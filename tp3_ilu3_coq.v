From Coq Require Import Arith List Lia.
Import ListNotations.

Fixpoint sorted (l:list nat): Prop :=
  match l with
    [] => True
  | x::l1 => x <=hd x l1 /\ sorted l1
  end.

Fixpoint insert x l :=
  match l with
    [] => [x]
  | y::l => if le_dec x y then x ::y::l else y::insert x l
  end.

(* TODO
  destruct sur l, destruct sur la condition d'un if
  *)
Lemma sorted_le: forall l, sorted l -> 
  forall a, a <= hd a l -> forall x, a < x -> a <= hd a (insert x l).
Proof.
  destruct l.
  - simpl.
    intros.
    lia.
  - simpl.
    intros.
    destruct (le_dec x n).
    -- simpl.
       lia.
    -- simpl.
       lia.
Qed.

(* TODO
  - induction sur l
  - destruct sur condition d'un if
  - utiliser (apply) sorted_le
  - lia pour l'arithmétique
*)
Lemma insert_sorted: forall l, sorted l -> forall x, sorted (insert x l).
Proof.
  induction l.
  - firstorder.
  - intros.
    simpl in *.
    destruct H as [H1 H2].
    destruct (le_dec x a) as [C1 | C2].
    -- simpl.
       repeat split.
       + firstorder.
       + firstorder.
       + firstorder.
    -- simpl.
       split.
       + firstorder.
         apply (sorted_le l H2 a H1 x).
         lia.
       + apply IHl.
         apply H2.
Qed.

Fixpoint sort l :=
  match l with
    [] => []
  | x::l => insert x (sort l)
  end.

(* TODO
  - induction sur l
  - utiliser insert_sorted
*)
Theorem sort_sorted: forall l, sorted (sort l).
Proof.
  induction l.
  intros.
  - easy.
  - simpl.
    apply insert_sorted.
    apply IHl.
Qed.

(**************************************************************)

Fixpoint split (l : list nat) :=
  match l with
  | [] => ([], [])
  | x::l => let (l1,l2) := split l in (x::l2,l1)
  end.

Lemma split_example : split [1; 2; 3; 4; 5] = ([1; 3; 5], [2; 4]).
Proof.
reflexivity.
Qed.

(* TODO
  - induction sur l
  - injection H en présence de H: (_,_) = split _
  - subst en présence de H:variable = ...
  - destruct (split l)  as [ll1 ll2] lorsque l n'apparait que dans (split l)
  - injection H en présence de H:(_,_)=(_,_)
  - rewrite Nat.add_comm pour la commutativité de l'addition
  - rewrite <-IHl pour appliquer l'hypothèse d'induction de droite à gauche
*)
Lemma length_split :
  forall l l1 l2, (l1,l2) = split l -> length l = length l1 + length l2.
Proof.
  induction l.
  simpl.
  intros.
  - injection H. 
    intros.
    subst.
    easy.
  - simpl.
    intros.
    destruct (split l) as [ll1 ll2].
    injection H.
    intros.
    subst.
    simpl.
    rewrite Nat.add_comm.
    rewrite <- IHl.
    firstorder.
    firstorder.
Qed.

(*
  TODO
  - destruct l (pas d'induction)
  - destruct (split l) as [ll1 ll2] en présence de let (l1,l2):=split l in ...
  - injection H en présence de H:(_,_)=(_,_)
  - discriminate en présence du but _::_ <> []
*)

Lemma split_nel :
  forall l l1 l2, (l1,l2) = split l -> length l > 1 -> l1 <> [].
Proof.
  destruct l.
  - simpl.
    intros.
    injection H.
    intros.
    subst.
    easy.
  - simpl.
    intros.
    destruct (split l) as [ll1 ll2].
    injection H.
    intros.
    subst.
    discriminate.
Qed.

(* TODO
  mêmes consignes + utiliser lia sur de l'arithmétique
*)
Lemma split_ner :
  forall l l1 l2, (l1,l2) = split l -> length l > 1 -> l2 <> [].
Proof.
destruct l.
- easy.
- simpl.
  destruct l.
  -- simpl.
     intros l1 l2 H Hlength.
     lia.
  -- simpl.
     destruct (split l) as [ll1 ll2].
     intros l1 l2 H Hlength.
     injection H as H1 H2.
     subst l2.
     easy.
Qed.

Fixpoint merge (xs:list nat) : list nat -> list nat := 
  match xs with 
    | nil => fun ys => ys
    | (x::xs') => 
      (fix inner_merge (ys:list nat) : list nat := 
         match ys with 
           | nil => x::xs'
           | y::ys' => if le_dec x y then 
                         x :: (merge xs' (y::ys'))
                       else 
                         y :: (inner_merge ys')
         end)
  end.

(* TODO
  preuve plus compliquée
    induction sur l1 puis dans le cas général induction sur l2
    ...
*)
Lemma merge_sorted: forall l1 l2, sorted l1 -> sorted l2 -> sorted (merge l1 l2).
Proof.
  induction l1.
  - simpl; auto.
  - simpl; induction l2; intros; auto.
  destruct (le_dec a a0) as [C1 | C2].
    -- split.
      + destruct l1.
        ++ simpl.
           apply C1.
        ++ simpl.
           destruct le_dec.
              * simpl. 
                simpl in H.
                apply H.
              * simpl.
                apply C1.
      + apply IHl1.
        destruct H as [H1 H2].
        ++ apply H2.
        ++ apply H0.
   -- assert (a0 < a) by lia.
      simpl.
      split.
      + inversion H0.
        destruct l2 as [| t q].
        ++ simpl.
           lia.
        ++ destruct (le_dec a t).
           * simpl.
             lia.
           * apply H2.
      + apply IHl2.
        ++ apply H.
        ++ assert (Hsorted : forall e l, sorted (e :: l) -> sorted l).
           * simpl. 
              intros.
              destruct H2 as [H3 H4].
              apply H4.
           * apply Hsorted in H0.
           apply H0.
Qed.

Require Import Recdef.

Function msort l {measure length l} := 
  match l with
     [] => []
  | [x] => [x]
  | _ => let (l1,l2) := split l in merge (msort l1) (msort l2)
  end.
Proof.
  - intros.
     symmetry in teq1.
     generalize (split_nel _ _ _ teq1); intro.
     generalize (split_ner _ _ _ teq1); intro.
     apply length_split in teq1.
     simpl in *.
     assert (length l2 > 0).
     destruct l2; simpl in *; try lia.
     exfalso; apply H; auto with arith.
     lia.
  - intros.
     symmetry in teq1.
     generalize (split_nel _ _ _ teq1); intro.
     generalize (split_ner _ _ _ teq1); intro.
     apply length_split in teq1.
     simpl in *.
     assert (length l3 > 0).
     destruct l3; simpl in *; try lia.
     exfalso; apply H0; auto with arith.
     lia.
Qed.

(* TODO
  induction sur n
  compliqué...
*)
Lemma msort_sortedN: forall n, forall l, length l <= n -> sorted (msort l).
Proof.
  induction n; simpl; intros; auto.
  - destruct l; simpl in *; auto.
      -- rewrite msort_equation; simpl; auto.
      -- simpl in H; lia. 
  - rewrite msort_equation.
    destruct l.
    -- easy.
    -- simpl in H.
       assert (length l <= n) by lia.
       destruct l.
       + easy.
       + simpl in *.
         remember (split l) as Hsplit.
         destruct Hsplit as [ll1 ll2].
         assert (Hl : (length ll1 + length ll2) = length l).
         {
            symmetry.
            apply length_split.
            apply HeqHsplit.
         }
         apply merge_sorted.
         ++ specialize IHn with (n0 :: ll1) as IHn1.
            apply IHn1.
            simpl.
            lia.
         ++ specialize IHn with (n1 :: ll2).
            apply IHn.
            assert (length ll2 <= length l) by lia.
            simpl.
            lia.
Qed.

Theorem msort_sorted: forall l, sorted (msort l).
Proof.
  intro.
  apply (msort_sortedN (length l)); auto.
Qed.


