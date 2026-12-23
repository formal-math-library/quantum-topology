/-
The commutation of two far crossings.
-/
import Canon.Lemmas.BorderedKnot.Duality.Relabel
import Canon.Lemmas.BorderedKnot.Invariance.FarCrossings.Operations

/-!
# Two far crossings change their heights

The words of two far crossings in the two orders have the same operations on lists of letters, so
their bimodules are equivalent and changing the heights keeps products up to equivalence.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.isInvariantMove_crossings_far`: the move.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations CrossingLocal Coefficients

attribute [local instance] Classical.propDecidable

variable {m k i j : ℕ} {S : Finset ℕ}

/-- The states of two crossings, the one at `j` above the one at `i`. -/
abbrev CrossingPair (m k i j : ℕ) : Type :=
  {v : CrossingState m k j × CrossingState m k i // v.2.upper = v.1.lower}

/-- The generators of a crossing above the straight bimodule. -/
def singleEquiv (q : Bool) :
    (crossingWord m k S [(q, j)]).Gen ≃ CrossingState m k j where
  toFun g := kindEquiv q g.1.1
  invFun A := ⟨((kindEquiv q).symm A, A.upper), by
    exact (kindEquiv_ends q _).1.trans (congrArg CrossingState.upper
      ((kindEquiv q).apply_symm_apply A))⟩
  left_inv g := by
    refine Subtype.ext (Prod.ext ((kindEquiv q).symm_apply_apply _) ?_)
    exact (kindEquiv_ends q g.1.1).1.symm.trans g.2
  right_inv A := (kindEquiv q).apply_symm_apply A

/-- A crossing above the straight bimodule has the operations of the crossing. -/
theorem box_straight_op (q : Bool) (X Y : (crossingOf q m k S j).Gen) (e e' : IdemState m k)
    (hX : (crossingOf q m k S j).right X = e) (hY : (crossingOf q m k S j).right Y = e')
    (as : List (PureElement m k S)) :
    ((crossingOf q m k S j).box (straight m k S)).op ⟨(X, e), hX⟩ as ⟨(Y, e'), hY⟩ =
      (crossingOf q m k S j).op X as Y := by
  refine (box_op_of_length_two (X := crossingOf q m k S j) (Y := straight m k S)
    (crossingOf_length q) ⟨(X, e), hX⟩ ⟨(Y, e'), hY⟩ as).trans ?_
  subst hX hY
  dsimp only
  have hin := (crossingOf_isDABimodule (m := m) (k := k) (S := S) (i := j) q).incoming X as Y
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp only [true_and, Coefficients.splitSum, map_zero, Finset.sum_const_zero, add_zero]
    split_ifs with he
    · rfl
    · exact (by_contra fun e => he (hin e) : _ = (0 : SliceAlgebra _ _ _)).symm
  · have hz : ∀ v : SliceAlgebra m k S, extend (fun _ : PureElement m k S =>
        (0 : SliceAlgebra m k (S.image (Equiv.swap j (j + 1))))) v = 0 := fun v =>
      LinearMap.congr_fun (g := 0) (ext_basisElem fun _ => by simp) v
    simp only [reduceCtorEq, false_and, if_false, Coefficients.splitSum, map_zero, hz,
      Finset.sum_const_zero, add_zero, zero_add]
    split_ifs with hc
    · rw [extend_basisElem]
    · rw [map_zero]
      exact (by_contra fun e => hc (hin e) : _ = (0 : SliceAlgebra _ _ _)).symm
  · have hz : ∀ v : SliceAlgebra m k S, extend (fun _ : PureElement m k S =>
        (0 : SliceAlgebra m k (S.image (Equiv.swap j (j + 1))))) v = 0 := fun v =>
      LinearMap.congr_fun (g := 0) (ext_basisElem fun _ => by simp) v
    simp only [reduceCtorEq, false_and, if_false, Coefficients.splitSum, map_zero, hz,
      Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_eq_single a.right]
    rotate_left
    · intro z _ hne
      rw [if_neg fun e : a.left = _ ∧ a.right = z => hne e.2.symm, map_zero]
    · simp
    by_cases hc : a.left = (crossingOf q m k S j).right X ∧ b.left = a.right ∧
        b.right = (crossingOf q m k S j).right Y
    · rw [if_pos (And.intro hc.1 rfl), if_pos (And.intro hc.2.1 hc.2.2), extend_basisElem,
        extend_basisElem]
    · rw [(by_contra fun e => hc (hin e) :
        (crossingOf q m k S j).op X [a, b] Y = (0 : SliceAlgebra _ _ _))]
      by_cases h1 : b.left = a.right ∧ b.right = (crossingOf q m k S j).right Y
      · rw [if_neg fun e : a.left = _ ∧ a.right = a.right => hc ⟨e.1, h1.1, h1.2⟩, map_zero]
      · rw [if_neg h1]
        simp only [map_zero, hz]
  · have hlen : 2 < (a :: b :: c :: r).length := by simp
    have hsplit : ∀ u v : List (PureElement m k S), u ++ v = a :: b :: c :: r →
        ∑ z, extend (fun x => extend (fun y => (crossingOf q m k S j).op X [x, y] Y)
          ((straight m k S).op z v ((crossingOf q m k S j).right Y)))
          ((straight m k S).op ((crossingOf q m k S j).right X) u z) = 0 := fun u v huv => by
      have := congrArg List.length huv
      simp only [List.length_append, List.length_cons] at this
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hu : u.length = 1
      · rw [straight_op_of_length (show v.length ≠ 1 by omega)]
        simp only [map_zero]
        exact LinearMap.congr_fun (g := 0) (ext_basisElem fun _ => by simp) _
      · rw [straight_op_of_length hu, map_zero]
    rw [crossingOf_length q X _ Y hlen, if_neg (by simp), zero_add,
      Duality.splitSum_congr_of_append (f' := fun _ _ => 0) _ hsplit, Coefficients.splitSum_zero,
      add_zero]
    exact map_zero _

/-- The operations of a word of one crossing on its states. -/
theorem singleEquiv_op (q : Bool) (g h : (crossingWord m k S [(q, j)]).Gen)
    (as : List (PureElement m k S)) :
    (crossingWord m k S [(q, j)]).op g as h =
      kindOp q S (singleEquiv q g) as (singleEquiv q h) :=
  (box_straight_op q g.1.1 h.1.1 g.1.2 h.1.2 g.2 h.2 as).trans (op_eq_kindOp q g.1.1 h.1.1 as)

/-- The generators of two crossings as pairs of states. -/
def pairEquiv (p q : Bool) :
    (crossingWord m k S [(p, i), (q, j)]).Gen ≃ CrossingPair m k i j where
  toFun g := ⟨(singleEquiv q g.1.2, kindEquiv p g.1.1), by
    exact (kindEquiv_ends p g.1.1).1.symm.trans (g.2.trans (kindEquiv_ends q g.1.2.1.1).2)⟩
  invFun v := ⟨((kindEquiv p).symm v.1.2, (singleEquiv q).symm v.1.1), by
    refine (kindEquiv_ends p ((kindEquiv p).symm v.1.2)).1.trans ?_
    refine Eq.trans ?_ (kindEquiv_ends q ((kindEquiv q).symm v.1.1)).2.symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact v.2⟩
  left_inv g := Subtype.ext (Prod.ext ((kindEquiv p).symm_apply_apply _)
    ((singleEquiv q).symm_apply_apply _))
  right_inv v := Subtype.ext (Prod.ext ((singleEquiv q).apply_symm_apply _)
    ((kindEquiv p).apply_symm_apply _))

/-- The operations of two crossings on their states. -/
theorem pairEquiv_op (p q : Bool) (g h : (crossingWord m k S [(p, i), (q, j)]).Gen)
    (as : List (PureElement m k S)) :
    (crossingWord m k S [(p, i), (q, j)]).op g as h =
      CrossingLocal.pairOp p q S (pairEquiv p q g).1.1 (pairEquiv p q g).1.2 (pairEquiv p q h).1.1
        (pairEquiv p q h).1.2 as := by
  refine (box_op_of_length_two (X := crossingOf p m k (upwardBelow [(q, j)] S) i)
    (Y := crossingWord m k S [(q, j)]) (crossingOf_length p) g h as).trans ?_
  simp only [CrossingLocal.pairOp, pairEquiv, singleEquiv_op, op_eq_kindOp]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ rfl) ?_
  · exact ite_congr (propext (and_congr_right fun _ => (singleEquiv q).injective.eq_iff.symm))
      (fun _ => rfl) fun _ => rfl
  · refine Coefficients.splitSum_congr _ fun u v => ?_
    exact Fintype.sum_equiv (singleEquiv q) _ _ fun z => rfl

/-- The generators in the other order. -/
noncomputable def exchangeEquiv (hf : IsFar i j) : CrossingPair m k i j ≃ CrossingPair m k j i :=
  haveI sq := fun v : CrossingPair m k i j => exists_isSquare hf v.1.1 v.1.2 v.2
  haveI sq' := fun v : CrossingPair m k j i => exists_isSquare hf.symm v.1.1 v.1.2 v.2
  { toFun := fun v => ⟨((sq v).choose, (sq v).choose_spec.choose),
      (sq v).choose_spec.choose_spec.middle'⟩
    invFun := fun v => ⟨((sq' v).choose, (sq' v).choose_spec.choose),
      (sq' v).choose_spec.choose_spec.middle'⟩
    left_inv := fun v => by
      have h1 := (sq v).choose_spec.choose_spec
      generalize hw : (⟨((sq v).choose, (sq v).choose_spec.choose), h1.middle'⟩ :
        CrossingPair m k j i) = w
      have h2 := (sq' w).choose_spec.choose_spec
      subst hw
      refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (h2.corner.trans h1.corner')
        (h2.top.trans h1.top))) (Subtype.ext (Prod.ext (h2.corner'.trans h1.corner) ?_)))
      exact h2.middle'.trans ((congrArg CrossingState.lower (Subtype.ext (Prod.ext
        (h2.corner.trans h1.corner') (h2.top.trans h1.top)))).trans v.2.symm)
    right_inv := fun w => by
      have h1 := (sq' w).choose_spec.choose_spec
      generalize hv : (⟨((sq' w).choose, (sq' w).choose_spec.choose), h1.middle'⟩ :
        CrossingPair m k i j) = v
      have h2 := (sq v).choose_spec.choose_spec
      subst hv
      refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (h2.corner.trans h1.corner')
        (h2.top.trans h1.top))) (Subtype.ext (Prod.ext (h2.corner'.trans h1.corner) ?_)))
      exact h2.middle'.trans ((congrArg CrossingState.lower (Subtype.ext (Prod.ext
        (h2.corner.trans h1.corner') (h2.top.trans h1.top)))).trans w.2.symm) }

/-- The two orders of a pair of states form a square. -/
theorem exchangeEquiv_spec (hf : IsFar i j) (v : CrossingPair m k i j) :
    IsSquare v.1.1 v.1.2 (exchangeEquiv hf v).1.1 (exchangeEquiv hf v).1.2 :=
  (exists_isSquare hf v.1.1 v.1.2 v.2).choose_spec.choose_spec

/-- Far exchanges keep the membership of a position in the upward points. -/
theorem mem_image_swap_far {t : ℕ} (h : t ≠ i ∧ t ≠ i + 1) :
    t ∈ S.image (Equiv.swap i (i + 1)) ↔ t ∈ S := by
  refine Finset.mem_image.trans ⟨fun ⟨u, hu, e⟩ => ?_, fun e => ⟨t, e, ?_⟩⟩
  · have e' := congrArg (Equiv.swap i (i + 1)) e
    rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne h.1 h.2] at e'
    exact e' ▸ hu
  · exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

/-- The membership of the positions of a crossing in the upward points below a far one. -/
theorem mem_image_pair_far (hf : IsFar i j) {t : ℕ} (ht : t = i ∨ t = i + 1) :
    t ∈ (S.image (Equiv.swap j (j + 1))).image (Equiv.swap i (i + 1)) ↔
      t ∈ S.image (Equiv.swap i (i + 1)) := by
  rw [image_swap_comm hf]
  exact mem_image_swap_far (by rcases hf with e | e <;> omega)

/-- The Maslov contribution of a crossing does not see a far one. -/
theorem crossingOf_maslov_far (hf : IsFar i j) (p : Bool)
    (X : (crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).Gen)
    (Y : (crossingOf p m k S i).Gen) (hc : (kindEquiv p X).corner = (kindEquiv p Y).corner) :
    (crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).maslov X =
      (crossingOf p m k S i).maslov Y := by
  have hi := mem_image_pair_far (S := S) hf (Or.inl rfl)
  have hi' := mem_image_pair_far (S := S) hf (Or.inr rfl)
  have key : ∀ q : Corner,
      q.maslov ((S.image (Equiv.swap j (j + 1))).image (Equiv.swap i (i + 1))) i =
        q.maslov (S.image (Equiv.swap i (i + 1))) i := fun q => by
    simp only [Corner.maslov, Corner.betweenOutgoing, Corner.positiveSign, hi, hi']
    congr
  cases p
  · exact congrArg Neg.neg ((key _).trans (congrArg (Corner.maslov _ i) hc))
  · exact (key _).trans (congrArg (Corner.maslov _ i) hc)

/-- The refined grading of a crossing does not see a far one. -/
theorem crossingOfGrading_far (hf : IsFar i j) (p : Bool)
    (X : (crossingOf p m k (S.image (Equiv.swap j (j + 1))) i).Gen)
    (Y : (crossingOf p m k S i).Gen) (hc : (kindEquiv p X).corner = (kindEquiv p Y).corner)
    (t : ℕ) :
    crossingOfGrading p X t = crossingOfGrading p Y (Equiv.swap j (j + 1) t) := by
  have hi := mem_image_pair_far (S := S) hf (Or.inl rfl)
  have hi' := mem_image_pair_far (S := S) hf (Or.inr rfl)
  have hne : j ≠ i ∧ j ≠ i + 1 ∧ j + 1 ≠ i ∧ j + 1 ≠ i + 1 := by rcases hf with e | e <;> omega
  have key : ∀ (q : Corner) (u : ℕ),
      crossingGrading ((S.image (Equiv.swap j (j + 1))).image (Equiv.swap i (i + 1))) i q
          (Sum.inl u) =
        crossingGrading (S.image (Equiv.swap i (i + 1))) i q
          (Sum.inl (Equiv.swap j (j + 1) u)) := fun q u => by
    simp only [crossingGrading, Sum.elim_inl, hi, hi', Equiv.swap_apply_def]
    by_cases h1 : u = j
    · simp [h1, hne.1, hne.2.1, hne.2.2.1]
    · by_cases h2 : u = j + 1
      · simp [h2, hne.1, hne.2.1, hne.2.2.1]
      · simp [h1, h2]
  cases p
  · exact congrArg Neg.neg ((key _ t).trans
      (congrArg (fun q => crossingGrading _ i q (Sum.inl _)) hc))
  · exact (key _ t).trans (congrArg (fun q => crossingGrading _ i q (Sum.inl _)) hc)

/-- Operations that agree on letters, up to the name of the upward points, give an equivalence. -/
theorem isEquivalentAlong_retarget_of_letters {m₂ k₂ m₁ k₁ : ℕ} {T T' S₁ : Finset ℕ}
    (e : T' = T) {P : DAOperations m₂ k₂ T m₁ k₁ S₁} {Q : DAOperations m₂ k₂ T' m₁ k₁ S₁}
    (hP : P.IsDABimodule) (hQ : Q.IsDABimodule) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (hW : IsOrientedMatching m₂ T m₁ S₁ W) {grP : P.Gen → ℕ ⊕ ℕ → ℚ}
    {grQ : Q.Gen → ℕ ⊕ ℕ → ℚ}
    (harcP : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grP x (W p) = grP x p)
    (harcQ : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grQ x (W p) = grQ x p)
    (hAP : ∀ x, P.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, grP x p) / 2)
    (hAQ : ∀ x, Q.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, grQ x p) / 2)
    (hdegP : ∀ x as y b, coeff (P.op x as y) b ≠ 0 →
      Duality.HasDegree P W grP (-1) x (inputWeight as) (Duality.wordDegree as) y b)
    (hdegQ : ∀ x as y b, coeff (Q.op x as y) b ≠ 0 →
      Duality.HasDegree Q W grQ (-1) x (inputWeight as) (Duality.wordDegree as) y b)
    {n : ℕ} (hnP : ∀ x as y, n < as.length → P.op x as y = 0)
    (hnQ : ∀ x as y, n < as.length → Q.op x as y = 0)
    (s : P.Gen ≃ Q.Gen) (hleft : ∀ x, Q.left (s x) = P.left x)
    (hright : ∀ x, Q.right (s x) = P.right x) (hmaslov : ∀ x, Q.maslov (s x) = P.maslov x)
    (hgr : ∀ x, ∀ p ∈ boundaryPoints m₂ m₁, grQ (s x) p = grP x p)
    (hop : ∀ x w y, (∀ a ∈ w, a.IsLetter) →
      renamePoints e.symm (P.op x w y) = Q.op (s x) w (s y)) :
    P.IsEquivalentAlong W (Q.retarget e) := by
  subst e
  exact Duality.isEquivalentAlong_of_letters hP hQ hW harcP harcQ hAP hAQ hdegP hdegQ hnP hnQ s
    hleft hright hmaslov hgr hop

/-- The two orders of two far crossings are equivalent. -/
theorem crossingWord_isEquivalentAlong_far (hf : IsFar i j) (p q : Bool)
    (hst : ∀ x ∈ [(p, i), (q, j)], 1 ≤ x.2 ∧ x.2 + 1 ≤ m)
    (e : upwardBelow [(q, j), (p, i)] S = upwardBelow [(p, i), (q, j)] S) :
    (crossingWord m k S [(p, i), (q, j)]).IsEquivalentAlong (crossingWordArcs [(p, i), (q, j)])
      ((crossingWord m k S [(q, j), (p, i)]).retarget e) := by
  have hst' : ∀ x ∈ [(q, j), (p, i)], 1 ≤ x.2 ∧ x.2 + 1 ≤ m := fun x hx =>
    hst x (by simpa [or_comm] using hx)
  have hsw : ∀ t, Equiv.swap j (j + 1) (Equiv.swap i (i + 1) t) =
      Equiv.swap i (i + 1) (Equiv.swap j (j + 1) t) := fun t => by
    simp only [Equiv.swap_apply_def]
    rcases hf with h | h <;> split_ifs <;> omega
  have hperm : crossingWordPerm [(p, i), (q, j)] = crossingWordPerm [(q, j), (p, i)] :=
    Equiv.ext fun t => hsw t
  have harcs : crossingWordArcs [(p, i), (q, j)] = crossingWordArcs [(q, j), (p, i)] := by
    rw [crossingWordArcs_eq, crossingWordArcs_eq, hperm]
  let s := ((pairEquiv (m := m) (k := k) (S := S) p q).trans (exchangeEquiv hf)).trans
    (pairEquiv (m := m) (k := k) (S := S) q p).symm
  have hsq : ∀ x, IsSquare (pairEquiv p q x).1.1 (pairEquiv p q x).1.2
      (pairEquiv q p (s x)).1.1 (pairEquiv q p (s x)).1.2 := fun x => by
    simp only [s, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact exchangeEquiv_spec hf _
  refine isEquivalentAlong_retarget_of_letters e (crossingWord_isDABimodule hst)
    (crossingWord_isDABimodule hst') (crossingWordArcs_isOrientedMatching hst)
    (fun x p _ => crossingWordGrading_arc _ x p)
    (fun x p _ => harcs ▸ crossingWordGrading_arc _ x p) (crossingWord_alexander hst)
    (crossingWord_alexander hst') (crossingWord_hasDegree hst)
    (fun g as h b hb => harcs ▸ crossingWord_hasDegree hst' g as h b hb)
    (crossingWord_length _) (crossingWord_length _) s (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (fun x r _ => ?_) fun x w y hw => ?_
  · exact (kindEquiv_ends q _).2.trans (((hsq x).bottom hf).trans (kindEquiv_ends p _).2.symm)
  · refine ((s x).1.2.2.symm.trans (kindEquiv_ends p _).1).trans ((hsq x).top.trans ?_)
    exact (kindEquiv_ends q _).1.symm.trans x.1.2.2
  · change (crossingOf q m k _ j).maslov (s x).1.1 +
        ((crossingOf p m k S i).maslov (s x).1.2.1.1 + 0) =
      (crossingOf p m k _ i).maslov x.1.1 + ((crossingOf q m k S j).maslov x.1.2.1.1 + 0)
    have e1 : (crossingOf q m k (upwardBelow [(p, i)] S) j).maslov (s x).1.1 =
        (crossingOf q m k S j).maslov x.1.2.1.1 :=
      crossingOf_maslov_far hf.symm q _ _ (hsq x).corner'
    have e2 : (crossingOf p m k (upwardBelow [(q, j)] S) i).maslov x.1.1 =
        (crossingOf p m k S i).maslov (s x).1.2.1.1 :=
      crossingOf_maslov_far hf p _ _ (hsq x).corner.symm
    rw [e1, e2]
    ring
  · have hg : ∀ t, strandGrading [(q, j), (p, i)] (s x) t =
        strandGrading [(p, i), (q, j)] x t := fun t => by
      simp only [strandGrading, add_zero]
      have e1 : crossingOfGrading q (s x).1.1 t =
          crossingOfGrading q x.1.2.1.1 (Equiv.swap i (i + 1) t) :=
        crossingOfGrading_far hf.symm q _ _ (hsq x).corner' t
      have e2 : crossingOfGrading p x.1.1 t =
          crossingOfGrading p (s x).1.2.1.1 (Equiv.swap j (j + 1) t) :=
        crossingOfGrading_far hf p _ _ (hsq x).corner.symm t
      rw [e1, e2]
      ring
    rcases r with t | t
    · exact hg t
    · simp only [crossingWordGrading, Sum.elim_inr, hperm]
      exact hg _
  · rw [pairEquiv_op, pairEquiv_op]
    exact pairOp_comm hf (hsq x) (hsq y) p q w hw

/-- Two far crossings change their heights without changing products up to equivalence. -/
theorem isInvariantMove_crossings_far (p q : Bool) (c d : ℕ) (hd : c + 2 ≤ d) :
    IsInvariantMove [Piece.crossing p c, Piece.crossing q d]
      [Piece.crossing q d, Piece.crossing p c] := by
  have hmove : PieceMove (crossingPieces [(q, d), (p, c)]) (crossingPieces [(p, c), (q, d)]) := by
    cases p <;> cases q
    · simpa [crossingPieces, Piece.crossing, Diagram.Elementary.ends] using
        PieceMove.commute .crossNeg .crossNeg c d false false hd (by decide) (by decide)
    · simpa [crossingPieces, Piece.crossing, Diagram.Elementary.ends] using
        PieceMove.commute .crossNeg .crossPos c d false false hd (by decide) (by decide)
    · simpa [crossingPieces, Piece.crossing, Diagram.Elementary.ends] using
        PieceMove.commute .crossPos .crossNeg c d false false hd (by decide) (by decide)
    · simpa [crossingPieces, Piece.crossing, Diagram.Elementary.ends] using
        PieceMove.commute .crossPos .crossPos c d false false hd (by decide) (by decide)
  exact isInvariantMove_crossingWord [(q, d), (p, c)] [(p, c), (q, d)] hmove
    fun m k S _ _ _ hst e => crossingWord_isEquivalentAlong_far (Or.inr hd) q p
      (fun x hx => hst x (List.mem_append.2 (Or.inl hx))) e

end BorderedKnot
