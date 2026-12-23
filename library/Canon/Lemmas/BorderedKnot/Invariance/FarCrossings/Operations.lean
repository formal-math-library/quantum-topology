/-
Two far crossings on lists of letters, in both orders.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.PointLetters
import Canon.Lemmas.BorderedKnot.Invariance.CrossingWordGradings
import Canon.Lemmas.BorderedKnot.Invariance.FarCrossings.Lift

/-!
# The operations of two far crossings

The box product of two far crossings has the same operations on lists of letters in either order,
along the exchange of the generators.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.CrossingLocal.pairOp`: the operations of one crossing below another on states.

## Main results

* `BorderedKnot.CrossingLocal.pairOp_comm`: the two orders.
-/

namespace BorderedKnot.CrossingLocal

open SliceState SliceAlgebra DAOperations Coefficients

attribute [local instance] Classical.propDecidable

variable {m k i j : ℕ} {S : Finset ℕ}

/-- The generators of a crossing of either kind as states of the crossing. -/
def kindEquiv : ∀ (p : Bool), (crossingOf p m k S i).Gen ≃ CrossingState m k i
  | true => Equiv.refl _
  | false => Equiv.refl _

/-- The states of a generator of a crossing of either kind. -/
theorem kindEquiv_ends (p : Bool) (g : (crossingOf p m k S i).Gen) :
    (crossingOf p m k S i).right g = (kindEquiv p g).upper ∧
      (crossingOf p m k S i).left g = (kindEquiv p g).lower := by
  cases p <;> exact ⟨rfl, rfl⟩

/-- The operations of a crossing of either kind on its states. -/
theorem op_eq_kindOp (p : Bool) (g h : (crossingOf p m k S i).Gen)
    (as : List (PureElement m k S)) :
    (crossingOf p m k S i).op g as h = kindOp p S (kindEquiv p g) as (kindEquiv p h) := by
  cases p <;> rfl

/-- A crossing takes at most two inputs. -/
theorem kindOp_of_length (p : Bool) (X Y : CrossingState m k i) {as : List (PureElement m k S)}
    (h : 2 < as.length) : kindOp p S X as Y = 0 := by
  obtain ⟨g, rfl⟩ := (kindEquiv (S := S) p).surjective X
  obtain ⟨g', rfl⟩ := (kindEquiv (S := S) p).surjective Y
  rw [← op_eq_kindOp]
  exact crossingOf_length p g as g' h

/-- An element has no weight and no exterior generator at a crossing. -/
def IsClearElem (i : ℕ) {T : Finset ℕ} (a : SliceAlgebra m k T) : Prop :=
  ∀ b, coeff a b ≠ 0 → IsClear i b.weight b.gens

/-- Inputs without weight away from a crossing give outputs without weight there. -/
theorem isClearElem_kindOp (hf : IsFar i j) (p : Bool) (X Y : CrossingState m k j)
    {as : List (PureElement m k S)} (has : ∀ a ∈ as, IsClear i a.weight a.gens) :
    IsClearElem i (kindOp p S X as Y) := by
  obtain ⟨g, rfl⟩ := (kindEquiv (S := S) p).surjective X
  obtain ⟨g', rfl⟩ := (kindEquiv (S := S) p).surjective Y
  rw [← op_eq_kindOp]
  intro b hb
  have hi := (kindEquiv (S := S) p g).2.1
  have key : ∀ t, (t = i ∨ t = i + 1) → b.totalWeight t = 0 := fun t ht => by
    by_cases htm : t ∈ Finset.Icc 1 m
    swap
    · rw [Finset.mem_Icc] at htm
      have hg : t ∉ b.gens := fun e => by
        have := Finset.mem_Icc.1 (Finset.mem_inter.1 (b.gens_subset e)).2
        omega
      simp [PureElement.totalWeight, hg, b.support t (by omega)]
    have hne : t ≠ j ∧ t ≠ j + 1 := by rcases hf with e | e <;> omega
    have hbal := crossingOf_balance p hb htm
    have hgr : ∀ z : (crossingOf p m k S j).Gen, crossingOfGrading p z t = 0 := fun z => by
      cases p <;> simp [crossingOfGrading, crossingGrading, hne.1, hne.2]
    have hin : inputWeight as t = 0 := by
      refine List.sum_eq_zero fun v hv => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      rcases ht with rfl | rfl <;>
        simp [PureElement.totalWeight, (has a ha).left_weight, (has a ha).right_weight,
          (has a ha).left_gens, (has a ha).right_gens]
    rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2, hgr, hgr, hin] at hbal
    have : (b.totalWeight t : ℚ) = 0 := by
      split_ifs at hbal <;> push_cast at hbal <;> linarith
    exact_mod_cast this
  have h1 := key i (Or.inl rfl)
  have h2 := key (i + 1) (Or.inr rfl)
  simp only [PureElement.totalWeight] at h1 h2
  refine ⟨by omega, by omega, fun e => ?_, fun e => ?_⟩
  · rw [if_pos e] at h1
    omega
  · rw [if_pos e] at h2
    omega

/-- Two inputs, one of them without weight at the crossing, give nothing. -/
theorem kindOp_pair_eq_zero (p : Bool) (X Y : CrossingState m k i) (a b : PureElement m k S)
    (h : IsClear i a.weight a.gens ∨ IsClear i b.weight b.gens) :
    kindOp p S X [a, b] Y = 0 := by
  obtain ⟨g, rfl⟩ := (kindEquiv (S := S) p).surjective X
  obtain ⟨g', rfl⟩ := (kindEquiv (S := S) p).surjective Y
  rw [← op_eq_kindOp]
  exact DDWindow.crossingOf_op_two_eq_zero p g g' a b
    (h.imp (fun e => ⟨e.left_weight, e.right_weight⟩) fun e => ⟨e.left_weight, e.right_weight⟩)

/-- Two elements, one of them without weight at the crossing, give nothing. -/
theorem extend_pair_eq_zero (p : Bool) (X Y : CrossingState m k i) {u v : SliceAlgebra m k S}
    (h : IsClearElem i u ∨ IsClearElem i v) :
    extend (fun a => extend (fun b => kindOp p S X [a, b] Y) v) u = 0 := by
  refine toFinsupp.injective ?_
  rw [toFinsupp_extend, Coefficients.spread_congr (g := fun _ => 0) fun a ha => ?_, map_zero]
  · simp [Coefficients.spread, Finsupp.linearCombination_apply]
  · rw [toFinsupp_extend, Coefficients.spread_congr (g := fun _ => 0) fun b hb => ?_]
    · simp [Coefficients.spread, Finsupp.linearCombination_apply]
    · rw [kindOp_pair_eq_zero p X Y a b (h.imp (fun e => e a (Finsupp.mem_support_iff.1 ha))
        fun e => e b (Finsupp.mem_support_iff.1 hb)), map_zero]

/-- The operations of a crossing `p` below a crossing `q` on their states. -/
noncomputable def pairOp (p q : Bool) (S : Finset ℕ) (A : CrossingState m k j)
    (B : CrossingState m k i) (A' : CrossingState m k j) (B' : CrossingState m k i)
    (as : List (PureElement m k S)) :
    SliceAlgebra m k ((S.image (Equiv.swap j (j + 1))).image (Equiv.swap i (i + 1))) :=
  (if as = [] ∧ A = A' then kindOp p _ B [] B' else 0) +
    extend (fun u => kindOp p _ B [u] B') (kindOp q S A as A') +
    splitSum (fun u v => ∑ Z : CrossingState m k j, extend (fun a => extend
      (fun b => kindOp p _ B [a, b] B') (kindOp q S Z v A')) (kindOp q S A u Z)) as

variable {p q : Bool} {A A' A₁ A₁' : CrossingState m k j} {B B' B₀ B₀' : CrossingState m k i}

/-- No outputs at the lower crossing from a part without weight at it. -/
theorem sum_pair_eq_zero (hf : IsFar i j) {u v : List (PureElement m k S)}
    (h : (∀ a ∈ u, IsClear i a.weight a.gens) ∨ ∀ a ∈ v, IsClear i a.weight a.gens) :
    ∑ Z : CrossingState m k j, extend (fun a => extend
      (fun b => kindOp p _ B [a, b] B') (kindOp q S Z v A')) (kindOp q S A u Z) = 0 :=
  Finset.sum_eq_zero fun Z _ => extend_pair_eq_zero p B B'
    (h.imp (fun e => isClearElem_kindOp hf q A Z e) fun e => isClearElem_kindOp hf q Z A' e)

/-- A cut of a list of more than one letter with a part that is no single letter. -/
theorem sum_pair_eq_zero_of_length (hf : IsFar i j) {u v : List (PureElement m k S)}
    (hu : ∀ a ∈ u, IsClear i a.weight a.gens ∨ IsClear j a.weight a.gens)
    (hv : ∀ a ∈ v, IsClear i a.weight a.gens ∨ IsClear j a.weight a.gens)
    (h : u.length ≠ 1 ∨ v.length ≠ 1) :
    ∑ Z : CrossingState m k j, extend (fun a => extend
      (fun b => kindOp p _ B [a, b] B') (kindOp q S Z v A')) (kindOp q S A u Z) = 0 := by
  have key : ∀ {w : List (PureElement m k S)},
      (∀ a ∈ w, IsClear i a.weight a.gens ∨ IsClear j a.weight a.gens) → w.length ≠ 1 →
      (∀ X Y : CrossingState m k j, kindOp q S X w Y = 0) ∨
        ∀ a ∈ w, IsClear i a.weight a.gens := by
    intro w hw hl
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
    · exact Or.inr fun a ha => absurd ha List.not_mem_nil
    · exact absurd rfl hl
    · simp only [List.forall_mem_cons] at hw ⊢
      rcases hw.1 with ha | ha
      · rcases hw.2.1 with hb | hb
        · exact Or.inr ⟨ha, hb, fun _ e => absurd e List.not_mem_nil⟩
        · exact Or.inl fun X Y => kindOp_pair_eq_zero q X Y a b (Or.inr hb)
      · exact Or.inl fun X Y => kindOp_pair_eq_zero q X Y a b (Or.inl ha)
    · exact Or.inl fun X Y => kindOp_of_length q X Y (by simp)
  rcases h with h | h
  · rcases key hu h with e | e
    · exact Finset.sum_eq_zero fun Z _ => by rw [e, map_zero]
    · exact sum_pair_eq_zero hf (Or.inl e)
  · rcases key hv h with e | e
    · refine Finset.sum_eq_zero fun Z _ => ?_
      rw [e]
      simp only [map_zero]
      exact LinearMap.congr_fun (g := 0) (ext_basisElem fun _ => by simp) _
    · exact sum_pair_eq_zero hf (Or.inr e)

/-- Renaming back. -/
theorem renamePoints_renamePoints {T T' : Finset ℕ} (h : T = T') (h' : T' = T)
    (a : SliceAlgebra m k T) : renamePoints h' (renamePoints h a) = a := by
  subst h
  rfl

/-- A letter is clear of one of two far crossings and has its weight at one point. -/
theorem clear_of_isLetter (hf : IsFar i j) {a : PureElement m k S} (ha : a.IsLetter) :
    (IsClear i a.weight a.gens ∨ IsClear j a.weight a.gens) ∧ IsPointWeight a.weight := by
  obtain ⟨t, -, h0⟩ := ha
  have hoff : ∀ u, u ≠ t → a.weight u = 0 ∧ u ∉ a.gens := fun u hu => by
    have e := h0 u hu
    simp only [PureElement.totalWeight] at e
    split_ifs at e with hg
    exact ⟨by omega, hg⟩
  refine ⟨?_, t, fun u hu => (hoff u hu).1⟩
  have hc : ∀ {c}, c ≠ t → c + 1 ≠ t → IsClear c a.weight a.gens := fun h1 h2 =>
    ⟨(hoff _ h1).1, (hoff _ h2).1, (hoff _ h1).2, (hoff _ h2).2⟩
  by_cases h : i ≠ t ∧ i + 1 ≠ t
  · exact Or.inl (hc h.1 h.2)
  · refine Or.inr (hc ?_ ?_) <;> rcases hf with e | e <;> omega

/-- One letter clear of the upper crossing passes it. -/
theorem renamePoints_one (hf : IsFar i j) (h : IsSquare A B B₀ A₁)
    (h' : IsSquare A' B' B₀' A₁') (p q : Bool) (a : PureElement m k S)
    (hl : a.left = A.upper) (hr : a.right = A'.upper) (hc : IsClear j a.weight a.gens) :
    renamePoints (image_swap_comm hf S)
        (extend (fun u => kindOp p _ B [u] B') (kindOp q S A [a] A')) =
      extend (fun u => kindOp q _ A₁ [u] A₁') (kindOp p S B₀ [a] B₀') := by
  have hP := possible_weight a
  rw [hl, hr] at hP
  have e := lift_one hf p q h h' hP a.gens_subset hc
  rwa [dataElem, ← hl, ← hr, PureElement.ofData_self, ofOption, extend_basisElem,
    extend_basisElem] at e

/-- Operations at states that the inputs do not join vanish. -/
theorem kindOp_eq_zero_of_not_composable (p : Bool) (X Y : CrossingState m k i)
    {as : List (PureElement m k S)} (h : ¬ Composable X.upper as Y.upper) :
    kindOp p S X as Y = 0 := by
  obtain ⟨g, rfl⟩ := (kindEquiv (S := S) p).surjective X
  obtain ⟨g', rfl⟩ := (kindEquiv (S := S) p).surjective Y
  rw [← op_eq_kindOp]
  by_contra e
  refine h ?_
  have := (crossingOf_isDABimodule p).incoming g as g' e
  rwa [(kindEquiv_ends p g).1, (kindEquiv_ends p g').1] at this

/-- Two far crossings have the same operations on lists of letters in both orders. -/
theorem pairOp_comm (hf : IsFar i j) (h : IsSquare A B B₀ A₁) (h' : IsSquare A' B' B₀' A₁')
    (p q : Bool) (as : List (PureElement m k S)) (has : ∀ a ∈ as, a.IsLetter) :
    renamePoints (image_swap_comm hf S) (pairOp p q S A B A' B' as) =
      pairOp q p S B₀ A₁ B₀' A₁' as := by
  have hcl : ∀ a ∈ as, (IsClear i a.weight a.gens ∨ IsClear j a.weight a.gens) ∧
      IsPointWeight a.weight := fun a ha => clear_of_isLetter hf (has a ha)
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp only [pairOp, true_and, Coefficients.splitSum]
    rw [sum_pair_eq_zero hf (Or.inl fun a ha => absurd ha List.not_mem_nil),
      sum_pair_eq_zero hf.symm (Or.inl fun a ha => absurd ha List.not_mem_nil), add_zero,
      add_zero, map_add, lift_nil hf p q h h']
    refine (add_comm _ _).trans (congrArg (· + _) ?_)
    rw [← lift_nil hf.symm q p h.symm h'.symm, renamePoints_renamePoints]
  · obtain ⟨hc, -⟩ := hcl a List.mem_cons_self
    have hz : ∀ {n n' : ℕ} (hnn : IsFar n n') (r r' : Bool) (C C' : CrossingState m k n')
        (D D' : CrossingState m k n), splitSum (fun u v => ∑ Z : CrossingState m k n',
          extend (fun x => extend (fun y => kindOp r _ D [x, y] D') (kindOp r' S Z v C'))
            (kindOp r' S C u Z)) [a] = 0 := fun hnn r r' C C' D D' => by
      simp only [Coefficients.splitSum]
      rw [sum_pair_eq_zero hnn (Or.inl fun x hx => absurd hx List.not_mem_nil),
        sum_pair_eq_zero hnn (Or.inr fun x hx => absurd hx List.not_mem_nil), add_zero]
    simp only [pairOp, hz hf, hz hf.symm, List.cons_ne_self, false_and, if_false,
      zero_add, add_zero]
    by_cases hcomp : a.left = A.upper ∧ a.right = A'.upper
    swap
    · rw [kindOp_eq_zero_of_not_composable q A A' (as := [a]) hcomp,
        kindOp_eq_zero_of_not_composable p B₀ B₀' (as := [a]) fun e =>
          hcomp ⟨e.1.trans h.top, e.2.trans h'.top⟩]
      simp only [map_zero]
    rcases hc with hc | hc
    · rw [← renamePoints_one hf.symm h.symm h'.symm q p a (hcomp.1.trans h.top.symm)
        (hcomp.2.trans h'.top.symm) hc, renamePoints_renamePoints]
    · exact renamePoints_one hf h h' p q a hcomp.1 hcomp.2 hc
  · simp only [List.forall_mem_cons] at hcl
    obtain ⟨⟨hca, hpa⟩, ⟨hcb, hpb⟩, -⟩ := hcl
    have hz : ∀ {n n' : ℕ} (hnn : IsFar n n') (r r' : Bool) (C C' : CrossingState m k n')
        (D D' : CrossingState m k n),
        (IsClear n a.weight a.gens ∨ IsClear n' a.weight a.gens) →
        (IsClear n b.weight b.gens ∨ IsClear n' b.weight b.gens) →
        splitSum (fun u v => ∑ Z : CrossingState m k n',
          extend (fun x => extend (fun y => kindOp r _ D [x, y] D') (kindOp r' S Z v C'))
            (kindOp r' S C u Z)) [a, b] =
        ∑ Z : CrossingState m k n', extend (fun x => extend (fun y => kindOp r _ D [x, y] D')
          (kindOp r' S Z [b] C')) (kindOp r' S C [a] Z) := fun hnn r r' C C' D D' e1 e2 => by
      simp only [Coefficients.splitSum]
      rw [sum_pair_eq_zero_of_length hnn (u := []) (v := [a, b]) (by simp)
          (by simpa using And.intro e1 e2) (Or.inl (by simp)),
        sum_pair_eq_zero_of_length hnn (u := [a, b]) (v := []) (by simpa using And.intro e1 e2)
          (by simp) (Or.inr (by simp)), zero_add, add_zero]
    simp only [pairOp, reduceCtorEq, false_and, if_false, zero_add, map_add]
    rw [hz hf p q A A' B B' hca hcb, hz hf.symm q p B₀ B₀' A₁ A₁' hca.symm hcb.symm]
    by_cases hj : IsClear j a.weight a.gens ∧ IsClear j b.weight b.gens
    · rw [kindOp_pair_eq_zero q A A' a b (Or.inl hj.1), map_zero, map_zero, zero_add,
        sum_pair_eq_zero hf.symm (Or.inl (by simpa using hj.1)), add_zero]
      by_cases hcomp : a.left = A.upper ∧ b.left = a.right ∧ b.right = A'.upper
      · exact lift_two hf p q h h' a b hpa hpb hj.1 hj.2 hcomp.1 hcomp.2.1 hcomp.2.2
      · rw [kindOp_eq_zero_of_not_composable p B₀ B₀' (as := [a, b]) fun e =>
          hcomp ⟨e.1.trans h.top, e.2.1, e.2.2.trans h'.top⟩, map_zero,
          Finset.sum_eq_zero fun Z _ => ?_, map_zero]
        by_cases e1 : a.left = A.upper ∧ a.right = Z.upper
        · rw [kindOp_eq_zero_of_not_composable q Z A' (as := [b]) fun e =>
            hcomp ⟨e1.1, e.1.trans e1.2.symm, e.2⟩]
          simp only [map_zero]
          exact LinearMap.congr_fun (g := 0) (ext_basisElem fun _ => by simp) _
        · rw [kindOp_eq_zero_of_not_composable q A Z (as := [a]) e1, map_zero]
    by_cases hi : IsClear i a.weight a.gens ∧ IsClear i b.weight b.gens
    · rw [kindOp_pair_eq_zero p B₀ B₀' a b (Or.inl hi.1), map_zero, zero_add,
        sum_pair_eq_zero hf (Or.inl (by simpa using hi.1)), map_zero, add_zero]
      by_cases hcomp : a.left = B₀.upper ∧ b.left = a.right ∧ b.right = B₀'.upper
      · rw [← lift_two hf.symm q p h.symm h'.symm a b hpa hpb hi.1 hi.2 hcomp.1 hcomp.2.1
          hcomp.2.2, renamePoints_renamePoints]
      · rw [kindOp_eq_zero_of_not_composable q A A' (as := [a, b]) fun e =>
          hcomp ⟨e.1.trans h.top.symm, e.2.1, e.2.2.trans h'.top.symm⟩, map_zero, map_zero,
          Finset.sum_eq_zero fun Z _ => ?_]
        by_cases e1 : a.left = B₀.upper ∧ a.right = Z.upper
        · rw [kindOp_eq_zero_of_not_composable p Z B₀' (as := [b]) fun e =>
            hcomp ⟨e1.1, e.1.trans e1.2.symm, e.2⟩]
          simp only [map_zero]
          exact LinearMap.congr_fun (g := 0) (ext_basisElem fun _ => by simp) _
        · rw [kindOp_eq_zero_of_not_composable p B₀ Z (as := [a]) e1, map_zero]
    have hmix : (IsClear j a.weight a.gens ∧ IsClear i b.weight b.gens) ∨
        (IsClear i a.weight a.gens ∧ IsClear j b.weight b.gens) := by tauto
    rcases hmix with ⟨ea, eb⟩ | ⟨ea, eb⟩
    · rw [kindOp_pair_eq_zero q A A' a b (Or.inl ea), kindOp_pair_eq_zero p B₀ B₀' a b
        (Or.inr eb), sum_pair_eq_zero hf (Or.inr (by simpa using eb)),
        sum_pair_eq_zero hf.symm (Or.inl (by simpa using ea))]
      simp only [map_zero, add_zero]
    · rw [kindOp_pair_eq_zero q A A' a b (Or.inr eb), kindOp_pair_eq_zero p B₀ B₀' a b
        (Or.inl ea), sum_pair_eq_zero hf (Or.inl (by simpa using ea)),
        sum_pair_eq_zero hf.symm (Or.inr (by simpa using eb))]
      simp only [map_zero, add_zero]
  · have hlen : 2 < (a :: b :: c :: r).length := by simp
    have hz : ∀ {n n' : ℕ} (hnn : IsFar n n') (r₀ r' : Bool) (C C' : CrossingState m k n')
        (D D' : CrossingState m k n),
        (∀ x ∈ a :: b :: c :: r, IsClear n x.weight x.gens ∨ IsClear n' x.weight x.gens) →
        splitSum (fun u v => ∑ Z : CrossingState m k n',
          extend (fun x => extend (fun y => kindOp r₀ _ D [x, y] D') (kindOp r' S Z v C'))
            (kindOp r' S C u Z)) (a :: b :: c :: r) = 0 := fun hnn r₀ r' C C' D D' hh => by
      rw [Duality.splitSum_congr_of_append (f' := fun _ _ => 0) _ fun u v huv => ?_,
        Coefficients.splitSum_zero]
      refine sum_pair_eq_zero_of_length hnn (fun x hx => hh x (by rw [← huv]; simp [hx]))
        (fun x hx => hh x (by rw [← huv]; simp [hx])) ?_
      have := congrArg List.length huv
      simp only [List.length_append, List.length_cons] at this
      omega
    simp only [pairOp, reduceCtorEq, false_and, if_false, zero_add, kindOp_of_length _ _ _ hlen,
      map_zero]
    rw [hz hf p q A A' B B' fun x hx => (hcl x hx).1,
      hz hf.symm q p B₀ B₀' A₁ A₁' fun x hx => (hcl x hx).1.symm, map_zero]

end BorderedKnot.CrossingLocal
