/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.RowFrame

/-!
# Rows without states

When the vectors of the states outside the chosen sets are zero, so is the vector of a row one of
whose triangles has such a state or one of whose cuts has another degree than its slit.  So sums
over all labels of rows are sums over the rows.

## Main results

* `FieldTheoryResults.CouponRows.rowVector_eq_zero`: no row, no vector.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C]

/-- The vectors of a state without vectors are zero in every order of the corners. -/
theorem cornerState_eq_zero (a b c : J) (i : I₀) (h : B a b c i = 0) (h' : B' a b c i = 0)
    (x y z : Fin 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (cornerState S S' D B B' a b c i x y z hxy hxz hyz).1 = 0 ∧
      (cornerState S S' D B B' a b c i x y z hxy hxz hyz).2 = 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
      | exact absurd rfl hxy
      | exact absurd rfl hxz
      | exact absurd rfl hyz
      | simp [cornerState, labelledState, EdgeObjects.toOrder, EdgeObjects.swapFirst,
          EdgeObjects.swapLast, increasingState, TraceDual.bendR, TraceDual.bendL,
          TraceDual.unbendR, TraceDual.unbendL, pairsThree, h, h']

/-- The tree of a gap is zero when one of its two vectors is. -/
theorem gapMap_eq_zero (p across low up down : J) (i i' : I₀)
    (h : vec102 S S' D B B' p up across i = 0 ∨ vec201 S S' D B B' across low down i' = 0) :
    gapMap S S' D B B' p across low up down i i' = 0 := by
  rcases h with h | h <;> simp only [gapMap, node, h] <;> simp [MonoidalCategory.tensorHom_def]

/-- The tree of a slit and of the gap after it is zero when one of its four vectors is. -/
theorem slotMap_eq_zero (hi lo up down : J) (x : RowSlot J I₀)
    (h : vec012 S S' D B B' x.upRight up hi (x.state 0) = 0 ∨
      vec021 S S' D B B' lo x.cut down (x.state 1) = 0 ∨
      vec102 S S' D B B' x.upRight x.nextUp x.across (x.state 2) = 0 ∨
      vec201 S S' D B B' x.across x.cut x.nextLow (x.state 3) = 0) :
    slotMap S S' D B B' hi lo up down x = 0 := by
  rcases h with h | h | h | h
  · simp only [slotMap, node, h]; simp [monoidalComp, MonoidalCategory.tensorHom_def]
  · simp only [slotMap, h]; simp [monoidalComp, MonoidalCategory.tensorHom_def]
  · simp only [slotMap, node, gapMap_eq_zero S S' D B B' x.upRight x.across x.cut x.nextUp
      x.nextLow (x.state 2) (x.state 3) (.inl h)]
    simp [monoidalComp, MonoidalCategory.tensorHom_def]
  · simp only [slotMap, node, gapMap_eq_zero S S' D B B' x.upRight x.across x.cut x.nextUp
      x.nextLow (x.state 2) (x.state 3) (.inr h)]
    simp [monoidalComp, MonoidalCategory.tensorHom_def]

variable [MonoidalLinear k C] [RightRigidCategory C] {G : Type w}
  [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j)) [DecidableEq J] {st : J → J → J → Finset I₀}
  (hst : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0) (r : RimLabels J)

include hst in
omit [MonoidalLinear k C] [DecidableEq J] in
/-- A part of a row without rows is zero. -/
theorem slotsMap_eq_zero [DecidableEq J] : ∀ (ts : List (G × J × J)) (x : ℕ → RowSlot J I₀)
    (up down : J) (i : I₀), ¬ IsSlotsLabels deg st r ts x up down i →
      slotsMap S S' D B B' hR hS ts x (rowEnd S S' D B B' r i) up down = 0
  | [], x, up, down, i, h => by
    simp only [slotsMap, rowEnd]
    split
    · next hd =>
      rw [show vec012 S S' D B B' r.topRight up r.rightSide i = 0 from
        (cornerState_eq_zero S S' D B B' _ _ _ i (hst _ _ _ i fun hi => h ⟨hd, hi⟩).1
          (hst _ _ _ i fun hi => h ⟨hd, hi⟩).2 _ _ _ _ _ _).1]
      simp
      rfl
    · rfl
  | t :: ts, x, up, down, i, h => by
    simp only [slotsMap]
    by_cases h' : IsSlotsLabels deg st r ts (fun j => x (j + 1)) (x 0).nextUp (x 0).nextLow i
    swap
    · rw [slotsMap_eq_zero ts _ _ _ i h']
      refine (congrArg (_ ≫ ·) (show (0 : _ ⟶ _) ⊗ₘ cutIota S S' D hR hS t (x 0).cut = 0 by
        simp [MonoidalCategory.tensorHom_def])).trans comp_zero
    have hz : ∀ a b c j, j ∉ st a b c → ∀ x y z hxy hxz hyz,
        (cornerState S S' D B B' a b c j x y z hxy hxz hyz).1 = 0 := fun a b c j hj _ _ _ _ _ _ =>
      (cornerState_eq_zero S S' D B B' a b c j (hst a b c j hj).1 (hst a b c j hj).2 _ _ _ _ _ _).1
    by_cases h0 : deg (x 0).cut = t.1
    swap
    · refine (congrArg (_ ≫ ·) (show _ ⊗ₘ cutIota S S' D hR hS t (x 0).cut = 0 by
        simp [cutIota, h0, MonoidalCategory.tensorHom_def])).trans comp_zero
    by_cases h1234 : (x 0).state 0 ∈ st (x 0).upRight up t.2.1 ∧
        (x 0).state 1 ∈ st t.2.2 (x 0).cut down ∧
        (x 0).state 2 ∈ st (x 0).upRight (x 0).nextUp (x 0).across ∧
        (x 0).state 3 ∈ st (x 0).across (x 0).cut (x 0).nextLow
    swap
    · simp only [not_and_or] at h1234
      rw [slotMap_eq_zero S S' D B B' _ _ _ _ _
        (h1234.imp (hz _ _ _ _ · _ _ _ _ _ _)
          (Or.imp (hz _ _ _ _ · _ _ _ _ _ _)
            (Or.imp (hz _ _ _ _ · _ _ _ _ _ _) (hz _ _ _ _ · _ _ _ _ _ _))))]
      exact zero_comp
    exact absurd ⟨⟨h0, h1234⟩, h'⟩ h

include hst in
omit [MonoidalLinear k C] in
/-- **No row, no vector.** -/
theorem rowVector_eq_zero (ts : List (G × J × J)) (x : RowLabels J I₀)
    (h : ¬ IsRowLabels deg st r ts x) : rowVector S S' D B B' hR hS r ts x = 0 := by
  have hz : ∀ a b c j, j ∉ st a b c → ∀ x y z hxy hxz hyz,
      (cornerState S S' D B B' a b c j x y z hxy hxz hyz).1 = 0 := fun a b c j hj _ _ _ _ _ _ =>
    (cornerState_eq_zero S S' D B B' a b c j (hst a b c j hj).1 (hst a b c j hj).2 _ _ _ _ _ _).1
  simp only [IsRowLabels, not_and_or] at h
  rcases h with h | h | h | h
  · rw [rowVector, gapMap_eq_zero S S' D B B' _ _ _ _ _ _ _ (.inl (hz _ _ _ _ h _ _ _ _ _ _)),
      zero_comp]
  · rw [rowVector, gapMap_eq_zero S S' D B B' _ _ _ _ _ _ _ (.inr (hz _ _ _ _ h _ _ _ _ _ _)),
      zero_comp]
  · rw [rowVector, show vec210 S S' D B B' r.leftSide x.firstLow r.bottomLeft (x.state 2) = 0 from
      hz _ _ _ _ h _ _ _ _ _ _]
    simp [MonoidalCategory.tensorHom_def]
  · rw [rowVector, slotsMap_eq_zero S S' D B B' hR hS hst r ts _ _ _ _ h]
    simp [MonoidalCategory.tensorHom_def]

end FieldTheoryResults.CouponRows

end
