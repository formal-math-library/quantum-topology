/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RowZero
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.MatrixFamily
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.PushInvariance
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.TopInvariance

/-!
# Cells without states

When the families of morphisms vanish off their states, the vector of cells that are not cells
with states is zero.  The sides of cells with states have the degrees that their slits prescribe,
so all the sides of their pushes by a side of degree one have covered degrees.

## Main results

* `FieldTheoryResults.CouponRows.cellsVector_eq_zero_of_not_isStateCells`: cells without states.
* `FieldTheoryResults.CouponRows.isPullTopCovered_of_deg_eq_one`,
  `FieldTheoryResults.CouponRows.isPullCovered_of_deg_eq_one`: the pushes of cells with states are covered.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponWeights

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*}
  (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C]

variable [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [DecidableEq J]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j)) {st : J → J → J → Finset I₀}
  (hvan : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)

include hvan in
omit [MonoidalLinear k C] [PivotalCategoryB C] in
/-- **Cells without states have zero vectors.** -/
theorem cellsVector_eq_zero_of_not_isStateCells (t' : J) :
    ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀)), ¬ IsStateCells deg st t' ts v l →
      cellsVector S S' D B B' hR hS ts v l (endTo S t') = 0
  | [], v, [], h => dif_neg h
  | [], _, _ :: _, _ => rfl
  | _ :: _, _, [], _ => rfl
  | t :: ts, v, y :: l, h => by
    change cellVector S S' D B B' hR hS t v y ≫ _ = 0
    by_cases hl : IsStateCells deg st t' ts y.side l
    swap
    · rw [cellsVector_eq_zero_of_not_isStateCells t' ts y.side l hl,
        MonoidalPreadditive.zero_whiskerRight]
      exact comp_zero
    have hy : ¬ IsStateCell deg st t v y := fun hy => h ⟨hy, hl⟩
    suffices h0 : cellVector S S' D B B' hR hS t v y = 0 by
      rw [h0]
      exact zero_comp
    have hz : ∀ {a b c : J} {i : I₀}, i ∉ st a b c → ∀ (x y z : Fin 3) (h : x ≠ y) (h' : x ≠ z)
        (h'' : y ≠ z), (StateSum.cornerState S S' D B B' a b c i x y z h h' h'').1 = 0 :=
      fun hi x y z h h' h'' => (cornerState_eq_zero S S' D B B' _ _ _ _ (hvan _ _ _ _ hi).1
        (hvan _ _ _ _ hi).2 x y z h h' h'').1
    by_cases h₀ : deg y.cut = t.1
    swap
    · simp [cellVector, cutIota, h₀, monoidalComp]
    have key : ∀ {V P Q P₁ Q₁ Q₂ T W : C} (a : V ⟶ P ⊗ Q) (b : P ⟶ P₁ ⊗ T) (c : P₁ ⟶ Q₁)
        (d : Q ⟶ Q₂) (r : (Q₁ ⊗ T) ⊗ Q₂ ⟶ W), a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0 →
        (a ≫ ((b ≫ (c ⊗ₘ 𝟙 T)) ⊗ₘ d)) ≫ r = 0 := by
      intro V P Q P₁ Q₁ Q₂ T W a b c d r h
      rcases h with rfl | rfl | rfl | rfl <;> simp
    simp only [IsStateCell, h₀, true_and, not_and_or] at hy
    refine key _ _ _ _ _ ?_
    rcases hy with h₁ | h₁ | h₁ | h₁
    · exact .inl (hz h₁ _ _ _ _ _ _)
    · exact .inr (.inl (hz h₁ _ _ _ _ _ _))
    · exact .inr (.inr (.inr (hz h₁ _ _ _ _ _ _)))
    · exact .inr (.inr (.inl (hz h₁ _ _ _ _ _ _)))

variable [DecidableEq I₀] (hst : IsStateBases S B B' tr st)

include hS hst in
omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq J] [DecidableEq G] in
/-- A triangle with a state has the degree of the product. -/
theorem deg_eq_mul_of_mem {a b c : J} {i : I₀} (hi : i ∈ st a b c) :
    deg b = deg a * deg c := by
  by_contra hne
  have h := hst.tr_comp a b c i hi i hi
  rw [γ.eq_zero_of_ne hne (hS b) (γ.tensor_mem (hS a) (hS c)) (B a b c i), zero_comp, map_zero,
    if_pos rfl] at h
  exact zero_ne_one h

include hS hst in
omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq G] [DecidableEq J] in
/-- The degrees in a cell with states. -/
theorem deg_of_isStateCell {t : G × J × J} {v : J} {y : Cell J I₀}
    (h : IsStateCell deg st t v y) :
    deg v = deg y.upLeft * deg y.downLeft ∧ deg y.upLeft = deg y.upRight * deg t.2.1 ∧
      deg y.cut = deg t.2.2 * deg y.downLeft ∧ deg y.side = deg y.upRight * deg y.cut :=
  ⟨deg_eq_mul_of_mem S B B' hS hst h.2.1, deg_eq_mul_of_mem S B B' hS hst h.2.2.1,
    deg_eq_mul_of_mem S B B' hS hst h.2.2.2.1, deg_eq_mul_of_mem S B B' hS hst h.2.2.2.2⟩

variable {z : J} (hz : deg z = 1) (hJ : ∀ j, Graded.Covers γ deg S (deg j))

include hz hJ in
omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq G] [DecidableEq J] [DecidableEq I₀] in
/-- The pushes to a new top by a side of degree one are covered. -/
theorem isPushTopCovered_of_deg_eq_one (l : List (Cell J I₀)) :
    IsPushTopCovered γ deg (S := S) z l :=
  fun y _ => by simp [hz, hJ]

include hz hJ in
omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq G] [DecidableEq J] [DecidableEq I₀] in
/-- The pushes to a new bottom by a side of degree one are covered. -/
theorem isPushCovered_of_deg_eq_one (l : List (Cell J I₀)) :
    IsPushCovered γ deg (S := S) z l :=
  fun y _ => by simp [hz, hJ]

include hS hst hz hJ in
omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq G] [DecidableEq J] in
/-- **The pulls to the top of cells with states by a side of degree one are covered.** -/
theorem isPullTopCovered_of_deg_eq_one (t' : J) : ∀ (ts : List (G × J × J)) (v : J)
    (l : List (Cell J I₀)), IsStateCells deg st t' ts v l →
      IsPullTopCovered γ deg (S := S) z ts l
  | [], _, [], _ => trivial
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | t :: ts, v, y :: l, h => by
    obtain ⟨h₁, h₂, -, h₄⟩ := deg_of_isStateCell S B B' hS hst h.1
    have e : (deg z)⁻¹ * deg y.side * (deg y.cut)⁻¹ = deg y.upRight := by
      rw [hz, inv_one, one_mul, h₄, mul_inv_cancel_right]
    exact ⟨⟨e ▸ hJ _, by rw [e, ← h₂]; exact hJ _, by rw [e, ← h₂, ← h₁]; exact hJ _⟩,
      isPullTopCovered_of_deg_eq_one t' ts y.side l h.2⟩

include hS hst hz hJ in
omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq G] [DecidableEq J] in
/-- **The pulls to the bottom of cells with states by a side of degree one are covered.** -/
theorem isPullCovered_of_deg_eq_one (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹) (t' : J) :
    ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀)),
      IsStateCells deg st t' ts v l → IsPullCovered γ deg (S := S) z ts l
  | [], _, [], _ => trivial
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | t :: ts, v, y :: l, h => by
    obtain ⟨h₁, -, h₃, -⟩ := deg_of_isStateCell S B B' hS hst h.1
    have e : (deg t.2.2)⁻¹ * (deg y.cut * (deg z)⁻¹) = deg y.downLeft := by
      rw [hz, inv_one, mul_one, h₃, inv_mul_cancel_left]
    exact ⟨⟨by rw [hz, one_mul]; exact hinv _, by rw [e]; exact hJ _,
      by rw [e, ← h₁]; exact hJ _⟩, isPullCovered_of_deg_eq_one hinv t' ts y.side l h.2⟩

end FieldTheoryResults.CouponRows

end
