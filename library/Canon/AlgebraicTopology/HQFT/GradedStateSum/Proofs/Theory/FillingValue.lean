/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FillingValue
import Canon.Lemmas.HQFT.StateSum.SmallCopy

/-!
# One value of all fillings of the same marks, in any universe

A compact manifold with a triangulation has a copy in the lowest universe, where two fillings of
the same marks have the same value.  As the value sees only the simplices, the signs and the
degrees of a filling, the same holds in any universe.

## Main results

* `Supplements.filling_value_eq`: two fillings of the same marks have the same value.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum

universe u w w' v' v₁ u₁

namespace Supplements

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}

/-- **Two fillings of the same marks have the same value**, for X-cobordisms of any universe. -/
theorem filling_value_eq (φ : FundamentalGroup.Concat X x ≃* G) (hγ : γ.IsGFusion k) {n : G → ℕ}
    {S : ∀ a, Fin (n a) → C} (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0) (F F' : Filling W m₀ m₁) :
    F.value φ (Reps.ofFamily hγ n S hS) = F'.value φ (Reps.ofFamily hγ n S hS) := by
  have := F.T.small_of_triangulationB
  have : Small.{0} W.base₀.M := TriangulationB.small_of_triangulationB m₀.T
  have : Small.{0} W.base₁.M := TriangulationB.small_of_triangulationB m₁.T
  let e := (Shrink.homeomorph.{0} W.W).symm
  let e₀ := (Shrink.homeomorph.{0} W.base₀.M).symm
  let e₁ := (Shrink.homeomorph.{0} W.base₁.M).symm
  exact eq_of_heq ((fillingCopy_value e e₀ e₁ φ _ F).symm.trans
    ((heq_of_eq (Filling.value_eq φ hγ hS hD _ _)).trans (fillingCopy_value e e₀ e₁ φ _ F')))

end Supplements
