/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.FillingValue
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.StateSum

/-!
# The state sum of a cobordism does not depend on its triangulation

## Main results

* `Supplements.stateSum_eq_stateSum`: two triangulations of a cobordism that agree on its bases
  have the same state sum.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace Supplements

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {X : Type v'} [TopologicalSpace X] {x : X}

/-- **The state sum does not depend on the triangulation.**  Two triangulations of class `C¹` of a
cobordism that extend the same triangulations of its bases have the same state sum. -/
theorem stateSum_eq_stateSum {G : Type w'} [Group G] [Subsingleton G] {γ : Grading G C}
    (hγ : γ.IsGFusion k) {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0) {W : XCobordism.{u} X x 2}
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M} (h₀ : T₀.IsOfClass (𝓡 2) 1)
    (h₁ : T₁.IsOfClass (𝓡 2) 1) (F F' : CobordismTriangulation W T₀ T₁)
    (hF : F.T.IsOfClass (𝓡∂ 3) 1) (hF' : F'.T.IsOfClass (𝓡∂ 3) 1) :
    F.stateSum (neutralSimples hS) = F'.stateSum (neutralSimples hS) := by
  let W' : XCobordism.{u} PUnit.{1} PUnit.unit 2 :=
    { W with
      charMap := ⟨fun _ => PUnit.unit, continuous_const⟩
      charMap_basepoint₀ := fun _ _ => rfl
      charMap_basepoint₁ := fun _ _ => rfl }
  let m₀ : Mark PUnit.unit W'.xBase₀ := ⟨T₀, h₀, fun _ => Path.refl _⟩
  let m₁ : Mark PUnit.unit W'.xBase₁ := ⟨T₁, h₁, fun _ => Path.refl _⟩
  have : Subsingleton (FundamentalGroup.Concat PUnit.{1} PUnit.unit) :=
    inferInstanceAs (Subsingleton (FundamentalGroup PUnit.{1} PUnit.unit)ᵐᵒᵖ)
  let φ : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* G :=
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }
  let Z (F : CobordismTriangulation W T₀ T₁) (hF : F.T.IsOfClass (𝓡∂ 3) 1) : Filling W' m₀ m₁ :=
    Filling.ofTriangulation m₀ m₁ F.T hF F.sign F.isFundamentalCycle F.ι₀ F.ι₁
      F.isSubtriangulation₀.injective F.isSubtriangulation₁.injective F.isSubtriangulation₀.lt
      F.isSubtriangulation₁.lt F.isSubtriangulation₀.mem F.isSubtriangulation₁.mem
      F.isSubtriangulation₀.apply F.isSubtriangulation₁.apply
  funext c c'
  exact ((Z F hF).stateSum_eq_value φ hγ hS hD c c').trans
    ((congrArg (fun A : Matrix _ _ k => (boundaryWeight hS m₁.T c)⁻¹ * A _ _ *
        boundaryWeight hS m₀.T c') (filling_value_eq φ hγ hS hD (Z F hF) (Z F' hF'))).trans
      ((Z F' hF').stateSum_eq_value φ hγ hS hD c c').symm)

end Supplements

end
