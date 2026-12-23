/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.Lemmas.HQFT.StateSum.Marks

/-!
# The state sum of a triangulated cylinder is a projection

## Main results

* `Supplements.stateSum_mul_self`: where there is a Turaev–Viro theory, the state sum of a
  triangulated cylinder with one triangulation at both ends is a projection.
-/

open CategoryTheory MonoidalCategory HQFT DefectTQFT
open scoped Manifold Matrix

universe u w v₁ u₁ v'

noncomputable section

namespace Supplements

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {X : Type v'} [TopologicalSpace X] {x : X}

/-- **The state sum of a cylinder is a projection** if the category has a Turaev–Viro theory: it is
the identity on the space of the surface, which is its image. -/
theorem stateSum_mul_self {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}
    {H : HQFT.{u} X x 2 k} (h : IsTuraevViroTheory S H) {M : XManifold.{u} X x 2}
    {T : TriangulationB M.M} (hT : T.IsOfClass (𝓡 2) 1) {W : XCobordism.{u} X x 2}
    (Cy : M.Cylinder W)
    (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph)) (hF : F.T.IsOfClass (𝓡∂ 3) 1) :
    (F.stateSum S * F.stateSum S : Matrix (SurfaceColouring S T) (SurfaceColouring S T) k) =
      F.stateSum S := by
  obtain ⟨-, -, -, emb, -, hrange, hτ, hact, -⟩ := h
  have h₀ := hT.map_diffeomorph Cy.base₀.toDiffeomorph
  have h₁ := hT.map_diffeomorph Cy.base₁.toDiffeomorph
  have hfix : ∀ y, F.stateSum S *ᵥ emb M T hT y = emb M T hT y := fun y => by
    refine (congrArg (F.stateSum S *ᵥ ·) (hact M _ Cy.base₀ T hT h₀ y)).symm.trans
      ((hτ W _ _ h₀ h₁ F hF _).symm.trans ?_)
    exact (congrArg (emb _ _ h₁) (LinearMap.congr_fun (H.τ_cylinder Cy) y)).trans
      (hact M _ Cy.base₁ T hT h₁ y)
  classical
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  obtain ⟨y, hy⟩ : F.stateSum S *ᵥ v ∈ LinearMap.range (emb M T hT) :=
    hrange M T hT W Cy F hF ▸ ⟨v, rfl⟩
  rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  exact (congrArg (F.stateSum S *ᵥ ·) hy).symm.trans ((hfix y).trans hy)

end Supplements

end
