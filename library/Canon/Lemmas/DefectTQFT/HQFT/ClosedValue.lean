/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.TuraevViro

/-!
# The Turaev–Viro theory on closed manifolds

The value of a Turaev–Viro theory on a cobordism between empty surfaces is the state sum of any
triangulation of it.

## Main statements

* `DefectTQFT.IsTuraevViroTheory.closed_value`
-/

open CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold TensorProduct Matrix

universe u w v' v₁ u₁

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}

/-- An empty surface has one colouring. -/
theorem subsingleton_surfaceColouring {M : Type u} [TopologicalSpace M] [IsEmpty M]
    (T : TriangulationB M) : Subsingleton (SurfaceColouring S T) := by
  have : IsEmpty (Fin T.numVertices) := ⟨fun v => IsEmpty.false (T.vertex v)⟩
  refine ⟨fun c c' => Sigma.ext (funext fun e => isEmptyElim e.1.1)
    (Function.hfunext rfl fun t => isEmptyElim t.1.1)⟩

/-- **The value on a closed manifold** is the state sum of any `C¹` triangulation of it. -/
theorem IsTuraevViroTheory.closed_value {H : HQFT.{u} X x 2 k} (h : IsTuraevViroTheory S H)
    (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (hT₀ : T₀.IsOfClass (𝓡 2) 1) (hT₁ : T₁.IsOfClass (𝓡 2) 1)
    (F : CobordismTriangulation W T₀ T₁) (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (c₀ : SurfaceColouring S T₀) (c₁ : SurfaceColouring S T₁) :
    H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)) = F.stateSum S c₁ c₀ := by
  obtain ⟨_, _, _, emb, _, _, hτ, -, -, hE⟩ := h
  have : Subsingleton (SurfaceColouring S T₀) := subsingleton_surfaceColouring T₀
  rw [← hE _ T₁ hT₁ h₁ _ c₁, hτ W T₀ T₁ hT₀ hT₁ F hF, Matrix.mulVec, dotProduct,
    Fintype.sum_subsingleton _ c₀, hE _ T₀ hT₀ h₀, LinearEquiv.apply_symm_apply, mul_one]

end DefectTQFT

end
