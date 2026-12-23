/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.StateSum
import Canon.DefectTQFT.HQFT.TuraevViro.Proofs.SphereCylinder

/-!
# The space of a sphere in a Turaev–Viro theory

## Main results

* `Supplements.finrank_space_sphere`: the space of a sphere is a line.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum FieldTheoryResults.SurgeryHQFT DefectTQFT
open scoped Manifold ContDiff

universe w w' v₁ u₁ v'

noncomputable section

namespace Supplements

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Subsingleton G] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) {n : G → ℕ}
  {S : ∀ a, Fin (n a) → C} (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
  {X : Type v'} [TopologicalSpace X] {x : X}

include hγ in
/-- **The space of a sphere is a line** in the Turaev–Viro theory of any fusion category. -/
theorem finrank_space_sphere {H : HQFT.{0} X x 2 k} (h : IsTuraevViroTheory (neutralSimples hS) H)
    {M : XManifold.{0} X x 2}
    (d : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.M) :
    Module.finrank k (H.space M) = 1 := by
  obtain ⟨-, hD, -, emb, hemb, hrange, -⟩ := h
  replace hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0 := hD
  let N : XManifold.{0} PUnit.{1} PUnit.unit 2 :=
    { M with
      charMap := ⟨fun _ => PUnit.unit, continuous_const⟩
      charMap_basepoint := fun _ _ => rfl }
  have : Subsingleton (FundamentalGroup.Concat PUnit.{1} PUnit.unit) :=
    inferInstanceAs (Subsingleton (FundamentalGroup PUnit.{1} PUnit.unit)ᵐᵒᵖ)
  let φ : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* G :=
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }
  let f : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization ≃ₜ N.M :=
    (Manifold.sphereTriangulation 2).toHomeomorph.trans d.toHomeomorph
  have hC : (tetrahedralSurface f).IsOfClass (𝓡 2) 1 :=
    (SphereModel.isOfClass_sphereTriangulation 2).map_diffeomorph d
  let η : ∀ v, Path (N.charMap ((tetrahedralSurface f).vertex v)) PUnit.unit := fun _ => Path.refl _
  let m : Mark PUnit.unit N := ⟨tetrahedralSurface f, hC, η⟩
  obtain ⟨Z, ε, hε, p, hp₀, hp₁, rfl⟩ := exists_prismFilling f hC η
  let Z := prismFilling f hC η ε hε p hp₀ hp₁
  let V : m.Col φ (Reps.ofFamily hγ n S hS) → m.Col φ (Reps.ofFamily hγ n S hS) → k :=
    Z.value φ (Reps.ofFamily hγ n S hS)
  obtain ⟨u, v, huv⟩ : ∃ u v : m.Col φ (Reps.ofFamily hγ n S hS) → k,
      ∀ c₀ c₁, V c₁ c₀ = u c₁ * v c₀ :=
    exists_value_eq_mul φ hγ hS hD f hC η ε hε p hp₀ hp₁
  obtain ⟨c₀, c₁, hne⟩ : ∃ c₀ c₁, V c₁ c₀ ≠ 0 :=
    exists_value_prismFilling_ne_zero φ hγ hS hD f hC η ε hε p hp₀ hp₁
  let F : CobordismTriangulation M.cylinderCobordism
      ((tetrahedralSurface f).mapHomeomorph M.cylinderData.base₀.toDiffeomorph.toHomeomorph)
      ((tetrahedralSurface f).mapHomeomorph M.cylinderData.base₁.toDiffeomorph.toHomeomorph) :=
    { Z.toCobordismTriangulation with }
  rw [← LinearMap.finrank_range_of_inj (hemb M (tetrahedralSurface f) hC),
    hrange M (tetrahedralSurface f) hC _ M.cylinderData F Z.isOfClass]
  let e := m.colEquivSurface φ hγ hS
  have hF : ∀ c c', F.stateSum (neutralSimples hS) c c' = (boundaryWeight hS m.T c)⁻¹ *
      V (e.symm c) (e.symm c') * boundaryWeight hS m.T c' := Z.stateSum_eq_value φ hγ hS hD
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h₀ => ?_)
  · rw [show F.stateSum (neutralSimples hS) = Matrix.vecMulVec
      (fun c => (boundaryWeight hS m.T c)⁻¹ * u (e.symm c))
      (fun c => v (e.symm c) * boundaryWeight hS m.T c) from
      funext fun c => funext fun c' => (hF c c').trans (by
        rw [huv, Matrix.vecMulVec_apply]
        ring)]
    exact Matrix.rank_vecMulVec_le _ _
  · have h₁ := congrFun (LinearMap.congr_fun (LinearMap.range_eq_bot.1
      (Submodule.finrank_eq_zero.1 h₀)) (Pi.single (e c₀) 1)) (e c₁)
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h₁
    have h₂ := (hF (e c₁) (e c₀)).symm.trans h₁
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h₂
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (boundaryWeight_ne_zero hS hγ hD _ _)) hne)
      (boundaryWeight_ne_zero hS hγ hD _ _) h₂

end Supplements

end
