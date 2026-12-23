/-
Two cellulations of a manifold give ground spaces of one dimension.
-/
import Canon.LatticeConjectures.WalkerWang.Skein.Proofs
import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs.SmoothStructure

/-!
# The ground space does not depend on the cellulation

On a smooth closed oriented three-manifold the ground space of every cellulation is the skein
module of the manifold, so two cellulations give ground spaces of one dimension.

## Main results

* `LatticeConjectures.finrank_groundSpace_eq_of_homeomorph`
* `LatticeConjectures.finrank_groundSpace_eq_of_triangulation`: the same for class `C¹`.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

namespace LatticeConjectures

universe u v w

variable {M D D' : Type u} [Fintype M] [DecidableEq M] {V E F V' E' F' : Type u}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype D'] [DecidableEq D'] [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- **Two cellulations of one manifold give ground spaces of one dimension.** -/
theorem finrank_groundSpace_eq_of_homeomorph (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    {Γ : CombinatorialMapB D V E F} {Γ' : CombinatorialMapB D' V' E' F'}
    {P P' : Type*} [Fintype P] [Fintype P'] (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)
    (L' : PlaquetteCurves Γ' P') (hL' : L'.IsCellulation) {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (h : Nonempty (Y ≃ₜ L.cellulatedSpace)) (h' : Nonempty (Y ≃ₜ L'.cellulatedSpace))
    (b : {dir : E → D // Γ.IsBranching dir}) (b' : {dir : E' → D' // Γ'.IsBranching dir}) :
    Module.finrank ℂ (L.groundSpace T B b) = Module.finrank ℂ (L'.groundSpace T B b') := by
  have := hC.1
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  obtain ⟨e⟩ := ((walkerWang_groundSpace_equiv_skeinModule_proved T B θ hC S hS Γ L hL Y h o).2.2
    b).2
  obtain ⟨e'⟩ := ((walkerWang_groundSpace_equiv_skeinModule_proved T B θ hC S hS Γ' L' hL' Y h'
    o).2.2 b').2
  rw [e.finrank_eq, e'.finrank_eq]

/-- The same for a manifold of class `C¹` with a triangulation: it is homeomorphic to a smooth
oriented manifold. -/
theorem finrank_groundSpace_eq_of_triangulation (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    {Γ : CombinatorialMapB D V E F} {Γ' : CombinatorialMapB D' V' E' F'}
    {P P' : Type*} [Fintype P] [Fintype P'] (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)
    (L' : PlaquetteCurves Γ' P') (hL' : L'.IsCellulation) {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) 1 Y] (τ : TriangulationB Y) (o : Manifold.Orientation (𝓡 3) Y)
    (h : Nonempty (Y ≃ₜ L.cellulatedSpace)) (h' : Nonempty (Y ≃ₜ L'.cellulatedSpace))
    (b : {dir : E → D // Γ.IsBranching dir}) (b' : {dir : E' → D' // Γ'.IsBranching dir}) :
    Module.finrank ℂ (L.groundSpace T B b) = Module.finrank ℂ (L'.groundSpace T B b') := by
  obtain ⟨Y₀, _, _, _, _, _, o₀, ⟨e₀⟩⟩ := exists_oriented_smooth_homeomorph τ o
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact finrank_groundSpace_eq_of_homeomorph T B θ hC S hS L hL L' hL' o₀ ⟨e₀.trans e⟩
    ⟨e₀.trans e'⟩ b b'

end LatticeConjectures
