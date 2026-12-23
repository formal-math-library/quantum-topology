/-
The state space of the Crane–Yetter theory is an invariant of the manifold.
-/
import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs

/-!
# The state space of the Crane–Yetter theory is an invariant of the manifold

The space `CraneYetter.stateSpace` is made from a triangulation, a cylinder over it and bases of
the fusion spaces. For a unitary premodular category none of them matters: the state spaces of two
triangulations of class `C¹` of homeomorphic closed oriented three-manifolds are isomorphic, and on
a smooth manifold they are the skein module.

## Main results

* `LatticeConjectures.finrank_groundSpace_eq_stateSpace`: the ground space of every cellulation has
  the dimension of the state space of every triangulation.
* `LatticeConjectures.nonempty_stateSpace_linearEquiv_of_homeomorph`: the invariance.
* `LatticeConjectures.nonempty_stateSpace_linearEquiv_skeinModule`: the skein module.
-/

open CategoryTheory MonoidalCategory TensorCat
open LatticeConjectures.DualCellulation
open scoped Manifold ContDiff

namespace LatticeConjectures

universe u v w

variable {M : Type u} [Fintype M] [DecidableEq M] {C : Type w} [Category.{v} C] [Preadditive C]
  [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The ground space of every cellulation has the dimension of the state space of every product
cylinder over every triangulation of class `C¹`, in all bases. -/
theorem finrank_groundSpace_eq_stateSpace (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (hl : CraneYetter.IsSimpleLabelling ℂ θ S)
    {D V E F : Type u} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*} [Fintype P]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation) (b : {dir : E → D // Γ.IsBranching dir})
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    (hY : Nonempty (Y ≃ₜ L.cellulatedSpace)) (o : Manifold.Orientation (𝓡 3) Y)
    {τ : TriangulationB Y} (hτ : τ.IsOfClass (𝓡 3) 1) {Z : τ.Cylinder} (hZ : IsProductCylinder Z)
    {oτ : τ.Orientation 3} (ε : Z.Orientation oτ) {ι : M → M → M → M → Type*}
    [∀ a b c d, Finite (ι a b c d)]
    (basis : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d)) :
    Module.finrank ℂ (L.groundSpace T B b) =
      Module.finrank ℂ (CraneYetter.stateSpace ℂ θ S hl basis Z ε) := by
  obtain ⟨ε', hε'⟩ :=
    exists_orientation_prism_cylinderOperator_eq ℂ θ S basis Z hZ.1 hZ.2.1 hZ.2.2 ε
  obtain ⟨e⟩ := nonempty_stateSpace_linearEquiv θ S hl basis τ.prism ε' hε'
  obtain ⟨e'⟩ := nonempty_groundSpace_equiv_stateSpace_prism T B θ hC S hS Γ L hL hY o b hτ ε'
    fun a b c d => by
      have := hC.1.finite_hom (S a ⊗ S b) (S c ⊗ S d)
      exact Module.finBasis ℂ _
  rw [e'.finrank_eq, ← e.finrank_eq]
  exact finrank_stateSpace_prism_eq_of_bases hC hτ o hl _ basis ε'

/-- **The state space is an invariant of the manifold.** Product cylinders over two triangulations
of class `C¹` of homeomorphic closed oriented three-manifolds have isomorphic state spaces, in any
bases of the fusion spaces. -/
theorem nonempty_stateSpace_linearEquiv_of_homeomorph (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (hl : CraneYetter.IsSimpleLabelling ℂ θ S)
    {Y Y' : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) 1 Y'] (h : Nonempty (Y ≃ₜ Y'))
    (o : Manifold.Orientation (𝓡 3) Y) (o' : Manifold.Orientation (𝓡 3) Y')
    {τ : TriangulationB Y} (hτ : τ.IsOfClass (𝓡 3) 1) {τ' : TriangulationB Y'}
    (hτ' : τ'.IsOfClass (𝓡 3) 1) {Z : τ.Cylinder} (hZ : IsProductCylinder Z) {Z' : τ'.Cylinder}
    (hZ' : IsProductCylinder Z') {oτ : τ.Orientation 3} (ε : Z.Orientation oτ)
    {oτ' : τ'.Orientation 3} (ε' : Z'.Orientation oτ') {ι ι' : M → M → M → M → Type*}
    [∀ a b c d, Finite (ι a b c d)] [∀ a b c d, Finite (ι' a b c d)]
    (basis : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    (basis' : ∀ a b c d, Module.Basis (ι' a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d)) :
    Nonempty (CraneYetter.stateSpace ℂ θ S hl basis Z ε ≃ₗ[ℂ]
      CraneYetter.stateSpace ℂ θ S hl basis' Z' ε') := by
  classical
  let _ := Fintype.ofFinite (Tet.{u} τ)
  let _ := Fintype.ofFinite (Tri τ)
  obtain ⟨G, hG⟩ := exists_isGluingOf.{u} τ hτ o oτ
  let _ := Fintype.ofFinite G.Plaquette
  have hcell := hG.isCellulation_dualSystem hτ o
  obtain ⟨e⟩ := hG.nonempty_homeomorph_cellulatedSpace hτ
  obtain ⟨f⟩ := h
  have := finite_stateSpace θ S hl basis Z ε
  have := finite_stateSpace θ S hl basis' Z' ε'
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  rw [← finrank_groundSpace_eq_stateSpace T B θ hC S hS hl _ hcell
    ⟨G.dualDir, G.dualDir_isBranching⟩ ⟨e⟩ o hτ hZ ε basis]
  exact finrank_groundSpace_eq_stateSpace T B θ hC S hS hl _ hcell
    ⟨G.dualDir, G.dualDir_isBranching⟩ ⟨f.symm.trans e⟩ o' hτ' hZ' ε' basis'

/-- On a smooth closed oriented three-manifold the state space is the skein module. -/
theorem nonempty_stateSpace_linearEquiv_skeinModule [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (hl : CraneYetter.IsSimpleLabelling ℂ θ S)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y)
    {τ : TriangulationB Y} (hτ : τ.IsOfClass (𝓡 3) 1) {Z : τ.Cylinder} (hZ : IsProductCylinder Z)
    {oτ : τ.Orientation 3} (ε : Z.Orientation oτ) {ι : M → M → M → M → Type*}
    [∀ a b c d, Finite (ι a b c d)]
    (basis : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d)) :
    Nonempty (CraneYetter.stateSpace ℂ θ S hl basis Z ε ≃ₗ[ℂ] RibbonSkein.skeinModule ℂ θ o) := by
  classical
  let _ := Fintype.ofFinite (Tet.{u} τ)
  let _ := Fintype.ofFinite (Tri τ)
  obtain ⟨G, hG⟩ := exists_isGluingOf.{u} τ hτ o oτ
  let _ := Fintype.ofFinite G.Plaquette
  have hcell := hG.isCellulation_dualSystem hτ o
  have hY := hG.nonempty_homeomorph_cellulatedSpace hτ
  obtain ⟨e⟩ := ((walkerWang_groundSpace_equiv_skeinModule_proved T B θ hC S hS _ _ hcell Y hY
    o).2.2 ⟨G.dualDir, G.dualDir_isBranching⟩).2
  have := finite_stateSpace θ S hl basis Z ε
  have h := finrank_groundSpace_eq_stateSpace T B θ hC S hS hl _ hcell
    ⟨G.dualDir, G.dualDir_isBranching⟩ hY o hτ hZ ε basis
  have := Module.Finite.equiv e
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (h.symm.trans e.finrank_eq)

end LatticeConjectures
