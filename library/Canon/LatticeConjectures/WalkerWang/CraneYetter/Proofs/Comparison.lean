/-
The Walker–Wang ground space and the state space of the prism.
-/
import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs.Independence
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTriangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismBases
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageGauge

/-!
# The ground space and the state space of the prism

The ground space of any cellulation has the dimension of that of the dual cellulation of a
triangulation, which is the dimension of the state space of the prism in split bases, hence in
any bases.

## Main results

* `LatticeConjectures.finrank_groundSpace_eq_stateSpace_of_stageMatrix`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open LatticeConjectures.DualCellulation
open scoped Manifold

namespace LatticeConjectures

universe u v w w'

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type u}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {Y : Type w'} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y] {τ : TriangulationB Y}
  [Fintype (Tet.{u} τ)] [DecidableEq (Tet.{u} τ)] [Fintype (Tri τ)] [DecidableEq (Tri τ)]

/-- **The ground space has the dimension of the state space of the prism**, given the dual
cellulation, its space and the stages in some bases with split indices. -/
theorem finrank_groundSpace_eq_stateSpace_of_stageMatrix (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    {Γ : CombinatorialMapB D V E F} {P : Type*} [Fintype P]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation) (hY : Nonempty (Y ≃ₜ L.cellulatedSpace))
    (o : Manifold.Orientation (𝓡 3) Y) (hτ : τ.IsOfClass (𝓡 3) 1) {oτ : τ.Orientation 3}
    {G : Gluing (Tet.{u} τ) (Tri τ) (Edg τ)} (hG : IsGluingOf τ oτ G)
    (hcell : (ofSystem G.dualSystem).IsCellulation)
    (hhom : Nonempty (Y ≃ₜ (ofSystem G.dualSystem).cellulatedSpace))
    (ε : τ.prism.Orientation oτ)
    (Bs : ∀ a b c d,
      Module.Basis (Σ x : M, T.V a b x × T.V c d x) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    (hstage : ∀ v, (stageMatrix ℂ θ S Bs ε v).transpose =
      plaquetteMatrix (ofSystem G.dualSystem) B (stateEquiv τ T G hG.1)
        (b := ⟨G.dualDir, G.dualDir_isBranching⟩) (stageGauge τ T G hG.1)
        (vertexPlaquettes τ G v))
    {ι : M → M → M → M → Type*} [∀ a b c d, Finite (ι a b c d)]
    (basis : ∀ a b c d, Module.Basis (ι a b c d) ℂ (S a ⊗ S b ⟶ S c ⊗ S d))
    (b : {dir : E → D // Γ.IsBranching dir}) :
    Module.finrank ℂ (L.groundSpace T B b) =
      Module.finrank ℂ (CraneYetter.stateSpace ℂ θ S
      ⟨hC.2, hS.1, hS.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩
      basis τ.prism ε) := by
  classical
  have := Fintype.ofFinite G.Plaquette
  rw [finrank_groundSpace_eq_of_triangulation T B θ hC S hS L hL (ofSystem G.dualSystem) hcell τ o
      hY hhom b ⟨G.dualDir, G.dualDir_isBranching⟩]
  exact (finrank_stateSpace_prism_eq_of_stageMatrix τ T G hG.1 B θ S _ Bs
    (fun _ hs => τ.card_le_of_chartedSpace hs) ε hstage).symm.trans
      (finrank_stateSpace_prism_eq_of_bases hC hτ o _ basis Bs ε).symm

end LatticeConjectures
