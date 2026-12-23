/-
The Walker–Wang ground space is the Crane–Yetter state space: proof.
-/
import Canon.LatticeConjectures.ProductCylinder
import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs.Comparison
import Canon.LatticeConjectures.WalkerWang.CraneYetter.Proofs.Existence
import Canon.LatticeConjectures.WalkerWang.CraneYetter.Statements
import Canon.Lemmas.LatticeConjectures.BranchingExistence
import Canon.Lemmas.LatticeConjectures.CraneYetter.CylinderTransport
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualCellulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualCurvesTriangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualSpace
import Canon.Lemmas.LatticeConjectures.CraneYetter.SplitBasis
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageContraction
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageSum
import Canon.Lemmas.LatticeConjectures.CraneYetter.VertexNets
import Canon.Lemmas.LatticeConjectures.LabelsAlong
import Canon.Lemmas.LatticeConjectures.Skein.GroundProjectors

/-!
# The Walker–Wang ground space and the Crane–Yetter state space: proof

The comparison is made on the dual cellulation of a triangulation. There the plaquettes at a vertex
of the triangulation multiply to the stage of that vertex in the state sum of the prism, so the
two projections have the same rank. Ground spaces of homeomorphic cellulations have equal
dimensions.

## Main results

* `LatticeConjectures.nonempty_groundSpace_equiv_stateSpace_prism`: the isomorphism on the prism.
* `LatticeConjectures.walkerWang_groundSpace_equiv_craneYetterStateSpace_proved`
-/

open CategoryTheory MonoidalCategory TensorCat
open LatticeConjectures.Modular LatticeConjectures.Skein LatticeConjectures.DualCellulation
open scoped Manifold

-- the proof imports more of Mathlib than the statement, whose instances are the ones to be used
attribute [local instance 10000] FiniteDimensional.finiteDimensional_self CategoryStruct.toQuiver

namespace LatticeConjectures

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type u}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]

/-- On the prism over a triangulation of class `C¹` of the manifold, the ground space is the state
space of the Crane–Yetter theory. -/
theorem nonempty_groundSpace_equiv_stateSpace_prism (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (Γ : CombinatorialMapB D V E F) {P : Type*} [Fintype P]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    (hY : Nonempty (Y ≃ₜ L.cellulatedSpace)) (o : Manifold.Orientation (𝓡 3) Y)
    (b : {dir : E → D // Γ.IsBranching dir}) {τ : TriangulationB Y} (hτ : τ.IsOfClass (𝓡 3) 1)
    {oτ : τ.Orientation 3} (ε : τ.prism.Orientation oτ)
    (basis : ∀ a b c d, Module.Basis (Fin (Module.finrank ℂ (S a ⊗ S b ⟶ S c ⊗ S d))) ℂ
      (S a ⊗ S b ⟶ S c ⊗ S d)) :
    Nonempty (L.groundSpace T B b ≃ₗ[ℂ] CraneYetter.stateSpace ℂ θ S
      ⟨hC.2, hS.1, hS.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩
      basis τ.prism ε) := by
  classical
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  let _ := Fintype.ofFinite (Tet.{u} τ)
  let _ := Fintype.ofFinite (Tri τ)
  obtain ⟨G, hG⟩ := exists_isGluingOf.{u} τ hτ o oτ
  let _ := Fintype.ofFinite G.Plaquette
  obtain ⟨σ⟩ := exists_splittings hC hS
  have := hC.1
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have := finite_stateSpace θ S
    ⟨hC.2, hS.1, hS.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩
    basis τ.prism ε
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  refine finrank_groundSpace_eq_stateSpace_of_stageMatrix T B θ hC S hS L hL hY o hτ hG
    (hG.isCellulation_dualSystem hτ o)
    (hG.nonempty_homeomorph_cellulatedSpace hτ) ε (fun a b c d => σ.couponBasis a b c d) ?_
    basis b
  intro v
  have hnets := fun γ β => sum_netOperator_vertexPlaquettes_eq_stageModel (T := T) (B := B)
    (hG := hG) (hG.plaquetteEdge_bijective hτ) v γ β
  refine transpose_stageMatrix_eq_plaquetteMatrix τ T G hG.1 B
    (hG.plaquetteEdge_bijective hτ)
    (ribbonScalarDim_eq_qdim hC hS) v
    (fun γ β => stageMatrix_apply ℂ θ S (fun a b c d => σ.couponBasis a b c d) ε
      (fun _ hs => τ.card_le_of_chartedSpace hs) γ β)
    (fun γ β => stageEntry_couponBasis_eq G hG σ hC hS (finrank_end_of_isPremodular hC)
      v γ β) ?_
  exact hnets

/-- **The Walker–Wang ground space is the Crane–Yetter state space.**

Route: the source gives no proof, it states this as an expectation; departure: own proof. On the
dual cellulation of a triangulation (`nonempty_groundSpace_equiv_stateSpace_prism`) the stage of
each vertex in the state sum of the prism is the product of the plaquettes at it. Other cellulations
are reached by the description of the ground space as a skein module
(`finrank_groundSpace_eq_of_triangulation`, from `walkerWang_groundSpace_equiv_skeinModule_proved`),
other product cylinders by equal state sums (`exists_orientation_prism_cylinderOperator_eq`). The
projections come from the nets of the curves (`Skein.projections_and_groundSpace_equiv_of_nets`),
the triangulation and its oriented prism from `exists_oriented_triangulation_prism`. -/
theorem walkerWang_groundSpace_equiv_craneYetterStateSpace_proved
    (T : FusionTheory M) (B : T.Braiding)
    (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular ℂ θ) (S : M → C) (hS : B.IsCoordinatesOf θ S)
    (Γ : CombinatorialMapB D V E F) {P : Type*} [Fintype P]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)
    (Y : Type*) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    (hY : Nonempty (Y ≃ₜ L.cellulatedSpace)) (o : Manifold.Orientation (𝓡 3) Y) :
    (∀ dir : (e : E) → {d : D // Γ.edge d = e},
      Function.Bijective fun c : (x : E ⊕ V) → T.SiteBasis Γ x ↦
        (fun e ↦ (c (.inl e)).1 (dir e), fun v ↦ c (.inr v))) ∧
    (∃ dir : E → D, Γ.IsBranching dir) ∧
    (∃ (τ : TriangulationB Y) (oτ : τ.Orientation 3) (Z : τ.Cylinder),
      τ.IsOfClass (𝓡 3) 1 ∧ IsProductCylinder Z ∧
        Nonempty (Z.Orientation oτ) ∧
        ∀ a b c d, Module.Finite ℂ (S a ⊗ S b ⟶ S c ⊗ S d)) ∧
    (∀ b : {dir : E → D // Γ.IsBranching dir},
      ((∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
        (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
        (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
        let A := (⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)).starProjection
        (∀ p, IsStarProjection (L.plaquetteOp T B b p * A)) ∧
          (∀ p q, Commute (L.plaquetteOp T B b p * A) (L.plaquetteOp T B b q * A)) ∧
          ∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p * A))) ∧
    (∀ (b : {dir : E → D // Γ.IsBranching dir}) (τ : TriangulationB Y) (oτ : τ.Orientation 3)
      (Z : τ.Cylinder) (ε : Z.Orientation oτ), τ.IsOfClass (𝓡 3) 1 → IsProductCylinder Z →
    ∀ (basis : ∀ a b c d, Module.Basis (Fin (Module.finrank ℂ (S a ⊗ S b ⟶ S c ⊗ S d))) ℂ
      (S a ⊗ S b ⟶ S c ⊗ S d)),
    Nonempty (L.groundSpace T B b ≃ₗ[ℂ] CraneYetter.stateSpace ℂ θ S
      ⟨hC.2, hS.1, hS.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1⟩
      basis Z ε)) ∧
    ∀ (D' V' E' F' P' : Type u) [Fintype D'] [DecidableEq D'] [Fintype V'] [DecidableEq V']
      [Fintype E'] [DecidableEq E'] [Fintype P'] (Γ' : CombinatorialMapB D' V' E' F')
      (L' : PlaquetteCurves Γ' P'), L'.IsCellulation → Nonempty (Y ≃ₜ L'.cellulatedSpace) →
    ∀ (b : {dir : E → D // Γ.IsBranching dir}) (b' : {dir : E' → D' // Γ'.IsBranching dir}),
      Module.finrank ℂ (L.groundSpace T B b) = Module.finrank ℂ (L'.groundSpace T B b') := by
  classical
  have hbr := fun b p s => loopOp_mul_admissibleProjection_eq (L := L) (T := T) (B := B) (b := b)
    L.trivalent p s
  have hfu := fun b p s t => netOperator_mul_eq_sum (L := L) (b := b) (s := s) (t := t) B
    (p₀ := p) (act := fun q => decide (q = p)) fun _ => decide_eq_true_iff
  obtain ⟨τ₀, oτ₀, hτ₀, hε₀⟩ := exists_oriented_triangulation_prism (n := 2) o
  refine ⟨bijective_labels_along T Γ, exists_isBranching Γ L.trivalent,
    ⟨τ₀, oτ₀, τ₀.prism, hτ₀, prism_ends_and_staircases τ₀, hε₀,
      fun a b c d => hC.1.finite_hom _ _⟩,
    fun b => (projections_and_groundSpace_equiv_of_nets (hbr b) (hfu b)).1,
    fun b τ oτ Z ε' hτ hZ basis => ?_, fun D' V' E' F' P' => ?_⟩
  · obtain ⟨ε, hε⟩ :=
      exists_orientation_prism_cylinderOperator_eq ℂ θ S basis Z hZ.1 hZ.2.1 hZ.2.2 ε'
    obtain ⟨e⟩ :=
      nonempty_groundSpace_equiv_stateSpace_prism T B θ hC S hS Γ L hL hY o b hτ ε basis
    exact (nonempty_stateSpace_linearEquiv θ S _ basis τ.prism ε hε).map e.trans
  · intro _ _ _ _ _ _ _ Γ' L' hL' hY' b b'
    exact finrank_groundSpace_eq_of_triangulation T B θ hC S hS L hL L' hL' τ₀ o hY hY' b b'

end LatticeConjectures
