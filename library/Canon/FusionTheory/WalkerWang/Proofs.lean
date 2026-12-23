/-
The Walker–Wang Hamiltonian consists of commuting projectors: the proof.
-/
import Canon.FusionTheory.WalkerWang
import Canon.FusionTheory.WalkerWang.Statements
import Canon.Lemmas.LatticeConjectures.BranchingExistence
import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Locality
import Mathlib.Algebra.Star.StarProjection
import Canon.Lemmas.FusionTheory.WalkerWang.VertexIdentities

/-!
# The Walker–Wang Hamiltonian consists of commuting projectors

For regular systems two strings on one visit fuse at every vertex, two strings of different loops
exchange, the visit matrices are unitary and the vacuum string changes nothing; the global
statement follows from these identities. For curves that may repeat edges the identities are known
on configurations admissible at every vertex, and doubling the graph carries them to the whole
space.

## Main results

* `FusionTheory.walkerWang_commuting_projectors_plaquetteSystem`: regular systems.
* `FusionTheory.walkerWang_commuting_projectors_proved`: every cellulation of a closed oriented
  three-manifold; the proof uses only that the curves are plaquette curves.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Commuting projectors on a regular system.** When every loop passes an edge at most once
the Walker–Wang Hamiltonian is minus a sum of commuting orthogonal projections on the whole
space, by the identities at one vertex. -/
theorem walkerWang_commuting_projectors_plaquetteSystem (T : FusionTheory M) (B : T.Braiding)
    (Γ : CombinatorialMapB D V E F) (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} [Fintype P]
    (L : Γ.PlaquetteSystem P) :
    (∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
      (∀ p, IsStarProjection (T.walkerWangPlaquette B Γ b L p)) ∧
      (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
      (∀ v p, Commute (T.vertexProj Γ b v) (T.walkerWangPlaquette B Γ b L p)) ∧
      (∀ p q, Commute (T.walkerWangPlaquette B Γ b L p) (T.walkerWangPlaquette B Γ b L q)) ∧
      T.walkerWangHamiltonian B Γ b L =
        -(∑ v, T.vertexProj Γ b v) - ∑ p, T.walkerWangPlaquette B Γ b L p :=
  walkerWang_commuting_projectors_of_local hΓ (isBondGauge_bondGauge B) (fusesAtVisits B hΓ L)
    (isUnitaryAtVisits hΓ) (isTrivialForVacuum hΓ) fun _ _ hpq s t =>
    ⟨exchangesAtEqualDarts B hΓ hpq s t, exchangesAtOppositeDarts B hΓ hpq s t⟩

open LatticeConjectures in
open scoped Manifold in
/-- **The Walker–Wang Hamiltonian consists of commuting projectors.**

Route: the source argues by pictures, that the diagrams of two adjacent loops agree in either order,
and refers to Walker and Wang for the plaquette operators; departure: own algebraic proof. On
configurations admissible everywhere the strings are nets, which fuse and multiply
(`LatticeConjectures.Modular.loopOp_mul_admissibleProjection_eq`,
`LatticeConjectures.Modular.netOperator_mul_eq_sum`,
`LatticeConjectures.Modular.netOperator_mul_netOperator`); doubling the graph along the edges that
two curves avoid carries this to all configurations
(`LatticeConjectures.PlaquetteCurves.commute_plaquetteOp`,
`LatticeConjectures.PlaquetteCurves.isStarProjection_plaquetteOp`). A plaquette operator is
self-adjoint because it is idempotent and does not increase norms
(`LatticeConjectures.PlaquetteCurves.norm_plaquetteOp_apply_le`). The vertex operators are diagonal,
and the strings keep admissibility at every vertex
(`LatticeConjectures.PlaquetteCurves.vertexProj_projections`). Not in the source: every trivalent
graph has a branching (`LatticeConjectures.exists_isBranching`), and for any orientation of the
edges a configuration amounts to the labels along it and the states of the vertices
(`LatticeConjectures.bijective_labels_along`). -/
theorem walkerWang_commuting_projectors_proved {M D : Type u} [Fintype M] [DecidableEq M]
    {V E F : Type u} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (T : FusionTheory M) (B : T.Braiding)
    (Γ : CombinatorialMapB D V E F) {P : Type*} [Fintype P] (L : PlaquetteCurves Γ P)
    (_hL : L.IsCellulation) (Y : Type*) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    (_hY : Nonempty (Y ≃ₜ L.cellulatedSpace)) (_o : Manifold.Orientation (𝓡 3) Y) :
    (∀ dir : (e : E) → {d : D // Γ.edge d = e},
      Function.Bijective fun c : (x : E ⊕ V) → T.SiteBasis Γ x ↦
        (fun e ↦ (c (.inl e)).1 (dir e), fun v ↦ c (.inr v))) ∧
    (∃ dir : E → D, Γ.IsBranching dir) ∧
    ∀ b : {dir : E → D // Γ.IsBranching dir},
      (∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
        (∀ p, IsStarProjection (L.plaquetteOp T B b p)) ∧
        (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
        (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
        (∀ p q, Commute (L.plaquetteOp T B b p) (L.plaquetteOp T B b q)) ∧
        L.hamiltonian T B b =
          -(∑ v, T.vertexProj Γ b v) - ∑ p, L.plaquetteOp T B b p :=
  ⟨bijective_labels_along T Γ, exists_isBranching Γ L.trivalent, fun b =>
    ⟨(L.vertexProj_projections T B b).1, L.isStarProjection_plaquetteOp B b,
      (L.vertexProj_projections T B b).2.1, (L.vertexProj_projections T B b).2.2,
      L.commute_plaquetteOp B b, rfl⟩⟩

end FusionTheory
