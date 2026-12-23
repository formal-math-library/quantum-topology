/-
The Walker–Wang model: commuting projectors.
-/
import Canon.LatticeConjectures.PlaquetteCurves.CellulatedSpace
import Canon.LatticeConjectures.WalkerWang.Hamiltonian
import Canon.Manifold.Orientation
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The Walker–Wang model: statements

* `FusionTheory.walkerWang_commuting_projectors`: the Hamiltonian is minus a sum of commuting
  orthogonal projections, on every cellulation.
-/

namespace FusionTheory

open LatticeConjectures
open scoped Manifold

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type u}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The Walker–Wang Hamiltonian consists of commuting projectors.** Let `T` be a fusion theory
with a braiding `B`: a unitary premodular category in unitary coordinates, whose braiding may be
degenerate. Let `Y` be a closed oriented three-manifold with a cellulation: it is homeomorphic to
the space cellulated by the plaquette curves `L`, which are the boundaries of the two-cells,
pushed on the boundary of the thickened resolved and framed one-skeleton `Γ`, a trivalent ribbon
graph. Then for every orientation of the edges the configurations are exactly a label for each
edge along it and a state for each vertex, vertex bases exist, and for each choice of them every
vertex operator `A_v` and every plaquette operator `B_p = D⁻² ∑_s d_s B_p^s` is an orthogonal
projection on the whole space, any two of them commute, and the Hamiltonian is minus their sum.

Catalogue: qt-thm-w-walkerwang-hamiltonian-consists-of-commuting-pro
Convention: the framing is the ribbon structure of Γ with the curves on the boundary of its thickening, one configuration for all two-cells; labels are recorded in both directions of an edge, so any orientation gives this space; a branching b, which always exists, only fixes the bases at vertices.
First proved or stated (we believe): Walker, Wang (2011), (3+1)-TQFTs and Topological Insulators. -/
theorem walkerWang_commuting_projectors (T : FusionTheory M) (B : T.Braiding)
    (Γ : CombinatorialMapB D V E F) {P : Type*} [Fintype P] (L : PlaquetteCurves Γ P)
    (hL : L.IsCellulation) (Y : Type*) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    (hY : Nonempty (Y ≃ₜ L.cellulatedSpace)) (o : Manifold.Orientation (𝓡 3) Y) :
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
          -(∑ v, T.vertexProj Γ b v) - ∑ p, L.plaquetteOp T B b p := sorry

end FusionTheory
