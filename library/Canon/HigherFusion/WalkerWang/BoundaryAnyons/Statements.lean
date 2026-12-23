/-
Boundary anyons of the Walker–Wang model of a modular category: statement.
-/
import Canon.FusionTheory.Nondegenerate
import Canon.LatticeConjectures.WalkerWang.Hamiltonian
import Canon.FurtherNotions.BoundaryStrings.Excitations
import Canon.FurtherNotions.BoundaryStrings.SurfacePath
import Mathlib.Analysis.Complex.Circle

/-!
# Boundary anyons of the Walker–Wang model: statement

* `HigherFusion.WalkerWang.walkerWang_boundaryAnyons`: for a modular category strings just above a
  smooth boundary create deconfined anyons, and on the solid torus the ground state is degenerate.
-/

open LatticeConjectures FurtherNotions.BoundaryStrings

namespace HigherFusion.WalkerWang

universe u

/-- **Boundary anyons of the Walker–Wang model for a modular category.** Let `T` be a fusion theory
with a nondegenerate braiding `B`, a unitary modular tensor category in coordinates, and let `S` be
a lattice with smooth boundary in a three-dimensional region `X`, whose resolved and framed
one-skeleton is `Γ` and whose two-cells have the curves `L`. Then vertex bases exist, and for each
choice of them:

* A string along a simple path just above the boundary surface commutes with the Hamiltonian except
  at its ends. So the energy of the state that it makes of a ground state exceeds that of the ground
  states at most by the number of the terms at the ends, however far apart these are. If the path is
  open and the label of the string is non-trivial, then it makes a pair of deconfined point
  excitations at its ends.
* If `X` is a solid torus, then the ground space has one dimension for each label, and the strings
  along any closed path that goes once round the non-contractible cycle of `X` take one ground state
  to an orthonormal basis of the ground space.

Catalogue: qt-thm-w-boundary-anyons-of-the-walkerwang-model-for-a-mo
First proved or stated (we believe): von Keyserlingk, Burnell, Simon (2012), Three-dimensional topological lattice models with surface anyons; Walker, Wang (2011), (3+1)-TQFTs and Topological Insulators (state space for manifolds with boundary).
See more: kbs-three-dimensional-topological p.34 ; kbs-three-dimensional-topological p.35
Convention: any cellulation stands for the cubic lattice; K has the disjoint curves of the two-cells and one more: the path runs on it, along no edge twice and, if open, not past its end vertices; the terms at an end are those of its vertex and its two-cells; b gives vertex bases; ground energy -(|V| + |P|). -/
theorem walkerWang_boundaryAnyons {M D : Type u} [Fintype M] [DecidableEq M] {V E F P : Type*}
    [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
    (T : FusionTheory M) (B : T.Braiding) (hB : B.IsNondegenerate) (Γ : CombinatorialMapB D V E F)
    (L : PlaquetteCurves Γ P) (X : Type*) [TopologicalSpace X] (S : LatticeIn L X) :
    (∃ dir : E → D, Γ.IsBranching dir) ∧ ∀ b : {dir : E → D // Γ.IsBranching dir},
      (∀ (K : PlaquetteCurves Γ (Option P)) (C : SurfacePath S K some none) (s : M),
        CommutesExceptAt L T B b (C.op T B b s) C.source C.target ∧
        (∀ Ω ∈ L.groundSpace T B b,
          (inner ℂ (C.op T B b s Ω) (L.hamiltonian T B b (C.op T B b s Ω))).re ≤
            ((2 + (C.sourceCells ∪ C.targetCells).ncard : ℝ) - (Fintype.card V + Fintype.card P)) *
              ‖C.op T B b s Ω‖ ^ 2) ∧
        (C.IsOpenPath → s ≠ T.one →
          CreatesDeconfinedExcitations L T B b (C.op T B b s) C.source C.target)) ∧
      (Nonempty (X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle) →
        Module.finrank ℂ (L.groundSpace T B b) = Fintype.card M ∧
        ∀ (K : PlaquetteCurves Γ (Option P)) (C : SurfacePath S K some none),
          C.WindsOnce → ∃ e : OrthonormalBasis M ℂ (L.groundSpace T B b),
            ∀ s, C.op T B b s (e T.one) = e s) :=
  sorry

end HigherFusion.WalkerWang
