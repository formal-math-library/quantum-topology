/-
Boundary anyons of the Walker–Wang model of a modular category: proof.
-/
import Canon.HigherFusion.WalkerWang.BoundaryAnyons.Statements
import Canon.Lemmas.LatticeConjectures.BranchingExistence
import Canon.Lemmas.FurtherTheorems.WalkerWang.ClosedPath
import Canon.Lemmas.FurtherTheorems.WalkerWang.EssentialPieces
import Canon.Lemmas.FurtherTheorems.WalkerWang.Excitations
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathEnergy
import Canon.Lemmas.FurtherTheorems.WalkerWang.SolidTorusCount
import Canon.Lemmas.FurtherNotions.BoundaryStrings.EdgeChain
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.GroundDimension

/-!
# Boundary anyons of the Walker–Wang model: proof

The operator of a string is a contraction of one tensor for each vertex that it passes. At every
common vertex it exchanges with the string of a two-cell, so it commutes with the terms away from
its ends. At its ends it puts its label on one of three empty edges. The dimension of the ground
space is the trace of the product of all projectors, a state sum over the pieces of the surface cut
along the curves of the two-cells.
-/

open LatticeConjectures FurtherNotions.BoundaryStrings

-- the inner product and the order of the statement: more instances of them are imported here
attribute [local instance 2000] InnerProductSpace.toInner ChainCompletePartialOrder.toPartialOrder
  HeytingAlgebra.toOrderBot

namespace HigherFusion.WalkerWang

universe u

/-- **Boundary anyons of the Walker–Wang model for a modular category**, proved.

Route: the source argues with pictures and cites no results. A string commutes with the terms away
from its ends as it keeps the vertices admissible (`StringPath.commute_op_vertexProj`) and exchanges
with the string of a two-cell at one common vertex at a time (`SurfacePath.commute_op_plaquetteOp`).
It violates the vertex terms at its ends, as a ground state has a part in which the edges there are
empty (`StringPath.createsExcitations_op`). Departure: the source reduces every ket to canonical
ones and tells these apart by a flux measurement; here the dimension is the trace of the product of
all projectors, a state sum over the pieces of the cut surface, which a count of the cells of the
solid torus evaluates (`FurtherTheorems.WalkerWang.card_add_one_eq`), and the closed strings move one
ground state to a basis because they fuse like the labels, with the traces of the regular
representation (`SurfacePath.exists_orthonormalBasis_op`), as a path round the torus is no boundary
and so cuts the surface into as many pieces as the two-cells do alone
(`FurtherTheorems.WalkerWang.card_pieces_eq`). -/
theorem walkerWang_boundaryAnyons_proved {M D : Type u} [Fintype M] [DecidableEq M]
    {V E F P : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype P]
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
            ∀ s, C.op T B b s (e T.one) = e s) := by
  refine ⟨exists_isBranching Γ L.trivalent, fun b => ⟨fun K C s => ?_, ?_⟩⟩
  · have h := C.commutesExceptAt_op (T := T) (B := B) (b := b) (s := s) S.once
    refine ⟨h, fun Ω hΩ => FurtherTheorems.WalkerWang.inner_hamiltonian_le L B b h.vertexProj
      (fun p hp => ?_) hΩ, fun hC hs =>
        ⟨h, C.createsExcitations_op (C.isAbove.imp fun _ h => h.1) S.hasPassage S.once hC hs⟩⟩
    rw [Set.mem_union, not_or, C.mem_sourceCells, C.mem_targetCells] at hp
    exact h.plaquetteOp p hp.1 hp.2
  · rintro ⟨e⟩
    have hcard := FurtherTheorems.WalkerWang.card_add_one_eq L S e
    have := Fintype.ofFinite (Quot L.AreAdjacent)
    exact ⟨FurtherNotions.WalkerWang.finrank_groundSpace_eq_card L b hB hcard, fun K C hC =>
      C.exists_orthonormalBasis_op T B b hB S.once hcard hC.1
        (FurtherTheorems.WalkerWang.card_pieces_eq hcard hC.1 hC.edgeChain_ne_sum)⟩

end HigherFusion.WalkerWang
