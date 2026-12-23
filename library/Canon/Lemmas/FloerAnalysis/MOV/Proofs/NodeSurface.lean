/-
The middle surface of a node off the knot it carries.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowDisc
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.CutJoined

/-!
# The middle surface off the carried knot

A knot carried by a flow meets the middle surface in its two feet.  The middle surface without
them is the surface on which systems are compared; a set reaches the feet when both are in its
closure.  A cut of the surface sees the discs below when the circles which bound discs off the
knot below the middle surface are killed by its crossing cocycle.

This is bookkeeping of the proof.

## Main definitions

* `FloerAnalysis.MOV.knotFreeSurface`, `FloerAnalysis.MOV.ReachesFeet`.
* `FloerAnalysis.MOV.HasKillingCut`.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M}

/-- The middle surface without the two feet of a curve. -/
def knotFreeSurface (m : H.MiddleSurface) (K : Circle → M.carrier) :
    TopologicalSpace.Opens m.surface.carrier :=
  ⟨{m.upperFoot K, m.lowerFoot K}ᶜ, (toFinite _).isClosed.isOpen_compl⟩

/-- The set reaches both feet. -/
def ReachesFeet (m : H.MiddleSurface) (K : Circle → M.carrier)
    (C : Set (knotFreeSurface m K)) : Prop :=
  {m.upperFoot K, m.lowerFoot K} ⊆ closure (Subtype.val '' C)

/-- Some system of as many circles as there are saddles of index one has a planar cut which
kills every circle bounding a disc below the middle surface off the curve. -/
def HasKillingCut (m : H.MiddleSurface) (K : Circle → M.carrier) : Prop :=
  ∃ (x : CutVertex (H.zeros 1).card (knotFreeSurface m K))
    (Q : PlanarCut (knotFreeSurface m K) (Fin (H.zeros 1).card)),
    IsCutBy x (ReachesFeet m K) Q ∧
      ∀ c : Circle → knotFreeSurface m K, Topology.IsEmbedding c →
        (∃ D : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
          range D ⊆ closure m.lowSide \ range K ∧
            ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
              D ζ = m.collar (((c u : knotFreeSurface m K) : m.surface.carrier), 0)) →
        Killed Q.walls.cocycle (range c)

end FloerAnalysis.MOV

end
