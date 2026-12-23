/-
Lifts of the segments of a drawing to the link and of chains of segments to paths in it.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.Arcs

/-!
# Lifted segments and chains

A drawing of a link lifts every segment to a piece of the link over it, the over segment above the
under segment at each crossing.  A chain of segments lifts to the path made of these pieces, run
through with the times of the chain.

## Main definitions

* `FloerLinks.OnePigment.MoveWrithe.IsSegmentLift`: the lifted segments.
* `FloerLinks.OnePigment.MoveWrithe.chainLift`: the lifted chain.

This file contains helper definitions only.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold
open FloerLinks.MovePlacement (EdgeChain)
open FloerLinks.SameLink (point overParam underParam)

namespace FloerLinks.OnePigment.MoveWrithe

/-- The pieces `γ e` of the link over the segments of a drawing. -/
structure IsSegmentLift (D : DrawnDiagram) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (γ : Fin D.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  continuousOn : ∀ e, ContinuousOn (γ e) (Icc 0 1)
  mem : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, γ e s ∈ L.carrier
  proj : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, planeProj (γ e s) = h (point D e s)
  join : ∀ e e', D.tail e' = D.head e → γ e' 0 = γ e 1
  cover : ∀ x ∈ L.carrier, ∃ e, ∃ s ∈ Icc (0 : ℝ) 1, γ e s = x
  over : ∀ c, γ (D.underEdge c) (underParam D c) 2 < γ (D.overEdge c) (overParam D c) 2

/-- The pieces over the segments of a chain, run through with its times. -/
def chainLift {D : DrawnDiagram} (γ : Fin D.numEdges → ℝ → EuclideanSpace ℝ (Fin 3))
    (C : EdgeChain D) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  γ (C.edge 0) (C.lo 0) + ∑ j ∈ Finset.range C.length,
    (γ (C.edge j) (C.lo j + max 0 (min 1 (u * C.length - j)) * (C.hi j - C.lo j)) -
      γ (C.edge j) (C.lo j))

end FloerLinks.OnePigment.MoveWrithe
