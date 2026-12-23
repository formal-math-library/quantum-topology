/-
Sheet flows in which every saddle lies in a subdivided triple.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Basic

/-!
# Subdivided triples of saddles

Three saddles form a triple when the arc out of the middle one runs between two notches, one on
each side, whose other arcs come from the outer two: two opposite quadrants of the middle saddle
reach zeros of `s`, so does one quadrant of each outer saddle, and each of the other two quadrants
of the middle saddle is that of an outer saddle next to it.

## Main definitions

* `Canon.Sutured.SheetFlow.quadrant`
* `Canon.Sutured.SheetFlow.reachesSuture`
* `Canon.Sutured.SheetFlow.IsTriple`
* `Canon.Sutured.SheetFlow.IsSubdivided`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {φ : N → ℂ}
  (G : SheetFlow o h s φ)

/-- A quadrant at a saddle: `a` is the side along the arc out of it, `b` that along the arc into
it, `true` for positive coordinates. -/
def quadrant (z : Fin G.size) (a b : Bool) : Filter N :=
  𝓝[G.regular ∩ {q | (G.chart z q 0 ≠ 0 ∧ decide (0 < G.chart z q 0) = a) ∧
    (G.chart z q 1 ≠ 0 ∧ decide (0 < G.chart z q 1) = b)}] G.saddle z

/-- The regular points whose component comes up to a zero of `s` on the rim. -/
def reachesSuture : Set N :=
  {r | r ∈ G.regular ∧
    ∃ q, h q = 0 ∧ φ q = 1 ∧ s q = 0 ∧ q ∈ closure (connectedComponentIn G.regular r)}

/-- The saddles `z₁, z₂, z₃` subdivide one arc. -/
structure IsTriple (z₁ z₂ z₃ : Fin G.size) : Prop where
  /-- One quadrant of the middle saddle reaches a suture. -/
  middle_first : ∀ᶠ q in G.quadrant z₂ false true, q ∈ G.reachesSuture
  /-- The opposite quadrant reaches a suture. -/
  middle_second : ∀ᶠ q in G.quadrant z₂ true false, q ∈ G.reachesSuture
  /-- A quadrant of the first saddle reaches a suture. -/
  first : ∀ᶠ q in G.quadrant z₁ true true, q ∈ G.reachesSuture
  /-- A quadrant of the last saddle reaches a suture. -/
  last : ∀ᶠ q in G.quadrant z₃ false false, q ∈ G.reachesSuture
  /-- A quadrant of the middle saddle is one of the first. -/
  join_first : ∀ᶠ q in G.quadrant z₂ false false,
    ∀ᶠ r in G.quadrant z₁ true false, r ∈ connectedComponentIn G.regular q
  /-- The opposite quadrant of the middle saddle is one of the last. -/
  join_last : ∀ᶠ q in G.quadrant z₂ true true,
    ∀ᶠ r in G.quadrant z₃ false true, r ∈ connectedComponentIn G.regular q

/-- Every saddle lies in a triple. -/
def IsSubdivided : Prop :=
  ∀ z, ∃ z₁ z₂ z₃, G.IsTriple z₁ z₂ z₃ ∧ (z = z₁ ∨ z = z₂ ∨ z = z₃)

end Canon.Sutured.SheetFlow
