import Canon.Tangle.PlanarDiagram
import Canon.Tangle.Diagram
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Circle

/-!
# Drawings of tangle diagram codes in the plane

A code `TangleB.PD` records a tangle diagram up to isotopy of the plane.  This file says when a
subset of the plane carries the diagram of a code, and when closed curves are the remaining free
circles of such a picture.

## Main definitions

* `Export.IsPlaneDrawing P lo hi A X C pos`: the code `P` is drawn on `A` in the strip between the
  heights `lo` and `hi`, with crossings at the points of `X`, crossing data `C` and darts at the
  points `pos`.
* `Export.IsLoopFamily A X f`: the sets `f i` are disjoint simple closed curves that miss `A` and
  `X`.
-/

open Set

namespace Export

/-- The code `P` is **drawn** on the subset `A` of the strip `ℝ × [lo, hi]` with crossings at the
points of `X`: `pos` puts the four darts of a crossing at one point, so that the crossings
correspond to the points of `X`, and the end points off `X`, those of the bottom of the code at
height `lo` and those of the top at height `hi`, each side from left to right in the order of the
code.  To every dart belongs a path that starts at its point, is the reverse of the path of the
dart at the other end of its edge, and meets no crossing, end point or other edge in between; so
each edge is an embedded arc, closed up only when its two ends are at one crossing.  At a crossing
the four paths leave in counterclockwise order, opposite darts in opposite directions.  The
crossing data `C`, a set of triples of a point, a tangent in front and a tangent behind, agree
with the over and under strands of the code: the pair of the direction of a dart and the next one
counterclockwise lies in `C` when the dart is on the strand in front and only then.  The set `A`
is the union of the paths; it lies strictly between the heights `lo` and `hi` except at the end
points, so that the edges meet the two boundary lines only where they end and every crossing is
inside the strip.

See more: standard textbooks
Convention: the strip lies in `ℝ × ℝ` with its standard orientation, its bottom at the height `lo < hi`; paths are continuous with non-zero one-sided velocity at crossings; free circles of the code are not part of the drawing. -/
def IsPlaneDrawing {a b : ℕ} (P : TangleB.PD a b) (lo hi : ℝ) (A X : Set (ℝ × ℝ))
    (C : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) (pos : P.Dart → ℝ × ℝ) : Prop :=
  ∃ (dir : P.Crossing × ZMod 4 → ℝ × ℝ) (path : P.Dart → ℝ → ℝ × ℝ),
    (∀ x : P.Crossing × ZMod 4, pos (Sum.inl x) = pos (Sum.inl (x.1, 0))) ∧
    BijOn (fun c => pos (Sum.inl (c, 0))) univ X ∧
    (lo < hi ∧ (∀ i, (pos (Sum.inr (Sum.inl i))).2 = lo) ∧
      (∀ j, (pos (Sum.inr (Sum.inr j))).2 = hi) ∧
      StrictMono (fun i => (pos (Sum.inr (Sum.inl i))).1) ∧
      StrictMono fun j => (pos (Sum.inr (Sum.inr j))).1) ∧
    (∀ p, pos (Sum.inr p) ∉ X) ∧
    (∀ d, ContinuousOn (path d) (Icc 0 1)) ∧ (∀ d, path d 0 = pos d) ∧
    (∀ d, ∀ s ∈ Icc (0 : ℝ) 1, path (P.edge d) s = path d (1 - s)) ∧
    (∀ d, ∀ s ∈ Ioo (0 : ℝ) 1, path d s ∉ X ∧ ∀ p, path d s ≠ pos (Sum.inr p)) ∧
    (∀ d e, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, path d s = path e t →
      (d = e ∧ s = t) ∨ (d = P.edge e ∧ s = 1 - t)) ∧
    (∀ x, ∃ r : ℝ, 0 < r ∧ HasDerivWithinAt (path (Sum.inl x)) (r • dir x) (Ici 0) 0) ∧
    (∀ x : P.Crossing × ZMod 4,
      0 < TangleB.det2 (dir x) (dir (x.1, x.2 + 1)) ∧ dir (x.1, x.2 + 2) = -dir x ∧
      ((pos (Sum.inl x), dir x, dir (x.1, x.2 + 1)) ∈ C ↔ P.isOver x = true)) ∧
    (⋃ d, path d '' Icc (0 : ℝ) 1) = A ∧
      ∀ q ∈ A, q.2 ∈ Ioo lo hi ∨ ∃ p, pos (Sum.inr p) = q

/-- The sets `f i` form a **family of loops** relative to `A` and `X`: each is a simple closed
curve in the plane, two of them are disjoint, and each misses `A` and `X`.

See more: standard textbooks
Convention: a loop is the image of an injective continuous map of the circle; the family may be empty. -/
def IsLoopFamily {k : ℕ} (A X : Set (ℝ × ℝ)) (f : Fin k → Set (ℝ × ℝ)) : Prop :=
  (∀ i, ∃ γ : C(Circle, ℝ × ℝ), Function.Injective γ ∧ f i = range γ) ∧
    Pairwise (fun i j => Disjoint (f i) (f j)) ∧ ∀ i, Disjoint (f i) A ∧ Disjoint (f i) X

end Export
