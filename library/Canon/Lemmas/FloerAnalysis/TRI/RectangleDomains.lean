/-
Bounds on the non-negative domains of rectangles in an admissible multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.TRI.LevelBounds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex

/-!
# Domains of rectangles

A rectangle with left vertices at the heights `l < m` is a polygon with four edges.  So in an
admissible multi-diagram the non-negative windings at the marked points of the rectangles with
given vertices, of any modulus, that do not wind about the basepoints are bounded, and a rectangle
that is non-negative at the marked points is non-negative off all the circles.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_winding_bound_rectangle`: the bound.
* `FloerAnalysis.MultiAnalyticData.winding_nonneg_of_rectangle`: positivity everywhere.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer Complex Metric Set
open scoped Topology Real

variable {n : ℕ} {l m : ℝ}

namespace MultiAnalyticData

variable {D : MultiDiagram n} (Δ : MultiAnalyticData D) {a b e o : Fin n}

/-- The non-negative windings of the rectangles of any modulus with given vertices that do not
wind about the basepoints are bounded at the marked points. -/
theorem exists_winding_bound_rectangle (hadm : D.IsAdmissible) (hab : a ≠ b) (hbe : b ≠ e)
    (heo : e ≠ o) (hao : a ≠ o) (x : D.Generator a b) (y : D.Generator b e)
    (z : D.Generator e o) (v : D.Generator a o) :
    ∃ M : ℕ, ∀ (l m : ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      -1 < l ∧ l < m ∧ m < 1 →
      BoundaryIn (rectangleBoundary l m (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
        (torus (range ∘ D.curve e)) (torus (range ∘ D.curve o)) x.1 y.1 z.1 v.1) u →
      (∀ q, HasDiscWinding SymmetricProductSpace.mk (D.w q) (diskExtension u) 0) →
      (∀ p ∈ Δ.marked, ∀ N, HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) N →
        0 ≤ N) →
      ∀ p ∈ Δ.marked, ∀ N, HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) N →
        N ≤ (M : ℤ) := by
  obtain ⟨M, hM⟩ := Δ.exists_winding_bound_polygon hadm 4 (Polygon.rectangleFamilies a b e o)
    (Polygon.rectangleVerticesOf x.1 y.1 z.1 v.1)
    (fun q hq => match q, hq with
      | 0, _ => ⟨b, hab.symm, x.2.2⟩
      | 1, _ => ⟨a, hao, v.2.1⟩
      | 2, _ => ⟨o, heo.symm, z.2.2⟩
      | 3, _ => ⟨e, hbe.symm, y.2.2⟩)
    (fun q hq => match q, hq with
      | 0, _ => ⟨o, hao.symm, v.2.2⟩
      | 1, _ => ⟨e, heo, z.2.1⟩
      | 2, _ => ⟨b, hbe, y.2.1⟩
      | 3, _ => ⟨a, hab, x.2.1⟩)
  refine ⟨M, fun l m u h hu => hM u (Polygon.rectangleTimes l m)
    (Polygon.rectangleTimes_le h.2.1.le) (Polygon.rectangleTimes_four l m) ?_⟩
  have hp := Polygon.isPolygonMap_of_boundaryIn (q := SymmetricProductSpace.mk) h hu
  exact ⟨hp.1, fun q hq => match q, hq with
    | 0, h => hp.2 0 h
    | 1, h => hp.2 1 h
    | 2, h => hp.2 2 h
    | 3, h => hp.2 3 h⟩

/-- A rectangle with non-negative windings at the marked points has non-negative windings at
every point off all the circles. -/
theorem winding_nonneg_of_rectangle (hab : a ≠ b) (hbe : b ≠ e) (heo : e ≠ o) (hao : a ≠ o)
    {x : D.Generator a b} {y : D.Generator b e} {z : D.Generator e o} {v : D.Generator a o}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h : -1 < l ∧ l < m ∧ m < 1)
    (hu : BoundaryIn (rectangleBoundary l m (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve e)) (torus (range ∘ D.curve o)) x.1 y.1 z.1 v.1) u)
    (h0 : ∀ p ∈ Δ.marked, ∀ N,
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) N → 0 ≤ N)
    {p : D.Surface} (hp : p ∉ ⋃ l, familySet D.curve l) {N : ℤ}
    (hN : HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) N) : 0 ≤ N :=
  have hmap := Polygon.isPolygonMap_of_boundaryIn (q := SymmetricProductSpace.mk) h hu
  Δ.winding_nonneg_of_polygon (isPolygon_of_isPolygonMap (f := Polygon.rectangleFamilies a b e o)
    (x := Polygon.rectangleVerticesOf x.1 y.1 z.1 v.1) (Polygon.rectangleTimes_le h.2.1.le)
    (Polygon.rectangleTimes_four l m) ⟨hmap.1, fun q hq => match q, hq with
      | 0, h => hmap.2 0 h
      | 1, h => hmap.2 1 h
      | 2, h => hmap.2 2 h
      | 3, h => hmap.2 3 h⟩
    (fun q hq => match q, hq with
      | 0, _ => ⟨b, hab.symm, x.2.2⟩
      | 1, _ => ⟨a, hao, v.2.1⟩
      | 2, _ => ⟨o, heo.symm, z.2.2⟩
      | 3, _ => ⟨e, hbe.symm, y.2.2⟩)
    (fun q hq => match q, hq with
      | 0, _ => ⟨o, hao.symm, v.2.2⟩
      | 1, _ => ⟨e, heo, z.2.1⟩
      | 2, _ => ⟨b, hbe, y.2.1⟩
      | 3, _ => ⟨a, hab, x.2.1⟩)) h0 hp hN

end MultiAnalyticData

end FloerAnalysis
