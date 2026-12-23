/-
Link diagrams of polygonal links: the diagram read off the vertical projection of closed polygons
in Euclidean 3-space.
-/
import Canon.Diagram.Basic
import Canon.Knot.Polygonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Sign.Defs

/-!
# Diagrams of polygonal links

A polygonal link in `ℝ³` is given by listing, for each of its components, the vertices of a closed
polygon in order.  Seen from above, such a link draws a picture in the plane of the first two
coordinates.  When this projection is regular, the picture is a link diagram: its crossings are
the points of the plane covered twice, and at each crossing the higher strand passes over.

## Main definitions

* `Diagram.PD.IsDiagramOfPolygons D v`: the code `D` is the link diagram drawn by the polygons
  with vertex lists `v`, whose vertical projection is regular.

The vertex lists are a family `v j : Fin (m j + 1) → ℝ³`, one list for each `j : Fin k`; the
`i`-th edge of the `j`-th polygon leads from `v j i` to `v j (i + 1)`, and the last edge leads
back to the first vertex.
-/

namespace Diagram

variable {k : ℕ} {m : Fin k → ℕ}

/-- The point at position `p.2` of the edge `p.1.2` of the polygon `p.1.1`: the edge leads from
the vertex `v j i` to the next vertex `v j (i + 1)` of the same polygon, the last vertex being
followed by the first. Position `0` is the first end of the edge. -/
def polygonPoint (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (p : (Σ j : Fin k, Fin (m j + 1)) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Knot.polygonPath (v p.1.1) (p.1.2, p.2)

/-- The union of the closed polygons with vertex lists `v`, as a subset of space. -/
def polygonCarrier (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  polygonPoint v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1)

/-- The shadow of a point of space: its vertical projection to the plane of the first two
coordinates. -/
def polygonShadow (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (x 0, x 1)

/-- The determinant of the shadows of the direction vectors of the edges `e` and `f`: it is
positive when the shadow of `f` points to the left of the shadow of `e`, and zero when the two
shadows are parallel or one of the edges is vertical. -/
def polygonTurn (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (e f : Σ j : Fin k, Fin (m j + 1)) : ℝ :=
  (v e.1 (e.2 + 1) 0 - v e.1 e.2 0) * (v f.1 (f.2 + 1) 1 - v f.1 f.2 1) -
    (v e.1 (e.2 + 1) 1 - v e.1 e.2 1) * (v f.1 (f.2 + 1) 0 - v f.1 f.2 0)

/-- The place of a parameter on its polygon, as a real number: the index of the edge plus the
position on the edge. The polygon `j` is run through once when the place grows by `m j + 1`. -/
def polygonPlace (p : (Σ j : Fin k, Fin (m j + 1)) × ℝ) : ℝ :=
  (p.1.2 : ℕ) + p.2

/-- The number `y` is the first member of the set `S`, repeated with period `T`, that is met when
the real line is run through from `x` in the direction `τ`: upwards if `τ = 1`, downwards if
`τ = -1`. The member met may be a later copy of `x` itself. -/
def IsNextOnCircle (S : Set ℝ) (T : ℝ) (τ : ℤ) (x y : ℝ) : Prop :=
  ∃ z : ℤ, 0 < τ * (y + z * T - x) ∧
    ∀ s ∈ S, ∀ w : ℤ, ¬ (0 < τ * (s + w * T - x) ∧ 0 < τ * (y + z * T - (s + w * T)))

/-- The passage through its crossing on which the dart `d` lies: the darts `0` and `2` lie on
the passage `a`, the darts `1` and `3` on the passage `b`. -/
def dartPassage {n : ℕ} (a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (d : Fin n × ZMod 4) :
    (Σ j : Fin k, Fin (m j + 1)) × ℝ :=
  if d.2 = 0 ∨ d.2 = 2 then a d.1 else b d.1

/-- The direction, `1` or `-1`, in which the dart `d` leaves its crossing, measured against the
direction in which the vertex list runs through the polygon. The dart `0` leaves along the
passage `a` in the direction `ε`, the dart `2` in the opposite direction; the dart `1` leaves
along the passage `b` on the left of the dart `0`, the dart `3` on its right. -/
noncomputable def dartDirection {n : ℕ}
    (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (ε : Fin n → ℤˣ) (d : Fin n × ZMod 4) : ℤ :=
  if d.2 = 0 then ε d.1
  else if d.2 = 1 then ε d.1 * SignType.sign (polygonTurn v (a d.1).1 (b d.1).1)
  else if d.2 = 2 then -ε d.1
  else -(ε d.1 * SignType.sign (polygonTurn v (a d.1).1 (b d.1).1))

/-- The code `D` is the link diagram of the polygonal link with vertex lists `v`, seen from above.

The lists `v j`, `j : Fin k`, are the vertices in order of `k` closed polygons in `ℝ³`. It is
asked that the polygons are simple and pairwise disjoint, so that they form a polygonal link, and
that the vertical projection `(x, y, z) ↦ (x, y)` of this link is regular: the only points of the
link with the same shadow are finitely many pairs, each pair lies in the interior of two edges
whose shadows cross, and no three points have the same shadow. The two points `a c`, `b c` of the
`c`-th pair are the passages of the link through the crossing `c` of the diagram. Then:

* `D.oddOver c` holds exactly when the passage `b c` is the higher one;
* the darts `0` and `2` at `c` are the two ends of the passage `a c`, the darts `1` and `3` those
  of `b c`, and the four are met in this order when turning counterclockwise around the crossing,
  the plane being seen from above with its usual orientation;
* `D.edge` joins the dart by which the link leaves a crossing to the dart by which it arrives at
  the next passage met along the polygon;
* `D.loops` is the number of polygons that pass through no crossing.

See more: hass-lagarias-pippenger-complexity p.8
See more: hass-lagarias-pippenger-complexity p.7
See more: hass-lagarias-pippenger-complexity p.3
Convention: a link diagram is undirected, as in the source: it records no direction of the strands and no crossing sign. Projection along the third coordinate; the higher strand passes over; counterclockwise is for the standard orientation of the plane; no vertex lies over or under another point of the link. -/
def PD.IsDiagramOfPolygons (D : PD)
    (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Set.InjOn (polygonPoint v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
    ∃ (a b : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ)
      (ε : Fin D.numCrossings → ℤˣ),
      Function.Injective (Sum.elim a b) ∧
      (∀ c, (a c).2 ∈ Set.Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
        polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
        (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2)) ∧
      (∀ p ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1, ∀ q ∈ Set.univ ×ˢ Set.Ico (0 : ℝ) 1, p ≠ q →
        polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
          ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c)) ∧
      (∀ d, (dartPassage a b (D.edge d)).1.1 = (dartPassage a b d).1.1 ∧
        dartDirection v a b ε (D.edge d) = -dartDirection v a b ε d ∧
        IsNextOnCircle
          (polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1})
          (m (dartPassage a b d).1.1 + 1) (dartDirection v a b ε d)
          (polygonPlace (dartPassage a b d)) (polygonPlace (dartPassage a b (D.edge d)))) ∧
      D.loops = (Finset.univ.filter fun j : Fin k => ∀ c, (a c).1.1 ≠ j ∧ (b c).1.1 ≠ j).card

end Diagram
