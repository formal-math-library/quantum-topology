/-
Polygons in the annulus between two rectangles.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.NetMotion
import Canon.Lemmas.AnnularIsotopy.AnnulusMarks

/-!
# Polygons in the annulus

A polygonal annular tangle is given by finitely many vertices in the annulus `A_{j,k}` and a
relation that tells which of them are joined by a straight segment.  It is read from top to bottom
like a curve.

## Main definitions

* `ComparisonTheorems.AnnularIsotopy.IsCurveGraph`: every vertex has two neighbours, or one at an end.
* `ComparisonTheorems.AnnularIsotopy.IsPolygonIn`: the segments lie in the annulus and meet only in
  vertices.
* `ComparisonTheorems.AnnularIsotopy.IsVertexPicture`: the word read from a polygon.
-/

open Set AnnularTL PlanarAlgebra PlanarAlgebraB

namespace ComparisonTheorems.AnnularIsotopy

variable {W : Type} {a b : ShadedObj}

/-- Being neighbours is symmetric; the vertices of `E` have one neighbour, all others have two. -/
structure IsCurveGraph (Adj : W → W → Prop) (E : Set W) : Prop where
  symm : ∀ v w, Adj v w → Adj w v
  ne : ∀ v w, Adj v w → v ≠ w
  inner : ∀ v ∉ E, ∃ u w, u ≠ w ∧ ∀ x, Adj v x ↔ x = u ∨ x = w
  outer : ∀ v ∈ E, ∃ u, ∀ x, Adj v x ↔ x = u

/-- The segments between neighbours lie in the annulus `A_{j,k}` and meet its boundary only in the
vertices of `E`, which lie at the marked points; two segments meet only in common vertices. -/
structure IsPolygonIn (j k : ℕ) (Adj : W → W → Prop) (E : Set W) (p : W → ℂ) : Prop where
  inj : Function.Injective p
  marks : p '' E = annulusMarks j k
  mem : ∀ v w, Adj v w → ∀ z ∈ segment ℝ (p v) (p w), z ∈ annulus j k
  boundary : ∀ v w, Adj v w → ∀ z ∈ segment ℝ (p v) (p w), z ∈ frontier (annulus j k) → z ∈ p '' E
  planar : ∀ v w v' w', Adj v w → Adj v' w' → ∀ z ∈ segment ℝ (p v) (p w),
    z ∈ segment ℝ (p v') (p w') →
      ({v, w} : Set W) = {v', w'} ∨ ∃ x ∈ ({v, w} ∩ {v', w'} : Set W), z = p x

/-- At the vertex `x` the polygon turns back as the entry `g` says: both neighbours are below it for
a cap and above it for a cup, and `g.1` vertices on its height lie on its left. -/
def VertexTurns (Adj : W → W → Prop) (p : W → ℂ) (x : W) (g : ℕ × Bool) : Prop :=
  {z | (p z).im = (p x).im ∧ (p z).re < (p x).re}.ncard = g.1 ∧
    ∀ y, Adj x y → if g.2 then (p y).im < (p x).im else (p x).im < (p y).im

/-- The polygon is read as the word `w` from top to bottom.  It turns back at the vertices `u` above
the hole and `v` below it; at the other vertices it does not.  On the heights of these vertices and
on the height of the middle of the hole all points of the polygon are vertices. -/
def IsVertexPicture (Adj : W → W → Prop) (E : Set W) (p : W → ℂ) (w : AnnularTLTangle a b) : Prop :=
  ∃ u v : List W, (u ++ v).Pairwise (fun x x' => (p x').im < (p x).im) ∧
    (∀ x ∈ u, x ∉ E ∧ 1 < (p x).im) ∧ List.Forall₂ (VertexTurns Adj p) u w.above ∧
    (∀ x ∈ v, x ∉ E ∧ (p x).im < 0) ∧ List.Forall₂ (VertexTurns Adj p) v w.below ∧
    (∀ x ∉ E, x ∉ u ++ v → ∃ y z, Adj x y ∧ Adj x z ∧ (p y).im < (p x).im ∧ (p x).im < (p z).im) ∧
    (∀ x y, Adj x y → (p x).im ≠ (p y).im) ∧
    (∀ x y, Adj x y → ∀ z ∈ u ++ v, ¬ ((p x).im < (p z).im ∧ (p z).im < (p y).im)) ∧
    (∀ x y, Adj x y → ¬ ((p x).im < 1 / 2 ∧ 1 / 2 < (p y).im)) ∧
    {z | (p z).im = 1 / 2 ∧ (p z).re < 0}.ncard = w.left

end ComparisonTheorems.AnnularIsotopy
