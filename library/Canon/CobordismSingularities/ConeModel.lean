import Canon.CobordismSingularities.Datum
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The pieces of which cones and moved links are built

The graphs of a cone on a link are given by a smooth curve in the plane of the radial coordinate
and one time, by the triples of the link moved along it and by the graph of the vertex.  A link
changes its body coordinates by `linkBody`.  Their properties are proved in
`Canon/Lemmas/CobordismSingularities/`.

## Main definitions

* `CobordismSingularities.coneRise`, `CobordismSingularities.coneRadial`: the curve.
* `CobordismSingularities.bendGraph p G`: a cylinder bent along the curve.
* `CobordismSingularities.vertexGraph hc I a`: the vertex.
* `CobordismSingularities.coneIntervals n k`: the intervals of a cone.
* `CobordismSingularities.moveBody i`: the move of body coordinates.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities

open Real

/-- The rise of the time along the curve of a cone: zero on `[-1, 1]`, and `s - 1` from `5/4`
on; an odd smooth monotone function. -/
noncomputable def coneRise (s : ℝ) : ℝ :=
  (s - 1) * smoothTransition (4 * (s - 1)) + (s + 1) * smoothTransition (-(4 * (s + 1)))

/-- The radial coordinate along the curve of a cone: `s` on `[-1, 1]`, and `1` from `5/4` on. -/
noncomputable def coneRadial (s : ℝ) : ℝ := s - coneRise s

section Graph

variable {X : Type} {F : Type} {E : X → Type} {d l : ℕ}

/-- A triple of a cylinder in the direction `p` moved to the parameter `s` of the curve of a
cone: the new first coordinate is the radial coordinate, the time in the direction `p` is
`1/2` plus the rise, and the component `c` of the vector in the direction `p` goes to `c` times
the velocity of the curve; the frame value is kept. -/
noncomputable def bendPoint (p : Fin d) (s : ℝ) (z : GraphInf F E d l) : GraphInf F E d l :=
  (((shiftInf (coneRadial s) z.1.1.1,
      (Function.update z.1.1.2.1 p (1 / 2 + coneRise s), z.1.1.2.2)),
    (shiftInf ((1 - deriv coneRise s) * z.1.2.2 p) z.1.2.1,
      Function.update z.1.2.2 p (deriv coneRise s * z.1.2.2 p))), z.2)

/-- The cone on a graph that is a cylinder in the direction `p`, without its vertex: the triples
of the graph moved along the curve, up to the edge of the unit box. -/
def bendGraph (p : Fin d) (G : Set (GraphInf F E d l)) : Set (GraphInf F E d l) :=
  {z | ∃ s ∈ Set.Ico (0 : ℝ) (3 / 2), ∃ zE ∈ G, z = bendPoint p s zE}

end Graph

section Vertex

variable {n c : ℕ} {L : Type}

/-- The frame of the vertex: the coordinates from `c` on. -/
noncomputable def vertexFrame (hc : c ≤ n) :
    (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n - c)) where
  toFun w := WithLp.toLp 2 fun e => w ⟨c + e.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The graph of the vertex labelled `a`, over the box of the intervals `I`. -/
noncomputable def vertexGraph {K : Fin n → ℕ} (hc : c ≤ n) (I : ∀ d, IntSimplex (K d) 0) (a : L) :
    Set (StratumGraph n c L 0) :=
  {z | z.1.1.1 = 0 ∧ z.1.1.2 ∈ boxFamily I ∧ (∀ d : Fin n, (d : ℕ) < c → z.1.1.2.1 d = 1 / 2) ∧
    z.1.2.1 = 0 ∧ (∀ d : Fin n, (d : ℕ) < c → z.1.2.2 d = 0) ∧
    z.2 = ⟨WithTopology.toTopology ⊥ a, vertexFrame hc z.1.2.2⟩}

end Vertex

/-- The intervals of a cone of codimension `k + 1`: `[0, 1/4] ≤ [3/4, 1]` in the first `k + 1`
directions and `[0, 1]` afterwards. -/
noncomputable def coneIntervals (n k : ℕ) (d : Fin n) :
    IntSimplex (morphismIndex n (k + 1) d).len 0 :=
  if (d : ℕ) ≤ k then endIntervals _ else IntSimplex.unitFamily _ 0

namespace SingularityDatum

variable {n k : ℕ} (X : SingularityDatum n (k + 1))

/-- The direction of the cone. -/
def coneDirection : Fin n := ⟨k, X.length_le⟩

end SingularityDatum

/-- The move of sequences along `linkBody i`, by zero outside its image. -/
noncomputable def bodyEmb (i : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  Function.extend (linkBody i) v 0

section Body

variable {d l : ℕ} {X : Type} {F : Type} {E : X → Type}

/-- The map of graph spaces that moves the body coordinates of points and vectors along
`linkBody i` and keeps times, parameters and values. -/
noncomputable def moveBody (i : ℕ) (z : GraphInf F E d l) : GraphInf F E d l :=
  (((bodyEmb i z.1.1.1, z.1.1.2), (bodyEmb i z.1.2.1, z.1.2.2)), z.2)

end Body

end CobordismSingularities
