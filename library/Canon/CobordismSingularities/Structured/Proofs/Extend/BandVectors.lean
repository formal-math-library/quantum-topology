import Canon.CobordismSingularities.Structured.OfFramedShape
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts.Translate

/-!
# Vectors in the bands of the walls

In a band of constant width a stratum consists of the vectors of the walls moved along the radial
coordinate; near the corners of a link with product walls the vectors of the link are sums of a
radial part, a vector of the shorter link and one of the deeper stratum.

## Main definitions

* `CobordismSingularities.Extend.bandVector p i j β q a b`: a vector of a wall moved.
* `CobordismSingularities.Extend.stratumPoint`, `stratumPart`: the parts along the stratum.
* `CobordismSingularities.Extend.cornerPoint i i' a b eS e`: a vector of a link near a corner.
* `CobordismSingularities.Extend.productVector k i s e`: a vector of a product wall with times.
* `CobordismSingularities.Extend.linkReplace k i x v`: the part at a link replaced.
-/

open HigherBord

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ}

/-- A vector of the wall of codimension `i + 1` moved to the radial coordinate `a`, its radial
component set to `b`. -/
def bandVector {X : StructuredShape n k} (p : X.Tuple m K l) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (β : Fin m) (q : FamilyVector n l × PointVector) (a b : ℝ) : FamilyVector n l :=
  setCoord (radialCoord k i) a b (wallImage p i j β q)

/-- The point with the coordinates of the stratum of codimension `i + 1` alone. -/
def stratumPoint (k i : ℕ) (y : TotalInf n l) : TotalInf n l :=
  ((stratumCoords k (i + 1)).indicator y.1, y.2)

/-- The vector with the coordinates of the stratum of codimension `i + 1` alone. -/
def stratumPart (k i : ℕ) (z : FamilyVector n l) : FamilyVector n l :=
  (stratumPoint k i z.1, ((stratumCoords k (i + 1)).indicator z.2.1, z.2.2))

/-- A point and vector of a link of codimension `i + 1` near a corner of codimension `i' + 1`:
the radial parts, the point and vector `e` of the shorter link and those `eS` of the stratum. -/
def cornerPoint (i i' : ℕ) (a b : ℝ) (eS e : PointVector) : PointVector :=
  (Pi.single (radialCoord i i') a + (productPoint i i' eS e).1,
    Pi.single (radialCoord i i') b + (productPoint i i' eS e).2)

/-- The vector of the product of a vector `s` of a stratum of codimension `i + 1` with a vector
`e` of its link, at the times of `s`. -/
def productVector (k i : ℕ) (s : FamilyVector n l) (e : PointVector) : FamilyVector n l :=
  (((productPoint k i (s.1.1, s.2.1) e).1, s.1.2), ((productPoint k i (s.1.1, s.2.1) e).2, s.2.2))

/-- The coordinates that a link of codimension `i + 1` uses in length `k`, read in the
coordinates of the link. -/
def linkProj (k i : ℕ) (x : ℕ → ℝ) : ℕ → ℝ := fun c => x (linkCoord k i c)

/-- The sequence `x` with those coordinates replaced by `v`. -/
def linkReplace (k i : ℕ) (x v : ℕ → ℝ) : ℕ → ℝ := x + linkEmb k i (v - linkProj k i x)

end CobordismSingularities.Extend
