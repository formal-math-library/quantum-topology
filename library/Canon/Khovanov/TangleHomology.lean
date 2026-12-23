/-
The annular closure of a balanced tangle and its sutured Khovanov homology.
-/
import Canon.Diagram.AnnularPresents
import Canon.Khovanov.AnnularHomology
import Canon.Knot.BalancedTangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sutured Khovanov homology of balanced tangles

Gluing the bottom of `D × I` to its top gives a solid torus `D × S¹`, which is placed in the
thickened annulus `A × I` with the circle factor going around the annulus.  The image of a tangle
with matched ends is its closure; the parametrisations of an oriented tangle orient its closure.
The sutured Khovanov homology of an `n`-strand tangle is the summand of annular degree `n` in the
sutured annular Khovanov homology of its closure, with its homological and quantum gradings, which
depend on that orientation.

## Main definitions

* `Knot.closureMap`: the map of `D × I` onto the solid torus in `A × I`.
* `Knot.BalancedTangle.IsOrientedClosure`: an oriented link of `A × I` is the oriented closure of a
  tangle.
* `Knot.BalancedTangle.IsOrientedClosureDiagram`: an oriented annular code is a diagram of it.
* `KhovanovB.tangleSKhPiece R T hA i j`: the part `SKh^i(T; j)` of the homology of a tangle `T`,
  read off such a diagram.
* `Knot.BalancedTangle.IsClosure`, `Knot.BalancedTangle.IsClosureDiagram`,
  `KhovanovB.tangleSKh R n A`: the closure and the homology with orientations and gradings
  forgotten.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The identification of `D × I`, its ends glued, with a solid torus in the thickened annulus
`1 ≤ r ≤ 2`, `0 ≤ height ≤ 1`: the point `(x + y i, t)` goes to radius `3/2 + x/2`, angle `2 π t`
and height `1/2 - y/2`.  It preserves the orientation of space and sends the projection
`(x + y i, t) ↦ (x, t)` to the square to the vertical projection to the annulus. -/
def closureMap (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(3 / 2 + p.1.re / 2) * Real.cos (2 * Real.pi * p.2),
    (3 / 2 + p.1.re / 2) * Real.sin (2 * Real.pi * p.2), 1 / 2 - p.1.im / 2]

namespace BalancedTangle

variable {n c : ℕ}

/-- The link `L` of the thickened annulus is a closure of the tangle `T`: after an isotopy of
`D × I` fixing the boundary, which straightens the tangle at its ends, the image of the tangle
under the gluing of `(z, 0)` to `(z, 1)` is exactly the link.

See more: grigsby-ni-sutured-khovanov-homology p.5
See more: grigsby-ni-sutured-khovanov-homology p.4
Convention: D × S¹ lies in A × I with S¹ going counterclockwise around the annulus and the real axis of D along the radius; an isotopy fixing the boundary makes the glued image smooth; the components of L may run either way, as direction enters only the homological and quantum gradings. -/
def IsClosure (T : BalancedTangle n c) {m : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  ∃ T' : BalancedTangle n c, T.IsotopicRelBoundary T' ∧ L.carrier = closureMap '' T'.carrier

/-- The annular code `A` is a diagram of the closure of `T`: for some closure with some
orientation it is a diagram on the annulus of this link.

See more: grigsby-ni-sutured-khovanov-homology p.5
Convention: the diagram of the closure is any code of a generic projection of any closure to the annulus, taken up to annular isotopy of the link; the orientation carried by the code is not kept. -/
def IsClosureDiagram (T : BalancedTangle n c) (A : Diagram.AnnularPD) : Prop :=
  ∃ (m : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (o : A.toPD.Orientation),
    T.IsClosure L ∧ A.IsDiagramOf o L

/-- `H` is an isotopy of `D × I` fixing the boundary pointwise: a smooth family of
diffeomorphisms of the cylinder that begins at the identity. -/
def IsBoundaryFixingIsotopy (H : (ℂ × ℝ) × ℝ → ℂ × ℝ) : Prop :=
  ContDiffOn ℝ ∞ H (cylinder ×ˢ Icc (0 : ℝ) 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsCylinderDiffeomorphism fun x => H (x, u)) ∧
    (∀ x ∈ cylinder, H (x, 0) = x) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ cylinder \ openCylinder, H (x, u) = x

/-- An isotopy fixing the boundary carries `T` to `T'` with its parametrisations, so with its
orientation. -/
def IsCarriedRelBoundary (T T' : BalancedTangle n c) : Prop :=
  ∃ H : (ℂ × ℝ) × ℝ → ℂ × ℝ, IsBoundaryFixingIsotopy H ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc i t = H (T.arc i t, 1)) ∧
    ∀ j t, T'.circle j t = H (T.circle j t, 1)

/-- Wherever the link `L` passes through a point `γ t`, `t ∈ S`, of the curve `γ`, its velocity
there is a positive multiple of that of the curve. -/
def RunsAlong {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, ∀ k s, L k s = γ t → SameRay ℝ (deriv (L k) s) (deriv γ t)

/-- The oriented link `L` of the thickened annulus is an oriented closure of the tangle `T`,
oriented by its parametrisations: after an isotopy of `D × I` fixing the boundary, which carries
the parametrised tangle `T` to a tangle `T'`, the link consists of the image of `T'` under the
gluing of `(z, 0)` to `(z, 1)` and runs along each of its arcs and circles in their directions.

See more: grigsby-ni-sutured-khovanov-homology p.5
See more: grigsby-ni-sutured-khovanov-homology p.4
Convention: D × S¹ sits in A × I, S¹ counterclockwise around the annulus, the real axis of D along the radius; ends are glued point over point after an isotopy fixing the boundary; the tangle's orientation is that of its parametrisations, so there is no such link unless directions agree across the seam. -/
def IsOrientedClosure (T : BalancedTangle n c) {m : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  ∃ T' : BalancedTangle n c, T.IsCarriedRelBoundary T' ∧
    L.carrier = closureMap '' T'.carrier ∧
    (∀ i, RunsAlong L (closureMap ∘ T'.arc i) (Ioo 0 1)) ∧
    ∀ j, RunsAlong L (closureMap ∘ T'.circle j) univ

/-- The oriented annular code `(A, o)` is a diagram of the closure of the oriented tangle `T`: it
is a diagram on the annulus of an oriented closure of `T`, so that at the crossings `o` is the
orientation induced by `T`.

See more: grigsby-ni-sutured-khovanov-homology p.5
Convention: any code of a generic projection of any oriented closure to the annulus, the link taken up to annular isotopy keeping directions; as for annular diagrams, the direction bit that o keeps for a loop without crossings is not compared, no grading depends on it. -/
def IsOrientedClosureDiagram (T : BalancedTangle n c) (A : Diagram.AnnularPD)
    (o : A.toPD.Orientation) : Prop :=
  ∃ (m : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
    T.IsOrientedClosure L ∧ A.IsDiagramOf o L

end BalancedTangle

end Knot

namespace KhovanovB

universe u

/-- The sutured Khovanov homology `SKh(T) = SKh(T̂; n)` of a balanced tangle `T` on `n` strands,
read off a diagram `A` of its closure (`Knot.BalancedTangle.IsClosureDiagram`): the summand of
annular degree `n`, all homological and quantum gradings `i`, `j` summed.

See more: grigsby-ni-sutured-khovanov-homology p.5
See more: glw-annular-khovanov-homology p.15
Convention: the gradings i, j are summed and only k = n occurs: it is the sum over i, j of the parts (i, j, n) of the closure's homology, as the tangle's complex is the closure's modulo k below n and none is higher; any coefficient ring, the source's being F₂; on other codes still the degree n summand. -/
def tangleSKh (R : Type u) [CommRing R] (n : ℕ) (A : Diagram.AnnularPD) :
    Submodule R (SKh R A) :=
  skhWeightPiece R A n

/-- The part `SKh^i(T; j) = SKh^i(T̂; j, n)` of the sutured Khovanov homology of an oriented
balanced tangle `T` on `n` strands, computed from a diagram `(A, o)` of its oriented closure `T̂`:
the classes of homological degree `i` and quantum degree `j`, both counted with the orientation
`o`, whose annular degree is the number `n` of strands.  The homology of `T` is the sum of these
parts over all `i` and `j`.

See more: grigsby-ni-sutured-khovanov-homology p.5
See more: glw-annular-khovanov-homology p.9
Convention: taken from the closure's complex, of which the tangle's is the quotient by annular degree k below n, none being higher, rather than from the tangle's own resolutions; any coefficient ring, the source's being F₂; a code that is no diagram of an oriented closure of T has no value. -/
def tangleSKhPiece (R : Type u) [CommRing R] {n c : ℕ} (T : Knot.BalancedTangle n c)
    {A : Diagram.AnnularPD} {o : A.toPD.Orientation} (_hA : T.IsOrientedClosureDiagram A o)
    (i j : ℤ) : Submodule R (SKh R A) :=
  skhPiece R A o i j n

end KhovanovB

end
