/-
The standard knots and links of Euclidean 3-space, and mirror images.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.LatticeCircles
import Canon.Lemmas.Knot.UnitUnlink

/-!
# Standard knots and links in `ℝ³`

Explicit parametrized links in `ℝ³ = EuclideanSpace ℝ (Fin 3)`, as values of `Knot.Link`:

* `Knot.unknot`: the plane circle, the standard trivial knot;
* `Knot.Link.IsUnknot`: the knots isotopic to the plane circle, the trivial knots;
* `Knot.trivialLink n`: `n` coplanar round circles of diameter `1/2` centred at lattice points,
  the standard trivial link;
* `Knot.hopfLink`: two round circles, each passing through the disc spanned by the other;
* `Knot.leftTrefoil`, `Knot.rightTrefoil`: the trefoil knot on a torus of revolution and its
  mirror image;
* `Knot.Link.mirror`: the mirror image of a link.

A knot `K` in `ℝ³` is trivial (an unknot) when `K.IsUnknot`, that is, `K.IsotopicB Knot.unknot`,
and a link `L` with `n` components is trivial when `L.IsotopicB (Knot.trivialLink n)`.  The model
`Knot.unlink n` of the trivial link, made of unit circles with centres `(3 i, 0, 0)`, is isotopic
to `Knot.trivialLink n`; the explicit constructions of the library are built on it
(`Canon.Lemmas.Knot.UnitUnlink`).
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The standard unknot: the parametrized knot in `ℝ³` given by the unit circle of the plane
`z = 0`, `t ↦ (cos t, sin t, 0)`.  The knots isotopic to it are the trivial knots,
`Knot.Link.IsUnknot`.

See more: cdm-vassiliev-book p.18
Convention: this is the plane circle of the source's Example 1.1.2 itself, with the parametrization given there. -/
def unknot : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => unknotCurve) (fun _ => contDiff_unknotCurve)
    (fun _ => periodic_unknotCurve) (fun _ => deriv_unknotCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, unknotCurve_injective h⟩)

/-- The trivial link with `n` components (`n ≥ 0`), the unlink: the `n` circles of diameter `1/2`
of the plane `z = 0` whose centres are the first `n` integer lattice points `(0, 0, 0)`, …,
`(n - 1, 0, 0)` of the `x`-axis, each oriented as the boundary of the disc that it bounds; the
`i`-th component is `t ↦ (i + cos t / 4, sin t / 4, 0)`.  A link with `n` components is trivial
when it is isotopic to this one.

See more: cdm-vassiliev-book p.20
See more: kronheimer-mrowka-unknot-detector p.112
Convention: the specific model of the second source; the lattice points are counted from the origin, the component `i` (from `0`) having centre `(i, 0, 0)`, and each circle is run counterclockwise in the plane, as the boundary of its disc. -/
def trivialLink (n : ℕ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Link.ofContDiff (fun i => latticeCircle i) (fun i => contDiff_latticeCircle i)
    (fun i => periodic_latticeCircle i) (fun i => deriv_latticeCircle_ne_zero i)
    (fun _ _ _ _ h => ⟨Fin.ext (latticeCircle_injective h).1, (latticeCircle_injective h).2⟩)

/-- The Hopf link: the link in `ℝ³` with two components, the circle `t ↦ (cos t, sin t, 0)` and
the circle `t ↦ (1 + cos t, 0, sin t)`.

See more: cdm-vassiliev-book p.20
Convention: the source's picture has no orientations; here the second circle crosses the disc of the first downwards, so that the linking number is `-1`, and reversing one circle gives the mirror image. -/
def hopfLink : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  Link.ofContDiff hopfCurve contDiff_hopfCurve periodic_hopfCurve deriv_hopfCurve_ne_zero
    (fun _ _ _ _ h => hopfCurve_injective h)

/-- The reflection of `ℝ³` in the plane `z = 0`: `(x, y, z) ↦ (x, y, -z)`. -/
def mirrorMap : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofInvolutive
      { toFun := fun p => !₂[p 0, p 1, -p 2]
        map_add' := fun p q => by
          ext i
          fin_cases i <;> simp [add_comm]
        map_smul' := fun c p => by
          ext i
          fin_cases i <;> simp }
      (fun p => by
        ext i
        fin_cases i <;> simp))

theorem mirrorMap_apply (p : EuclideanSpace ℝ (Fin 3)) : mirrorMap p = !₂[p 0, p 1, -p 2] := rfl

namespace Link

variable {n : ℕ}

/-- A knot in `ℝ³` is trivial, or an unknot, when it is isotopic to the plane circle
`Knot.unknot`.

See more: cdm-vassiliev-book p.20
Convention: the source's equivalence of knots is isotopy, here `Knot.Link.IsotopicB` of parametrized knots; reparametrizing or reversing a knot does not change the property, so it is the same for oriented and for unoriented knots. -/
def IsUnknot (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Prop :=
  K.IsotopicB unknot

/-- The mirror image of a link in `ℝ³`: each component is composed with the reflection
`(x, y, z) ↦ (x, y, -z)` in the plane `z = 0`.

See more: cdm-vassiliev-book p.23
Convention: the source does not name the reflection; here it is the reflection in the plane `z = 0`, and the reflection in any other plane gives an isotopic link. -/
def mirror (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  L.map mirrorMap mirrorMap.contDiff.contMDiff mirrorMap.injective (fun x => by
    rw [mfderiv_eq_fderiv, mirrorMap.fderiv]
    exact mirrorMap.injective)

end Link

/-- The left trefoil knot, also the `(2, 3)`-torus knot of the source: the knot in `ℝ³` given by
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`.

See more: cdm-vassiliev-book p.18 -/
def leftTrefoil : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => trefoilCurve) (fun _ => contDiff_trefoilCurve)
    (fun _ => periodic_trefoilCurve) (fun _ => deriv_trefoilCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, trefoilCurve_injective h⟩)

/-- The right trefoil knot: the mirror image of the left trefoil, given by
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin 3t)`.

See more: cdm-vassiliev-book p.20
See more: cdm-vassiliev-book p.24 -/
def rightTrefoil : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  leftTrefoil.mirror

end Knot
