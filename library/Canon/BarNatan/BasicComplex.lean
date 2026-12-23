/-
The basic complexes `Ω₁` and `Ω₂` of Bar-Natan's structural conjecture.
-/
import Canon.BarNatan.ElementaryCobordism
import Canon.BarNatan.KhovanovComplex
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Single

/-!
# Basic complexes

Within the formal complexes over the formal direct sums of smoothings without boundary points
with degree shifts, whose differentials are of degree `0` between the shifted objects, two are
singled out up to degree shifts and height shifts:

* `Ω₁`, whose only non-zero chain object is one circle;
* `Ω₂`, with two non-zero chain objects in consecutive heights, each of them one circle, whose
  differential is the surface of genus one with a circle at the bottom and a circle at the top.

That surface has degree `-2`, so in `Ω₂` the grading of the second circle is shifted up by `2`
more than that of the first.  A formal complex is basic when it is one of these, for some
degree shift and some height.

## Main definitions

* `BarNatan.Cobordism.handle`: the surface of genus one between two circles.
* `BarNatan.ShiftedSmoothing.circle`, `BarNatan.ShiftedSmoothing.handle`: the circle `○{m}` as
  a formal direct sum, and the surface of genus one as a morphism from `○{m}` to `○{m + 2}`.
* `BarNatan.omegaOne`, `BarNatan.omegaTwo`: the complexes `Ω₁` and `Ω₂` with the degree shift
  `m`, placed in height `s`.
* `BarNatan.IsBasic`: the basic complexes.
-/

open CategoryTheory

namespace BarNatan

/-- The connected surface of genus one with a circle at the bottom and a circle at the top, as
a cobordism from one circle to one circle. -/
def Cobordism.handle : Cobordism (Smoothing.circles 1) (Smoothing.circles 1) where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun q => q.elim0
  rel_pair' := fun q => q.elim0
  genus := fun _ => 1
  genus_congr := fun _ _ _ => rfl
  closed := 0

namespace ShiftedSmoothing

/-- The circle `○{m}`: the formal direct sum whose only summand is the smoothing made of one
circle, with its grading shifted up by `m`. -/
noncomputable def circle (m : ℤ) : Mat_ (ShiftedSmoothing 0) :=
  (Mat_.embedding (ShiftedSmoothing 0)).obj (mk (Smoothing.circles 1) m)

/-- The surface of genus one with a circle at the bottom and a circle at the top, as a morphism
from `○{m}` to `○{m + 2}`: it is of degree `-2`, that is, of degree `0` between these shifted
circles. -/
noncomputable def handle (m : ℤ) : circle m ⟶ circle (m + 2) :=
  (Mat_.embedding (ShiftedSmoothing 0)).map
    (X := mk (Smoothing.circles 1) m) (Y := mk (Smoothing.circles 1) (m + 2))
    ⟨Cob3l.homMk Cobordism.handle, by
      have h := Cob3l.homMk_mem_homogeneous Cobordism.handle
      have e : Cobordism.handle.degree = m - (m + 2) :=
        (by decide : Cobordism.handle.degree = -2).trans (by ring)
      rwa [e] at h⟩

end ShiftedSmoothing

/-- The complex `Ω₁` with the degree shift `m`, placed in height `s`: its chain object in height
`s` is the circle `○{m}`, and all its other chain objects are zero. -/
noncomputable def omegaOne (m s : ℤ) : Kom (Mat_ (ShiftedSmoothing 0)) :=
  ⟨(HomologicalComplex.single (Mat_ (ShiftedSmoothing 0)) (ComplexShape.up ℤ) s).obj
      (ShiftedSmoothing.circle m),
    s, s, fun r hr => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) s _ r
      (by omega)⟩

/-- The complex `Ω₂` with the degree shift `m`, placed in the heights `s` and `s + 1`: its chain
object in height `s` is the circle `○{m}`, its chain object in height `s + 1` is the circle
`○{m + 2}`, its differential between them is the surface of genus one with a circle at the
bottom and a circle at the top, and all its other chain objects are zero. -/
noncomputable def omegaTwo (m s : ℤ) : Kom (Mat_ (ShiftedSmoothing 0)) :=
  ⟨HomologicalComplex.double (ShiftedSmoothing.handle m)
      (show (ComplexShape.up ℤ).Rel s (s + 1) from rfl),
    s, s + 1, fun r hr => HomologicalComplex.isZero_double_X _ _ r (by omega) (by omega)⟩

/-- A formal complex over the formal direct sums of smoothings without boundary points with
degree shifts is **basic** when, up to a degree shift and a height shift, it is one of two
complexes: the complex `Ω₁` whose only non-zero chain object is the smoothing made of one
circle, or the complex `Ω₂` with two non-zero chain objects, in consecutive heights, each the
smoothing made of one circle, whose only non-zero differential is the connected surface of genus
one with a circle at the bottom and a circle at the top.  That is, for some integers `m` and
`s` the complex is isomorphic to `○{m}` placed in height `s`, or to `○{m} ⟶ ○{m + 2}` placed
in the heights `s` and `s + 1`.

See more: bar-natan-tangles-cobordisms p.50
See more: bar-natan-tangles-cobordisms p.50
Convention: the differentials are of degree `0` between the shifted objects, as in `Kh`; the surface of genus one has degree `-2`, so the second circle of `Ω₂` carries the shift `m + 2`; a complex is one of the two up to an isomorphism of complexes. -/
def IsBasic (K : Kom (Mat_ (ShiftedSmoothing 0))) : Prop :=
  ∃ m s : ℤ, Nonempty (K ≅ omegaOne m s) ∨ Nonempty (K ≅ omegaTwo m s)

end BarNatan
