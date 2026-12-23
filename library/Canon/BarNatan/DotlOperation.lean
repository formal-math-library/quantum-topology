/-
The operation of a planar arc diagram on the categories of dotted cobordisms and on the formal
complexes over them, without gradings.
-/
import Canon.BarNatan.ComplexOperation
import Canon.BarNatan.DottedPlanar
import Canon.Lemmas.BarNatan.DottedPlanarFunctor

/-!
# The operation of a planar arc diagram on complexes over `Cob³•/l`

A planar arc diagram `D` glues smoothings into its holes and glues morphisms of the categories
`Cob³•/l` of dotted cobordisms modulo the local relations into the cylinders over its holes
(`BarNatan.ArcDiagram.dotlMap`).  This is a functor in all holes at once, additive in each, so
it induces an operation on formal complexes by the construction of a tensor product of
complexes.  Degree shifts play no role here; `BarNatan.PlanarArcDiagram.dottedComplexOp` is the
version for shifted smoothings and morphisms of degree `0`.

## Main definitions

* `BarNatan.ArcDiagram.dotlOp`: the functor `(∀ i, Cob3Dotl R (ks i)) ⥤ Cob3Dotl R k` of a
  planar arc diagram.
* `BarNatan.PlanarArcDiagram.dotlComplexOp`: the operation of a planar arc diagram on the formal
  complexes over the categories `Cob3Dotl R`.
-/

open CategoryTheory

namespace BarNatan

variable {R : Type} [CommRing R]

/-- The operation of a planar arc diagram `D` on the categories `Cob³•/l`: the functor that
sends a smoothing in every hole to the smoothing glued from them along `D`, and a morphism of
dotted cobordisms in every hole to the morphism glued from them over `D`. -/
noncomputable def ArcDiagram.dotlOp {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ i, Cob3Dotl R (ks i)) ⥤ Cob3Dotl R k where
  obj X := Cob3Dotl.of R (D.smoothing fun i => Cob3Dotl.smoothing R (X i))
  map f := D.dotlMap R hD f
  map_id X := D.dotlMap_id R hD X
  map_comp f g := D.dotlMap_comp R hD f g

/-- The **operation of a planar arc diagram on formal complexes over `Cob³•/l`**, the complex
`D(Ω₁, …, Ω_d)`: `D` has `d` holes, the hole `i` with `ks i` marked points, and `k` marked points
on the outer circle; `Ω i` is a formal complex over the formal direct sums of smoothings with
`ks i` boundary points and dotted cobordisms modulo the local relations, without any grading;
the value is the formal complex of the same kind with `k` boundary points formed like a tensor
product.

* In degree `r` it is the formal direct sum, over the multidegrees with `r₁ + ⋯ + r_d = r`, of
  the smoothings glued by `D` from one summand of each `Ω i` in degree `rᵢ`.
* Its differential is the sum over the holes `i` of `(-1)^(r₁ + ⋯ + r_{i-1})` times the entries
  glued by `D` from the differential of `Ω i` in the hole `i` and identities in all other holes.

Only the wiring diagram of `D` is used, as the dotted cobordisms are abstract surfaces.

Convention: this is the operation of Section 5 over the category `Cob³•/l` of Section 11.2, for any commutative ring and with no degree shifts; multidegrees with a zero chain object are left out of the sums; all differentials would be zero if the prescribed maps did not compose to zero, which they do.

See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.51 -/
noncomputable def PlanarArcDiagram.dotlComplexOp {d : ℕ} {ks : Fin d → ℕ} {k : ℕ}
    (D : PlanarArcDiagram (Fin d) ks k) (Ω : ∀ i, Kom (Mat_ (Cob3Dotl R (ks i)))) :
    Kom (Mat_ (Cob3Dotl R k)) :=
  complexOperation (D.toArcDiagram.dotlOp D.planar) Ω

end BarNatan
