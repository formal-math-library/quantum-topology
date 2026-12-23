/-
Formal complexes of cobordisms regarded over dotted cobordisms modulo the local relations.
-/
import Canon.BarNatan.DottedKob
import Canon.BarNatan.FormalComplex
import Canon.Lemmas.BarNatan.CubeMatrix

/-!
# Formal complexes regarded over `Cob³•/l`

A formal complex of smoothings and formal combinations of cobordisms, such as the Khovanov bracket
of a tangle diagram, can be read over the category `Cob³•/l` of dotted cobordisms modulo their
local relations, every cobordism being one without dots.  This is done by a functor, as
`BarNatan.toKob` does for `Cob³/l`.

## Main definitions

* `BarNatan.toKobDotl R k`: the functor from the formal complexes over `Mat(Cob³)` with `k`
  boundary points to those over `Mat(Cob³•/l)` with coefficients in `R`.
-/

open CategoryTheory

namespace BarNatan

/-- The functor that regards a formal complex of cobordisms **over dotted cobordisms modulo the
local relations**: the chain objects keep their smoothings, and each entry of a differential or of
a chain map, a formal `ℤ`-combination of cobordisms, becomes the same combination of the classes
in `Cob³•/l` of the dotted cobordisms without dots on the same surfaces.

Convention: a complex regarded within `Kom(Mat(Cob³•/l))` is the value of this functor; as in Section 11.2, `Cob³•/l` takes the place of the quotient `Cob³/l` of `Cob³` in Kob; its coefficients are in any commutative ring `R`, the combinations read are over `ℤ`.

See more: bar-natan-tangles-cobordisms p.12
See more: bar-natan-tangles-cobordisms p.14
See more: bar-natan-tangles-cobordisms p.51 -/
noncomputable def toKobDotl (R : Type) [CommRing R] (k : ℕ) :
    Kom (Mat_ (Free ℤ (Cob3 k))) ⥤ Kom (Mat_ (Cob3Dotl R k)) :=
  (finiteLength (Mat_ (Cob3Dotl R k))).lift
    ((finiteLength (Mat_ (Free ℤ (Cob3 k)))).ι ⋙
      (Free.lift ℤ (Cob3.toDotl R k)).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ))
    fun K => K.property.imp fun _ => Exists.imp fun _ h i hi =>
      (Free.lift ℤ (Cob3.toDotl R k)).mapMat_.map_isZero (h i hi)

end BarNatan
