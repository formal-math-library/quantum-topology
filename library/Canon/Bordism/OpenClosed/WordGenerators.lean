/-
The generating morphisms of the category 2Cob^ext.
-/
import Canon.Bordism.OpenClosed.Generators
import Canon.Bordism.OpenClosed.Word

/-!
# The generating morphisms of `2Cob^ext`

The classes of the ten generators as morphisms between sequences. The one-manifold of the
one-letter sequence is the circle, or the interval, disjoint union the empty one-manifold; the
generators are moved along this identification and along the one for concatenation.

## Main definitions

* `OpenClosedWord.circleIso`, `OpenClosedWord.intervalIso`: the one-manifolds of the one-letter
  sequences.
* `OpenClosedWord.discHom`, `capHom`, `pantsHom`, `copantsHom`, `halfDiscHom`, `halfDiscCapHom`,
  `mergeHom`, `splitHom`, `zipperHom`, `cozipperHom`: the generators.
-/

open CategoryTheory MonoidalCategory OpenClosedBordism

noncomputable section

namespace OpenClosedWord

/-- The one-manifold of the sequence `(0)` is the circle. -/
def circleIso : circle.toCurve ≅ CompactOrientedCurve.circle :=
  ρ_ CompactOrientedCurve.circle

/-- The one-manifold of the sequence `(1)` is the interval. -/
def intervalIso : interval.toCurve ≅ CompactOrientedCurve.interval :=
  ρ_ CompactOrientedCurve.interval

/-- The disc, from the empty sequence to `(0)`.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def discHom : 𝟙_ OpenClosedWord ⟶ circle :=
  homMk (v := 𝟙_ OpenClosedWord) (Hom.mk disc ≫ circleIso.inv)

/-- The disc read backwards, from `(0)` to the empty sequence.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def capHom : circle ⟶ 𝟙_ OpenClosedWord :=
  homMk (w := 𝟙_ OpenClosedWord) (circleIso.hom ≫ Hom.mk cap)

/-- The pair of pants, from `(0, 0)` to `(0)`.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def pantsHom : circle ⊗ circle ⟶ circle :=
  homMk ((tensorIso circle circle).inv ≫ (circleIso.hom ⊗ₘ circleIso.hom) ≫ Hom.mk pants ≫
    circleIso.inv)

/-- The pair of pants read backwards, from `(0)` to `(0, 0)`.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def copantsHom : circle ⟶ circle ⊗ circle :=
  homMk (circleIso.hom ≫ Hom.mk copants ≫ (circleIso.inv ⊗ₘ circleIso.inv) ≫
    (tensorIso circle circle).hom)

/-- The half disc, from the empty sequence to `(1)`.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def halfDiscHom : 𝟙_ OpenClosedWord ⟶ interval :=
  homMk (v := 𝟙_ OpenClosedWord) (Hom.mk halfDisc ≫ intervalIso.inv)

/-- The half disc read backwards, from `(1)` to the empty sequence.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def halfDiscCapHom : interval ⟶ 𝟙_ OpenClosedWord :=
  homMk (w := 𝟙_ OpenClosedWord) (intervalIso.hom ≫ Hom.mk halfDiscCap)

/-- The merging strip, from `(1, 1)` to `(1)`.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def mergeHom : interval ⊗ interval ⟶ interval :=
  homMk ((tensorIso interval interval).inv ≫ (intervalIso.hom ⊗ₘ intervalIso.hom) ≫
    Hom.mk merge ≫ intervalIso.inv)

/-- The merging strip read backwards, from `(1)` to `(1, 1)`.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def splitHom : interval ⟶ interval ⊗ interval :=
  homMk (intervalIso.hom ≫ Hom.mk split ≫ (intervalIso.inv ⊗ₘ intervalIso.inv) ≫
    (tensorIso interval interval).hom)

/-- The zipper, from `(0)` to `(1)`.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def zipperHom : circle ⟶ interval :=
  homMk (circleIso.hom ≫ Hom.mk zipper ≫ intervalIso.inv)

/-- The zipper read backwards, from `(1)` to `(0)`.

See more: lauda-pfeiffer-open-closed-strings p.18 -/
def cozipperHom : interval ⟶ circle :=
  homMk (intervalIso.hom ≫ Hom.mk cozipper ≫ circleIso.inv)

end OpenClosedWord
