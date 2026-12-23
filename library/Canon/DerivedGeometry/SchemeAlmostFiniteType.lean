import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.DerivedGeometry.UnderlyingScheme
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Schemes almost of finite type

Derived schemes in the sense of Gaitsgory and Rozenblyum are separated; those almost of finite
type that are also quasi-compact are the setting of the theory of ind-coherent sheaves.

## Main definitions

* `DerivedGeometry.Prestack.IsSchemeAlmostFiniteType Z`: `Z` is a quasi-compact separated derived
  scheme almost of finite type.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Z : Prestack k)

/-- The prestack `Z` is a *scheme almost of finite type*: a quasi-compact derived scheme whose
affine opens have algebras almost of finite type and whose underlying scheme is separated.

See more: gaitsgory-rozenblyum-vol1 p.164 ; gaitsgory-rozenblyum-vol1 p.159
Convention: quasi-compactness is part of the notion, as in the source's category of such schemes; a scheme is separated when its underlying classical scheme is separated over k. -/
def IsSchemeAlmostFiniteType : Prop :=
  IsQuasiCompactScheme Z ∧ IsLocallyAlmostFiniteType Z ∧
    ∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
      (e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀),
      IsUnderlyingScheme Z.obj X₀ e ∧ AlgebraicGeometry.IsSeparated X₀.hom

end DerivedGeometry.Prestack
