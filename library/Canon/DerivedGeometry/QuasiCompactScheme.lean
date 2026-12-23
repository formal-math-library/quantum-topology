import Canon.DerivedGeometry.AffineMorphism
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.DerivedGeometry.Prestack
import Canon.DerivedGeometry.ZariskiOpen

/-!
# Quasi-compact derived schemes

A derived scheme is a derived stack with a Zariski open cover by affines; it is quasi-compact if
finitely many suffice.

## Main definitions

* `DerivedGeometry.Prestack.IsQuasiCompactScheme X`: `X` is a quasi-compact derived scheme.
* `DerivedGeometry.Prestack.IsDiagonalAffine X`: the diagonal of `X` is affine.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (X : Prestack k)

/-- A prestack is a *quasi-compact derived scheme* if it is a derived stack and finitely many
affine Zariski opens cover it, openness and fields being read through `π₀`.

See more: ben-zvi-francis-nadler-integral-transforms p.22 -/
def IsQuasiCompactScheme : Prop :=
  IsDerivedStack X.obj ∧ HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj

/-- The diagonal of a prestack, over animated algebras, is affine.

See more: gaitsgory-rozenblyum-vol1 p.158 -/
abbrev IsDiagonalAffine : Prop :=
  HasAffineDiagonal X.proj

end DerivedGeometry.Prestack
