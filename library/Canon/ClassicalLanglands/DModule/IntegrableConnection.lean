import Canon.AlgebraicGeometry.Modules.VectorBundle
import Canon.DerivedGeometry.DModules

/-!
# Integrable connections as D-modules
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- A left `D_X`-module on a smooth scheme `X` over a field of characteristic zero is an integrable
connection if its underlying `O_X`-module is a vector bundle, that is, locally free of finite rank.
The vector fields then act on the sections of the bundle by a flat connection, which determines the
action of all differential operators.

Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Mustaţă, D-modules and singularities, Propositions 3.10 and 3.18; Gaitsgory–Rozenblyum,
Crystals and D-modules, arXiv:1111.2087, 0.1.1
Convention: a vector bundle with a flat connection is given as the left `D_X`-module that it amounts to, `X` being smooth over a field of characteristic zero; on any other scheme over a commutative ring the property is a default outside the usual setting, and no flat connection is meant there. -/
def IsIntegrableConnection : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  fun M => Scheme.Modules.IsVectorBundle ((forgetAction X).obj M)

end ClassicalLanglands
