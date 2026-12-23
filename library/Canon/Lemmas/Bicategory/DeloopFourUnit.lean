/-
Symmetric monoidal homomorphisms of the double delooping of `ℤ/4` whose unit comparison has a
non-zero unit.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Lemmas.Bicategory.DeloopFourSymmetric

/-!
# Unit comparisons with non-zero units

`DeloopFour.unitShift q` is the adjoint equivalence of the object of `Deloop` with itself on the
identity 1-cell whose unit has the value `q` and whose counit has the value `-q`, and
`DeloopFour.symHomUnit k g q` is `symHom 0 0 0 0 0 0 k g` with this equivalence as unit
comparison.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

/-- The adjoint equivalence on the identity 1-cell of `Deloop` with unit `q` and counit `-q`. -/
def unitShift (q : ZMod 4) : Bicategory.Equivalence pt pt where
  hom := 𝟙 _
  inv := 𝟙 _
  unit := isoOf q
  counit := isoOf (-q)
  left_triangle := by
    apply Iso.ext
    revert q
    decide +kernel

/-- The symmetric monoidal endomorphism `(k; γ = g)` of `sym 0 0 0` whose unit comparison has
the unit `q`. The cells `γ`, `δ` and the axioms only see the 1-cell of the unit comparison. -/
def symHomUnit (k g q : ZMod 4) : SymmetricMonoidalHomomorphism (sym 0 0 0) (sym 0 0 0) :=
  { symHom 0 0 0 0 0 0 k g with ι := unitShift q }

end CategoryTheory.Bicategory.DeloopFour
