/-
The trivial factorization algebra of a symmetric monoidal bicategory.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitHomomorphism
import Canon.RepresentationTheory.GeometricLanglands.BoundaryTheory.FactorizationAlgebra

/-!
# The trivial factorization algebra

Every symmetric monoidal bicategory `C` has, on each set of points, the factorization algebra all
of whose values are the unit object and whose insertions of units are identities.

## Main definitions

* `ComplementaryLemmas.UnitHomomorphism.trivialAlgebra C P`: this factorization algebra.
-/

universe w v u u₁

open CategoryTheory Bicategory

noncomputable section

namespace ComplementaryLemmas.UnitHomomorphism

variable (C : SymMonBicat.{w, v, u}) (P : Type u₁)

/-- **The trivial factorization algebra** on `P`: all its values are the unit object. -/
def trivialAlgebra : UnitalFactorizationAlgebra C P where
  toHomomorphism := unitHomomorphism (FinsetFamily P) C
  isEquivalence_map _ _ := Bicategory.IsEquivalence.id _

variable {P}

/-- The values of the trivial factorization algebra are the unit object. -/
@[simp] theorem trivialAlgebra_obj (F : LocallyDiscrete (FinsetFamily P)) :
    (trivialAlgebra C P).values.obj F = C.monoidal.tensorUnit.unit := rfl

/-- The insertions of units of the trivial factorization algebra are identities. -/
@[simp] theorem trivialAlgebra_map {F G : LocallyDiscrete (FinsetFamily P)} (f : F ⟶ G) :
    (trivialAlgebra C P).values.map f = 𝟙 C.monoidal.tensorUnit.unit := rfl

end ComplementaryLemmas.UnitHomomorphism
