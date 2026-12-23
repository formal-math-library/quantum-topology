import Canon.HigherCat.Adjoints
import Canon.HigherCat.UnderlyingSegal

/-!
# Duals in monoidal n-uple simplicial spaces

A monoidal structure on a higher category `C` is given here in Segal's form: a simplicial object
`M` in n-uple simplicial spaces with `M_1 = C`, in which `M_0` is the unit, `M_m` stands for the
`m`-fold power of `C` and the inner face from `M_2` to `M_1` is the monoidal product. No symmetry
is part of it. The bar construction of `M` is the (n+1)-uple simplicial space with `M` as its
first direction: the higher category with one object whose 1-morphisms are the objects of `C`,
composed by the monoidal product. A dual of an object of `C` is an adjoint of it there.

## Main definitions

* `HigherCat.HasDualsForObjects M`: every object has a left dual and a right dual.
* `HigherCat.HasMonoidalDuals M`: duals for objects, and adjoints for the morphisms of `M_1`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- A monoidal n-uple simplicial space, given in Segal's form by a simplicial object `M` in
n-uple simplicial spaces whose term `M_1` is the underlying higher category `C`, has duals for
objects when every object of `C` has a left dual and a right dual. Duals are adjoints in the bar
construction of `M`, the (n+1)-uple simplicial space whose level `(a, k_1, …, k_n)` is the level
`(k_1, …, k_n)` of `M_a`: its 1-morphisms are the objects of `C`, composed by the monoidal
product, and its 2-morphisms are the 1-morphisms of `C` up to invertible 2-morphisms, so that an
evaluation and a coevaluation with their two identities are a counit and a unit of an
adjunction there.

See more: lurie-classification-tft-cobordism-hypothesis p.42
See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: a monoidal structure on `C` is a simplicial object `M` with `M_1 = C` (Segal's form), without symmetry; `M` may be any simplicial object, the source's being monoidal; duals in the monoidal homotopy category are adjoints for the 1-morphisms of the bar construction. -/
def HasDualsForObjects (M : SimplicialObject (NUpleSimplicialSpace.{u} n)) : Prop :=
  AdmitsAdjoints 1 ((joinFirst n).obj M)

/-- A monoidal n-uple simplicial space, given in Segal's form by a simplicial object `M` in
n-uple simplicial spaces whose term `M_1` is the underlying higher category `C`, has duals when
it has duals for objects and `C` has adjoints: every object of `C` has a left and a right dual,
and every `j`-morphism of `C` with `0 < j < n` has a left and a right adjoint.

See more: lurie-classification-tft-cobordism-hypothesis p.42
See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: a monoidal structure on `C` is a simplicial object `M` with `M_1 = C` (Segal's form), without symmetry; `M` may be any simplicial object, the source's being monoidal; for `n ≤ 1` the second condition is empty. -/
def HasMonoidalDuals (M : SimplicialObject (NUpleSimplicialSpace.{u} n)) : Prop :=
  HasDualsForObjects M ∧ HasAdjoints (M.obj (op ⦋1⦌))

end HigherCat
