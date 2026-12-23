/-
The categories of sets, of groups and of abelian groups in a fixed universe.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Types.Basic

/-!
# The categories **Sets**, **Groups** and **Ab**

Once a universe is fixed, the sets in it with the functions between them form a category, and so
do the groups in it with the group homomorphisms; the abelian groups form a full subcategory of
the category of groups.  Mathlib has these categories as `Type u`, `GrpCat` and `CommGrpCat`; this
file gives them the names used in arithmetic geometry.

## Main definitions

* `CategoryTheory.Sets`: the category of sets and functions.
* `CategoryTheory.Groups`: the category of groups and group homomorphisms.
* `CategoryTheory.Ab`: the category of abelian groups and group homomorphisms.
-/

namespace CategoryTheory

universe u

/-- The category **Sets** of the sets of a fixed universe: its objects are the sets in the
universe, its morphisms are the functions between them, composed as functions, and the
identities are the identity functions.

Original citation: Poonen (2017), Rational points on varieties, p.12.
See more: Leinster, Basic Category Theory, arXiv:1612.09375, Examples 1.1.3(a),(b) and after Definition
1.2.18; Adámek, Herrlich, Strecker, Abstract and Concrete Categories, 3.3; Loregian, Coend calculus,
arXiv:1501.02503
Convention: the universe is a universe level `u` of Lean and a set in it is a type in `Type u`; this is Mathlib's category of types. -/
abbrev Sets : Type (u + 1) :=
  Type u

/-- The category **Groups** of the groups of a fixed universe: its objects are the groups whose
underlying sets lie in the universe and its morphisms are the group homomorphisms.

Original citation: Poonen (2017), Rational points on varieties, p.12.
See more: Leinster, Basic Category Theory, arXiv:1612.09375, Examples 1.1.3(a),(b) and after Definition
1.2.18; Adámek, Herrlich, Strecker, Abstract and Concrete Categories, 3.3; Loregian, Coend calculus,
arXiv:1501.02503
Convention: the universe is a universe level `u` of Lean; this is Mathlib's category `GrpCat` of groups written multiplicatively. -/
abbrev Groups : Type (u + 1) :=
  GrpCat.{u}

/-- The category **Ab** of the abelian groups of a fixed universe: its objects are the abelian
groups whose underlying sets lie in the universe and its morphisms are the group homomorphisms,
so that it is a full subcategory of the category of groups.

Original citation: Poonen (2017), Rational points on varieties, p.12.
See more: Leinster, Basic Category Theory, arXiv:1612.09375, Examples 1.1.3(a),(b) and after Definition
1.2.18; Adámek, Herrlich, Strecker, Abstract and Concrete Categories, 3.3; Loregian, Coend calculus,
arXiv:1501.02503
Convention: the universe is a universe level `u` of Lean; this is Mathlib's category `CommGrpCat` of commutative groups written multiplicatively, like the groups of `CategoryTheory.Groups`; it is equivalent to the category `AddCommGrpCat` of abelian groups written additively. -/
abbrev Ab : Type (u + 1) :=
  CommGrpCat.{u}

end CategoryTheory
