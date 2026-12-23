import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Quotient

/-!
# The category `p-group`

Abelian groups with homomorphisms known up to sign: the target of projective functors such as
instanton homology on cobordisms.
-/

open CategoryTheory

namespace InstantonFloer

/-- The relation `g = ±h` on homomorphisms of abelian groups.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-projective-functor-and-the-category-p-group. -/
def signRel : HomRel AddCommGrpCat.{0} := fun _ _ h g => g = h ∨ g = -h

/-- `p-group`: abelian groups, morphisms the unordered pairs `{h, -h}`. A projective functor
`C → p-group` is a functor `C ⥤ PGroup`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §4.1, unnumbered (prose).
Catalogue: qt-def-projective-functor-and-the-category-p-group. -/
def PGroup : Type 1 := CategoryTheory.Quotient signRel

instance : Category PGroup := inferInstanceAs (Category (CategoryTheory.Quotient _))

/-- The object of `p-group` given by an abelian group. -/
def PGroup.of (A : AddCommGrpCat.{0}) : PGroup := ⟨A⟩

end InstantonFloer
