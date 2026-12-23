/-
Finite semisimple categories, by representatives and by classes of simple objects.
-/
import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Canon.Lemmas.Bicategory.Presemisimple.Unfold

/-!
# Finite semisimple categories and the classes of their simple objects

A finite semisimple category has only finitely many simple objects up to isomorphism.  This may be
said with finitely many objects that represent them all, or with the set of isomorphism classes of
simple objects.

## Main result

* `CategoryTheory.Linear.isFiniteSemisimple_iff_isFiniteSemisimpleCategory`: the two definitions
  agree.
-/

universe w v u

namespace CategoryTheory.Linear

/-- A linear category is finite semisimple, with finitely many objects that represent all simple
objects, exactly when it is so with finitely many isomorphism classes of simple objects. -/
theorem isFiniteSemisimple_iff_isFiniteSemisimpleCategory (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] :
    IsFiniteSemisimple k C ↔ IsFiniteSemisimpleCategory C k := by
  refine ⟨fun h => ?_, fun h => .mk_of_finite_simpleClasses h.toIsSemisimpleCategory
    h.finiteDimensional_hom h.finite_simpleClasses⟩
  have := h.1
  exact ⟨h.2.1, h.finite_simpleClasses⟩

end CategoryTheory.Linear
