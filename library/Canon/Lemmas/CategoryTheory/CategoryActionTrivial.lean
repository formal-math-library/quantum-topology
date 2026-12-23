/-
The trivial action of a group on a category, as a monoidal functor to autoequivalences.
-/
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Canon.Lemmas.CategoryTheory.ConstMonoidal

/-!
# The trivial action of a group on a category

`CategoryTheory.CategoryAction.trivial G C` is the action of the group `G` on the category `C`
in which every element acts by the identity functor: the constant functor from the discrete
monoidal category of `G` at the unit object of the autoequivalences of `C`, with its monoidal
structure `Functor.constUnitMonoidalB`.
-/

universe w v u

namespace CategoryTheory.CategoryAction

open MonoidalCategory

/-- The trivial action of `G` on `C`: every element acts by the identity functor, and the
isomorphisms of the monoidal structure are identities. -/
def trivial (G : Type w) [Group G] (C : Type u) [Category.{v} C] : CategoryAction G C where
  functor := (Functor.const (Discrete G)).obj (𝟙_ (Autoequivalences C))
  monoidal := Functor.constUnitMonoidalB (Discrete G)

/-- In the trivial action every element acts by the unit object of the autoequivalences. -/
theorem trivial_functor_obj (G : Type w) [Group G] (C : Type u) [Category.{v} C]
    (g : Discrete G) : (trivial G C).functor.obj g = 𝟙_ (Autoequivalences C) :=
  rfl

end CategoryTheory.CategoryAction
