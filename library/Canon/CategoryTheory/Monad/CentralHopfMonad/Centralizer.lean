/-
The centralizer of a monoidal category with left duals.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.ConjBifunctor
import Mathlib.CategoryTheory.Limits.Shapes.End

/-!
# Centralizers

* `CategoryTheory.Centralizer C`: a choice of a coend `Z(V)` of `conjBifunctor V` for every `V`.
* `CategoryTheory.Centralizer.ι`: its universal dinatural transformation.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory Limits Opposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (C) in
/-- A **centralizer** of a monoidal category in which every object has a left dual `∨X`: for
every object `V` a coend `Z(V) = ∫^X ∨X ⊗ V ⊗ X` of `(X, Y) ↦ ∨X ⊗ V ⊗ Y`, with its universal
dinatural transformation. The category is centralizable when one exists.

See more: bruguieres-virelizier-quantum-double-hopf p.32
Convention: the source's left dual `∨X` is Mathlib's right dual `Xᘁ`, and the universal natural transformation `∂_{V,X} : V ⊗ X ⟶ X ⊗ Z(V)` is given by its transpose `∨X ⊗ V ⊗ X ⟶ Z(V)`. -/
structure Centralizer where
  /-- The universal dinatural transformation, as a cowedge. -/
  cowedge : ∀ V : C, Cowedge (conjBifunctor V)
  /-- It is a coend. -/
  isColimit : ∀ V : C, IsColimit (cowedge V)

namespace Centralizer

variable (Z : Centralizer C)

/-- The universal dinatural transformation `i^V_X : ∨X ⊗ V ⊗ X ⟶ Z(V)`.

See more: shimizu-non-degeneracy-conditions p.8
See more: bruguieres-virelizier-quantum-double-hopf p.32
Convention: the source's `∂_{V,X} : V ⊗ X ⟶ X ⊗ Z(V)` is the transpose `(X ⊗ i^V_X)(coev_X ⊗ V ⊗ X)` of this family; the two carry the same information, with the same universal property. -/
abbrev ι (V X : C) : (Xᘁ ⊗ V) ⊗ X ⟶ (Z.cowedge V).pt :=
  (Z.cowedge V).π X

end Centralizer

end CategoryTheory
