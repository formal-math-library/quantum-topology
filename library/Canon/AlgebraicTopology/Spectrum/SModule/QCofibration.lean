import Canon.AlgebraicTopology.Spectrum.SModule.CellAlgebra
import Mathlib.CategoryTheory.Retract

universe w w' v u

open CategoryTheory Limits

namespace CategoryTheory.Monad

variable {C : Type u} [Category.{v} C] (T : Monad C) {ι : Type w'} {A B : ι → C}

/-- A `T`-algebra `Y` is *q-cofibrant* for the cells `i k : A k ⟶ B k` if it is a retract, in the
category of `T`-algebras, of a *cell `T`-algebra*: an algebra `Z` for which the map `X ⟶ Z` from an
initial `T`-algebra `X` is a relative cell `T`-algebra (`RelativeCellAlgebra`, sequential
attachment of free cells `T (i k)`). For EKMM's monad `𝕋` on S-modules, with `i` the cone
inclusions `S^q → CS^q`, these are the q-cofibrant S-algebras.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §4.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §8 (relative
OI-cell complex); §9, after (9.7); Spitzweck, Operads, algebras and modules in general model
categories, arXiv:math/0101102.
Catalogue: ht-def-cofibrant-object-in-the-model-category-of-s-algebras. -/
def IsQCofibrant (i : ∀ k, A k ⟶ B k) (Y : T.Algebra) : Prop :=
  ∃ (X Z : T.Algebra) (hX : IsInitial X),
    Nonempty (T.RelativeCellAlgebra.{w} i (hX.to Z)) ∧ Nonempty (Retract Y Z)

end CategoryTheory.Monad
