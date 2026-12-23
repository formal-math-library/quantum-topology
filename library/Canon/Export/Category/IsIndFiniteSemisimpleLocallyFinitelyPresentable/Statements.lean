/-
Statement: ind-completions of finite semisimple categories are locally finitely presentable.
-/
import Canon.PrTensor.IndCompletion
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Local finite presentability of ind-completions

The ind-completion of a finite semisimple linear category is locally finitely presentable.
-/

open CategoryTheory

namespace Export

universe u

variable {k : Type u} [Field k] {M : Type (u + 1)} [Category.{u} M] [Abelian M] [Linear k M]

/-- An abelian linear category that is the ind-completion of a finite semisimple linear category
is locally finitely presentable: cocomplete, with a small set of finitely presentable objects of
which every object is a filtered colimit.

Catalogue: qt-thm-w-export-isindfinitesemisimple-islocallyfinitelypresentable -/
theorem isLocallyFinitelyPresentable_of_isFiniteSemisimple [PrTensor.IsFiniteSemisimple k M] :
    IsLocallyFinitelyPresentable.{u} M :=
  sorry

end Export
