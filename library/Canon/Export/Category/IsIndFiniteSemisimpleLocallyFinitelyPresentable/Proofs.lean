/-
Proof: ind-completions of finite semisimple categories are locally finitely presentable.
-/
import Canon.Bridge.Proofs.Export.Category.IndFiniteSemisimple
import Canon.Export.Category.IsIndFiniteSemisimpleLocallyFinitelyPresentable.Statements

/-!
# Local finite presentability of ind-completions: proof

The other part of the library's theorem, through the translation of finite semisimplicity.
-/

open CategoryTheory

namespace Export

universe u

variable {k : Type u} [Field k] {M : Type (u + 1)} [Category.{u} M] [Abelian M] [Linear k M]

/-- Proof of `Export.isLocallyFinitelyPresentable_of_isFiniteSemisimple`.

Route: `Canon.IsIndFiniteSemisimple.isLocallyFinitelyPresentable` (simples form a strong generator
of finitely presentable objects) instead of the cited general theorem on ind-categories, through
`Export.isLocallyFinitelyPresentable_of_indCompletion`. -/
theorem isLocallyFinitelyPresentable_of_isFiniteSemisimple_proved
    [PrTensor.IsFiniteSemisimple k M] : IsLocallyFinitelyPresentable.{u} M :=
  isLocallyFinitelyPresentable_of_indCompletion (k := k) ‹_›

end Export
