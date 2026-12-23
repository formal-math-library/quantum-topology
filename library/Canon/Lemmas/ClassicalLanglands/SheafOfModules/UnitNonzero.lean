import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Properties

/-!
# The functions on a nonempty scheme are not zero

## Main results

* `AlgebraicGeometry.Scheme.Modules.not_isZero_structureSheaf`
-/

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Modules

/-- The functions on a nonempty scheme are not the zero module. -/
theorem not_isZero_structureSheaf {Y : Scheme.{u}} [Nonempty Y] :
    ¬ IsZero (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) := fun h =>
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  have : Nontrivial Γ(Y, ⊤) := Scheme.component_nontrivial Y ⊤
  one_ne_zero (α := Γ(Y, ⊤))
    (congrArg (fun f => f.val.app (op (⊤ : Y.Opens)) (1 : Γ(Y, ⊤))) (h.eq_of_src (𝟙 _) 0))

end AlgebraicGeometry.Scheme.Modules
