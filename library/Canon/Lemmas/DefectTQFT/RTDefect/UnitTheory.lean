/-
The trivial defect theory and Euler-type rescalings.
-/
import Canon.DefectTQFT.RTDefect.Theory

/-!
# The trivial defect theory

Every surface gets the field and every cobordism the identity: a symmetric monoidal functor on
defect surfaces and cobordisms for any defect data.

## Main definitions

* `DefectTQFT.RTDefect.unitTheory k D`: this theory.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable (k : Type v) [Field k] (D : DefectData.{u} 3)

/-- The trivial theory. -/
def unitTheory : DefectTheory k D where
  obj _ := 𝟙_ (ModuleCat.{v} k)
  map _ := 𝟙 _
  μ _ := λ_ _
  ε _ := Iso.refl _
  map_comp _ _ _ _ := (Category.comp_id _).symm
  map_congr _ _ _ := rfl
  map_id _ _ _ := rfl
  μ_natural _ _ _ _ _ _ := by simp
  associativity _ _ _ _ _ _ := by monoidal
  left_unitality _ _ _ _ := by simp
  right_unitality _ _ _ _ := by simp [unitors_equal]
  braided _ _ _ _ := by simp [← unitors_equal]
  finite _ := Module.Finite.self k

end DefectTQFT.RTDefect

end
