import Canon.ClassicalLanglands.DModule.Resolution

/-!
# The tensor product with a relative bimodule on sheaves of modules

A relative bimodule `T` tensors presheaves of modules into sheaves of modules; on sheaves of
modules this is `M ↦ T ⊗_{f⁻¹R} f⁻¹M`.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.sheafTensorOnSheaves`
-/

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)

/-- The functor `M ↦ T ⊗_{f⁻¹R} f⁻¹M` on sheaves of modules. -/
abbrev sheafTensorOnSheaves : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S :=
  SheafOfModules.forget R ⋙ T.sheafTensor

end ClassicalLanglands.RelativeBimodule
