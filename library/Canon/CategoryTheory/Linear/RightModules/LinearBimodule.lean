/-
Bimodules between linear categories as functors to right modules.
-/
import Canon.CategoryTheory.Linear.FreeCocompletion

/-!
# Linear bimodules as functors to right modules

A functor `K` from `Cᵒᵖ` to the category of right modules over `D` is linear in the variable of `D`
by construction.  It is a bimodule between the linear categories `C` and `D` if it is linear in the
variable of `C` too.

## Main definitions

* `CategoryTheory.Linear.RightModule.PreBimodule`: functors from `Cᵒᵖ` to right modules over `D`.
* `CategoryTheory.Linear.RightModule.IsLinearBimodule`: linearity in the variable of `C`.
* `CategoryTheory.Linear.RightModule.Bimodule`: the bimodules between `C` and `D`.
-/

universe v

open CategoryTheory

namespace CategoryTheory.Linear.RightModule

variable {k : Type v} [CommRing k] {C : Type v} [SmallCategory C] [Preadditive C] [Linear k C]
  {D : Type v} [SmallCategory D] [Preadditive D] [Linear k D]

/-- A functor from `Cᵒᵖ` to right modules over `D`, linear in the variable of `D` by construction;
nothing is asked in the variable of `C`. -/
abbrev PreBimodule (k : Type v) [CommRing k] (C D : Type v) [SmallCategory C] [Preadditive C]
    [Linear k C] [SmallCategory D] [Preadditive D] [Linear k D] :=
  Cᵒᵖ ⥤ RightModule k D

/-- The functor `K` from `Cᵒᵖ` to right modules over `D`, which is linear in the variable of `D`,
is a bimodule of linear categories: it is linear also in the variable of `C`.

See more: bdsv-modular-categories-bordism p.10 Definition 2.8
Convention: k is a commutative ring, here not only a field, and the values are k-modules. K is the curried form of a linear functor on Cᵒᵖ and D, which the source reads as a bimodule from D to C. -/
class IsLinearBimodule (K : PreBimodule k C D) : Prop where
  map_linear : ∀ ⦃A' A : C⦄ (r : k) (f g : A' ⟶ A),
    K.map (r • f + g).op = r • K.map f.op + K.map g.op

/-- The **bimodules** between the linear categories `C` and `D`, contravariant in `C`: the functors
from `Cᵒᵖ` to right modules over `D` that are linear in the variable of `C` too, with the natural
transformations between them. -/
abbrev Bimodule (k : Type v) [CommRing k] (C D : Type v) [SmallCategory C] [Preadditive C]
    [Linear k C] [SmallCategory D] [Preadditive D] [Linear k D] :=
  ObjectProperty.FullSubcategory fun K : PreBimodule k C D => IsLinearBimodule K

end CategoryTheory.Linear.RightModule
