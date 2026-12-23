/-
The split Grothendieck group of an additive category with grading shifts, as a module over the
Laurent polynomials.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The split Grothendieck group of a graded additive category

Let `C` be an additive category with grading shift functors `f ↦ f{s}`, `s ∈ ℤ`: in the source,
a hom category `mU̇n` of the graded additive 2-category `U̇`.  Its split Grothendieck group
`K₀(C)` is the module over the Laurent polynomials `ℤ[q, q⁻¹]` with one generator `[f]` for every
object `f` and the relations `[f] = [f₁] + [f₂]` whenever `f ≅ f₁ ⊕ f₂`, and `[f{s}] = qˢ [f]`.
The split Grothendieck ring of `U̇` is the direct sum of the `K₀(mU̇n)`, with the multiplication
induced by the composition of 1-morphisms.

The shift is a `HasShift C ℤ` of Mathlib, `f{s}` is `f⟦s⟧`, and `q` is the variable `T 1` of
`ℤ[T;T⁻¹]`.

## Main definitions

* `CategoryTheory.GradedSplitGrothendieckGroup C`: the `ℤ[q, q⁻¹]`-module `K₀(C)`.
* `CategoryTheory.GradedSplitGrothendieckGroup.of f`: the class `[f]`.
-/

namespace CategoryTheory

open Limits LaurentPolynomial

universe v u

/-- The relations of `K₀(C)`: the submodule of the free `ℤ[q, q⁻¹]`-module on the objects of `C`
spanned by the elements `[f] - ([f₁] + [f₂])`, one for each isomorphism `f ≅ f₁ ⊕ f₂`, and the
elements `[f{s}] - qˢ [f]`. -/
noncomputable def GradedSplitGrothendieckGroup.relations (C : Type u) [Category.{v} C]
    [HasZeroMorphisms C] [HasBinaryBiproducts C] [HasShift C ℤ] :
    Submodule ℤ[T;T⁻¹] (C →₀ ℤ[T;T⁻¹]) :=
  Submodule.span ℤ[T;T⁻¹]
    ({x | ∃ f f₁ f₂ : C, Nonempty (f ≅ f₁ ⊞ f₂) ∧
        x = Finsupp.single f 1 - (Finsupp.single f₁ 1 + Finsupp.single f₂ 1)} ∪
      {x | ∃ (f : C) (s : ℤ), x = Finsupp.single (f⟦s⟧) 1 - Finsupp.single f (T s)})

/-- The split Grothendieck group `K₀(C)` of an additive category `C` with grading shifts
`f ↦ f{s}`, `s ∈ ℤ`, as a module over `ℤ[q, q⁻¹]`: the module with one generator `[f]` for every
object `f` of `C`, subject to the relations `[f] = [f₁] + [f₂]` whenever `f ≅ f₁ ⊕ f₂`, and
`[f{s}] = qˢ [f]` for every `s ∈ ℤ`.

In the source `C` is a hom category `mU̇n` of the graded additive 2-category `U̇`, and the split
Grothendieck ring `K₀(U̇)` is the direct sum of the modules `K₀(mU̇n)` over all pairs of objects.

Convention: the grading shift `f{s}` is the shift `f⟦s⟧` of a `HasShift C ℤ`, and `q` is the variable `T 1` of the Laurent polynomial ring `LaurentPolynomial ℤ`, so `qˢ = T s`.

See more: lauda-categorification-quantum-sl2 p.80 -/
def GradedSplitGrothendieckGroup (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasBinaryBiproducts C] [HasShift C ℤ] : Type u :=
  (C →₀ ℤ[T;T⁻¹]) ⧸ GradedSplitGrothendieckGroup.relations C

namespace GradedSplitGrothendieckGroup

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
  [HasShift C ℤ]

noncomputable instance : AddCommGroup (GradedSplitGrothendieckGroup C) :=
  inferInstanceAs (AddCommGroup ((C →₀ ℤ[T;T⁻¹]) ⧸ relations C))

noncomputable instance : Module ℤ[T;T⁻¹] (GradedSplitGrothendieckGroup C) :=
  inferInstanceAs (Module ℤ[T;T⁻¹] ((C →₀ ℤ[T;T⁻¹]) ⧸ relations C))

variable {C}

variable (C) in
/-- The quotient map from the free `ℤ[q, q⁻¹]`-module on the objects of `C` onto `K₀(C)`. -/
noncomputable def mk : (C →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] GradedSplitGrothendieckGroup C :=
  (relations C).mkQ

/-- The class `[f]` in `K₀(C)` of an object `f`. -/
noncomputable def of (f : C) : GradedSplitGrothendieckGroup C :=
  mk C (Finsupp.single f 1)

end GradedSplitGrothendieckGroup

end CategoryTheory
