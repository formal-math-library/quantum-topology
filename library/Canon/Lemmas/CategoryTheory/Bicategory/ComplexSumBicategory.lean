/-
The one-object bicategory of complexes of rational vector spaces, composed by the direct sum.
-/
import Canon.Lemmas.CategoryTheory.ShiftSum
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# The one-object bicategory of complexes of rational vector spaces

The category of cochain complexes of vector spaces over `ℚ` is monoidal under the direct sum of
complexes, so it is the category of 1-morphisms of a bicategory `ComplexBicategory` with one
object: the 1-morphisms are the complexes, composed by the direct sum, and the 2-morphisms are
the maps of complexes.  Its category of 1-morphisms is preadditive, has finite direct sums and
has the shift `(x⟦t⟧).X d = x.X (d + t)`.

This file transports the dimension counts of `Canon.Lemmas.CategoryTheory.ShiftSum` to the
1-morphisms of this bicategory.

## Main results

* `CategoryTheory.ShiftSum.finrank_biproduct_complex`: the dimension of the degree `d` part of a
  direct sum of 1-morphisms is the sum of the dimensions of their parts of degree `d`.
* `CategoryTheory.ShiftSum.finrank_biproduct_shift_complex`: the dimension of the degree `d` part
  of a direct sum `⨁ₖ x⟦s k⟧` of shifts of a 1-morphism `x`.
* `CategoryTheory.ShiftSum.finrank_biproduct_shift_line`: for the 1-morphism `line`, the complex
  `ℚ` in degree `0`, it is the number of the `k` with `d + s k = 0`.
-/

namespace CategoryTheory.ShiftSum

open Limits

/-- The complexes of vector spaces over `ℚ` form a monoidal category under the direct sum. -/
noncomputable abbrev complexSumMonoidal : MonoidalCategory (CochainComplex (ModuleCat.{0} ℚ) ℤ) :=
  (CartesianMonoidalCategory.ofHasFiniteProducts
    (C := CochainComplex (ModuleCat.{0} ℚ) ℤ)).toMonoidalCategory

attribute [local instance] complexSumMonoidal hasFiniteBiproducts_cochainComplex

/-- The bicategory with one object whose 1-morphisms are the complexes of vector spaces over
`ℚ`, composed by the direct sum, and whose 2-morphisms are the maps of complexes. -/
def ComplexBicategory : Type :=
  MonoidalSingleObj (CochainComplex (ModuleCat.{0} ℚ) ℤ)

namespace ComplexBicategory

/-- The bicategory structure on `ComplexBicategory`: its 1-morphisms are the complexes, composed by
the direct sum, and its 2-morphisms are the maps of complexes. -/
noncomputable instance bicategory : Bicategory ComplexBicategory :=
  inferInstanceAs (Bicategory (MonoidalSingleObj (CochainComplex (ModuleCat.{0} ℚ) ℤ)))

/-- The object of `ComplexBicategory`. -/
noncomputable def star : ComplexBicategory :=
  MonoidalSingleObj.star (CochainComplex (ModuleCat.{0} ℚ) ℤ)

/-- The 1-morphisms of `ComplexBicategory` between two objects form a preadditive category. -/
noncomputable instance preadditiveHom (a b : ComplexBicategory) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (CochainComplex (ModuleCat.{0} ℚ) ℤ))

/-- The category of the 1-morphisms of `ComplexBicategory` between two objects has finite
biproducts. -/
instance hasFiniteBiproductsHom (a b : ComplexBicategory) : HasFiniteBiproducts (a ⟶ b) :=
  hasFiniteBiproducts_cochainComplex

/-- The category of the 1-morphisms of `ComplexBicategory` between two objects carries the shift of
complexes by the integers. -/
noncomputable instance hasShiftHom (a b : ComplexBicategory) : HasShift (a ⟶ b) ℤ :=
  inferInstanceAs (HasShift (CochainComplex (ModuleCat.{0} ℚ) ℤ) ℤ)

/-- A complex of vector spaces over `ℚ`, as a 1-morphism of `ComplexBicategory`. -/
abbrev ofComplex (x : CochainComplex (ModuleCat.{0} ℚ) ℤ) : star ⟶ star :=
  x

/-- The complex of vector spaces over `ℚ` that a 1-morphism of `ComplexBicategory` is. -/
abbrev complex {a b : ComplexBicategory} (x : a ⟶ b) : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  x

/-- The 1-morphism of `ComplexBicategory` that is the complex `ℚ` in degree `0`. -/
noncomputable def line : star ⟶ star :=
  ofComplex rationalLine

end ComplexBicategory

open ComplexBicategory

/-- For a 1-morphism `x` of `ComplexBicategory` with finite-dimensional parts and integers
`s 0, …`, the dimension of the degree `d` part of the direct sum of the shifts `x⟦s k⟧` is the
sum of the dimensions of the parts of `x` of degree `d + s k`. -/
theorem finrank_biproduct_shift_complex {n : ℕ} (s : Fin n → ℤ) {a b : ComplexBicategory}
    (x : a ⟶ b) [∀ i, Module.Finite ℚ ((complex x).X i)] (d : ℤ) :
    Module.finrank ℚ ((complex (⨁ fun k => x⟦s k⟧)).X d) =
      ∑ k, Module.finrank ℚ ((complex x).X (d + s k)) :=
  finrank_biproduct_shift_X s x d

/-- For 1-morphisms `f 0, …` of `ComplexBicategory` with finite-dimensional parts, the dimension
of the degree `d` part of their direct sum is the sum of the dimensions of their parts of degree
`d`. -/
theorem finrank_biproduct_complex {n : ℕ} {a b : ComplexBicategory} (f : Fin n → (a ⟶ b))
    [∀ k i, Module.Finite ℚ ((complex (f k)).X i)] (d : ℤ) :
    Module.finrank ℚ ((complex (⨁ f)).X d) = ∑ k, Module.finrank ℚ ((complex (f k)).X d) := by
  let F := HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) d
  let g : Fin n → CochainComplex (ModuleCat.{0} ℚ) ℤ := fun k => complex (f k)
  have e₁ : F.obj (⨁ g) ≅ ⨁ (F.obj ∘ g) := F.mapBiproduct g
  have e₂ : (⨁ (F.obj ∘ g)) ≅ ModuleCat.of ℚ (∀ k, (F.obj ∘ g) k) := ModuleCat.biproductIsoPi _
  have h := (e₁ ≪≫ e₂).toLinearEquiv.finrank_eq
  have : ∀ k, Module.Finite ℚ ((F.obj ∘ g) k) := fun k =>
    inferInstanceAs (Module.Finite ℚ ((complex (f k)).X d))
  have : ∀ k, Module.Free ℚ ((F.obj ∘ g) k) := fun k =>
    inferInstanceAs (Module.Free ℚ ((complex (f k)).X d))
  rw [Module.finrank_pi_fintype] at h
  exact h

/-- A direct sum of 1-morphisms of `ComplexBicategory` with finite-dimensional parts has
finite-dimensional parts. -/
theorem finite_biproduct_complex {n : ℕ} {a b : ComplexBicategory} (f : Fin n → (a ⟶ b))
    [∀ k i, Module.Finite ℚ ((complex (f k)).X i)] (d : ℤ) :
    Module.Finite ℚ ((complex (⨁ f)).X d) := by
  let F := HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) d
  let g : Fin n → CochainComplex (ModuleCat.{0} ℚ) ℤ := fun k => complex (f k)
  have e₁ : F.obj (⨁ g) ≅ ⨁ (F.obj ∘ g) := F.mapBiproduct g
  have e₂ : (⨁ (F.obj ∘ g)) ≅ ModuleCat.of ℚ (∀ k, (F.obj ∘ g) k) := ModuleCat.biproductIsoPi _
  have : ∀ k, Module.Finite ℚ ((F.obj ∘ g) k) := fun k =>
    inferInstanceAs (Module.Finite ℚ ((complex (f k)).X d))
  exact Module.Finite.equiv (e₁ ≪≫ e₂).toLinearEquiv.symm

/-- The 1-morphism `line` has dimension `1` in degree `0` and `0` in the other degrees. -/
theorem finrank_line_X (i : ℤ) : Module.finrank ℚ ((complex line).X i) = if i = 0 then 1 else 0 :=
  finrank_rationalLine_X i

/-- The parts of the 1-morphism `line` are finite-dimensional. -/
theorem finite_line_X (i : ℤ) : Module.Finite ℚ ((complex line).X i) :=
  finite_rationalLine_X i

/-- For integers `s 0, …`, the dimension of the degree `d` part of the direct sum of the shifts
`line⟦s k⟧` is the number of the `k` with `d + s k = 0`. -/
theorem finrank_biproduct_shift_line {n : ℕ} (s : Fin n → ℤ) (d : ℤ) :
    Module.finrank ℚ ((complex (⨁ fun k => line⟦s k⟧)).X d) =
      (Finset.univ.filter fun k => d + s k = 0).card :=
  finrank_biproduct_shift_rationalLine_X s d

/-- Isomorphic 1-morphisms of `ComplexBicategory` have the same dimension in every degree. -/
theorem finrank_complex_X_eq_of_iso {a b : ComplexBicategory} {x y : a ⟶ b} (e : x ≅ y) (d : ℤ) :
    Module.finrank ℚ ((complex x).X d) = Module.finrank ℚ ((complex y).X d) :=
  ((HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) d).mapIso
    (show complex x ≅ complex y from e)).toLinearEquiv.finrank_eq

end CategoryTheory.ShiftSum
