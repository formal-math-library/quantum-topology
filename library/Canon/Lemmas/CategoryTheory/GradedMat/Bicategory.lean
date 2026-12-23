/-
The bicategory of graded finite sets on a set of objects.
-/
import Canon.Bicategory.Preadditive
import Canon.CategoryTheory.Preadditive.GradedSplitGrothendieck
import Canon.Lemmas.CategoryTheory.GradedMat.Dimension
import Canon.Lemmas.CategoryTheory.GradedMat.Monoidal
import Canon.Lemmas.CategoryTheory.GradedMat.Shift
import Canon.Lemmas.CategoryTheory.GradedSplitGrothendieck
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The bicategory of graded finite sets on a set of objects

For a set `ι`, the bicategory `GradedMatBicategory ι` has the elements of `ι` for objects, the
graded finite sets for 1-morphisms between any two objects, composed by the tensor product, and
the rational matrices of degree zero for 2-morphisms.  It is a graded additive 2-category: the
categories of 1-morphisms are additive with grading shifts, and the composition is additive in
each variable and commutes with the shifts up to isomorphism.  Taking `ι` with one element
gives the monoidal category of finite-dimensional graded vector spaces, written on bases.

## Main definitions and results

* `CategoryTheory.GradedMat.gdim_tensor`, `CategoryTheory.GradedMat.gdim_shift`: the graded
  dimension is multiplicative on tensor products and `gdim (X{s}) = T ^ s * gdim X`.
* `CategoryTheory.GradedMat.gdimHom`: the graded dimension on the classes in the split
  Grothendieck group of `GradedMat`.
* `CategoryTheory.GradedMat.of_eq_gdim_smul`, `CategoryTheory.GradedMat.gdimHom_injective`:
  the class of a graded finite set is its graded dimension times the class of the unit, so the
  graded dimension is injective on the split Grothendieck group.
* `CategoryTheory.GradedMatBicategory`: the bicategory.
* `CategoryTheory.GradedMatBicategory.gdimAt`: the graded dimension of the component at a pair
  of objects, on the direct sum of the split Grothendieck groups of the categories of
  1-morphisms.
-/

namespace CategoryTheory

open MonoidalCategory Limits LaurentPolynomial

universe u

namespace GradedMat

/-- Shifting the first factor of a tensor product shifts the tensor product. -/
noncomputable def shiftTensorIso (X Y : GradedMat) (s : ℤ) : X⟦s⟧ ⊗ Y ≅ (X ⊗ Y)⟦s⟧ :=
  ofEquiv (X := tensor (shiftObj X s) Y) (Y := shiftObj (tensor X Y) s)
    (Equiv.refl (X.carrier × Y.carrier)) fun p => add_right_comm (X.deg p.1) (Y.deg p.2) s

/-- Shifting the second factor of a tensor product shifts the tensor product. -/
noncomputable def tensorShiftIso (X Y : GradedMat) (s : ℤ) : X ⊗ Y⟦s⟧ ≅ (X ⊗ Y)⟦s⟧ :=
  ofEquiv (X := tensor X (shiftObj Y s)) (Y := shiftObj (tensor X Y) s)
    (Equiv.refl (X.carrier × Y.carrier)) fun p => add_assoc (X.deg p.1) (Y.deg p.2) s

/-- The graded dimension of a tensor product is the product of the graded dimensions. -/
theorem gdim_tensor (X Y : GradedMat) : gdim (X ⊗ Y) = gdim X * gdim Y := by
  change ∑ p : X.carrier × Y.carrier, T (X.deg p.1 + Y.deg p.2) = gdim X * gdim Y
  rw [gdim, gdim, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => T_add _ _

/-- The graded dimension of the unit object is `1`. -/
theorem gdim_unit : gdim (𝟙_ GradedMat) = 1 := by
  change ∑ _x : PUnit.{1}, (T 0 : ℤ[T;T⁻¹]) = 1
  rw [Finset.univ_unique, Finset.sum_singleton, T_zero]

/-- The graded dimension of a shift: `gdim (X{s}) = T ^ s * gdim X`. -/
theorem gdim_shift (X : GradedMat) (s : ℤ) : gdim (X⟦s⟧) = T s * gdim X := by
  change ∑ x : X.carrier, T (X.deg x + s) = T s * gdim X
  rw [gdim, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [T_add, mul_comm]

/-- The graded dimension on the classes in the split Grothendieck group of the graded finite
sets: the linear map over the Laurent polynomials with `[X] ↦ gdim X`. -/
noncomputable def gdimHom : GradedSplitGrothendieckGroup GradedMat →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  GradedSplitGrothendieckGroup.lift gdim
    (fun _ _ _ e => by rw [gdim_eq_of_iso e, gdim_biprod])
    (fun X s => by rw [gdim_shift, smul_eq_mul])

/-- The value of `gdimHom` on a class. -/
theorem gdimHom_of (X : GradedMat) : gdimHom (GradedSplitGrothendieckGroup.of X) = gdim X :=
  GradedSplitGrothendieckGroup.lift_of _ _ _ X

section Classes

open GradedSplitGrothendieckGroup

/-- The class of a graded finite set with no elements is zero. -/
theorem of_eq_zero_of_isEmpty (X : GradedMat) [IsEmpty X.carrier] :
    (of X : GradedSplitGrothendieckGroup GradedMat) = 0 := by
  have e : X ≅ sum X X :=
    ofEquiv (Y := sum X X) (Equiv.equivOfIsEmpty X.carrier (X.carrier ⊕ X.carrier))
      fun x => isEmptyElim x
  have h := of_eq_add_of_iso (e ≪≫ (biprodIsoSum X X).symm)
  exact left_eq_add.1 h

/-- The graded finite set with one element, of degree `s`. -/
abbrev point (s : ℤ) : GradedMat where
  carrier := PUnit.{1}
  deg _ := s

/-- The class of the one-element set of degree `s` is `T ^ s` times the class of the unit. -/
theorem of_point (s : ℤ) :
    (of (point s) : GradedSplitGrothendieckGroup GradedMat) =
      (T s : ℤ[T;T⁻¹]) • of (𝟙_ GradedMat) := by
  have e : point s ≅ (𝟙_ GradedMat)⟦s⟧ :=
    ofEquiv (X := point s) (Y := shiftObj unit s) (Equiv.refl PUnit.{1}) fun _ => zero_add s
  rw [of_eq_of_iso e, of_shift]

/-- The graded dimension of the one-element set of degree `s` is `T ^ s`. -/
theorem gdim_point (s : ℤ) : gdim (point s) = T s := by
  rw [gdim, Finset.univ_unique, Finset.sum_singleton]

/-- The class of a graded finite set is its graded dimension times the class of the unit. -/
theorem of_mk_eq_gdim_smul (α : Type) [Fintype α] :
    ∀ [DecidableEq α] (d : α → ℤ),
      (of (⟨α, d⟩ : GradedMat) : GradedSplitGrothendieckGroup GradedMat) =
        gdim ⟨α, d⟩ • of (𝟙_ GradedMat) := by
  refine Fintype.induction_empty_option (P := fun α _ => ∀ [DecidableEq α] (d : α → ℤ),
    (of (⟨α, d⟩ : GradedMat) : GradedSplitGrothendieckGroup GradedMat) =
      gdim ⟨α, d⟩ • of (𝟙_ GradedMat)) ?_ ?_ ?_ α
  · intro α β _ e h _ d
    let : Fintype α := Fintype.ofEquiv β e.symm
    let : DecidableEq α := Classical.decEq α
    have i : (⟨α, d ∘ e⟩ : GradedMat) ≅ ⟨β, d⟩ :=
      ofEquiv (X := ⟨α, d ∘ e⟩) (Y := ⟨β, d⟩) e fun _ => rfl
    rw [← of_eq_of_iso i, ← gdim_eq_of_iso i]
    exact h (d ∘ e)
  · intro _ d
    rw [of_eq_zero_of_isEmpty, gdim, Finset.univ_eq_empty, Finset.sum_empty, zero_smul]
  · intro α _ h _ d
    let : DecidableEq α := Classical.decEq α
    have i : (⟨Option α, d⟩ : GradedMat) ≅ sum ⟨α, d ∘ some⟩ (point (d none)) :=
      ofEquiv (X := ⟨Option α, d⟩) (Y := sum ⟨α, d ∘ some⟩ (point (d none)))
        (Equiv.optionEquivSumPUnit α) fun x => by cases x <;> rfl
    rw [of_eq_of_iso i, gdim_eq_of_iso i, gdim_sum, add_smul, gdim_point, ← of_point,
      ← h (d ∘ some)]
    exact of_eq_add_of_iso (biprodIsoSum _ _).symm

/-- The class of a graded finite set is its graded dimension times the class of the unit. -/
theorem of_eq_gdim_smul (X : GradedMat) :
    (of X : GradedSplitGrothendieckGroup GradedMat) = gdim X • of (𝟙_ GradedMat) :=
  of_mk_eq_gdim_smul X.carrier X.deg

/-- Every element of the split Grothendieck group of the graded finite sets is its graded
dimension times the class of the unit. -/
theorem eq_gdimHom_smul (x : GradedSplitGrothendieckGroup GradedMat) :
    x = gdimHom x • of (𝟙_ GradedMat) := by
  induction x using GradedSplitGrothendieckGroup.induction_on with
  | zero => rw [map_zero, zero_smul]
  | of X => rw [gdimHom_of, ← of_eq_gdim_smul]
  | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy]
  | smul r x hx => rw [map_smul, smul_eq_mul, mul_smul, ← hx]

/-- The graded dimension is injective on the split Grothendieck group of the graded finite
sets. -/
theorem gdimHom_injective : Function.Injective gdimHom := fun x y h => by
  rw [eq_gdimHom_smul x, eq_gdimHom_smul y, h]

end Classes

end GradedMat

/-- The bicategory on the set of objects `ι` whose 1-morphisms between any two objects are the
graded finite sets, composed by the tensor product, and whose 2-morphisms are the rational
matrices of degree zero. -/
def GradedMatBicategory (ι : Type u) : Type u :=
  ι

namespace GradedMatBicategory

variable {ι : Type u}

/-- The bicategory structure on `GradedMatBicategory ι`: the category of 1-morphisms between any two
objects is `GradedMat`, the identity 1-morphism is the unit object, the composite of two 1-morphisms
is their tensor product, and the whiskerings, the associators and the unitors are those of the
monoidal category `GradedMat`. -/
instance bicategory : Bicategory.{0, 1} (GradedMatBicategory ι) where
  Hom _ _ := GradedMat
  id _ := 𝟙_ GradedMat
  comp X Y := X ⊗ Y
  whiskerLeft X _ _ f := X ◁ f
  whiskerRight f Z := f ▷ Z
  associator X Y Z := α_ X Y Z
  leftUnitor X := λ_ X
  rightUnitor X := ρ_ X
  whisker_exchange := whisker_exchange

/-- The object of the bicategory given by an element of `ι`. -/
def obj (i : ι) : GradedMatBicategory ι :=
  i

/-- A graded finite set, as a 1-morphism between two objects. -/
def hom (a b : GradedMatBicategory ι) (X : GradedMat) : a ⟶ b :=
  X

/-- The type of objects of `GradedMatBicategory ι` is finite when `ι` is finite. -/
instance fintype [Fintype ι] : Fintype (GradedMatBicategory ι) :=
  inferInstanceAs (Fintype ι)

/-- The category of 1-morphisms between two objects of `GradedMatBicategory ι` is preadditive. -/
instance preadditiveHom (a b : GradedMatBicategory ι) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive GradedMat)

/-- The category of 1-morphisms between two objects of `GradedMatBicategory ι` has binary
biproducts. -/
instance hasBinaryBiproductsHom (a b : GradedMatBicategory ι) : HasBinaryBiproducts (a ⟶ b) :=
  inferInstanceAs (HasBinaryBiproducts GradedMat)

/-- The category of 1-morphisms between two objects of `GradedMatBicategory ι` has the grading
shifts by the integers. -/
noncomputable instance hasShiftHom (a b : GradedMatBicategory ι) : HasShift (a ⟶ b) ℤ :=
  inferInstanceAs (HasShift GradedMat ℤ)

/-- The bicategory `GradedMatBicategory ι` is locally preadditive: whiskering on either side is
additive in the 2-morphism. -/
instance locallyPreadditive : Bicategory.LocallyPreadditive (GradedMatBicategory ι) where
  whiskerLeft_add f _ _ η θ := GradedMat.whiskerLeft_add f η θ
  add_whiskerRight η θ h := GradedMat.add_whiskerRight η θ h

/-- Shifting the first 1-morphism of a composite shifts the composite, up to isomorphism. -/
theorem nonempty_shift_comp_iso {a b c : GradedMatBicategory ι} (f : a ⟶ b) (g : b ⟶ c)
    (s : ℤ) : Nonempty (f⟦s⟧ ≫ g ≅ (f ≫ g)⟦s⟧) :=
  ⟨GradedMat.shiftTensorIso f g s⟩

/-- Shifting the second 1-morphism of a composite shifts the composite, up to isomorphism. -/
theorem nonempty_comp_shift_iso {a b c : GradedMatBicategory ι} (f : a ⟶ b) (g : b ⟶ c)
    (s : ℤ) : Nonempty (f ≫ g⟦s⟧ ≅ (f ≫ g)⟦s⟧) :=
  ⟨GradedMat.tensorShiftIso f g s⟩

/-- The graded dimension of the component at the pair `(a, b)`: the linear map on the direct
sum, over all pairs of objects, of the split Grothendieck groups of the categories of
1-morphisms, that takes an element of the summand of `(a, b)` to its graded dimension and
vanishes on the other summands. -/
noncomputable def gdimAt (a b : GradedMatBicategory ι) :
    (DirectSum (GradedMatBicategory ι × GradedMatBicategory ι) fun p =>
      GradedSplitGrothendieckGroup (p.1 ⟶ p.2)) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  GradedMat.gdimHom ∘ₗ DirectSum.component ℤ[T;T⁻¹]
    (GradedMatBicategory ι × GradedMatBicategory ι)
    (fun p => GradedSplitGrothendieckGroup (p.1 ⟶ p.2)) (a, b)

open Classical in
/-- The graded dimension of the component at `(a, b)` of an element of the summand of
`(a, b)`. -/
theorem gdimAt_lof (a b : GradedMatBicategory ι) (x : GradedSplitGrothendieckGroup (a ⟶ b)) :
    gdimAt a b (DirectSum.lof ℤ[T;T⁻¹] (GradedMatBicategory ι × GradedMatBicategory ι)
      (fun p => GradedSplitGrothendieckGroup (p.1 ⟶ p.2)) (a, b) x) = GradedMat.gdimHom x := by
  rw [gdimAt, LinearMap.comp_apply, DirectSum.component.lof_self]

open Classical in
/-- The graded dimension of the component at `(a, b)` of the class of a 1-morphism
`a ⟶ b`. -/
theorem gdimAt_lof_of (a b : GradedMatBicategory ι) (X : a ⟶ b) :
    gdimAt a b (DirectSum.lof ℤ[T;T⁻¹] (GradedMatBicategory ι × GradedMatBicategory ι)
      (fun p => GradedSplitGrothendieckGroup (p.1 ⟶ p.2)) (a, b)
        (GradedSplitGrothendieckGroup.of X)) = GradedMat.gdim X :=
  (gdimAt_lof a b _).trans (GradedMat.gdimHom_of X)

open Classical in
/-- The graded dimension of the component at `(a, b)` vanishes on the summands of the other
pairs. -/
theorem gdimAt_lof_of_ne {a b c d : GradedMatBicategory ι} (h : (c, d) ≠ (a, b))
    (x : GradedSplitGrothendieckGroup (c ⟶ d)) :
    gdimAt a b (DirectSum.lof ℤ[T;T⁻¹] (GradedMatBicategory ι × GradedMatBicategory ι)
      (fun p => GradedSplitGrothendieckGroup (p.1 ⟶ p.2)) (c, d) x) = 0 := by
  rw [gdimAt, LinearMap.comp_apply, DirectSum.component.of _ _ _, dif_neg h, map_zero]

end GradedMatBicategory

end CategoryTheory
