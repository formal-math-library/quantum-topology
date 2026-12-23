/-
Commutative semigroups as dg symmetric monoidal categories of lines.
-/
import Canon.Lemmas.CategoryTheory.Linear.DegreeZeroDG
import Mathlib.Tactic.LinearCombination

/-!
# Lines indexed by a commutative semigroup

One line for each element of a commutative semigroup, all scalars as morphisms between any two,
all in degree zero.  A symmetric sign `μ` twists the product of morphisms, and the associator is
then the failure of `μ` to be bilinear.

* `CategoryTheory.SemigroupLine`: the category.
* `CategoryTheory.SemigroupLine.twistedProduct`: the dgsm structure of a symmetric sign.
-/

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory

/-- The line at an element of a semigroup. -/
@[ext]
structure SemigroupLine (S : Type) : Type where
  /-- The element. -/
  idx : S

namespace SemigroupLine

variable {S : Type}

/-- A morphism of lines is a rational number. -/
instance : Category (SemigroupLine S) where
  Hom _ _ := ℚ
  id _ := (1 : ℚ)
  comp f g := (f : ℚ) * g
  id_comp f := one_mul (f : ℚ)
  comp_id f := mul_one (f : ℚ)
  assoc f g h := mul_assoc (f : ℚ) g h

/-- The morphisms are added as numbers. -/
instance : Preadditive (SemigroupLine S) where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℚ)
  add_comp _ _ _ f f' g := @add_mul ℚ _ _ _ f f' g
  comp_add _ _ _ f g g' := @mul_add ℚ _ _ _ f g g'

/-- The morphisms are multiplied by numbers. -/
instance : Linear ℚ (SemigroupLine S) where
  homModule _ _ := inferInstanceAs (Module ℚ ℚ)
  smul_comp _ _ _ r f g := @smul_mul_assoc ℚ ℚ _ _ _ r f g
  comp_smul _ _ _ f r g := @mul_smul_comm ℚ ℚ _ _ _ r f g

/-- The dg category of the lines, in degree zero. -/
abbrev DG (S : Type) : Type := DegreeZeroDG ℚ (SemigroupLine S)

/-- The line at `s` in the dg category. -/
abbrev at' (s : S) : DG S := (⟨s⟩ : SemigroupLine S)

/-- The number of a morphism. -/
def val {X Y : DG S} (f : X ⟶ Y) : ℚ := f

/-- The morphism with a given number. -/
def ofVal {X Y : DG S} (x : ℚ) : X ⟶ Y := x

/-- Morphisms with the same number are equal. -/
theorem val_injective {X Y : DG S} {f g : X ⟶ Y} (h : val f = val g) : f = g := h

/-- The number of the morphism with a given number. -/
theorem val_ofVal {X Y : DG S} (x : ℚ) : val (ofVal x : X ⟶ Y) = x := rfl

/-- The number of a composite. -/
theorem val_comp {X Y Z : DG S} (f : X ⟶ Y) (g : Y ⟶ Z) : val (f ≫ g) = val f * val g := rfl

/-- The number of an identity. -/
theorem val_id (X : DG S) : val (𝟙 X) = 1 := rfl

/-- The number of a morphism between equal lines that is their identification. -/
theorem val_eqToHom {X Y : DG S} (h : X = Y) : val (eqToHom h) = 1 := by subst h; rfl

/-- The number of a multiple by a sign. -/
theorem val_units_smul {X Y : DG S} (u : ℤˣ) (f : X ⟶ Y) :
    val (u • f) = ((u : ℤ) : ℚ) * val f := by
  rw [Units.smul_def]
  exact zsmul_eq_mul (val f) (u : ℤ)

variable [AddCommSemigroup S] (μ : S → S → ℚ)

/-- The failure of `μ` to be bilinear. -/
def defect (a b c : S) : ℚ := μ a b * μ (a + b) c * μ b c * μ a (b + c)

/-- The product of morphisms twisted by `μ`. -/
def twistedHom (X X' Y Y' : DG S) :
    (X ⟶ X') →ₗ[ℚ] (Y ⟶ Y') →ₗ[ℚ] (at' (X.idx + Y.idx) ⟶ at' (X'.idx + Y'.idx)) :=
  (μ X.idx Y.idx * μ X'.idx Y'.idx) • LinearMap.mul ℚ ℚ

/-- The number of a product of morphisms. -/
theorem val_twistedHom {X X' Y Y' : DG S} (f : X ⟶ X') (g : Y ⟶ Y') :
    val (twistedHom μ X X' Y Y' f g) = μ X.idx Y.idx * μ X'.idx Y'.idx * (val f * val g) := rfl

variable {μ} (hμ : ∀ a b, μ a b * μ a b = 1) (hμc : ∀ a b, μ a b = μ b a)

include hμ in
/-- The square of the failure is one. -/
theorem defect_mul_self (a b c : S) : defect μ a b c * defect μ a b c = 1 := by
  unfold defect
  linear_combination
    (μ (a + b) c * μ (a + b) c * (μ b c * μ b c) * (μ a (b + c) * μ a (b + c))) * hμ a b +
      (μ b c * μ b c * (μ a (b + c) * μ a (b + c))) * hμ (a + b) c +
      (μ a (b + c) * μ a (b + c)) * hμ b c + hμ a (b + c)

include hμc in
/-- The hexagon's factors. -/
theorem defect_hexagon (a b c : S) :
    defect μ a b c * defect μ b c a =
      μ a b * μ (a + b) c * μ a c * μ b (a + c) * (μ b c * μ b c) * (μ a (b + c) * μ a (b + c)) := by
  unfold defect
  rw [hμc c a, hμc (b + c) a, add_comm c a]
  ring

/-- The dgsm category of a symmetric sign: products of lines add indices, products of morphisms
are twisted by `μ`, and the associator is the failure of `μ` to be bilinear. -/
@[implicit_reducible]
def twistedProduct : DGSymmetricMonoidalCategory ℚ (DG S) where
  tensorObj X Y := at' (X.idx + Y.idx)
  tensorHom {X X' Y Y'} := twistedHom μ X X' Y Y'
  tensorHom_mem {X X' Y Y' p r f g} hf hg := by
    refine DegreeZeroDG.mem_homDeg_iff.2 fun h => val_injective ?_
    rw [val_twistedHom]
    by_cases hp : p = 0
    · rw [show g = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hg (by omega)]
      show μ X.idx Y.idx * μ X'.idx Y'.idx * (val f * 0) = 0
      ring
    · rw [show f = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hf hp]
      show μ X.idx Y.idx * μ X'.idx Y'.idx * (0 * val g) = 0
      ring
  d_tensorHom {X X' Y Y' p f} g _ := by
    rw [show d X X' f = 0 from rfl, show d Y Y' g = 0 from rfl]
    simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    rfl
  tensorHom_id X Y := val_injective (by rw [val_twistedHom, hμ, val_id, val_id, val_id]; ring)
  tensorHom_comp {X X' X'' Y Y' Y'' p r f} f' g {g'} hf _ := by
    refine val_injective ?_
    rw [val_comp, val_twistedHom, val_twistedHom, val_units_smul, val_twistedHom, val_comp,
      val_comp]
    by_cases hp : p = 0
    · rw [hp, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one]
      linear_combination (μ X.idx Y.idx * μ X''.idx Y''.idx *
        (val f * val g * val f' * val g')) * hμ X'.idx Y'.idx
    · rw [show val f = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hf hp]
      ring
  associator X Y Z :=
    { hom := ofVal (defect μ X.idx Y.idx Z.idx)
      inv := ofVal (defect μ X.idx Y.idx Z.idx)
      hom_inv_id := defect_mul_self hμ _ _ _
      inv_hom_id := defect_mul_self hμ _ _ _ }
  associator_mem _ _ _ := DegreeZeroDG.closedDegZero_all _
  associator_naturality {X X' Y Y' Z Z'} f g h := by
    refine val_injective ?_
    rw [val_comp, val_comp, val_twistedHom, val_twistedHom, val_twistedHom, val_twistedHom]
    simp only [val_ofVal, defect]
    linear_combination (val f * val g * val h * (μ (X.idx + Y.idx) Z.idx * μ X.idx Y.idx *
        μ Y'.idx Z'.idx * μ X'.idx (Y'.idx + Z'.idx))) *
      ((μ (X'.idx + Y'.idx) Z'.idx * μ (X'.idx + Y'.idx) Z'.idx) * hμ X'.idx Y'.idx +
        hμ (X'.idx + Y'.idx) Z'.idx -
        (μ X.idx (Y.idx + Z.idx) * μ X.idx (Y.idx + Z.idx)) * hμ Y.idx Z.idx -
        hμ X.idx (Y.idx + Z.idx))
  braiding X Y :=
    { hom := ofVal 1
      inv := ofVal 1
      hom_inv_id := mul_one (1 : ℚ)
      inv_hom_id := mul_one (1 : ℚ) }
  braiding_mem _ _ := DegreeZeroDG.closedDegZero_all _
  braiding_naturality {X X' Y Y' p r f g} hf _ := by
    refine val_injective ?_
    rw [val_comp, val_units_smul, val_comp, val_twistedHom, val_twistedHom]
    simp only [val_ofVal]
    by_cases hp : p = 0
    · rw [hp, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one, hμc Y.idx,
        hμc Y'.idx]
      ring
    · rw [show val f = 0 from DegreeZeroDG.eq_zero_of_mem_homDeg hf hp]
      ring
  pentagon W X Y Z := by
    refine val_injective ?_
    rw [val_comp, val_comp, val_comp, val_twistedHom, val_twistedHom]
    simp only [val_ofVal, val_id, defect, add_assoc]
    generalize W.idx = w, X.idx = x, Y.idx = y, Z.idx = z
    linear_combination (μ w x * μ (w + x) y * μ (w + (x + y)) z * μ y z * μ x (y + z) *
        μ w (x + (y + z))) *
      ((μ (w + (x + y)) z * μ (w + (x + y)) z * (μ w (x + (y + z)) * μ w (x + (y + z))) *
          (μ w (x + y) * μ w (x + y)) * (μ (x + y) z * μ (x + y) z)) * hμ x y +
      (μ (w + (x + y)) z * μ (w + (x + y)) z * (μ w (x + (y + z)) * μ w (x + (y + z))) *
          (μ (x + y) z * μ (x + y) z)) * hμ w (x + y) +
      (μ (w + (x + y)) z * μ (w + (x + y)) z * (μ w (x + (y + z)) * μ w (x + (y + z)))) *
        hμ (x + y) z +
      (μ w (x + (y + z)) * μ w (x + (y + z))) * hμ (w + (x + y)) z +
      hμ w (x + (y + z)) - hμ (w + x) (y + z))
  hexagon X Y Z := by
    refine val_injective ?_
    rw [val_comp, val_comp, val_comp, val_comp, val_twistedHom, val_twistedHom]
    simp only [val_ofVal, val_id, one_mul, mul_one]
    rw [defect_hexagon hμc]
    simp only [defect]
    generalize X.idx = x, Y.idx = y, Z.idx = z
    rw [add_comm z x, add_comm y x, hμc y x]
    linear_combination (μ x y * μ (x + y) z * μ x z * μ y (x + z)) *
      (μ y z * μ y z * hμ x (y + z) + hμ y z -
        (μ (x + y) z * μ (x + y) z * hμ y (x + z) + hμ (x + y) z))
  symmetry _ _ := mul_one (1 : ℚ)

end SemigroupLine

end CategoryTheory

end
