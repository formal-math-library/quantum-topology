import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# The algebra of the powers of a line bundle

For an object `L` of a monoidal category whose tensor product preserves countable coproducts,
`P = ∐ₙ L^⊗n` is a monoid. It is commutative when the braiding of `L` with itself is the identity,
as it is for a line bundle. This is the algebra whose sections lift powers of sections of an ample
line bundle and whose localisations give generation.

Multiplication is built from the shift `L ⊗ P ⟶ P` by recursion on the left degree, so no
identification of `L^⊗a ⊗ L^⊗b` with `L^⊗(a + b)` is needed.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonObj

universe w v u

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (L : C)

/-- The tensor powers of an object. -/
@[reducible] def linePower : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => L ⊗ linePower n

variable [HasColimitsOfShape (Discrete (ULift.{w} ℕ)) C]
  [∀ X : C, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (tensorRight X)]

/-- The coproduct of all the powers. -/
noncomputable def powerAlgebra : C := ∐ fun n : ULift.{w} ℕ => linePower L n.down

/-- The inclusion of a power. -/
noncomputable def powerι (n : ℕ) : linePower L n ⟶ powerAlgebra L :=
  Sigma.ι (fun n : ULift.{w} ℕ => linePower L n.down) ⟨n⟩

variable {L}

omit [∀ X : C, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (tensorLeft X)] in
/-- Maps out of `P ⊗ X` are determined on the powers. -/
lemma powerAlgebra_tensor_hom_ext {X Y : C} {f g : powerAlgebra L ⊗ X ⟶ Y}
    (h : ∀ n, powerι L n ▷ X ≫ f = powerι L n ▷ X ≫ g) : f = g :=
  (isColimitCofanMkObjOfIsColimit (tensorRight X) _ _
    (coproductIsCoproduct fun n : ULift.{w} ℕ => linePower L n.down)).hom_ext fun n =>
      h n.as.down

omit [∀ X : C, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (tensorRight X)] in
/-- Maps out of `X ⊗ P` are determined on the powers. -/
lemma tensor_powerAlgebra_hom_ext {X Y : C} {f g : X ⊗ powerAlgebra L ⟶ Y}
    (h : ∀ n, X ◁ powerι L n ≫ f = X ◁ powerι L n ≫ g) : f = g :=
  (isColimitCofanMkObjOfIsColimit (tensorLeft X) _ _
    (coproductIsCoproduct fun n : ULift.{w} ℕ => linePower L n.down)).hom_ext fun n =>
      h n.as.down

variable (L) in
/-- The shift `L ⊗ P ⟶ P`, raising the degree by one. -/
noncomputable def powerShift : L ⊗ powerAlgebra L ⟶ powerAlgebra L :=
  (isColimitCofanMkObjOfIsColimit (tensorLeft L) _ _
    (coproductIsCoproduct fun n : ULift.{w} ℕ => linePower L n.down)).desc
      (Cofan.mk (powerAlgebra L) fun n => powerι L (n.down + 1))

omit [∀ X : C, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (tensorRight X)] in
/-- The shift on a power. -/
@[reassoc (attr := simp)]
lemma powerι_powerShift (n : ℕ) : L ◁ powerι L n ≫ powerShift L = powerι L (n + 1) :=
  (isColimitCofanMkObjOfIsColimit (tensorLeft L) _ _
    (coproductIsCoproduct fun n : ULift.{w} ℕ => linePower L n.down)).fac _ ⟨⟨n⟩⟩

variable (L) in
/-- Multiplication by the elements of degree `a`. -/
noncomputable def powerRow : ∀ a, linePower L a ⊗ powerAlgebra L ⟶ powerAlgebra L
  | 0 => (λ_ _).hom
  | a + 1 => (α_ _ _ _).hom ≫ L ◁ powerRow a ≫ powerShift L

variable (L) in
/-- The multiplication of the algebra of powers. -/
noncomputable def powerMul : powerAlgebra L ⊗ powerAlgebra L ⟶ powerAlgebra L :=
  (isColimitCofanMkObjOfIsColimit (tensorRight (powerAlgebra L)) _ _
    (coproductIsCoproduct fun n : ULift.{w} ℕ => linePower L n.down)).desc
      (Cofan.mk (powerAlgebra L) fun n => powerRow L n.down)

/-- The multiplication on a power. -/
@[reassoc (attr := simp)]
lemma powerι_powerMul (a : ℕ) : powerι L a ▷ powerAlgebra L ≫ powerMul L = powerRow L a :=
  (isColimitCofanMkObjOfIsColimit (tensorRight (powerAlgebra L)) _ _
    (coproductIsCoproduct fun n : ULift.{w} ℕ => linePower L n.down)).fac _ ⟨⟨a⟩⟩

/-- Multiplication commutes with the shift on the left. -/
lemma powerShift_powerMul : powerShift L ▷ powerAlgebra L ≫ powerMul L =
    (α_ _ _ _).hom ≫ L ◁ powerMul L ≫ powerShift L := by
  refine (isColimitCofanMkObjOfIsColimit (tensorLeft L ⋙ tensorRight (powerAlgebra L)) _ _
    (coproductIsCoproduct fun n : ULift.{w} ℕ => linePower L n.down)).hom_ext fun ⟨⟨n⟩⟩ => ?_
  change (L ◁ powerι L n) ▷ powerAlgebra L ≫ _ = (L ◁ powerι L n) ▷ powerAlgebra L ≫ _
  rw [← comp_whiskerRight_assoc, powerι_powerShift, powerι_powerMul, powerRow,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, powerι_powerMul]

omit [∀ X : C, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (tensorRight X)] in
/-- The row of degree `a` at the unit. -/
lemma powerRow_one (a : ℕ) :
    linePower L a ◁ powerι L 0 ≫ powerRow L a = (ρ_ _).hom ≫ powerι L a := by
  induction a with
  | zero =>
    rw [powerRow, leftUnitor_naturality, unitors_equal]
  | succ a ih =>
    simp only [powerRow, linePower]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih,
      MonoidalCategory.whiskerLeft_comp_assoc, powerι_powerShift, ← Category.assoc,
      ← rightUnitor_tensor_hom]

/-- Associativity of multiplication in each left degree. -/
lemma powerRow_assoc (a : ℕ) :
    powerRow L a ▷ powerAlgebra L ≫ powerMul L =
      (α_ _ _ _).hom ≫ linePower L a ◁ powerMul L ≫ powerRow L a := by
  induction a with
  | zero => simp [powerRow, linePower]
  | succ a ih =>
    simp only [powerRow, linePower, comp_whiskerRight, Category.assoc]
    rw [powerShift_powerMul, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ih, associator_naturality_right_assoc]
    simp

noncomputable instance : MonObj (powerAlgebra L) where
  one := powerι L 0
  mul := powerMul L
  one_mul := powerι_powerMul 0
  mul_one := by
    refine powerAlgebra_tensor_hom_ext fun a => ?_
    rw [← whisker_exchange_assoc, powerι_powerMul, powerRow_one, ← rightUnitor_naturality]
  mul_assoc := by
    refine (isColimitCofanMkObjOfIsColimit
      (tensorRight (powerAlgebra L) ⋙ tensorRight (powerAlgebra L)) _ _
      (coproductIsCoproduct fun n : ULift.{w} ℕ => linePower L n.down)).hom_ext fun ⟨⟨a⟩⟩ => ?_
    change (powerι L a ▷ _) ▷ _ ≫ _ = (powerι L a ▷ _) ▷ _ ≫ _
    rw [← comp_whiskerRight_assoc, powerι_powerMul, powerRow_assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc, powerι_powerMul]

variable [SymmetricCategory C] (hL : (β_ L L).hom = 𝟙 (L ⊗ L))

omit [∀ X : C, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (tensorRight X)] in
include hL in
/-- Multiplication commutes with the shift on the right. -/
lemma powerRow_powerShift (a : ℕ) :
    linePower L a ◁ powerShift L ≫ powerRow L a =
      (α_ _ _ _).inv ≫ (β_ (linePower L a) L).hom ▷ powerAlgebra L ≫ (α_ _ _ _).hom ≫
        L ◁ powerRow L a ≫ powerShift L := by
  induction a with
  | zero =>
    simp only [powerRow, linePower, leftUnitor_naturality, braiding_tensorUnit_left]
    simp
  | succ a ih =>
    simp only [powerRow, linePower]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih,
      BraidedCategory.braiding_tensor_left_hom]
    simp [hL]

include hL in
/-- Multiplication in degree `a` may be done on either side. -/
lemma powerRow_comm (a : ℕ) :
    (β_ (linePower L a) (powerAlgebra L)).hom ≫ powerAlgebra L ◁ powerι L a ≫ powerMul L =
      powerRow L a := by
  induction a with
  | zero =>
    change _ ≫ _ ◁ η ≫ μ = _
    rw [MonObj.mul_one]
    simp [powerRow, linePower, braiding_tensorUnit_left]
  | succ a ih =>
    have h : powerAlgebra L ◁ powerShift L ≫ powerMul L =
        (α_ _ _ _).inv ≫ (β_ (powerAlgebra L) L).hom ▷ powerAlgebra L ≫ (α_ _ _ _).hom ≫
          L ◁ powerMul L ≫ powerShift L := by
      refine powerAlgebra_tensor_hom_ext fun n => ?_
      rw [← whisker_exchange_assoc, powerι_powerMul, powerRow_powerShift hL,
        associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
        associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        powerι_powerMul]
    simp only [powerRow, linePower]
    rw [← powerι_powerShift, MonoidalCategory.whiskerLeft_comp_assoc, h,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← ih,
      BraidedCategory.braiding_tensor_left_hom]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have e {Y : C} (g : (L ⊗ powerAlgebra L) ⊗ linePower L a ⟶ Y) :
        (β_ L (powerAlgebra L)).hom ▷ linePower L a ≫
          (β_ (powerAlgebra L) L).hom ▷ linePower L a ≫ g = g := by
      rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp]
    simp [e]

include hL in
/-- The algebra of powers is commutative when the braiding of `L` with itself is the identity. -/
theorem isCommMonObj_powerAlgebra : IsCommMonObj (powerAlgebra L) := by
  refine ⟨powerAlgebra_tensor_hom_ext fun a => ?_⟩
  change powerι L a ▷ _ ≫ _ ≫ powerMul L = powerι L a ▷ _ ≫ powerMul L
  rw [BraidedCategory.braiding_naturality_left_assoc, powerι_powerMul, powerRow_comm hL]

end DerivedGeometry.PerfectStacks
