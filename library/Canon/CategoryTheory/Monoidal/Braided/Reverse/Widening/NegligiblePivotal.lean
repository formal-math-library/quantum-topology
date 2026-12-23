import Canon.CategoryTheory.Monoidal.Braided.Reverse


noncomputable section

namespace NegligiblePivotalWidening

open CategoryTheory MonoidalCategory PivotalCategory Limits

structure Tw (k : Type) [Field k] (G : Type) [Group G] (χ : G →* kˣ) : Type where
  as : G

variable {k : Type} [Field k] {G : Type} [Group G] {χ : G →* kˣ}

def diag (k : Type) [Field k] {G : Type} (g h : G) : Submodule k k where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {a b} ha hb hne := by rw [ha hne, hb hne, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx hne := by rw [hx hne, smul_zero]

instance : Category (Tw k G χ) where
  Hom X Y := ↥(diag k X.as Y.as)
  id _ := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.as = Y.as
    · rw [g.2 (fun hYZ => h (hXY.trans hYZ)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

def v {X Y : Tw k G χ} (f : X ⟶ Y) : k := f.1

lemma hom_ext {X Y : Tw k G χ} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

lemma v_eq_zero {X Y : Tw k G χ} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 := f.2 h

def ofEq {A B : Tw k G χ} (h : A.as = B.as) (x : k) : A ⟶ B := ⟨x, fun h' => (h' h).elim⟩

def isoOfEq {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) : A ≅ B where
  hom := ofEq h u
  inv := ofEq h.symm ↑u⁻¹
  hom_inv_id := Subtype.ext (u.mul_inv)
  inv_hom_id := Subtype.ext (u.inv_mul)

@[simp] lemma v_comp {X Y Z : Tw k G χ} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl
@[simp] lemma v_id (X : Tw k G χ) : v (𝟙 X) = 1 := rfl
@[simp] lemma v_ofEq {A B : Tw k G χ} (h : A.as = B.as) (x : k) : v (ofEq h x) = x := rfl
@[simp] lemma v_isoOfEq_hom {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).hom = u := rfl
@[simp] lemma v_isoOfEq_inv {A B : Tw k G χ} (h : A.as = B.as) (u : kˣ) :
    v (isoOfEq h u).inv = ↑u⁻¹ := rfl
@[simp] lemma v_eqToHom {X Y : Tw k G χ} (h : X = Y) : v (eqToHom h) = 1 := by subst h; rfl

instance twMonoidalStruct : MonoidalCategoryStruct (Tw k G χ) where
  tensorObj X Y := ⟨X.as * Y.as⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.as * ·) e)⟩
  whiskerRight f Y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· * Y.as) e)⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases e : X₁.as = Y₁.as
    · rw [g.2 (fun e' => h (congrArg₂ (· * ·) e e')), mul_zero]
    · rw [f.2 e, zero_mul]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc X.as Y.as Z.as) 1
  leftUnitor X := isoOfEq (one_mul X.as) 1
  rightUnitor X := isoOfEq (mul_one X.as) 1

@[simp] lemma tensor_as (X Y : Tw k G χ) : (X ⊗ Y).as = X.as * Y.as := rfl
@[simp] lemma unit_as : (𝟙_ (Tw k G χ)).as = 1 := rfl
@[simp] lemma v_whiskerLeft (X : Tw k G χ) {Y Z : Tw k G χ} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] lemma v_whiskerRight {X Y : Tw k G χ} (f : X ⟶ Y) (Z : Tw k G χ) : v (f ▷ Z) = v f := rfl
@[simp] lemma v_tensorHom {X₁ Y₁ X₂ Y₂ : Tw k G χ} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] lemma v_associator_hom (X Y Z : Tw k G χ) : v (α_ X Y Z).hom = 1 := rfl
@[simp] lemma v_associator_inv (X Y Z : Tw k G χ) : v (α_ X Y Z).inv = 1 := by simp [v]; rfl
@[simp] lemma v_leftUnitor_hom (X : Tw k G χ) : v (λ_ X).hom = 1 := rfl
@[simp] lemma v_leftUnitor_inv (X : Tw k G χ) : v (λ_ X).inv = 1 := by simp [v]; rfl
@[simp] lemma v_rightUnitor_hom (X : Tw k G χ) : v (ρ_ X).hom = 1 := rfl
@[simp] lemma v_rightUnitor_inv (X : Tw k G χ) : v (ρ_ X).inv = 1 := by simp [v]; rfl

instance : MonoidalCategory (Tw k G χ) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp; ring)
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp; ring)
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

instance : LeftRigidCategory (Tw k G χ) where
  leftDual X :=
    { leftDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := ofEq (by exact (inv_mul_cancel X.as).symm) 1
          evaluation' := ofEq (by exact mul_inv_cancel X.as) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

@[simp] lemma leftDual_as (X : Tw k G χ) : (ᘁX).as = X.as⁻¹ := rfl
@[simp] lemma v_coevaluation (X : Tw k G χ) : v (η_ (ᘁX) X) = 1 := rfl
@[simp] lemma v_evaluation (X : Tw k G χ) : v (ε_ (ᘁX) X) = 1 := rfl
@[simp] lemma v_coevaluation' (X : Tw k G χ) :
    v (@ExactPairing.coevaluation' _ _ _ (ᘁX) X _) = 1 := rfl
@[simp] lemma v_evaluation' (X : Tw k G χ) : v (@ExactPairing.evaluation' _ _ _ (ᘁX) X _) = 1 :=
  rfl

instance : PivotalCategory (Tw k G χ) where
  pivot X := isoOfEq (by exact (inv_inv X.as).symm) (χ X.as)
  pivot_naturality {X Y} f := by
    apply hom_ext
    simp only [leftAdjointMate, v_comp, v_isoOfEq_hom, v_whiskerLeft, v_whiskerRight,
      v_leftUnitor_inv, v_rightUnitor_hom, v_associator_hom, v_coevaluation, v_evaluation]
    by_cases h : X.as = Y.as
    · rw [h]; ring
    · rw [v_eq_zero f h]; ring
  pivot_tensor X Y := by
    apply hom_ext
    simp [leftAdjointMate, leftDualTensorIso, leftDualIso, ExactPairing.tensor_coevaluation,
      ExactPairing.tensor_evaluation, monoidalComp]

@[simp] lemma v_pivot_hom (X : Tw k G χ) : v (pivot X).hom = χ X.as := rfl
@[simp] lemma v_pivot_inv (X : Tw k G χ) : v (pivot X).inv = ↑(χ X.as)⁻¹ := rfl

instance : Preadditive (Tw k G χ) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(diag k X.as Y.as))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

@[simp] lemma v_zero {X Y : Tw k G χ} : v (0 : X ⟶ Y) = 0 := rfl

lemma v_leftTrace {X : Tw k G χ} (f : X ⟶ X) : v (leftTrace f) = v f * χ X.as := by
  simp [leftTrace]

lemma v_rightTrace {X : Tw k G χ} (f : X ⟶ X) : v (rightTrace f) = ↑(χ X.as)⁻¹ * v f := by
  simp [rightTrace]

abbrev TwTwo : Type :=
  Tw ℚ (Multiplicative ℤ) (zpowersHom ℚˣ (Units.mk0 (2 : ℚ) two_ne_zero))

theorem isNegligible_of_not_isSpherical :
    IsNegligible (0 : (⟨Multiplicative.ofAdd 1⟩ : TwTwo) ⟶ ⟨Multiplicative.ofAdd 1⟩) ∧
      ¬ IsNegligible (𝟙 (⟨Multiplicative.ofAdd 1⟩ : TwTwo)) ∧ ¬ IsSpherical TwTwo := by
  have hχ : ((zpowersHom ℚˣ (Units.mk0 (2 : ℚ) two_ne_zero) (Multiplicative.ofAdd 1) : ℚˣ) : ℚ)
      = 2 := by
    simp [zpowersHom_apply]
  refine ⟨fun g => hom_ext ?_, fun h => ?_, fun h => ?_⟩
  · rw [v_rightTrace, v_comp, v_zero, zero_mul, mul_zero, v_zero]
  · have e := congrArg v (h (𝟙 _))
    rw [v_rightTrace, v_zero, Category.comp_id, v_id, mul_one, Units.val_inv_eq_inv_val] at e
    change ((zpowersHom ℚˣ (Units.mk0 (2 : ℚ) two_ne_zero) (Multiplicative.ofAdd 1) : ℚˣ) : ℚ)⁻¹
      = 0 at e
    rw [hχ] at e
    norm_num at e
  · have e := congrArg v (h.leftTrace_eq_rightTrace (𝟙 (⟨Multiplicative.ofAdd 1⟩ : TwTwo)))
    rw [v_leftTrace, v_rightTrace, v_id, one_mul, mul_one, Units.val_inv_eq_inv_val] at e
    change ((zpowersHom ℚˣ (Units.mk0 (2 : ℚ) two_ne_zero) (Multiplicative.ofAdd 1) : ℚˣ) : ℚ)
      = ((zpowersHom ℚˣ (Units.mk0 (2 : ℚ) two_ne_zero) (Multiplicative.ofAdd 1) : ℚˣ) : ℚ)⁻¹
      at e
    rw [hχ] at e
    norm_num at e

theorem isSpherical_trivial_character :
    IsSpherical (Tw ℚ (Multiplicative ℤ) 1) ∧
      ¬ IsNegligible (𝟙 (⟨Multiplicative.ofAdd 1⟩ : Tw ℚ (Multiplicative ℤ) 1)) := by
  refine ⟨⟨fun {_} f => hom_ext ?_⟩, fun h => ?_⟩
  · rw [v_leftTrace, v_rightTrace]
    simp [mul_comm]
  · have e := congrArg v (h (𝟙 _))
    rw [v_rightTrace, v_zero, Category.comp_id, v_id, mul_one] at e
    simp at e

end NegligiblePivotalWidening
