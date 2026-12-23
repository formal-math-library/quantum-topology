import Canon.CategoryTheory.Monoidal.Spherical.Semisimple


noncomputable section

namespace CategoryTheory.SemisimpleWidening.FrobeniusSchurNonSpherical

open MonoidalCategory PivotalCategory Limits

structure Line (G : Type) [Group G] (χ : G →* ℚˣ) : Type where
  as : G

variable {G : Type} [Group G] {χ : G →* ℚˣ}

def lineHom {G : Type} (g h : G) : Submodule ℚ ℚ where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {a b} ha hb hne := by rw [ha hne, hb hne, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx hne := by rw [hx hne, smul_zero]

instance : Category (Line G χ) where
  Hom X Y := ↥(lineHom X.as Y.as)
  id _ := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.as = Y.as
    · rw [g.2 (fun hYZ => h (hXY.trans hYZ)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

def v {X Y : Line G χ} (f : X ⟶ Y) : ℚ := f.1

lemma hom_ext {X Y : Line G χ} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

lemma v_eq_zero {X Y : Line G χ} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 := f.2 h

def ofEq {A B : Line G χ} (h : A.as = B.as) (x : ℚ) : A ⟶ B := ⟨x, fun h' => (h' h).elim⟩

def isoOfEq {A B : Line G χ} (h : A.as = B.as) (u : ℚˣ) : A ≅ B where
  hom := ofEq h u
  inv := ofEq h.symm ↑u⁻¹
  hom_inv_id := Subtype.ext (u.mul_inv)
  inv_hom_id := Subtype.ext (u.inv_mul)

@[simp] lemma v_comp {X Y Z : Line G χ} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl
@[simp] lemma v_id (X : Line G χ) : v (𝟙 X) = 1 := rfl
@[simp] lemma v_ofEq {A B : Line G χ} (h : A.as = B.as) (x : ℚ) : v (ofEq h x) = x := rfl
@[simp] lemma v_isoOfEq_hom {A B : Line G χ} (h : A.as = B.as) (u : ℚˣ) :
    v (isoOfEq h u).hom = u := rfl
@[simp] lemma v_isoOfEq_inv {A B : Line G χ} (h : A.as = B.as) (u : ℚˣ) :
    v (isoOfEq h u).inv = ↑u⁻¹ := rfl
@[simp] lemma v_eqToHom {X Y : Line G χ} (h : X = Y) : v (eqToHom h) = 1 := by subst h; rfl

instance lineMonoidalStruct : MonoidalCategoryStruct (Line G χ) where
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

@[simp] lemma tensor_as (X Y : Line G χ) : (X ⊗ Y).as = X.as * Y.as := rfl
@[simp] lemma unit_as : (𝟙_ (Line G χ)).as = 1 := rfl
@[simp] lemma v_whiskerLeft (X : Line G χ) {Y Z : Line G χ} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] lemma v_whiskerRight {X Y : Line G χ} (f : X ⟶ Y) (Z : Line G χ) : v (f ▷ Z) = v f :=
  rfl
@[simp] lemma v_tensorHom {X₁ Y₁ X₂ Y₂ : Line G χ} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] lemma v_associator_hom (X Y Z : Line G χ) : v (α_ X Y Z).hom = 1 := rfl
@[simp] lemma v_associator_inv (X Y Z : Line G χ) : v (α_ X Y Z).inv = 1 := by simp [v]; rfl
@[simp] lemma v_leftUnitor_hom (X : Line G χ) : v (λ_ X).hom = 1 := rfl
@[simp] lemma v_leftUnitor_inv (X : Line G χ) : v (λ_ X).inv = 1 := by simp [v]; rfl
@[simp] lemma v_rightUnitor_hom (X : Line G χ) : v (ρ_ X).hom = 1 := rfl
@[simp] lemma v_rightUnitor_inv (X : Line G χ) : v (ρ_ X).inv = 1 := by simp [v]; rfl

instance : MonoidalCategory (Line G χ) where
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

instance : LeftRigidCategory (Line G χ) where
  leftDual X :=
    { leftDual := ⟨X.as⁻¹⟩
      exact :=
        { coevaluation' := ofEq (by exact (inv_mul_cancel X.as).symm) 1
          evaluation' := ofEq (by exact mul_inv_cancel X.as) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

@[simp] lemma leftDual_as (X : Line G χ) : (ᘁX).as = X.as⁻¹ := rfl
@[simp] lemma v_coevaluation (X : Line G χ) : v (η_ (ᘁX) X) = 1 := rfl
@[simp] lemma v_evaluation (X : Line G χ) : v (ε_ (ᘁX) X) = 1 := rfl
@[simp] lemma v_coevaluation' (X : Line G χ) :
    v (@ExactPairing.coevaluation' _ _ _ (ᘁX) X _) = 1 := rfl
@[simp] lemma v_evaluation' (X : Line G χ) :
    v (@ExactPairing.evaluation' _ _ _ (ᘁX) X _) = 1 := rfl

instance : PivotalCategory (Line G χ) where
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

@[simp] lemma v_pivot_hom (X : Line G χ) : v (pivot X).hom = χ X.as := rfl
@[simp] lemma v_pivot_inv (X : Line G χ) : v (pivot X).inv = ↑(χ X.as)⁻¹ := rfl

instance : Preadditive (Line G χ) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(lineHom X.as Y.as))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

instance : Linear ℚ (Line G χ) where
  homModule X Y := inferInstanceAs (Module ℚ ↥(lineHom X.as Y.as))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

instance : MonoidalPreadditive (Line G χ) where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance : MonoidalLinear ℚ (Line G χ) where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

@[simp] lemma v_smul {X Y : Line G χ} (r : ℚ) (f : X ⟶ Y) : v (r • f) = r * v f := rfl
lemma v_leftTrace {X : Line G χ} (f : X ⟶ X) : v (leftTrace f) = v f * χ X.as := by
  simp [leftTrace]

lemma v_rightTrace {X : Line G χ} (f : X ⟶ X) : v (rightTrace f) = ↑(χ X.as)⁻¹ * v f := by
  simp [rightTrace]

lemma as_eq_of_iso {X Y : Line G χ} (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have := congrArg v e.hom_inv_id
  rw [v_comp, v_eq_zero e.hom h, zero_mul, v_id] at this
  exact zero_ne_one this

abbrev Deg : Type := ℤˣ × Multiplicative ℤ

def chiSymp : Deg →* ℚˣ :=
  (Units.map (Int.castRingHom ℚ).toMonoidHom).comp (MonoidHom.fst ℤˣ (Multiplicative ℤ)) *
    (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)).comp (MonoidHom.snd ℤˣ (Multiplicative ℤ))

def chiOrth : Deg →* ℚˣ :=
  (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)).comp (MonoidHom.snd ℤˣ (Multiplicative ℤ))

theorem isEmpty_iso_unit (χ : Deg →* ℚˣ) :
    IsEmpty ((⟨(-1, 1)⟩ : Line Deg χ) ≅ 𝟙_ (Line Deg χ)) :=
  ⟨fun e => by
    have h : (-1 : ℤˣ) = 1 := congrArg (fun d : Deg => d.1) (as_eq_of_iso e)
    exact absurd h (by decide)⟩

theorem not_isSpherical_symp : ¬ IsSpherical (Line Deg chiSymp) := fun h => by
  have e := congrArg v (h.leftTrace_eq_rightTrace (𝟙 (⟨(1, Multiplicative.ofAdd 1)⟩ :
    Line Deg chiSymp)))
  rw [v_leftTrace, v_rightTrace, v_id] at e
  norm_num [chiSymp] at e

theorem not_isSpherical_orth : ¬ IsSpherical (Line Deg chiOrth) := fun h => by
  have e := congrArg v (h.leftTrace_eq_rightTrace (𝟙 (⟨(1, Multiplicative.ofAdd 1)⟩ :
    Line Deg chiOrth)))
  rw [v_leftTrace, v_rightTrace, v_id] at e
  norm_num [chiOrth] at e

structure Bit : Type where
  on : Bool

def bitE (b : Bool) : ℚ := cond b 1 0

@[simp] lemma bitE_true : bitE true = 1 := rfl
@[simp] lemma bitE_false : bitE false = 0 := rfl

def bitHom (a b : Bool) : Submodule ℚ ℚ where
  carrier := {x | (a && b) = false → x = 0}
  add_mem' {x y} hx hy h := by rw [hx h, hy h, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx h := by rw [hx h, smul_zero]

@[simp] lemma mem_bitHom {a b : Bool} {x : ℚ} :
    x ∈ bitHom a b ↔ ((a && b) = false → x = 0) := Iff.rfl

lemma bitE_mem {a b c : Bool} (h : (a && b) = false → c = false) : bitE c ∈ bitHom a b :=
  fun h' => by rw [h h', bitE_false]

lemma mul_mem_bitHom {a b c : Bool} {x y : ℚ} (hx : x ∈ bitHom a b) (hy : y ∈ bitHom b c) :
    x * y ∈ bitHom a c := fun h => by
  cases a
  · rw [hx rfl, zero_mul]
  · have hc : c = false := h
    subst hc
    rw [hy (Bool.and_false b), mul_zero]

lemma tensor_mem_bitHom {a b c d : Bool} {x y : ℚ} (hx : x ∈ bitHom a b)
    (hy : y ∈ bitHom c d) : x * y ∈ bitHom (a && c) (b && d) := fun h => by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

lemma bitE_mul_of_mem {a b : Bool} {x : ℚ} (hx : x ∈ bitHom a b) : bitE a * x = x := by
  cases a
  · rw [hx rfl, mul_zero]
  · rw [bitE_true, one_mul]

lemma mul_bitE_of_mem {a b : Bool} {x : ℚ} (hx : x ∈ bitHom a b) : x * bitE b = x := by
  cases b
  · rw [hx (Bool.and_false a), zero_mul]
  · rw [bitE_true, mul_one]

instance : Category Bit where
  Hom X Y := ↥(bitHom X.on Y.on)
  id X := ⟨bitE X.on, bitE_mem fun h => by cases h' : X.on <;> simp_all⟩
  comp f g := ⟨f.1 * g.1, mul_mem_bitHom f.2 g.2⟩
  id_comp f := Subtype.ext (bitE_mul_of_mem f.2)
  comp_id f := Subtype.ext (mul_bitE_of_mem f.2)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

def bv {X Y : Bit} (f : X ⟶ Y) : ℚ := f.1

lemma bit_hom_ext {X Y : Bit} {f g : X ⟶ Y} (h : bv f = bv g) : f = g := Subtype.ext h

@[simp] lemma bv_mk {X Y : Bit} (x : ℚ) (h : x ∈ bitHom X.on Y.on) :
    bv (⟨x, h⟩ : X ⟶ Y) = x := rfl

@[simp] lemma bv_false_left {Y : Bit} (f : (⟨false⟩ : Bit) ⟶ Y) : bv f = 0 := f.2 rfl
@[simp] lemma bv_false_right {X : Bit} (f : X ⟶ (⟨false⟩ : Bit)) : bv f = 0 :=
  f.2 (Bool.and_false X.on)

def bitIso {A B : Bit} (h : A.on = B.on) : A ≅ B where
  hom := ⟨bitE A.on, bitE_mem fun h' => by rw [← h] at h'; cases h'' : A.on <;> simp_all⟩
  inv := ⟨bitE B.on, bitE_mem fun h' => by rw [h] at h'; cases h'' : B.on <;> simp_all⟩
  hom_inv_id := Subtype.ext (by
    show bitE A.on * bitE B.on = bitE A.on
    rw [h]; cases B.on <;> simp)
  inv_hom_id := Subtype.ext (by
    show bitE B.on * bitE A.on = bitE B.on
    rw [h]; cases B.on <;> simp)

@[simp] lemma bv_comp {X Y Z : Bit} (f : X ⟶ Y) (g : Y ⟶ Z) : bv (f ≫ g) = bv f * bv g := rfl
@[simp] lemma bv_id (X : Bit) : bv (𝟙 X) = bitE X.on := rfl
@[simp] lemma bv_bitIso_hom {A B : Bit} (h : A.on = B.on) : bv (bitIso h).hom = bitE A.on := rfl
@[simp] lemma bv_bitIso_inv {A B : Bit} (h : A.on = B.on) : bv (bitIso h).inv = bitE B.on := rfl
@[simp] lemma bv_eqToHom {X Y : Bit} (h : X = Y) : bv (eqToHom h) = bitE X.on := by subst h; rfl

instance bitMonoidalStruct : MonoidalCategoryStruct Bit where
  tensorObj X Y := ⟨X.on && Y.on⟩
  whiskerLeft X _ _ f := ⟨bitE X.on * f.1,
    tensor_mem_bitHom (bitE_mem fun h => by cases h' : X.on <;> simp_all) f.2⟩
  whiskerRight f Y := ⟨f.1 * bitE Y.on,
    tensor_mem_bitHom f.2 (bitE_mem fun h => by cases h' : Y.on <;> simp_all)⟩
  tensorHom f g := ⟨f.1 * g.1, tensor_mem_bitHom f.2 g.2⟩
  tensorUnit := ⟨true⟩
  associator X Y Z := bitIso (Bool.and_assoc X.on Y.on Z.on)
  leftUnitor X := bitIso (Bool.true_and X.on)
  rightUnitor X := bitIso (Bool.and_true X.on)

@[simp] lemma bit_tensor_on (X Y : Bit) : (X ⊗ Y).on = (X.on && Y.on) := rfl
@[simp] lemma bit_unit_on : (𝟙_ Bit).on = true := rfl
@[simp] lemma bv_whiskerLeft (X : Bit) {Y Z : Bit} (f : Y ⟶ Z) :
    bv (X ◁ f) = bitE X.on * bv f := rfl
@[simp] lemma bv_whiskerRight {X Y : Bit} (f : X ⟶ Y) (Z : Bit) :
    bv (f ▷ Z) = bv f * bitE Z.on := rfl
@[simp] lemma bv_tensorHom {X₁ Y₁ X₂ Y₂ : Bit} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    bv (f ⊗ₘ g) = bv f * bv g := rfl
@[simp] lemma bv_associator_hom (X Y Z : Bit) :
    bv (α_ X Y Z).hom = bitE ((X.on && Y.on) && Z.on) := rfl
@[simp] lemma bv_associator_inv (X Y Z : Bit) :
    bv (α_ X Y Z).inv = bitE (X.on && (Y.on && Z.on)) := rfl
@[simp] lemma bv_leftUnitor_hom (X : Bit) : bv (λ_ X).hom = bitE X.on := rfl
@[simp] lemma bv_leftUnitor_inv (X : Bit) : bv (λ_ X).inv = bitE X.on := rfl
@[simp] lemma bv_rightUnitor_hom (X : Bit) : bv (ρ_ X).hom = bitE (X.on && true) := rfl
@[simp] lemma bv_rightUnitor_inv (X : Bit) : bv (ρ_ X).inv = bitE X.on := rfl

instance : MonoidalCategory Bit where
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    rcases X₁ with ⟨_ | _⟩ <;> rcases Y₁ with ⟨_ | _⟩ <;> rcases X₂ with ⟨_ | _⟩ <;>
      rcases Y₂ with ⟨_ | _⟩ <;> apply bit_hom_ext <;> simp
  id_tensorHom_id X Y := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> apply bit_hom_ext <;> simp
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    apply bit_hom_ext
    simp only [bv_tensorHom, bv_comp]
    ring
  whiskerLeft_id X Y := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> apply bit_hom_ext <;> simp
  id_whiskerRight X Y := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> apply bit_hom_ext <;> simp
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    rcases X₁ with ⟨_ | _⟩ <;> rcases X₂ with ⟨_ | _⟩ <;> rcases X₃ with ⟨_ | _⟩ <;>
      rcases Y₁ with ⟨_ | _⟩ <;> rcases Y₂ with ⟨_ | _⟩ <;> rcases Y₃ with ⟨_ | _⟩ <;>
      apply bit_hom_ext <;> first | (simp; done) | (simp; ring)
  leftUnitor_naturality {X Y} f := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> apply bit_hom_ext <;> simp
  rightUnitor_naturality {X Y} f := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> apply bit_hom_ext <;> simp
  pentagon W X Y Z := by
    rcases W with ⟨_ | _⟩ <;> rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
      rcases Z with ⟨_ | _⟩ <;> apply bit_hom_ext <;> simp
  triangle X Y := by
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;> apply bit_hom_ext <;> simp

instance : LeftRigidCategory Bit where
  leftDual X :=
    { leftDual := ⟨X.on⟩
      exact :=
        { coevaluation' := ⟨bitE X.on, bitE_mem fun h => by cases h' : X.on <;> simp_all⟩
          evaluation' := ⟨bitE X.on, bitE_mem fun h => by cases h' : X.on <;> simp_all⟩
          coevaluation_evaluation' := by
            rcases X with ⟨_ | _⟩ <;> apply bit_hom_ext <;> simp
          evaluation_coevaluation' := by
            rcases X with ⟨_ | _⟩ <;> apply bit_hom_ext <;> simp } }

@[simp] lemma bit_leftDual_on (X : Bit) : (ᘁX).on = X.on := rfl
@[simp] lemma bv_coevaluation (X : Bit) : bv (η_ (ᘁX) X) = bitE X.on := rfl
@[simp] lemma bv_evaluation (X : Bit) : bv (ε_ (ᘁX) X) = bitE X.on := rfl
@[simp] lemma bv_coevaluation' (X : Bit) :
    bv (@ExactPairing.coevaluation' _ _ _ (ᘁX) X _) = bitE X.on := rfl
@[simp] lemma bv_evaluation' (X : Bit) :
    bv (@ExactPairing.evaluation' _ _ _ (ᘁX) X _) = bitE X.on := rfl

instance : PivotalCategory Bit where
  pivot X := Iso.refl X
  pivot_naturality {X Y} f := by
    apply bit_hom_ext
    simp [leftAdjointMate]
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩
    · simp
    · simp
    · simp
    · simp
      exact (one_mul _).symm
  pivot_tensor X Y := by
    apply bit_hom_ext
    simp [leftAdjointMate, leftDualTensorIso, leftDualIso, ExactPairing.tensor_coevaluation,
      ExactPairing.tensor_evaluation, monoidalComp]
    rcases X with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩
    · simp
    · simp
    · simp
    · simp
      rfl

instance : Preadditive Bit where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(bitHom X.on Y.on))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

instance : Linear ℚ Bit where
  homModule X Y := inferInstanceAs (Module ℚ ↥(bitHom X.on Y.on))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

instance : MonoidalPreadditive Bit where
  whiskerLeft_zero := Subtype.ext (mul_zero _)
  zero_whiskerRight := Subtype.ext (zero_mul _)
  whiskerLeft_add f g := Subtype.ext (mul_add _ f.1 g.1)
  add_whiskerRight f g := Subtype.ext (add_mul f.1 g.1 _)

instance : MonoidalLinear ℚ Bit where
  whiskerLeft_smul X _ _ r f := Subtype.ext (mul_smul_comm r (bitE X.on) f.1)
  smul_whiskerRight r _ _ f X := Subtype.ext (smul_mul_assoc r f.1 (bitE X.on))

section Product

variable {C D : Type*} [Category C] [Category D]

scoped instance prodPreadditive [Preadditive C] [Preadditive D] : Preadditive (C × D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f f' g := Prod.ext (Preadditive.add_comp _ _ _ f.1 f'.1 g.1)
    (Preadditive.add_comp _ _ _ f.2 f'.2 g.2)
  comp_add _ _ _ f g g' := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 g'.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 g'.2)

scoped instance prodLinear (R : Type*) [Semiring R] [Preadditive C] [Preadditive D] [Linear R C]
    [Linear R D] : Linear R (C × D) where
  homModule X Y := inferInstanceAs (Module R ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp _ _ _ r f g := Prod.ext (Linear.smul_comp _ _ _ r f.1 g.1)
    (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g := Prod.ext (Linear.comp_smul _ _ _ f.1 r g.1)
    (Linear.comp_smul _ _ _ f.2 r g.2)

variable [MonoidalCategory C] [MonoidalCategory D]

scoped instance prodMonoidalPreadditive [Preadditive C] [Preadditive D] [MonoidalPreadditive C]
    [MonoidalPreadditive D] : MonoidalPreadditive (C × D) where
  whiskerLeft_zero := Prod.ext MonoidalPreadditive.whiskerLeft_zero
    MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := Prod.ext MonoidalPreadditive.zero_whiskerRight
    MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g := Prod.ext (MonoidalPreadditive.whiskerLeft_add f.1 g.1)
    (MonoidalPreadditive.whiskerLeft_add f.2 g.2)
  add_whiskerRight f g := Prod.ext (MonoidalPreadditive.add_whiskerRight f.1 g.1)
    (MonoidalPreadditive.add_whiskerRight f.2 g.2)

scoped instance prodMonoidalLinear (R : Type*) [Semiring R] [Preadditive C] [Preadditive D]
    [Linear R C] [Linear R D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [MonoidalLinear R C] [MonoidalLinear R D] : MonoidalLinear R (C × D) where
  whiskerLeft_smul X _ _ r f := Prod.ext (MonoidalLinear.whiskerLeft_smul X.1 r f.1)
    (MonoidalLinear.whiskerLeft_smul X.2 r f.2)
  smul_whiskerRight r _ _ f X := Prod.ext (MonoidalLinear.smul_whiskerRight r f.1 X.1)
    (MonoidalLinear.smul_whiskerRight r f.2 X.2)

variable [LeftRigidCategory C] [LeftRigidCategory D]

scoped instance prodExactPairing (X : C × D) : ExactPairing (ᘁX.1, ᘁX.2) X where
  coevaluation' := (η_ (ᘁX.1) X.1, η_ (ᘁX.2) X.2)
  evaluation' := (ε_ (ᘁX.1) X.1, ε_ (ᘁX.2) X.2)
  coevaluation_evaluation' := Prod.ext (ExactPairing.coevaluation_evaluation' (X := ᘁX.1))
    (ExactPairing.coevaluation_evaluation' (X := ᘁX.2))
  evaluation_coevaluation' := Prod.ext (ExactPairing.evaluation_coevaluation' (X := ᘁX.1))
    (ExactPairing.evaluation_coevaluation' (X := ᘁX.2))

scoped instance prodLeftRigid : LeftRigidCategory (C × D) where
  leftDual X := ⟨(ᘁX.1, ᘁX.2)⟩

scoped instance prodPivotal [PivotalCategory C] [PivotalCategory D] :
    PivotalCategory (C × D) where
  pivot X := Iso.prod (pivot X.1) (pivot X.2)
  pivot_naturality f := Prod.ext (pivot_naturality f.1) (pivot_naturality f.2)
  pivot_tensor A B := Prod.ext (pivot_tensor A.1 B.1) (pivot_tensor A.2 B.2)

end Product

theorem not_bijective_unit_pair (χ : Deg →* ℚˣ) :
    ¬ Function.Bijective fun c : ℚ => c • 𝟙 (𝟙_ (Line Deg χ × Bit)) := by
  rintro ⟨-, hs⟩
  obtain ⟨c, hc⟩ := hs ((0, 𝟙 _) : 𝟙_ (Line Deg χ × Bit) ⟶ 𝟙_ _)
  have h1 : c * 1 = 0 := congrArg (fun g : 𝟙_ (Line Deg χ × Bit) ⟶ 𝟙_ _ => v g.1) hc
  have h2 : c * 1 = 1 := congrArg (fun g : 𝟙_ (Line Deg χ × Bit) ⟶ 𝟙_ _ => bv g.2) hc
  rw [h1] at h2
  exact zero_ne_one h2

theorem isScalarSimple_pair (χ : Deg →* ℚˣ) :
    IsScalarSimple ℚ ((⟨(-1, 1)⟩, ⟨false⟩) : Line Deg χ × Bit) := by
  refine ⟨fun c d h => ?_, fun f => ⟨v f.1, Prod.ext (hom_ext ?_) (bit_hom_ext ?_)⟩⟩
  · have h1 : c * 1 = d * 1 :=
      congrArg (fun g : ((⟨(-1, 1)⟩, ⟨false⟩) : Line Deg χ × Bit) ⟶ (⟨(-1, 1)⟩, ⟨false⟩) =>
        v g.1) h
    rwa [mul_one, mul_one] at h1
  · exact mul_one (v f.1)
  · rw [bv_false_left, bv_false_left]

end CategoryTheory.SemisimpleWidening.FrobeniusSchurNonSpherical
