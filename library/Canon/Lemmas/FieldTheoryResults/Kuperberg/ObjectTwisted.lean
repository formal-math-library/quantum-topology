/-
The twisted cointegrals and integrals of a Hopf object: Kuperberg's Lemma 3.8.
-/
import Canon.Lemmas.FieldTheoryResults.Kuperberg.ObjectSlice

/-!
# Twisted cointegrals of a Hopf object

Let `P` be a system of integrals of a Hopf object of a symmetric monoidal category, `α` its dual
phase element and `q = α(a)`, an endomorphism of the unit object. The powers of `α` form a group
of characters. The twisted cointegral of index `m` is the right cointegral sliced by `α ^ m`, the
left slice by `α ^ m` gives it times `q ^ m`, and the antipode sends it to `q ^ (1 - m)` times the
one of index `1 - m`. So the left cointegral is the twisted one of index `1`.

## Main results

* `FieldTheoryResults.Kuperberg.twistedCointegral_mul`, `FieldTheoryResults.Kuperberg.mul_twistedCointegral`.
* `FieldTheoryResults.Kuperberg.leftCointegral_eq`.
* `FieldTheoryResults.Kuperberg.twistedCointegral_antipode`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe v u

namespace FieldTheoryResults.Kuperberg

open _root_.Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {H : C} [HopfObj H]

/-- The counit of a bimonoid object respects products and units. -/
theorem isMonHom_counit : IsMonHom (ε : H ⟶ 𝟙_ C) where
  one_hom := BimonObj.one_counit H
  mul_hom := by
    rw [BimonObj.mul_counit, Comon.tensorObj_counit]
    rfl

/-- The convolution product of two forms which respect products and units does so, too. -/
theorem isMonHom_formMul (f g : H ⟶ 𝟙_ C) [IsMonHom f] [IsMonHom g] :
    IsMonHom (formMul f g) := by
  have := isMonHom_leftSlice f
  rw [← leftSlice_comp_form]
  infer_instance

/-- The antipode reverses the convolution product of forms. -/
theorem antipode_comp_formMul (f g : H ⟶ 𝟙_ C) :
    (𝒮 : H ⟶ H) ≫ formMul f g = formMul (𝒮 ≫ g) (𝒮 ≫ f) := by
  rw [← leftSlice_comp_form, antipode_comp_leftSlice_assoc, rightSlice_comp_form]

/-- A character composed with the antipode is a character. -/
theorem isMonHom_antipode_comp (f : H ⟶ 𝟙_ C) [IsMonHom f] : IsMonHom ((𝒮 : H ⟶ H) ≫ f) where
  one_hom := by rw [HopfObj.one_antipode_assoc, IsMonHom.one_hom]
  mul_hom := by
    rw [← Category.assoc, HopfObj.mul_antipode, Category.assoc, Category.assoc, IsMonHom.mul_hom,
      ← BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc]
    congr 1
    show (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom
    rw [braiding_tensorUnit_right, unitors_equal, Category.assoc, ← unitors_equal,
      Iso.inv_hom_id, Category.comp_id, unitors_equal]

variable (P : Integrals H)

/-- The dual phase element respects products and units. -/
theorem isMonHom_dualPhase : IsMonHom P.dualPhase where
  one_hom := P.one_dualPhase
  mul_hom := P.mul_dualPhase

/-- `α ∘ 𝒮` is a left inverse of `α` for the convolution product. -/
theorem formMul_antipode_dualPhase : formMul (𝒮 ≫ P.dualPhase) P.dualPhase = ε := by
  have := isMonHom_dualPhase P
  rw [formMul, ← Category.id_comp P.dualPhase, ← Category.assoc 𝒮, Category.comp_id,
    ← tensorHom_comp_tensorHom, Category.assoc, tensorHom_id]
  have h : μ ≫ P.dualPhase = (P.dualPhase ⊗ₘ P.dualPhase) ≫ (λ_ (𝟙_ C)).hom := P.mul_dualPhase
  rw [← h, HopfObj.antipode_left_assoc, P.one_dualPhase, Category.comp_id]

/-- `α ∘ 𝒮` is a right inverse of `α` for the convolution product. -/
theorem formMul_dualPhase_antipode : formMul P.dualPhase (𝒮 ≫ P.dualPhase) = ε := by
  rw [formMul, ← Category.id_comp P.dualPhase, ← Category.assoc 𝒮, Category.comp_id,
    ← tensorHom_comp_tensorHom, Category.assoc, id_tensorHom]
  have h : μ ≫ P.dualPhase = (P.dualPhase ⊗ₘ P.dualPhase) ≫ (λ_ (𝟙_ C)).hom := P.mul_dualPhase
  rw [← h, HopfObj.antipode_right_assoc, P.one_dualPhase, Category.comp_id]

/-- The counit is the unit of the convolution monoid of forms. -/
theorem toConvForm_counit : toConvForm (ε : H ⟶ 𝟙_ C) = 1 :=
  (Category.comp_id (ε : H ⟶ 𝟙_ C)).symm

/-- The dual phase element as a unit of the convolution monoid of forms. -/
def dualPhaseUnit : (Conv H (𝟙_ C))ˣ where
  val := toConvForm P.dualPhase
  inv := toConvForm (𝒮 ≫ P.dualPhase)
  val_inv := by
    rw [← toConvForm_formMul, formMul_dualPhase_antipode, toConvForm_counit]
  inv_val := by
    rw [← toConvForm_formMul, formMul_antipode_dualPhase, toConvForm_counit]

/-- The powers of a form are its powers in the convolution monoid. -/
theorem toConvForm_formPow (f : H ⟶ 𝟙_ C) (n : ℕ) :
    toConvForm (formPow f n) = toConvForm f ^ n := by
  induction n with
  | zero => rw [pow_zero, ← toConvForm_counit]; rfl
  | succ n ih =>
    rw [pow_succ', ← ih, ← toConvForm_formMul]
    rfl

/-- The integer powers of the dual phase element are those of the unit of the convolution
monoid. -/
theorem toConvForm_dualPhasePow (m : ℤ) :
    toConvForm (P.dualPhasePow m) = ((dualPhaseUnit P ^ m : (Conv H (𝟙_ C))ˣ) : Conv H (𝟙_ C)) := by
  obtain n | n := m
  · show toConvForm (formPow P.dualPhase n) = _
    rw [toConvForm_formPow, Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  · show toConvForm (formPow (𝒮 ≫ P.dualPhase) (n + 1)) = _
    rw [toConvForm_formPow, zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl

/-- The convolution product adds the exponents of the dual phase element. -/
theorem formMul_dualPhasePow (m n : ℤ) :
    formMul (P.dualPhasePow m) (P.dualPhasePow n) = P.dualPhasePow (m + n) := by
  show toConvForm (formMul (P.dualPhasePow m) (P.dualPhasePow n)) = toConvForm (P.dualPhasePow (m + n))
  rw [toConvForm_formMul, toConvForm_dualPhasePow, toConvForm_dualPhasePow,
    toConvForm_dualPhasePow, ← Units.val_mul, ← zpow_add]

/-- The power `0` of the dual phase element is the counit. -/
@[simp]
theorem dualPhasePow_zero : P.dualPhasePow 0 = ε := rfl

/-- The power `1` of the dual phase element is this element. -/
theorem dualPhasePow_one : P.dualPhasePow 1 = P.dualPhase := by
  show toConvForm (P.dualPhasePow 1) = toConvForm P.dualPhase
  rw [toConvForm_dualPhasePow, zpow_one]
  rfl

/-- The power `-1` of the dual phase element is its composite with the antipode. -/
theorem dualPhasePow_neg_one : P.dualPhasePow (-1) = 𝒮 ≫ P.dualPhase := by
  show toConvForm (P.dualPhasePow (-1)) = toConvForm (𝒮 ≫ P.dualPhase)
  rw [toConvForm_dualPhasePow, zpow_neg_one]
  rfl

/-- The powers of the dual phase element are characters. -/
theorem isMonHom_dualPhasePow (m : ℤ) : IsMonHom (P.dualPhasePow m) := by
  have := isMonHom_dualPhase P
  induction m using Int.induction_on with
  | zero => exact isMonHom_counit
  | succ i ih => rw [← formMul_dualPhasePow, dualPhasePow_one]; exact isMonHom_formMul _ _
  | pred i ih =>
    have := isMonHom_antipode_comp P.dualPhase
    rw [sub_eq_add_neg, ← formMul_dualPhasePow, dualPhasePow_neg_one]
    exact isMonHom_formMul _ _

/-- The square of the antipode fixes the dual phase element. -/
theorem antipode_antipode_dualPhase : (𝒮 : H ⟶ H) ≫ 𝒮 ≫ P.dualPhase = P.dualPhase := by
  have h : toConvForm (𝒮 ≫ 𝒮 ≫ P.dualPhase) * toConvForm (𝒮 ≫ P.dualPhase) = 1 := by
    rw [← toConvForm_formMul, ← antipode_comp_formMul, formMul_dualPhase_antipode,
      HopfObj.antipode_counit, toConvForm_counit]
  exact left_inv_eq_right_inv (M := Conv H (𝟙_ C)) (a := toConvForm (𝒮 ≫ P.dualPhase))
    (b := toConvForm (𝒮 ≫ 𝒮 ≫ P.dualPhase)) (c := toConvForm P.dualPhase) h
    (dualPhaseUnit P).inv_val

/-- The antipode inverts the powers of the dual phase element. -/
theorem antipode_dualPhasePow (m : ℤ) :
    (𝒮 : H ⟶ H) ≫ P.dualPhasePow m = P.dualPhasePow (-m) := by
  induction m using Int.induction_on with
  | zero => exact HopfObj.antipode_counit H
  | succ i ih =>
    rw [← formMul_dualPhasePow, antipode_comp_formMul, ih, dualPhasePow_one,
      ← dualPhasePow_neg_one, formMul_dualPhasePow]
    congr 1
    omega
  | pred i ih =>
    rw [sub_eq_add_neg, ← formMul_dualPhasePow, antipode_comp_formMul, ih, dualPhasePow_neg_one,
      antipode_antipode_dualPhase, ← dualPhasePow_one, formMul_dualPhasePow]
    congr 1
    omega

/-- The twisted cointegral is the right cointegral sliced by a power of the dual phase. -/
theorem twistedCointegral_eq_slice (m : ℤ) :
    P.twistedCointegral m = P.rightCointegral ≫ rightSlice (P.dualPhasePow m) := rfl

/-- The twisted cointegral of index `0` is the right cointegral. -/
theorem twistedCointegral_zero : P.twistedCointegral 0 = P.rightCointegral := by
  rw [twistedCointegral_eq_slice, dualPhasePow_zero, rightSlice_counit, Category.comp_id]

/-- A further right slice by a power of the dual phase shifts the index of a twisted cointegral. -/
theorem twistedCointegral_rightSlice (m n : ℤ) :
    P.twistedCointegral m ≫ rightSlice (P.dualPhasePow n) = P.twistedCointegral (n + m) := by
  rw [twistedCointegral_eq_slice, twistedCointegral_eq_slice, Category.assoc,
    rightSlice_comp_rightSlice, formMul_dualPhasePow]

/-- A left slice by a power of `α` and one by the opposite power compose to the identity. -/
theorem leftSlice_dualPhasePow_neg (m : ℤ) :
    leftSlice (P.dualPhasePow (-m)) ≫ leftSlice (P.dualPhasePow m) = 𝟙 H := by
  rw [leftSlice_comp_leftSlice, formMul_dualPhasePow, neg_add_cancel, dualPhasePow_zero,
    leftSlice_counit]

/-- A right slice by a power of `α` and one by the opposite power compose to the identity. -/
theorem rightSlice_dualPhasePow_neg (m : ℤ) :
    rightSlice (P.dualPhasePow (-m)) ≫ rightSlice (P.dualPhasePow m) = 𝟙 H := by
  rw [rightSlice_comp_rightSlice, formMul_dualPhasePow, add_neg_cancel, dualPhasePow_zero,
    rightSlice_counit]

/-- A point moved by an endomorphism of monoid objects with the right inverse `τ'` is multiplied
from the right as the point is, after `τ'`. -/
theorem point_mul_comp_isMonHom (x : 𝟙_ C ⟶ H) (τ τ' : H ⟶ H) [IsMonHom τ]
    (h : τ' ≫ τ = 𝟙 H) :
    (λ_ H).inv ≫ (x ≫ τ) ▷ H ≫ μ = τ' ≫ ((λ_ H).inv ≫ x ▷ H ≫ μ) ≫ τ := by
  have e : H ◁ τ' ≫ (τ ⊗ₘ τ) = τ ▷ H := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, h, tensorHom_id]
  calc (λ_ H).inv ≫ (x ≫ τ) ▷ H ≫ μ
      = (λ_ H).inv ≫ x ▷ H ≫ H ◁ τ' ≫ (τ ⊗ₘ τ) ≫ μ := by rw [reassoc_of% e]; simp
    _ = _ := by
        rw [← IsMonHom.mul_hom τ, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
        simp

/-- A point moved by an endomorphism of monoid objects with the right inverse `τ'` is multiplied
from the left as the point is, after `τ'`. -/
theorem mul_point_comp_isMonHom (x : 𝟙_ C ⟶ H) (τ τ' : H ⟶ H) [IsMonHom τ]
    (h : τ' ≫ τ = 𝟙 H) :
    (ρ_ H).inv ≫ H ◁ (x ≫ τ) ≫ μ = τ' ≫ ((ρ_ H).inv ≫ H ◁ x ≫ μ) ≫ τ := by
  have e : τ' ▷ H ≫ (τ ⊗ₘ τ) = H ◁ τ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, h, id_tensorHom]
  calc (ρ_ H).inv ≫ H ◁ (x ≫ τ) ≫ μ
      = (ρ_ H).inv ≫ H ◁ x ≫ τ' ▷ H ≫ (τ ⊗ₘ τ) ≫ μ := by rw [reassoc_of% e]; simp
    _ = _ := by
        rw [← IsMonHom.mul_hom τ, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
        simp

/-- The law of a twisted cointegral: `e_m y = α^(-m)(y) e_m`. -/
theorem twistedCointegral_mul (m : ℤ) :
    (λ_ H).inv ≫ P.twistedCointegral m ▷ H ≫ μ =
      P.dualPhasePow (-m) ≫ P.twistedCointegral m := by
  have := isMonHom_dualPhasePow P m
  have := isMonHom_rightSlice (P.dualPhasePow m)
  rw [twistedCointegral_eq_slice, point_mul_comp_isMonHom _ _ _ (rightSlice_dualPhasePow_neg P m),
    P.rightCointegral_mul, Category.assoc, rightSlice_comp_counit_assoc]

/-- The law of a twisted cointegral from the left: `y e_m = α^(1-m)(y) e_m`. -/
theorem mul_twistedCointegral (m : ℤ) :
    (ρ_ H).inv ≫ H ◁ P.twistedCointegral m ≫ μ =
      P.dualPhasePow (1 - m) ≫ P.twistedCointegral m := by
  have := isMonHom_dualPhasePow P m
  have := isMonHom_rightSlice (P.dualPhasePow m)
  rw [twistedCointegral_eq_slice, mul_point_comp_isMonHom _ _ _ (rightSlice_dualPhasePow_neg P m),
    P.mul_rightCointegral, Category.assoc, rightSlice_comp_form_assoc, ← dualPhasePow_one,
    formMul_dualPhasePow, ← sub_eq_add_neg]

/-- **Uniqueness of left cointegrals.** A left cointegral is `μ_R` of it times `e_L`. -/
theorem eq_comp_leftCointegral (g : 𝟙_ C ⟶ H)
    (hg : (ρ_ H).inv ≫ H ◁ g ≫ μ = ε ≫ g) : g = g ≫ P.rightIntegral ≫ P.leftCointegral := by
  have : IsIso (𝒮 : H ⟶ H) := P.antipodeIso.isIso_hom
  have hS : (g ≫ 𝒮) ▷ H ≫ μ = 𝟙_ C ◁ ε ≫ (ρ_ (𝟙_ C)).hom ≫ g ≫ 𝒮 := by
    rw [← cancel_epi ((λ_ H).inv), ← cancel_epi (𝒮 : H ⟶ H)]
    have e : (𝒮 : H ⟶ H) ≫ (λ_ H).inv ≫ (g ≫ 𝒮) ▷ H ≫ μ =
        ((ρ_ H).inv ≫ H ◁ g ≫ μ) ≫ 𝒮 := by
      simp only [Category.assoc, HopfObj.mul_antipode]
      rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_right_assoc,
        tensorHom_def_assoc, ← comp_whiskerRight_assoc,
        leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, braiding_tensorUnit_right]
      simp
    rw [e, hg, ← leftUnitor_inv_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc,
      HopfObj.antipode_counit_assoc, Category.assoc]
  have h := P.comp_antipodeInv_of_mul _ hS
  rw [Category.assoc, P.antipode_antipodeInv, Category.comp_id] at h
  have h1 := congrArg (fun t => t ≫ P.rightIntegral) h
  simp only [Category.assoc, P.leftCointegral_rightIntegral, Category.comp_id] at h1
  have h2 : g ≫ P.rightIntegral ≫ P.leftCointegral =
      g ≫ 𝒮 ≫ P.rightIntegral ≫ P.leftCointegral := by
    rw [← Category.assoc g, h1, Category.assoc, Category.assoc]
  rw [h2]
  exact h.trans (Category.assoc _ _ _)

/-- A unital form sliced on the right does not change `μ_R`. -/
theorem rightSlice_comp_rightIntegral (f : H ⟶ 𝟙_ C) [IsMonHom f] :
    rightSlice f ≫ P.rightIntegral = P.rightIntegral := by
  rw [rightSlice_comp_form, ← leftSlice_comp_form]
  have h : leftSlice P.rightIntegral = P.rightIntegral ≫ η := P.comul_rightIntegral
  rw [h, Category.assoc, IsMonHom.one_hom]
  exact Category.comp_id _

/-- The left cointegral is the twisted cointegral of index `1`. -/
theorem leftCointegral_eq : P.leftCointegral = P.twistedCointegral 1 := by
  have := isMonHom_dualPhasePow P 1
  have h := eq_comp_leftCointegral P (P.twistedCointegral 1) (by
    rw [mul_twistedCointegral, sub_self, dualPhasePow_zero])
  have hn : P.twistedCointegral 1 ≫ P.rightIntegral = 𝟙 (𝟙_ C) := by
    rw [twistedCointegral_eq_slice, Category.assoc, rightSlice_comp_rightIntegral,
      P.rightCointegral_rightIntegral]
  rw [h, reassoc_of% hn]

/-- `S e = α(e₁) e₂`: the antipode on the right cointegral is a left slice by `α`. -/
theorem rightCointegral_antipode :
    P.rightCointegral ≫ 𝒮 = P.rightCointegral ≫ leftSlice P.dualPhase := by
  rw [← P.antipodeFormula_eq, Integrals.antipodeFormula, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
  simp only [Integrals.dualPhase, leftSlice, braiding_tensorUnit_right, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]
  monoidal

/-- The scalar `q = α(a)`. -/
def q : End (𝟙_ C) := P.phase ≫ P.dualPhase

/-- The left slice by `α` of the right cointegral is `q` times the left cointegral. -/
theorem rightCointegral_leftSlice_dualPhase :
    P.rightCointegral ≫ leftSlice P.dualPhase = q P ≫ P.twistedCointegral 1 := by
  have := isMonHom_dualPhase P
  have := isMonHom_leftSlice P.dualPhase
  have hinv : leftSlice (P.dualPhasePow (-1)) ≫ leftSlice P.dualPhase = 𝟙 H := by
    rw [← dualPhasePow_one, leftSlice_dualPhasePow_neg]
  have h := eq_comp_leftCointegral P (P.rightCointegral ≫ leftSlice P.dualPhase) (by
    rw [mul_point_comp_isMonHom _ _ _ hinv, P.mul_rightCointegral, Category.assoc,
      leftSlice_comp_form_assoc, ← dualPhasePow_one, formMul_dualPhasePow, neg_add_cancel,
      dualPhasePow_zero])
  have hn : (P.rightCointegral ≫ leftSlice P.dualPhase) ≫ P.rightIntegral = q P := by
    rw [Category.assoc, leftSlice_comp_form, ← rightSlice_comp_form, q, Integrals.phase]
    simp only [rightSlice, Category.assoc]
  rw [h, ← Category.assoc, hn, leftCointegral_eq]

/-- `S e_R = q e_L`. -/
theorem rightCointegral_antipode_eq : P.rightCointegral ≫ 𝒮 = q P ≫ P.leftCointegral := by
  rw [rightCointegral_antipode, rightCointegral_leftSlice_dualPhase, leftCointegral_eq]

/-- The antipode sends the twisted cointegral of index `m` to `q` times the twisted cointegral of
index `1` sliced on the left by `α^(-m)`. -/
theorem twistedCointegral_antipode_slice (m : ℤ) :
    P.twistedCointegral m ≫ 𝒮 =
      q P ≫ P.leftCointegral ≫ leftSlice (P.dualPhasePow (-m)) := by
  have h : (𝒮 : H ⟶ H) ≫ leftSlice (P.dualPhasePow (-m)) =
      rightSlice (P.dualPhasePow m) ≫ 𝒮 := by
    rw [antipode_comp_leftSlice, antipode_dualPhasePow, neg_neg]
  rw [twistedCointegral_eq_slice, Category.assoc, ← h, ← Category.assoc, rightCointegral_antipode_eq,
    Category.assoc]

omit [SymmetricCategory C] in
/-- A composite of endomorphisms of the unit object as their tensor product. -/
theorem endUnit_comp_eq (x y : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ (λ_ (𝟙_ C)).hom = x ≫ y := by
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal, unitors_inv_equal,
    rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- The scalar `q = α(a)` is invertible, with inverse `α(S a)`. -/
def qUnit : (End (𝟙_ C))ˣ where
  val := q P
  inv := P.phase ≫ 𝒮 ≫ P.dualPhase
  val_inv := by
    show (P.phase ≫ 𝒮 ≫ P.dualPhase) ≫ q P = 𝟙 _
    rw [q, ← P.phase_counit, ← formMul_antipode_dualPhase P, formMul, ← Category.assoc P.phase Δ,
      P.phase_comul]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
    simp only [endUnit_comp_eq, Category.assoc]
  inv_val := by
    show q P ≫ P.phase ≫ 𝒮 ≫ P.dualPhase = 𝟙 _
    rw [q, ← P.phase_counit, ← formMul_dualPhase_antipode P, formMul, ← Category.assoc P.phase Δ,
      P.phase_comul]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
    simp only [endUnit_comp_eq, Category.assoc]

/-- The value of the scalar unit `qUnit` is `q`. -/
@[simp]
theorem val_qUnit : ((qUnit P : (End (𝟙_ C))ˣ) : End (𝟙_ C)) = q P := rfl

/-- The left slice by `α ^ j` gives `q ^ j` times the twisted cointegral of index `j`. -/
theorem rightCointegral_leftSlice_dualPhasePow (j : ℤ) :
    P.rightCointegral ≫ leftSlice (P.dualPhasePow j) =
      ((qUnit P ^ j : (End (𝟙_ C))ˣ) : End (𝟙_ C)) ≫ P.twistedCointegral j := by
  have step : ∀ i : ℤ, P.rightCointegral ≫ leftSlice (P.dualPhasePow (i + 1)) =
      q P ≫ (P.rightCointegral ≫ leftSlice (P.dualPhasePow i)) ≫
        rightSlice (P.dualPhasePow 1) := by
    intro i
    rw [show i + 1 = 1 + i by omega, ← formMul_dualPhasePow, ← leftSlice_comp_leftSlice,
      dualPhasePow_one, reassoc_of% rightCointegral_leftSlice_dualPhase P,
      twistedCointegral_eq_slice, dualPhasePow_one, Category.assoc, Category.assoc,
      rightSlice_comp_leftSlice]
  induction j using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, dualPhasePow_zero, leftSlice_counit, Category.comp_id,
      twistedCointegral_zero]
    exact (Category.id_comp _).symm
  | succ i ih =>
    rw [step, ih, zpow_add_one, Units.val_mul, val_qUnit, End.mul_def]
    simp only [Category.assoc]
    rw [twistedCointegral_rightSlice, show (1 : ℤ) + i = i + 1 by omega]
  | pred i ih =>
    have h := step (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    have h' := congrArg (fun t => (P.phase ≫ 𝒮 ≫ P.dualPhase) ≫ t ≫
      rightSlice (P.dualPhasePow (-1))) h
    have hq : (P.phase ≫ 𝒮 ≫ P.dualPhase) ≫ q P = 𝟙 _ := (qUnit P).val_inv
    have hc : (((qUnit P)⁻¹ : (End (𝟙_ C))ˣ) : End (𝟙_ C)) = P.phase ≫ 𝒮 ≫ P.dualPhase := rfl
    generalize P.phase ≫ 𝒮 ≫ P.dualPhase = c at h' hq hc
    simp only [Category.assoc, twistedCointegral_rightSlice] at h'
    rw [reassoc_of% hq, rightSlice_comp_rightSlice,
      formMul_dualPhasePow, neg_add_cancel, dualPhasePow_zero, rightSlice_counit,
      Category.comp_id] at h'
    rw [← h', zpow_sub_one, Units.val_mul, End.mul_def, Category.assoc,
      show (-1 : ℤ) + -(i : ℤ) = -(i : ℤ) - 1 by omega]
    exact congrArg (· ≫ _) hc.symm

/-- **Kuperberg's Lemma 3.8**: the antipode sends the twisted cointegral of index `m` to
`q ^ (1 - m)` times the one of index `1 - m`. -/
theorem twistedCointegral_antipode (m : ℤ) :
    P.twistedCointegral m ≫ 𝒮 =
      ((qUnit P ^ (1 - m) : (End (𝟙_ C))ˣ) : End (𝟙_ C)) ≫ P.twistedCointegral (1 - m) := by
  rw [twistedCointegral_antipode_slice, leftCointegral_eq, ← Category.assoc,
    ← rightCointegral_leftSlice_dualPhase, Category.assoc, ← dualPhasePow_one,
    leftSlice_comp_leftSlice, formMul_dualPhasePow, rightCointegral_leftSlice_dualPhasePow,
    sub_eq_add_neg]

/-- The twisted cointegrals are eigenvectors of the square of the antipode for the scalar `q`. -/
theorem twistedCointegral_antipode_antipode (m : ℤ) :
    P.twistedCointegral m ≫ 𝒮 ≫ 𝒮 = q P ≫ P.twistedCointegral m := by
  rw [← Category.assoc, twistedCointegral_antipode, Category.assoc, twistedCointegral_antipode,
    ← Category.assoc, ← End.mul_def, ← Units.val_mul, ← zpow_add,
    show 1 - (1 - m) + (1 - m) = (1 : ℤ) by omega, zpow_one, sub_sub_cancel, val_qUnit]

end FieldTheoryResults.Kuperberg
