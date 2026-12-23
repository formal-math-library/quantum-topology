import Canon.Lemmas.Algebra.ComplexCharacter
import Canon.Lemmas.ComplementaryLemmas.GLTwo.Endomorphism
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# Data for the trivial quotient of a principal series of `GL(2, F)`

Over every non-archimedean local field `F` there are characters `μ₁`, `μ₂` of `Fˣ` whose principal
series has the trivial representation as a quotient, non-trivial smooth characters of the group of
unipotent matrices `(1 x; 0 1)`, and the automorphism `g ↦ g / det g` of `GL(2, F)`, which fixes
these matrices.
-/

open ValuativeRel Matrix GeneralLinearGroup IsNonarchimedeanLocalField
  IsNonarchimedeanLocalField.GLTwo
open scoped NNReal Topology

noncomputable section

namespace ComplementaryLemmas.GLTwo

/-- The automorphism `g ↦ g / det g` of `GL(2, F)`. -/
def divDet (F : Type*) [Field F] : GL (Fin 2) F ≃* GL (Fin 2) F :=
  let f : GL (Fin 2) F →* GL (Fin 2) F :=
    { toFun := fun g => scalar (Fin 2) (det g)⁻¹ * g
      map_one' := by rw [map_one, inv_one, map_one, one_mul]
      map_mul' := fun g h => by
        have hc := GeneralLinearGroup.scalar_commute (det h)⁻¹ g
        rw [map_mul, mul_inv, map_mul, mul_assoc, mul_assoc, ← mul_assoc _ g h, hc, mul_assoc] }
  have hf : f.comp f = MonoidHom.id _ := MonoidHom.ext fun g => by
    change scalar (Fin 2) (det (scalar (Fin 2) (det g)⁻¹ * g))⁻¹ *
      (scalar (Fin 2) (det g)⁻¹ * g) = g
    rw [map_mul, det_scalar, ← mul_assoc, ← map_mul, Fintype.card_fin, sq, inv_mul_cancel_right,
      inv_inv, mul_inv_cancel, map_one, one_mul]
  f.toMulEquiv f hf hf

/-- The entries of `g / det g`. -/
theorem coe_divDet {F : Type*} [Field F] (g : GL (Fin 2) F) :
    (divDet F g : Matrix (Fin 2) (Fin 2) F) =
      (g : Matrix (Fin 2) (Fin 2) F).det⁻¹ • (g : Matrix (Fin 2) (Fin 2) F) := by
  change ((scalar (Fin 2) (det g)⁻¹ * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = _
  rw [Units.val_mul, coe_scalar, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul,
    Units.val_inv_eq_inv_val]
  rfl

/-- The character `(1 x; 0 1) ↦ ψ(x)`. -/
def unipotentChar {F : Type*} [Field F] (ψ : AddChar F ℂ) :
    (upperRightHom (R := F)).toMonoidHom.range →* ℂˣ where
  toFun u := ψ.toMonoidHom.toHomUnits
    (Multiplicative.ofAdd (((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1))
  map_one' := by
    rw [OneMemClass.coe_one, Units.val_one, Matrix.one_apply_ne (by decide), ofAdd_zero, map_one]
  map_mul' := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    rw [← map_mul, ← ofAdd_add]
    refine congrArg _ (congrArg _ ?_)
    change (!![1, a.toAdd; 0, 1] * !![1, b.toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) F) 0 1 =
      (!![1, a.toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) F) 0 1 +
        (!![1, b.toAdd; 0, 1] : Matrix (Fin 2) (Fin 2) F) 0 1
    simp [add_comm]

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The character `|a|^{1/2}` of `Fˣ`. -/
def sqrtAbs : Fˣ →* ℂˣ :=
  Units.map ((Complex.ofRealHom : ℝ →* ℂ).comp
    ((NNReal.toRealHom : ℝ≥0 →* ℝ).comp ((NNReal.sqrtHom : ℝ≥0 →* ℝ≥0).comp
      (normalizedAbsValue F : F →* ℝ≥0))))

/-- The value of `sqrtAbs`. -/
theorem coe_sqrtAbs (a : Fˣ) :
    (sqrtAbs F a : ℂ) = ((NNReal.sqrt (normalizedAbsValue F (a : F)) : ℝ) : ℂ) := rfl

/-- The principal series of `|·|^{1/2}` and `|·|^{-1/2}` has the trivial quotient. -/
theorem isModulusPair_sqrtAbs : IsModulusPair (sqrtAbs F) (sqrtAbs F)⁻¹ := by
  intro a₁ a₂
  rw [MonoidHom.inv_apply, ← Units.val_mul, ← map_inv, ← map_mul, ← div_eq_mul_inv, coe_sqrtAbs,
    ← Complex.ofReal_mul, ← NNReal.coe_mul, NNReal.mul_self_sqrt]

variable {F} in
/-- That principal series has a largest proper subrepresentation. -/
theorem exists_isGreatest {μ₁ μ₂ : Fˣ →* ℂˣ} (hμ : IsModulusPair μ₁ μ₂) :
    ∃ R : Subrepresentation (principalSeriesRep F μ₁ μ₂), IsGreatest {W | W ≠ ⊤} R := by
  obtain ⟨J, hJ0, hJ, hJm⟩ := exists_trivialQuotient hμ
  refine ⟨⟨LinearMap.ker J, fun g v hv => by rw [LinearMap.mem_ker, hJ]; exact hv⟩,
    fun h => hJ0 (LinearMap.ker_eq_top.1 (congrArg Subrepresentation.toSubmodule h)),
    fun W hW => hJm W fun h => hW (Subrepresentation.toSubmodule_injective h)⟩

/-- A non-archimedean local field has a non-trivial smooth additive character. -/
theorem exists_addChar_ne_one : ∃ ψ : AddChar F ℂ, (∀ᶠ x in 𝓝 0, ψ x = 1) ∧ ψ ≠ 1 := by
  obtain ⟨ϖ, hϖ⟩ := exists_uniformiser F
  have hlt : normalizedAbsValue F (ϖ : F) < 1 := by
    rw [normalizedAbsValue_eq_zpow hϖ, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (one_lt_card_residueField F)
  have h1 : (1 : F) ∉ ball ϖ := fun h => hlt.not_ge (by simpa [mem_ball] using h)
  have h2 : Multiplicative.ofAdd (QuotientAddGroup.mk (s := ball ϖ) (1 : F)) ≠ 1 := fun h =>
    h1 ((QuotientAddGroup.eq_zero_iff _).1 (Multiplicative.ofAdd.injective h))
  obtain ⟨χ, hχ⟩ := CommGroup.exists_character_apply_ne_one h2
  let ψ : AddChar F ℂ := AddChar.toMonoidHomEquiv.symm
    ((Units.coeHom ℂ).comp (χ.comp (QuotientAddGroup.mk' (ball ϖ)).toMultiplicative))
  refine ⟨ψ, ?_, fun h => hχ (Units.ext (DFunLike.congr_fun h (1 : F)))⟩
  filter_upwards [(isOpen_ball ϖ).mem_nhds (zero_mem _)] with x hx
  have hx' : QuotientAddGroup.mk (s := ball ϖ) x = 0 := (QuotientAddGroup.eq_zero_iff _).2 hx
  change (χ (Multiplicative.ofAdd (QuotientAddGroup.mk (s := ball ϖ) x)) : ℂ) = 1
  rw [hx', ofAdd_zero, map_one, Units.val_one]

end ComplementaryLemmas.GLTwo
