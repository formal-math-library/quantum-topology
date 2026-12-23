import Canon.NumberTheory.LocalField.Unramified
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-!
# The two normalised absolute values of a non-archimedean local field agree

The factor by which multiplication by `a` scales a Haar measure of `(F, +)` is `|a| = q^{-ord a}`.
-/

open MeasureTheory ValuativeRel WithZero
open scoped NNReal ENNReal Pointwise

namespace ComplementaryLemmas.GLTwo

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

open IsNonarchimedeanLocalField

/-- The residue field has more than one element. -/
theorem one_lt_card_residueField : (1 : ℝ≥0) < Nat.card 𝓀[F] := by
  exact_mod_cast Finite.one_lt_card

variable {F} in
/-- `|a| = q ^ n` if the valuation of `a` is `exp n`. -/
theorem normalizedAbsValue_eq_zpow {a : F} {n : ℤ}
    (h : valueGroupWithZeroIsoInt F (valuation F a) = exp n) :
    normalizedAbsValue F a = (Nat.card 𝓀[F] : ℝ≥0) ^ n := by
  change WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_card_residueField F))
    (valueGroupWithZeroIsoInt F (valuation F a)) = _
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ exp_ne_zero]
  rfl

variable {F} in
/-- The valuation of a unit is `exp n` for an integer `n`. -/
theorem exists_valuation_eq_exp (a : Fˣ) :
    ∃ n : ℤ, valueGroupWithZeroIsoInt F (valuation F (a : F)) = exp n := by
  have h : valueGroupWithZeroIsoInt F (valuation F (a : F)) ≠ 0 := by
    rw [Ne, map_eq_zero, map_eq_zero]
    exact a.ne_zero
  exact ⟨_, (exp_log h).symm⟩

/-- There is a uniformiser, with `|ϖ| = q⁻¹`, as a unit of `F`. -/
theorem exists_uniformiser :
    ∃ ϖ : Fˣ, valueGroupWithZeroIsoInt F (valuation F (ϖ : F)) = exp (-1) := by
  obtain ⟨x, hx⟩ := valuation_surjective ((valueGroupWithZeroIsoInt F).symm (exp (-1)))
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    have := congrArg (valueGroupWithZeroIsoInt F) hx
    rw [map_zero, OrderMonoidIso.apply_symm_apply] at this
    exact exp_ne_zero this.symm
  exact ⟨Units.mk0 x hx0, by rw [Units.val_mk0, hx, OrderMonoidIso.apply_symm_apply]⟩

variable {F} in
/-- `|a| ≤ 1` exactly on the ring of integers. -/
theorem normalizedAbsValue_le_one_iff' (a : F) : normalizedAbsValue F a ≤ 1 ↔ a ∈ 𝒪[F] := by
  rw [Valuation.mem_integer_iff]
  change WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_card_residueField F))
    (valueGroupWithZeroIsoInt F (valuation F a)) ≤ 1 ↔ _
  rw [WithZeroMulInt.toNNReal_le_one_iff (one_lt_card_residueField F),
    ← map_one (valueGroupWithZeroIsoInt F), map_le_map_iff]

variable {F} in
/-- `|a| = 1` exactly if the valuation of `a` is `1`. -/
theorem normalizedAbsValue_eq_one_iff (a : F) : normalizedAbsValue F a = 1 ↔ valuation F a = 1 := by
  change WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_card_residueField F))
    (valueGroupWithZeroIsoInt F (valuation F a)) = 1 ↔ _
  rw [WithZeroMulInt.toNNReal_eq_one_iff _ (ne_zero_of_lt (one_lt_card_residueField F))
    (one_lt_card_residueField F).ne']
  exact EmbeddingLike.map_eq_one_iff

variable {F} in
/-- The absolute values are powers of `q`: `|a| < 1` means `|a| ≤ q⁻¹`. -/
theorem normalizedAbsValue_lt_one_iff (a : F) :
    normalizedAbsValue F a < 1 ↔ normalizedAbsValue F a ≤ (Nat.card 𝓀[F] : ℝ≥0)⁻¹ := by
  have hq := one_lt_card_residueField F
  refine ⟨fun h => ?_, fun h => h.trans_lt (inv_lt_one_of_one_lt₀ hq)⟩
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero]; exact zero_le
  · obtain ⟨n, hn⟩ := exists_valuation_eq_exp (Units.mk0 a ha)
    rw [Units.val_mk0] at hn
    rw [normalizedAbsValue_eq_zpow hn] at h ⊢
    rw [← zpow_neg_one]
    have : n < 0 := (zpow_lt_one_iff_right₀ hq).1 h
    exact zpow_le_zpow_right₀ hq.le (by omega)

/-- The ring of integers of a non-archimedean local field is open. -/
theorem isOpen_integer : IsOpen (𝒪[F] : Set F) := (valuation F).isOpen_integer

/-- The ring of integers of a non-archimedean local field is compact. -/
theorem isCompact_integer : IsCompact (𝒪[F] : Set F) := isCompact_closedBall F 1

/-- An element of absolute value `1` carries the ring of integers onto itself. -/
theorem smul_integer_of_normalizedAbsValue_eq_one {u : Fˣ} (hu : normalizedAbsValue F (u : F) = 1) :
    u • (𝒪[F] : Set F) = 𝒪[F] := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, Units.smul_def, smul_eq_mul, SetLike.mem_coe,
    SetLike.mem_coe, ← normalizedAbsValue_le_one_iff', ← normalizedAbsValue_le_one_iff', map_mul,
    Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one, one_mul]

/-- The maximal ideal has index `q` in the ring of integers, so its Haar measure is `q⁻¹` times
that of the ring of integers. -/
theorem card_mul_measure_maximalIdeal [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {ϖ : Fˣ}
    (hϖ : valueGroupWithZeroIsoInt F (valuation F (ϖ : F)) = exp (-1)) :
    (Nat.card 𝓀[F] : ℝ≥0∞) * μ (ϖ • (𝒪[F] : Set F)) = μ 𝒪[F] := by
  have hemb : Topology.IsOpenEmbedding (𝒪[F].subtype.toAddMonoidHom : 𝒪[F] →+ F) :=
    (isOpen_integer F).isOpenEmbedding_subtypeVal
  have hν : (μ.comap (𝒪[F].subtype.toAddMonoidHom : 𝒪[F] →+ F)).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.comap μ (mH := inferInstance) hemb
  have hidx : (𝓂[F].toAddSubgroup).index = Nat.card 𝓀[F] := rfl
  have : (𝓂[F].toAddSubgroup).FiniteIndex := ⟨by rw [hidx]; exact Nat.card_pos.ne'⟩
  have himg : (𝒪[F].subtype.toAddMonoidHom : 𝒪[F] →+ F) '' (𝓂[F].toAddSubgroup : Set 𝒪[F]) =
      ϖ • (𝒪[F] : Set F) := by
    ext x
    have hx : x ∈ ϖ • (𝒪[F] : Set F) ↔ normalizedAbsValue F x < 1 := by
      rw [normalizedAbsValue_lt_one_iff, Set.mem_smul_set_iff_inv_smul_mem, Units.smul_def,
        smul_eq_mul, SetLike.mem_coe, ← normalizedAbsValue_le_one_iff', map_mul,
        Units.val_inv_eq_inv_val, map_inv₀, normalizedAbsValue_eq_zpow hϖ, zpow_neg_one, inv_inv,
        mul_comm, ← le_div_iff₀ (zero_lt_one.trans (one_lt_card_residueField F)), one_div]
    rw [hx]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine lt_of_le_of_ne ((normalizedAbsValue_le_one_iff' _).2 y.2) fun h1 => ?_
      refine (IsLocalRing.mem_maximalIdeal _).1 hy ((Valuation.integer.integers
        (valuation F)).isUnit_iff_valuation_eq_one.2 ?_)
      exact (normalizedAbsValue_eq_one_iff _).1 h1
    · intro h1
      refine ⟨⟨x, (normalizedAbsValue_le_one_iff' _).1 h1.le⟩, ?_, rfl⟩
      refine (IsLocalRing.mem_maximalIdeal _).2 fun hu => h1.ne ?_
      exact (normalizedAbsValue_eq_one_iff _).2 ((Valuation.integer.integers
        (valuation F)).isUnit_iff_valuation_eq_one.1 hu)
  have hopen : IsOpen (𝓂[F].toAddSubgroup : Set 𝒪[F]) := by
    rw [← Set.preimage_image_eq (𝓂[F].toAddSubgroup : Set 𝒪[F]) hemb.injective, himg]
    exact ((isOpen_integer F).smul ϖ).preimage hemb.continuous
  have key := AddSubgroup.index_mul_measure 𝓂[F].toAddSubgroup hopen.measurableSet
    (μ.comap (𝒪[F].subtype.toAddMonoidHom : 𝒪[F] →+ F))
  rw [hemb.measurableEmbedding.comap_apply, hemb.measurableEmbedding.comap_apply, himg, hidx,
    Set.image_univ] at key
  refine key.trans (congrArg μ ?_)
  exact Subtype.range_coe

/-- Multiplication by `a` scales the Haar measures of `F` by the normalised absolute value. -/
theorem distribHaarChar_eq_normalizedAbsValue (a : Fˣ) :
    distribHaarChar F a = normalizedAbsValue F (a : F) := by
  borelize F
  have h0 : (Measure.addHaar : Measure F) 𝒪[F] ≠ 0 :=
    ((isOpen_integer F).measure_pos _ ⟨0, zero_mem _⟩).ne'
  have h1 : (Measure.addHaar : Measure F) 𝒪[F] ≠ ∞ := (isCompact_integer F).measure_lt_top.ne
  obtain ⟨ϖ, hϖ⟩ := exists_uniformiser F
  obtain ⟨n, hn⟩ := exists_valuation_eq_exp a
  have hq : (Nat.card 𝓀[F] : ℝ≥0) ≠ 0 := (zero_lt_one.trans (one_lt_card_residueField F)).ne'
  have hϖ' : distribHaarChar F ϖ = normalizedAbsValue F (ϖ : F) := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul h0 h1 ?_
    rw [← card_mul_measure_maximalIdeal F Measure.addHaar hϖ, normalizedAbsValue_eq_zpow hϖ,
      zpow_neg_one, ENNReal.coe_inv hq, ENNReal.coe_natCast, ENNReal.inv_mul_cancel_left]
    · exact_mod_cast hq
    · exact ENNReal.natCast_ne_top _
  have hu : normalizedAbsValue F ((a * ϖ ^ n : Fˣ) : F) = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
      normalizedAbsValue_eq_zpow hn,
      normalizedAbsValue_eq_zpow hϖ, zpow_neg_one, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ hq)]
  have hu' : distribHaarChar F (a * ϖ ^ n) = 1 := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul h0 h1 ?_
    rw [smul_integer_of_normalizedAbsValue_eq_one F hu, ENNReal.coe_one, one_mul]
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, ← hϖ'] at hu
  rw [map_mul, map_zpow] at hu'
  exact mul_right_cancel₀ (zpow_ne_zero _ (distribHaarChar_pos (A := F) (g := ϖ)).ne')
    (hu'.trans hu.symm)

end ComplementaryLemmas.GLTwo
