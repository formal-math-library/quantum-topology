/-
Tests of Kosaki's index.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Duality
import Canon.Lemmas.FurtherNotions.KosakiIndex.Examples
import Canon.Lemmas.FurtherNotions.KosakiIndex.Multiplicative
import Canon.Lemmas.FurtherNotions.KosakiIndex.Scalar
import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.PimsnerPopaSum
import Canon.Lemmas.Subfactor.TraceExpectationNormal
import Canon.Lemmas.VonNeumann.MinimalIndex
import Canon.Lemmas.VonNeumann.TypeI
import Canon.Subfactor.Witnesses.SubgroupIndex

/-!
# Tests of Kosaki's index

The extended positive part of a von Neumann algebra `M` contains the bounded positive operators of
`M` and no others, diagonal operators with unbounded and infinite eigenvalues, and the closed
subspaces; for the scalars it is `[0, ∞]`.  Vector functionals and the trace are normal weights, and
the functional that vanishes only on the operators of finite rank is not.  A conditional expectation
is an operator-valued weight exactly if it is normal and faithful, and the operator-valued weights
to the scalars are the normal faithful semifinite weights.

The weight `E⁻¹` exists and is unique for every normal faithful conditional expectation `E`; it is
`x ↦ ∑ i, b i * x * star (b i)` for a finite quasi-basis `b`, the inverse of the identity is the
identity, and the inverse of `E⁻¹` is `E`.  For factors of every type the index is the index from
finite quasi-bases, and it is infinite exactly if there is no such basis.  It is `1` only for equal
factors and multiplicative.  It is `4` for the trace of the `2 × 2` matrices, `9/2` for another
state, infinite for the scalars in an infinite-dimensional von Neumann algebra, and Jones' index for
a subfactor of type `II₁`; every number in `[4, ∞]` is an index.
-/

namespace FurtherNotions.KosakiIndexTests

universe u

open kosakiIndex VonNeumannAlgebra Subfactor
open scoped ENNReal NNReal InnerProductSpace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A P N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-! ### The extended positive part -/

/-- A bounded positive operator is in the extended positive part of `M` exactly if it is in `M`. -/
theorem isExtendedPositive_iff_mem {x : H →L[ℂ] H} (h0 : 0 ≤ x) :
    IsExtendedPositive M (fun ξ => ENNReal.ofReal (x.reApplyInnerSelf ξ)) ↔ x ∈ M := by
  refine ⟨fun h => ?_, fun hx => isExtendedPositive_vectorWeight hx h0⟩
  rw [← M.commutant_commutant]
  refine mem_commutant_of_forall_unitary _ fun u hu huu => ?_
  have h1 : star u * x * u = x := by
    refine eq_of_reApplyInnerSelf_eq (star_left_conjugate_nonneg h0 u) h0 fun ξ => ?_
    have h2 := h.2.2.2 u hu huu ξ
    have h3 : ∀ y : H →L[ℂ] H, 0 ≤ y → ∀ η, 0 ≤ y.reApplyInnerSelf η := fun y hy =>
      ((ContinuousLinearMap.nonneg_iff_isPositive _).1 hy).2
    refine (ENNReal.ofReal_eq_ofReal_iff (h3 _ (star_left_conjugate_nonneg h0 u) ξ)
      (h3 x h0 ξ)).1 ?_
    exact (vectorWeight_conj u x ξ).trans h2
  rw [Commute, SemiconjBy]
  nth_rw 2 [← h1]
  rw [← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem huu, one_mul]

/-- **Unbounded operators.** Diagonal operators with eigenvalues in `[0, ∞]`. -/
theorem isExtendedPositive_diagonal {ι : Type*} (e : ι → H) (c : ι → ℝ≥0∞) :
    IsExtendedPositive (allOperators H) fun ξ => ∑' i, c i * ‖⟪e i, ξ⟫_ℂ‖ₑ ^ 2 := by
  refine isExtendedPositive_allOperators (fun a ξ => ?_) (fun ξ η => ?_)
    (lowerSemicontinuous_tsum fun i => LowerSemicontinuous.ennreal_const_mul ?_ (c i))
  · simp only [inner_smul_right, enorm_mul, mul_pow, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => mul_left_comm _ _ _
  · simp only [inner_add_right, inner_sub_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun i => ?_
    rw [← mul_add, enorm_add_sq_add_enorm_sub_sq]
    ring
  · exact Continuous.lowerSemicontinuous (by fun_prop)

/-- **Operators on subspaces.** The forms with values `0` and `∞` are the closed subspaces. -/
theorem isExtendedPositive_indicator_iff (K : Submodule ℂ H) :
    IsExtendedPositive (allOperators H) ((K : Set H)ᶜ.indicator fun _ => ⊤) ↔
      IsClosed (K : Set H) := by
  have h0 : ∀ ξ : H, ξ ∈ K → (K : Set H)ᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) ξ = 0 := fun ξ h =>
    Set.indicator_of_notMem (not_not.2 h) _
  have h1 : ∀ ξ : H, ξ ∉ K → (K : Set H)ᶜ.indicator (fun _ => (⊤ : ℝ≥0∞)) ξ = ⊤ := fun ξ h =>
    Set.indicator_of_mem h _
  refine ⟨fun h => ?_, fun h => isExtendedPositive_allOperators (fun c ξ => ?_) (fun ξ η => ?_) ?_⟩
  · convert h.2.2.1.isClosed_preimage 0 using 1
    ext ξ
    by_cases hξ : ξ ∈ K
    · simp [hξ]
    · simp [hξ]
  · rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, h0 _ K.zero_mem]
      simp
    by_cases hξ : ξ ∈ K
    · rw [h0 _ hξ, h0 _ (K.smul_mem c hξ), mul_zero]
    · rw [h1 _ hξ, h1 _ fun h' => hξ ((K.smul_mem_iff hc).1 h'), ENNReal.mul_top]
      simpa using hc
  · by_cases hξ : ξ ∈ K
    · by_cases hη : η ∈ K
      · rw [h0 _ hξ, h0 _ hη, h0 _ (K.add_mem hξ hη), h0 _ (K.sub_mem hξ hη)]
        simp
      · rw [h1 _ hη, h1 _ fun h' => hη ((K.add_mem_iff_right hξ).1 h')]
        simp
    · rw [h1 _ hξ]
      by_cases h2 : ξ + η ∈ K
      · rw [h1 (ξ - η) fun h3 => hξ ?_]
        · simp
        have h4 := K.smul_mem (2⁻¹ : ℂ) (K.add_mem h2 h3)
        rwa [show (2⁻¹ : ℂ) • (ξ + η + (ξ - η)) = ξ by module] at h4
      · rw [h1 _ h2]
        simp
  · exact h.isOpen_compl.lowerSemicontinuous_indicator bot_le

/-- The extended positive part of the scalars is `[0, ∞]`. -/
theorem isExtendedPositive_scalarOperators_iff {q : H → ℝ≥0∞} :
    IsExtendedPositive (scalarOperators H) q ↔ ∃ r : ℝ≥0∞, ∀ ξ, q ξ = r * ‖ξ‖ₑ ^ 2 := by
  refine ⟨fun h => h.exists_eq_mul_enorm_sq isFactorB_scalarOperators ?_, fun ⟨r, hr⟩ => ?_⟩
  · rw [commutant_scalarOperators]
    exact isExtendedPositive_allOperators h.1 h.2.1 h.2.2.1
  · rw [funext hr]
    simpa only [vectorWeight_one] using
      (isExtendedPositive_vectorWeight (one_mem (scalarOperators H)) zero_le_one).const_mul r

/-- The norm is not a quadratic form. -/
theorem not_isExtendedPositive_enorm [Nontrivial H] :
    ¬ IsExtendedPositive M fun ξ : H => ‖ξ‖ₑ := by
  intro h
  obtain ⟨ξ, hξ⟩ := exists_norm_eq H zero_le_one
  have h1 := h.1 2 ξ
  have h2 : ‖ξ‖ₑ = 1 := by rw [← ofReal_norm, hξ, ENNReal.ofReal_one]
  have h3 : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm]; simp
  simp only [enorm_smul, h2, h3, mul_one] at h1
  norm_num at h1

/-! ### Weights -/

/-- Sums of vector functionals, such as the trace of all operators, are normal weights. -/
theorem isNormalWeight_tsum {ι : Type*} (M : VonNeumannAlgebra H) (e : ι → H) :
    IsNormalWeight M fun x => ∑' i, ENNReal.ofReal (x.reApplyInnerSelf (e i)) :=
  IsNormalWeight.tsum fun i => isNormalWeight_vectorWeight M (e i)

/-- Only the values at the positive elements of `M` count. -/
theorem isNormalWeight_congr {φ ψ : (H →L[ℂ] H) → ℝ≥0∞} (hφ : IsNormalWeight M φ)
    (h : ∀ x ∈ M, 0 ≤ x → φ x = ψ x) : IsNormalWeight M ψ :=
  hφ.congr h

/-- The functional that is `0` at the operators of finite rank and `∞` at all others is additive
and homogeneous, but not normal. -/
theorem isNormalWeight_finiteRank_iff :
    IsNormalWeight (allOperators H)
      (Set.indicator {x | ¬ FiniteDimensional ℂ x.range} fun _ => ⊤) ↔ FiniteDimensional ℂ H := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hH
    have h1 := h.map_isLUB (fun x _ => mem_allOperators x) ?_ ?_ ?_
      isLUB_starProjection_finiteDimensional
    · rw [Set.indicator_of_mem] at h1
      · refine ENNReal.top_ne_zero (h1.trans ?_)
        simp only [ENNReal.iSup_eq_zero]
        rintro _ ⟨K, hK, rfl⟩
        refine Set.indicator_of_notMem (not_not.2 ?_) _
        rw [Submodule.range_starProjection]
        exact hK
      · intro h2
        have h3 : (1 : H →L[ℂ] H).range = ⊤ := LinearMap.range_id
        rw [h3] at h2
        exact hH (Module.Finite.equiv Submodule.topEquiv)
    · rintro _ ⟨K, hK, rfl⟩
      exact isStarProjection_starProjection.nonneg
    · exact ⟨_, ⊥, inferInstance, rfl⟩
    · rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩
      exact ⟨_, ⟨K ⊔ L, inferInstance, rfl⟩,
        Submodule.starProjection_le_starProjection_iff.2 le_sup_left,
        Submodule.starProjection_le_starProjection_iff.2 le_sup_right⟩
  · refine (IsNormalWeight.tsum (ι := Empty) (φ := fun i => i.elim) fun i => i.elim).congr
      fun x _ _ => ?_
    rw [Set.indicator_of_notMem (not_not.2 (inferInstanceAs (FiniteDimensional ℂ x.range)))]
    simp

/-! ### Operator-valued weights -/

/-- **Conditional expectations.** An expectation of `P` onto `A` is an operator-valued weight
exactly if it is normal and faithful. -/
theorem isOperatorValuedWeight_expectation_iff (hE : IsExpectation A P E) :
    IsOperatorValuedWeight A P (fun x ξ => ENNReal.ofReal ((E x).reApplyInnerSelf ξ)) ↔
      IsNormalOn P E ∧ IsFaithfulOn P E := by
  refine ⟨fun h => ⟨fun s hs hne hdir x hx => ?_, fun x hx h0 => ?_⟩, fun h =>
    isOperatorValuedWeight_expectation hE h.1 h.2⟩
  · obtain ⟨y₀, hy₀⟩ := hne
    have hxP : x ∈ P := mem_of_isLUB P hs ⟨y₀, hy₀⟩ hdir hx
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact expectation_le_expectation hE (hs hy) hxP (hx.1 hy)
    · have h1 := fun ξ => (h.2.2.1 ξ).map_isLUB (s := {z | ∃ y ∈ s, y₀ ≤ y ∧ z = y - y₀})
        (x := x - y₀) ?_ ?_ ?_ ?_ ?_
      · have h2 : E (x - y₀) ≤ b - E y₀ := by
          refine le_of_forall_vectorWeight_le (hE.map_nonneg (sub_mem hxP (hs hy₀))
            (sub_nonneg.2 (hx.1 hy₀))) (sub_nonneg.2 (hb ⟨y₀, hy₀, rfl⟩)) fun ξ =>
              (h1 ξ).trans_le (iSup₂_le ?_)
          rintro _ ⟨y, hy, hyy, rfl⟩
          refine (isNormalWeight_vectorWeight (allOperators H) ξ).mono (mem_allOperators _)
            (mem_allOperators _) (hE.map_nonneg (sub_mem (hs hy) (hs hy₀)) (sub_nonneg.2 hyy)) ?_
          rw [hE.map_sub (hs hy) (hs hy₀)]
          exact sub_le_sub_right (hb ⟨y, hy, rfl⟩) _
        rwa [hE.map_sub hxP (hs hy₀), sub_le_sub_iff_right] at h2
      · rintro _ ⟨y, hy, -, rfl⟩
        exact sub_mem (hs hy) (hs hy₀)
      · rintro _ ⟨y, -, hyy, rfl⟩
        exact sub_nonneg.2 hyy
      · exact ⟨_, y₀, hy₀, le_rfl, rfl⟩
      · rintro _ ⟨y, hy, hyy, rfl⟩ _ ⟨z, hz, -, rfl⟩
        obtain ⟨w, hw, hyw, hzw⟩ := hdir y hy z hz
        exact ⟨_, ⟨w, hw, hyy.trans hyw, rfl⟩, sub_le_sub_right hyw _, sub_le_sub_right hzw _⟩
      · refine ⟨?_, fun c hc => ?_⟩
        · rintro _ ⟨y, hy, -, rfl⟩
          exact sub_le_sub_right (hx.1 hy) _
        · refine sub_le_iff_le_add.2 (hx.2 fun y hy => ?_)
          obtain ⟨w, hw, hyw, hyw₀⟩ := hdir y hy y₀ hy₀
          exact hyw.trans (sub_le_iff_le_add.1 (hc ⟨w, hw, hyw₀, rfl⟩))
  · refine CStarRing.star_mul_self_eq_zero_iff x |>.1 <|
      h.2.2.2.2.1 (star x * x) (mul_mem (star_mem hx) hx) (star_mul_self_nonneg x) ?_
    funext ξ
    simp [h0, ContinuousLinearMap.reApplyInnerSelf_apply]

/-- **Weights.** The operator-valued weights to the scalars are the normal faithful semifinite
weights. -/
theorem isOperatorValuedWeight_scalarOperators_iff [Nontrivial H] {φ : (H →L[ℂ] H) → ℝ≥0∞} :
    IsOperatorValuedWeight (scalarOperators H) P (fun x ξ => φ x * ‖ξ‖ₑ ^ 2) ↔
      IsNormalWeight P φ ∧ (∀ x ∈ P, 0 ≤ x → φ x = 0 → x = 0) ∧
        ∀ ξ : H, (∀ x ∈ P, φ (star x * x) ≠ ⊤ → x ξ = 0) → ξ = 0 := by
  obtain ⟨ζ, hζ⟩ := exists_norm_eq H zero_le_one
  have hζ' : ‖ζ‖ₑ = 1 := by rw [← ofReal_norm, hζ, ENNReal.ofReal_one]
  have hle : scalarOperators H ≤ P := fun x hx => by
    obtain ⟨c, rfl⟩ := mem_scalarOperators.1 hx
    exact Subfactor.smul_mem_vonNeumann P c (one_mem P)
  have hfin : ∀ x : H →L[ℂ] H, (∃ r : ℝ≥0, ∀ η : H, φ (star x * x) * ‖η‖ₑ ^ 2 ≤ r * ‖η‖ₑ ^ 2) ↔
      φ (star x * x) ≠ ⊤ := fun x => by
    refine ⟨fun ⟨r, hr⟩ => ne_top_of_le_ne_top ENNReal.coe_ne_top (b := r) ?_, fun h =>
      ⟨(φ (star x * x)).toNNReal, fun η => by rw [ENNReal.coe_toNNReal h]⟩⟩
    simpa [hζ'] using hr ζ
  refine ⟨fun h => ⟨?_, fun x hx h0 h1 => ?_, ?_⟩, fun h => ⟨hle, fun x _ _ => ?_, fun ξ => ?_,
    fun a ha x hx h0 ξ => ?_, fun x hx h0 h1 => ?_, ?_⟩⟩
  · simpa [hζ'] using h.2.2.1 ζ
  · refine h.2.2.2.2.1 x hx h0 ?_
    simp [h1]
    rfl
  · simpa only [hfin] using h.2.2.2.2.2
  · simpa only [vectorWeight_one] using
      (isExtendedPositive_vectorWeight (one_mem (scalarOperators H)) zero_le_one).const_mul _
  · exact h.1.mul_const _
  · obtain ⟨c, rfl⟩ := mem_scalarOperators.1 ha
    have h2 : star (c • (1 : H →L[ℂ] H)) * x * c • 1 = ((‖c‖₊ ^ 2 : ℝ≥0) : ℂ) • x := by
      rw [star_smul, star_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
        mul_comm, Complex.star_def, Complex.conj_mul']
      norm_cast
    beta_reduce
    rw [h2, h.1.map_smul _ hx h0, smul_apply, one_apply_eq_self, enorm_smul]
    push_cast
    rw [← enorm_eq_nnnorm]
    ring
  · refine h.2.1 x hx h0 ?_
    simpa [hζ'] using congrFun h1 ζ
  · simpa only [hfin] using h.2.2

/-- **The trace** of all operators is an operator-valued weight to the scalars. -/
theorem isOperatorValuedWeight_trace {ι : Type*} (e : HilbertBasis ι ℂ H) :
    IsOperatorValuedWeight (scalarOperators H) (allOperators H)
      fun x ξ => (∑' i, ENNReal.ofReal (x.reApplyInnerSelf (e i))) * ‖ξ‖ₑ ^ 2 :=
  FurtherNotions.kosakiIndex.isOperatorValuedWeight_trace e

/-- The trace does not commute with the multiplication by operators that are not scalars. -/
theorem not_isOperatorValuedWeight_trace {ι : Type*} (e : HilbertBasis ι ℂ H) {i j : ι}
    (hij : i ≠ j) : ¬ IsOperatorValuedWeight (allOperators H) (allOperators H)
      fun x ξ => (∑' i, ENNReal.ofReal (x.reApplyInnerSelf (e i))) * ‖ξ‖ₑ ^ 2 := by
  intro h
  set p := InnerProductSpace.rankOne ℂ (e i) (e i)
  have hp : IsStarProjection p :=
    InnerProductSpace.isStarProjection_rankOne_self (e.orthonormal.1 i)
  have h1 := h.2.2.2.1 p (mem_allOperators _) p (mem_allOperators _) hp.nonneg (e j)
  have h2 : p (e j) = 0 := by
    rw [InnerProductSpace.rankOne_apply, e.orthonormal.2 hij, zero_smul]
  have h3 : ‖e j‖ₑ = 1 := by rw [← ofReal_norm, e.orthonormal.1 j, ENNReal.ofReal_one]
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq] at h1
  simp only [h2, h3, enorm_zero, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, ENNReal.tsum_eq_zero] at h1
  have h4 : p (e i) = e i := by
    rw [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
    simp
  have h5 := h1 i
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, h4, inner_self_eq_norm_sq, e.orthonormal.1 i,
    one_pow, ENNReal.ofReal_one] at h5
  exact one_ne_zero h5

/-! ### The operators of Connes -/

/-- For the scalars the operator is `φ(1)⁻¹ |ξ⟩⟨ξ|`. -/
theorem spatialForm_scalarOperators {φ : (H →L[ℂ] H) → ℝ≥0∞}
    (hφ : IsNormalWeight (scalarOperators H) φ) (ξ η : H) :
    spatialForm (scalarOperators H) φ ξ η = (φ 1)⁻¹ * ‖⟪η, ξ⟫_ℂ‖ₑ ^ 2 := by
  have h : ∀ c : ℂ, φ (star (c • (1 : H →L[ℂ] H)) * c • 1) = ‖c‖ₑ ^ 2 * φ 1 := fun c => by
    have h2 : star (c • (1 : H →L[ℂ] H)) * c • 1 = ((‖c‖₊ ^ 2 : ℝ≥0) : ℂ) • (1 : H →L[ℂ] H) := by
      rw [star_smul, star_one, smul_mul_assoc, one_mul, smul_smul, Complex.star_def,
        Complex.conj_mul']
      norm_cast
    rw [h2, hφ.map_smul _ (one_mem _) zero_le_one, ENNReal.coe_pow, enorm_eq_nnnorm]
  refine le_antisymm (iSup₂_le fun x hx => iSup_le fun h1 => ?_)
    (ENNReal.mul_le_of_forall_lt fun s hs r hr => ?_)
  · obtain ⟨c, rfl⟩ := mem_scalarOperators.1 hx
    rw [h] at h1
    rw [smul_apply, one_apply_eq_self, inner_smul_right, enorm_mul, mul_pow]
    exact mul_le_mul_left (ENNReal.le_inv_iff_mul_le.2 h1) _
  · have hs' : s ≠ ⊤ := hs.ne_top
    have h1 : ‖((√s.toReal : ℝ) : ℂ)‖ₑ ^ 2 = s := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hs']
    refine le_iSup₂_of_le (((√s.toReal : ℝ) : ℂ) • (1 : H →L[ℂ] H))
      (mem_scalarOperators.2 ⟨_, rfl⟩) (le_iSup_of_le ?_ ?_)
    · rw [h, h1]
      exact ENNReal.le_inv_iff_mul_le.1 hs.le
    · rw [smul_apply, one_apply_eq_self, inner_smul_right, enorm_mul, mul_pow, h1]
      exact mul_le_mul_right hr.le s

/-- For the trace of all operators the operator is `‖ξ‖² • 1`. -/
theorem spatialForm_trace {ι : Type*} (e : HilbertBasis ι ℂ H) (ξ η : H) :
    spatialForm (allOperators H) (fun x => ∑' i, ENNReal.ofReal (x.reApplyInnerSelf (e i))) ξ η =
      ‖ξ‖ₑ ^ 2 * ‖η‖ₑ ^ 2 := by
  have htr : ∀ x : H →L[ℂ] H, ∑' i, ENNReal.ofReal ((star x * x).reApplyInnerSelf (e i)) =
      ∑' i, ‖x (e i)‖ₑ ^ 2 := fun x => tsum_congr fun i => vectorWeight_star_mul_self _ x
  have hsum : ∀ v : H, ∑' i, ‖⟪v, e i⟫_ℂ‖ₑ ^ 2 = ‖v‖ₑ ^ 2 := fun v => by
    have h1 := (e.hasSum_inner_mul_inner v v).mapL Complex.reCLM
    have h2 : ∀ i, Complex.reCLM (⟪v, e i⟫_ℂ * ⟪e i, v⟫_ℂ) = ‖⟪v, e i⟫_ℂ‖ ^ 2 := fun i => by
      rw [← inner_conj_symm (e i) v, Complex.mul_conj']
      norm_cast
    simp only [h2] at h1
    have h3 : Complex.reCLM ⟪v, v⟫_ℂ = ‖v‖ ^ 2 := (inner_self_eq_norm_sq (𝕜 := ℂ) v)
    rw [h3] at h1
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h1.summable, h1.tsum_eq]
  refine le_antisymm (iSup₂_le fun x _ => iSup_le fun h1 => ?_) ?_
  · replace h1 : ∑' i, ‖x (e i)‖ₑ ^ 2 ≤ 1 := (htr x).ge.trans h1
    have h2 : ‖star x η‖ₑ ^ 2 ≤ ‖η‖ₑ ^ 2 := by
      rw [← hsum]
      calc ∑' i, ‖⟪star x η, e i⟫_ℂ‖ₑ ^ 2 ≤ ∑' i, ‖η‖ₑ ^ 2 * ‖x (e i)‖ₑ ^ 2 :=
            ENNReal.tsum_le_tsum fun i => by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
                ← mul_pow]
              exact pow_le_pow_left' (enorm_inner_le _ _) 2
        _ ≤ ‖η‖ₑ ^ 2 := by
              rw [ENNReal.tsum_mul_left]
              exact mul_le_of_le_one_right' h1
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    refine (pow_le_pow_left' (enorm_inner_le _ _) 2).trans ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul_right h2 _
  · rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    rcases eq_or_ne η 0 with rfl | hη
    · simp
    have hself : ∀ v : H, ‖⟪v, v⟫_ℂ‖ₑ = ‖v‖ₑ ^ 2 := fun v => by
      rw [inner_self_eq_norm_sq_to_K, enorm_pow, ← ofReal_norm, ← ofReal_norm]
      simp
    set t : ℂ := (((‖ξ‖ * ‖η‖)⁻¹ : ℝ) : ℂ)
    have ht : ‖t‖ₑ * (‖ξ‖ₑ * ‖η‖ₑ) = 1 := by
      have h0 : 0 < ‖ξ‖ * ‖η‖ := mul_pos (norm_pos_iff.2 hξ) (norm_pos_iff.2 hη)
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (norm_nonneg _), Complex.norm_real, norm_inv,
        Real.norm_of_nonneg h0.le, inv_mul_cancel₀ h0.ne', ENNReal.ofReal_one]
    refine le_iSup₂_of_le (t • InnerProductSpace.rankOne ℂ η ξ) (mem_allOperators _)
      (le_iSup_of_le ?_ ?_)
    · refine (htr _).trans_le ?_
      simp only [smul_apply, InnerProductSpace.rankOne_apply, enorm_smul, mul_pow]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hsum, ← mul_pow, ← mul_pow, ht, one_pow]
    · rw [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right,
        enorm_mul, enorm_mul, hself, hself, ← mul_pow]
      refine (congrArg (· ^ 2) ?_).le
      rw [sq, ← mul_assoc, ht, one_mul]

/-- For the functional of a cyclic vector `η` the operator at `η` is `1`. -/
theorem spatialForm_of_dense {η : H} (h : Dense {ξ | ∃ x ∈ M, x η = ξ}) (ζ : H) :
    spatialForm M (fun x => ENNReal.ofReal (x.reApplyInnerSelf η)) η ζ = ‖ζ‖ₑ ^ 2 := by
  have h1 := spatialForm_vectorWeight (N := M) η (one_mem _) ζ
  have h2 : cyclicProjection M η = 1 := by
    refine ContinuousLinearMap.ext_on (h.mono Submodule.subset_span) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact cyclicProjection_apply hx η
  rw [h2, star_one, one_mul, one_mul, one_apply_eq_self] at h1
  exact h1.symm.trans (vectorWeight_one ζ)

/-! ### The operator-valued weight `E⁻¹` -/

/-- **Existence** of `E⁻¹` for every normal faithful conditional expectation. -/
theorem exists_isInverseWeight (hE : IsExpectation N M E) (hn : IsNormalOn M E)
    (hf : IsFaithfulOn M E) : ∃ T, IsInverseWeight N M E T :=
  ⟨_, isInverseWeight_inverseWeight hE hn hf⟩

/-- **Uniqueness** of `E⁻¹` on the positive elements of the commutant of `N`. -/
theorem isInverseWeight_iff {S T : (H →L[ℂ] H) → H → ℝ≥0∞} (hT : IsInverseWeight N M E T) :
    IsInverseWeight N M E S ↔ ∀ x ∈ N.commutant, 0 ≤ x → S x = T x := by
  refine ⟨fun hS x hx h0 => (hS.eq_inverseWeight hx h0).trans (hT.eq_inverseWeight hx h0).symm,
    fun h => ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1.congr fun x hx h0 => (h x hx h0).symm,
      fun φ hφ ξ a ha h0 h1 => (h a ha h0).trans (hT.2.2.2.2 φ hφ ξ a ha h0 h1)⟩⟩

/-- For a finite quasi-basis `b` of Watatani, `E⁻¹ x` is `∑ i, b i * x * star (b i)`. -/
theorem isInverseWeight_apply_of_isQuasiBasis {T : (H →L[ℂ] H) → H → ℝ≥0∞}
    (hT : IsInverseWeight N M E T) {n : ℕ} {b : Fin n → H →L[ℂ] H} (hb : IsQuasiBasis M E b)
    {x : H →L[ℂ] H} (hx : x ∈ N.commutant) (h0 : 0 ≤ x) (ξ : H) :
    T x ξ = ENNReal.ofReal ((∑ i, b i * x * star (b i)).reApplyInnerSelf ξ) := by
  rw [hT.eq_inverseWeight hx h0, inverseWeight_eq_rowForm hT.1 hb hx h0,
    reApplyInnerSelf_sum_mul_mul_star]

/-- The inverse of the identity is the identity. -/
theorem isInverseWeight_id (M : VonNeumannAlgebra H) :
    IsInverseWeight M M id fun x ξ => ENNReal.ofReal (x.reApplyInnerSelf ξ) := by
  have hE : IsExpectation M M id := ⟨le_rfl, fun _ hx => hx, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ h => h, fun _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  have hn : IsNormalOn M id := fun s _ _ _ x hx => by rwa [Set.image_id]
  have hf : IsFaithfulOn M id := fun x _ h => (CStarRing.star_mul_self_eq_zero_iff x).1 h
  refine (isInverseWeight_iff (isInverseWeight_inverseWeight hE hn hf)).2 fun x hx h0 => ?_
  funext ξ
  rw [inverseWeight_eq_rowForm hE (b := fun _ : Unit => 1) ⟨fun _ => one_mem M, fun y _ => by simp⟩
    hx h0]
  exact vectorWeight_eq ξ x

/-- **Duality.** With the commutants in place of the algebras, `E` is the inverse of `E⁻¹`. -/
theorem isInverseWeight_duality {T : (H →L[ℂ] H) → H → ℝ≥0∞} (hT : IsInverseWeight N M E T)
    {ζ ξ : H} {a : H →L[ℂ] H} (h0 : 0 ≤ a)
    (h : ∀ η, ENNReal.ofReal (a.reApplyInnerSelf η) =
      spatialForm M.commutant (fun y => ENNReal.ofReal (y.reApplyInnerSelf ζ)) ξ η) (η : H) :
    ENNReal.ofReal ((E a).reApplyInnerSelf η) = spatialForm N.commutant (fun y => T y ζ) ξ η :=
  hT.map_eq_spatialForm h0 h η

/-- The state with eigenvalues `w j` on the matrices: `E⁻¹ x` is `∑ j, (w j)⁻¹ ⟪e j, x (e j)⟫`. -/
theorem isInverseWeight_weightedFunctional {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {T : (H →L[ℂ] H) → H → ℝ≥0∞}
    (hT : IsInverseWeight (scalarOperators H) (allOperators H)
      (scalarExpectation (weightedFunctional w e)) T) {x : H →L[ℂ] H} (h0 : 0 ≤ x) (ξ : H) :
    T x ξ = ENNReal.ofReal (∑ j, (w j)⁻¹ * x.reApplyInnerSelf (e j)) * ‖ξ‖ₑ ^ 2 := by
  have hx : x ∈ (scalarOperators H).commutant := by
    rw [commutant_scalarOperators]
    exact mem_allOperators x
  rw [hT.eq_inverseWeight hx h0, inverseWeight_eq_rowForm hT.1 (isQuasiBasis_scaledUnit hw e) hx h0]
  have h1 : rowForm (scaledUnit w e) x ξ =
      (∑ j, (w j)⁻¹ * x.reApplyInnerSelf (e j)) * ‖ξ‖ ^ 2 := by
    have h2 : ∀ p : ι × ι, x.reApplyInnerSelf (star (scaledUnit w e p) ξ) =
        (w p.2)⁻¹ * x.reApplyInnerSelf (e p.2) * ‖⟪e p.1, ξ⟫_ℂ‖ ^ 2 := fun p => by
      rw [star_scaledUnit, smul_apply, InnerProductSpace.rankOne_apply,
        ContinuousLinearMap.reApplyInnerSelf_smul, ContinuousLinearMap.reApplyInnerSelf_smul,
        Complex.norm_real, norm_inv, inv_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hw _).le]
      ring
    rw [rowForm, Finset.sum_congr rfl fun p _ => h2 p, Fintype.sum_prod_type_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [← Finset.mul_sum, e.sum_sq_norm_inner_right]
  rw [h1, ENNReal.ofReal_mul' (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### The index -/

/-- For factors the operator `E⁻¹ 1` is the index. -/
theorem isInverseWeight_apply_one [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    {T : (H →L[ℂ] H) → H → ℝ≥0∞} (hT : IsInverseWeight N M E T) (ξ : H) :
    T 1 ξ = kosakiIndex N M E * ‖ξ‖ₑ ^ 2 :=
  hT.apply_one hN hM ξ

/-- The index is at least `1`. -/
theorem one_le (N M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) :
    1 ≤ kosakiIndex N M E :=
  one_le_kosakiIndex N M E

/-- The index of the identity is `1`. -/
theorem kosakiIndex_id [Nontrivial H] (hM : M.IsFactorB) : kosakiIndex M M id = 1 :=
  le_antisymm (sInf_le ⟨inferInstance, hM, hM, _, isInverseWeight_id M, fun ξ => by
    rw [one_mul]
    exact vectorWeight_one ξ⟩) (one_le_kosakiIndex M M id)

/-- **The index from finite bases.** For factors of every type Kosaki's index is the index computed
from a finite quasi-basis. -/
theorem kosakiIndex_eq [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hE : IsExpectation N M E) (hn : IsNormalOn M E) (hf : IsFaithfulOn M E) :
    kosakiIndex N M E = Subfactor.kosakiIndex N M E :=
  kosakiIndex_eq_kosakiIndex hN hM hE hn hf

/-- For factors of every type the index is infinite exactly if there is no finite quasi-basis. -/
theorem kosakiIndex_eq_top_iff [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hE : IsExpectation N M E) (hn : IsNormalOn M E) (hf : IsFaithfulOn M E) :
    kosakiIndex N M E = ⊤ ↔ ¬ ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H), IsQuasiBasis M E b := by
  refine ⟨fun h ⟨n, b, hb⟩ => ?_, fun h => by_contra fun h' => h ?_⟩
  · obtain ⟨r, hr⟩ := exists_sum_mul_star_eq_smul hM hE hb
    exact ENNReal.coe_ne_top ((kosakiIndex_eq_of_isQuasiBasis hN hM hE hn hf hb hr).symm.trans h)
  · exact exists_isQuasiBasis_of_kosakiIndex_ne_top h'

/-- **Matrices.** The index of the expectation of all operators onto the scalars given by the state
with eigenvalues `w j` is `∑ j, (w j)⁻¹`. -/
theorem kosakiIndex_weightedFunctional {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : OrthonormalBasis ι ℂ H) {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) :
    kosakiIndex (scalarOperators H) (allOperators H) (scalarExpectation (weightedFunctional w e)) =
      ENNReal.ofReal (∑ j, (w j)⁻¹) := by
  have hH : Nontrivial H := ⟨⟨e (Classical.arbitrary ι), 0, e.orthonormal.ne_zero _⟩⟩
  have hE := isExpectation_scalarExpectation_weightedFunctional (fun i => (hw i).le) hw1 e
  refine kosakiIndex_eq_of_isQuasiBasis isFactorB_scalarOperators isFactor_allOperators hE
    (fun s _ hne hdir x hx => isLUB_scalarExpectation_weightedFunctional (fun i => (hw i).le) e
      hne hdir hx) ?_ (isQuasiBasis_scaledUnit hw e) ?_
  · exact (isQuasiBasis_scaledUnit hw e).isFaithfulOn hE (sum_scaledUnit_mul_star hw e)
      (Finset.sum_pos (fun j _ => inv_pos.2 (hw j)) Finset.univ_nonempty)
  · rw [sum_scaledUnit_mul_star hw e]
    congr 1
    exact congrArg _ (Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => (inv_pos.2 (hw j)).le)).symm

/-- Two examples on the plane: the normalised trace has index `4`, the state with eigenvalues `1/3`
and `2/3` has index `9/2`. -/
theorem kosakiIndex_fin_two :
    kosakiIndex (scalarOperators (EuclideanSpace ℂ (Fin 2))) (allOperators _) (scalarExpectation
      (weightedFunctional (fun _ => 1 / 2) (EuclideanSpace.basisFun (Fin 2) ℂ))) = 4 ∧
    kosakiIndex (scalarOperators (EuclideanSpace ℂ (Fin 2))) (allOperators _) (scalarExpectation
      (weightedFunctional ![1 / 3, 2 / 3] (EuclideanSpace.basisFun (Fin 2) ℂ))) = 9 / 2 := by
  rw [kosakiIndex_weightedFunctional _ (fun _ => by norm_num) (by simp),
    kosakiIndex_weightedFunctional _ (fun i => by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_two]; norm_num)]
  refine ⟨by norm_num, ?_⟩
  rw [show ∑ j, (![1 / 3, 2 / 3] j : ℝ)⁻¹ = 9 / 2 by simp [Fin.sum_univ_two]; norm_num,
    ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

/-- The value is `∞` by default unless `E` is a normal faithful conditional expectation of a factor
`M` onto a factor `N`. -/
theorem kosakiIndex_eq_top_of_not (h : ¬ (N.IsFactorB ∧ M.IsFactorB ∧ IsExpectation N M E ∧
    IsNormalOn M E ∧ IsFaithfulOn M E)) : kosakiIndex N M E = ⊤ :=
  sInf_eq_top.2 fun _ ⟨_, hN, hM, _, hT, _⟩ => (h ⟨hN, hM, hT.1, hT.2.1, hT.2.2.1⟩).elim

/-- The scalars have index `∞` in a von Neumann algebra of infinite dimension. -/
theorem kosakiIndex_scalarOperators_eq_top (hM : ¬ FiniteDimensional ℂ M.toStarSubalgebra)
    (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : kosakiIndex (scalarOperators H) M E = ⊤ := by
  by_contra h
  obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_kosakiIndex_ne_top h
  have hE := (not_not.1 fun h' => h (kosakiIndex_eq_top_of_not h')).2.2.1
  choose c hc using fun (i : Fin n) (x : M.toStarSubalgebra) =>
    mem_scalarOperators.1 (hE.map_mem (mul_mem (star_mem (hb.mem i)) x.2))
  have h1 : ⊤ ≤ Submodule.span ℂ
      (Set.range fun i => (⟨b i, hb.mem i⟩ : M.toStarSubalgebra)) := fun x _ => by
    rw [show x = ∑ i, c i x • (⟨b i, hb.mem i⟩ : M.toStarSubalgebra) from Subtype.ext <| by
      rw [← hb.expansion x.2]
      simp [hc]]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact hM (Module.finite_def.2 (top_le_iff.1 h1 ▸ Submodule.fg_span (Set.finite_range _)))

open GroupVonNeumann in
/-- **Values.** Every number in `[4, ∞]` is the index of a normal faithful conditional expectation
between factors. -/
theorem exists_kosakiIndex_eq {t : ℝ≥0∞} (ht : 4 ≤ t) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)), N.IsFactorB ∧ M.IsFactorB ∧
      IsExpectation N M E ∧ IsNormalOn M E ∧ IsFaithfulOn M E ∧ kosakiIndex N M E = t := by
  by_cases h : t = ⊤
  · obtain ⟨-, hM, -⟩ := jonesIndex_groupVN_posAffine
    have hle : scalarOperators _ ≤ groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)) := fun x hx => by
      obtain ⟨c, rfl⟩ := mem_scalarOperators.1 hx
      exact smul_mem_vonNeumann _ c (one_mem _)
    have hτ := isTrace_groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))
    exact ⟨_, _, _, _, _, _, _, isFactorB_scalarOperators, hM.1,
      hτ.isExpectation_traceExpectation hle, hτ.isNormalOn_traceExpectation hle,
      hτ.isFaithfulOn_traceExpectation hle,
      (kosakiIndex_scalarOperators_eq_top hM.2.1 _).trans h.symm⟩
  · lift t to ℝ≥0 using h
    have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
    set s := √(1 - 4 / (t : ℝ))
    have hs : s ^ 2 = 1 - 4 / (t : ℝ) :=
      Real.sq_sqrt (sub_nonneg.2 ((div_le_one (by linarith)).2 ht'))
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs1 : s < 1 := by
      have : 0 < 4 / (t : ℝ) := by positivity
      nlinarith
    have hw : ∀ i : Fin 2, 0 < ![(1 - s) / 2, (1 + s) / 2] i := fun i => by
      fin_cases i <;> simp <;> linarith
    have hw1 : ∑ i, ![(1 - s) / 2, (1 + s) / 2] i = 1 := by
      simp [Fin.sum_univ_two]
      ring
    set e := EuclideanSpace.basisFun (Fin 2) ℂ
    have hE := isExpectation_scalarExpectation_weightedFunctional (fun i => (hw i).le) hw1 e
    refine ⟨_, _, _, _, _, _, _, isFactorB_scalarOperators, isFactor_allOperators, hE,
      fun u _ hne hdir x hx => isLUB_scalarExpectation_weightedFunctional (fun i => (hw i).le) e
        hne hdir hx, (isQuasiBasis_scaledUnit hw e).isFaithfulOn hE (sum_scaledUnit_mul_star hw e)
        (Finset.sum_pos (fun j _ => inv_pos.2 (hw j)) Finset.univ_nonempty),
      (kosakiIndex_weightedFunctional e hw hw1).trans ?_⟩
    have h1 : ∑ i, (![(1 - s) / 2, (1 + s) / 2] i)⁻¹ = t := by
      have h2 : 1 - s ≠ 0 := by linarith
      have h3 : 1 + s ≠ 0 := by linarith
      have h4 : (1 - s) * (1 + s) * t = 4 := by
        rw [show (1 - s) * (1 + s) = 4 / t by linarith]
        exact div_mul_cancel₀ _ (by linarith)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      linarith
    rw [h1, ENNReal.ofReal_coe_nnreal]

/-- The index is `1` only for equal factors. -/
theorem kosakiIndex_eq_one_iff [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hE : IsExpectation N M E) (hn : IsNormalOn M E) (hf : IsFaithfulOn M E) :
    kosakiIndex N M E = 1 ↔ N = M :=
  FurtherNotions.kosakiIndex_eq_one_iff hN hM hE hn hf

/-- The index is multiplicative. -/
theorem kosakiIndex_comp [Nontrivial H] {F : (H →L[ℂ] H) → (H →L[ℂ] H)} (hN : N.IsFactorB)
    (hM : M.IsFactorB) (hP : P.IsFactorB) (hE : IsExpectation N M E) (hnE : IsNormalOn M E)
    (hfE : IsFaithfulOn M E) (hF : IsExpectation M P F) (hnF : IsNormalOn P F)
    (hfF : IsFaithfulOn P F) :
    kosakiIndex N P (E ∘ F) = kosakiIndex M P F * kosakiIndex N M E :=
  FurtherNotions.kosakiIndex_comp hN hM hP hE hnE hfE hF hnF hfF

/-- **Jones' index.** For factors of type `II₁` the index of the expectation that preserves the
trace is the Jones index. -/
theorem kosakiIndex_traceExpectation (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) :
    kosakiIndex N M (traceExpectation N τ) = jonesIndex N M := by
  have hH := nontrivial_of_isTrace hτ
  have hE := hτ.isExpectation_traceExpectation hNM
  rw [kosakiIndex_eq_kosakiIndex hN.1 hM.1 hE (hτ.isNormalOn_traceExpectation hNM)
    (hτ.isFaithfulOn_traceExpectation hNM), kosakiIndex_eq_quasiBasisIndex hN.1 hM.1 hE]
  exact (jonesIndex_eq_quasiBasisIndex_traceExpectation
    (fun _ _ _ _ hM hNM hτ h => exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h)
    hN.1 hM.1 hNM hτ).symm

open GroupVonNeumann in
/-- **A subfactor of index two.** In the affine group of the rational line, the von Neumann algebras
of the orientation-preserving maps and of the whole group are factors of type `II₁`. -/
theorem kosakiIndex_posAffine :
    kosakiIndex (groupVN posAffine) (groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)))
      (traceExpectation (groupVN posAffine) groupTrace) = 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := jonesIndex_groupVN_posAffine
  rw [kosakiIndex_traceExpectation h1 h2 h3 (isTrace_groupVN ⊤), h4]

/-- **The inequality of Pimsner and Popa.** Between factors `E x` is at least `x` divided by the
index. -/
theorem inv_kosakiIndex_smul_le [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB)
    (hE : IsExpectation N M E) (hn : IsNormalOn M E) (hf : IsFaithfulOn M E) {x : H →L[ℂ] H}
    (hx : x ∈ M) (h0 : 0 ≤ x) : ((kosakiIndex N M E).toReal⁻¹ : ℂ) • x ≤ E x := by
  by_cases h : kosakiIndex N M E = ⊤
  · simpa [h] using hE.map_nonneg hx h0
  · obtain ⟨n, b, hb⟩ := exists_isQuasiBasis_of_kosakiIndex_ne_top h
    obtain ⟨r, hr⟩ := exists_sum_mul_star_eq_smul hM hE hb
    have h1 := kosakiIndex_eq_of_isQuasiBasis hN hM hE hn hf hb hr
    have h2 : (r : ℝ) ≠ 0 := fun h2 => by
      have h3 := one_le_kosakiIndex N M E
      rw [h1, NNReal.coe_eq_zero.1 h2] at h3
      simp at h3
    have h3 := hb.inv_smul_le hE hr h2 (sqrt_mem M hx)
    rw [(CFC.sqrt_nonneg x).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self x h0] at h3
    simpa [h1] using h3

end FurtherNotions.KosakiIndexTests
