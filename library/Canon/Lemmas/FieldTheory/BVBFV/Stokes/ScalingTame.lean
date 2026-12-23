/-
Velocities respecting the scales of configurations whose scales shrink linearly.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ScaledDomination

/-!
# Velocities at a linear family of configurations

A family `t ↦ M₀ b + t • M₁ s` of configurations has, for each height or separation, the scale
`φ (M₀ b)`, unless `φ ∘ M₀` vanishes, when it has the scale `t • φ (M₁ s)`.  A velocity `ξ` which
respects these leading scales at `(b, s)` is mapped to three velocities which respect, for small
`t` and with a constant independent of `t`, the scales of the configuration: the motion of the
limit moving the shrinking part as a dilation does, the motion of the shrinking part, and the
dilation of the latter.

* `BVBFV.RespectsScale`: one scale respected.
* `BVBFV.leadingTerm`: the leading scale.
* `BVBFV.exists_threePieces`: the three velocities.
* `BVBFV.IsLeadingSeparated.eventually_limit_tame`: every multiple of the dilation respects the
  scales eventually.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The velocity `V` of a quantity `Q` respects, with constant `C`, its scale: below the threshold
`σ` it is the dilation by `lam`, above it is bounded by the scale. -/
def RespectsScale (C σ lam : ℝ) (Q V : F) : Prop :=
  (‖Q‖ ≤ σ → V = lam • Q) ∧ (σ < ‖Q‖ → ‖V‖ ≤ C * ‖Q‖ ∧ lam * σ ≤ C * ‖Q‖)

/-- Respecting a scale grows with the constant. -/
theorem RespectsScale.mono {C C' σ lam : ℝ} {Q V : F} (h : RespectsScale C σ lam Q V)
    (hC : C ≤ C') : RespectsScale C' σ lam Q V :=
  ⟨h.1, fun hσ => ⟨(h.2 hσ).1.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
    (h.2 hσ).2.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩⟩

/-- A quantity which is zero and does not move respects its scale. -/
theorem respectsScale_zero (C : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (lam : ℝ) :
    RespectsScale C σ lam (0 : F) 0 :=
  ⟨fun _ => (smul_zero _).symm, fun h => absurd h (by simpa using hσ)⟩

/-- A shrinking quantity respects the shrunk scale. -/
theorem RespectsScale.smul {C σ lam t : ℝ} {Q V : F} (h : RespectsScale C σ lam Q V) (ht : 0 < t) :
    RespectsScale C (t * σ) lam (t • Q) (t • V) := by
  refine ⟨fun h' => ?_, fun h' => ?_⟩ <;>
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h'
  · rw [h.1 (le_of_mul_le_mul_left h' ht), smul_comm]
  · obtain ⟨h1, h2⟩ := h.2 (lt_of_mul_lt_mul_left h' ht.le)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    constructor
    · calc t * ‖V‖ ≤ t * (C * ‖Q‖) := mul_le_mul_of_nonneg_left h1 ht.le
        _ = C * (t * ‖Q‖) := by ring
    · calc lam * (t * σ) = t * (lam * σ) := by ring
        _ ≤ t * (C * ‖Q‖) := mul_le_mul_of_nonneg_left h2 ht.le
        _ = C * (t * ‖Q‖) := by ring

/-- A quantity above the threshold which moves less than its size respects its scale. -/
theorem respectsScale_of_lt {C σ lam : ℝ} {Q V : F} (hC : 1 ≤ C) (hσ : σ < ‖Q‖)
    (hV : ‖V‖ ≤ ‖Q‖) (hls : lam * σ ≤ ‖Q‖) : RespectsScale C σ lam Q V :=
  ⟨fun h => absurd h hσ.not_ge, fun _ =>
    ⟨hV.trans (le_mul_of_one_le_left (norm_nonneg _) hC),
      hls.trans (le_mul_of_one_le_left (norm_nonneg _) hC)⟩⟩

/-- The perturbation `dQ` of a quantity `Q` is small for the dilation factor `lam`. -/
def IsSmallShift (lam : ℝ) (Q dQ : F) : Prop :=
  lam * ‖dQ‖ ≤ 1 ∧ (Q ≠ 0 → lam * ‖dQ‖ ≤ ‖Q‖ ∧ 2 * ‖dQ‖ ≤ ‖Q‖)

/-- A perturbed quantity above the threshold. -/
theorem RespectsScale.shift_of_lt {C σ lam : ℝ} {Q V dQ : F} (h : RespectsScale C σ lam Q V)
    (hlam : 0 ≤ lam) (hσ0 : 0 ≤ σ) (hC : 0 ≤ C) (hd : IsSmallShift lam Q dQ) (hσ : σ < ‖Q‖) :
    0 < ‖Q + dQ‖ ∧ lam * σ + ‖Q‖ ≤ (2 * C + 2) * ‖Q + dQ‖ ∧
      ‖V + lam • dQ‖ ≤ (2 * C + 2) * ‖Q + dQ‖ := by
  have hQ : Q ≠ 0 := fun h' => by
    rw [h', norm_zero] at hσ
    exact hσ.not_ge hσ0
  obtain ⟨hd1, hd2⟩ := hd.2 hQ
  have hQpos : 0 < ‖Q‖ := norm_pos_iff.2 hQ
  have hlow : ‖Q‖ / 2 ≤ ‖Q + dQ‖ := by
    have h1 := norm_sub_le (Q + dQ) dQ
    rw [add_sub_cancel_right] at h1
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ 2 * C + 2)
  obtain ⟨hV, hls⟩ := h.2 hσ
  refine ⟨(half_pos hQpos).trans_le hlow, by nlinarith, (norm_add_le _ _).trans ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam]
  nlinarith

/-- A perturbed quantity below the threshold moves as the dilation does. -/
theorem RespectsScale.shift_of_le {C σ lam : ℝ} {Q V dQ : F} (h : RespectsScale C σ lam Q V)
    (hlam : 0 ≤ lam) (hσ : ‖Q‖ ≤ σ) :
    V + lam • dQ = lam • (Q + dQ) ∧ lam * ‖Q + dQ‖ ≤ lam * σ + lam * ‖dQ‖ :=
  ⟨by rw [h.1 hσ, smul_add], (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add hσ le_rfl)) hlam).trans_eq (mul_add _ _ _)⟩

/-- Two perturbed quantities respect their scales with one threshold. -/
theorem exists_threshold_respectsScale {C σ lam : ℝ} {Q V dQ : F} {Q' V' dQ' : G}
    (hlam : 0 ≤ lam) (hσ0 : 0 ≤ σ) (hC : 0 ≤ C) (hls : lam * σ ≤ C)
    (h : RespectsScale C σ lam Q V) (h' : RespectsScale C σ lam Q' V')
    (hd : IsSmallShift lam Q dQ) (hd' : IsSmallShift lam Q' dQ')
    (hlt : ‖Q‖ < ‖Q'‖ → ‖Q + dQ‖ < ‖Q' + dQ'‖ ∧ lam * ‖dQ‖ ≤ ‖Q'‖)
    (hgt : ‖Q'‖ < ‖Q‖ → ‖Q' + dQ'‖ < ‖Q + dQ‖ ∧ lam * ‖dQ'‖ ≤ ‖Q‖) :
    ∃ σ' lam' : ℝ, 0 ≤ lam' ∧ lam' * σ' ≤ 2 * C + 2 ∧
      RespectsScale (2 * C + 2) σ' lam' (Q + dQ) (V + lam • dQ) ∧
      RespectsScale (2 * C + 2) σ' lam' (Q' + dQ') (V' + lam • dQ') := by
  rcases le_or_gt ‖Q‖ σ with hQ | hQ <;> rcases le_or_gt ‖Q'‖ σ with hQ' | hQ'
  · obtain ⟨e, he⟩ := h.shift_of_le (dQ := dQ) hlam hQ
    obtain ⟨e', he'⟩ := h'.shift_of_le (dQ := dQ') hlam hQ'
    refine ⟨max ‖Q + dQ‖ ‖Q' + dQ'‖, lam, hlam, ?_,
      ⟨fun _ => e, fun hlt => absurd hlt (le_max_left _ _).not_gt⟩,
      ⟨fun _ => e', fun hlt => absurd hlt (le_max_right _ _).not_gt⟩⟩
    rw [mul_max_of_nonneg _ _ hlam]
    exact max_le (by linarith [hd.1]) (by linarith [hd'.1])
  · obtain ⟨e, he⟩ := h.shift_of_le (dQ := dQ) hlam hQ
    obtain ⟨-, hb1, hb2⟩ := h'.shift_of_lt hlam hσ0 hC hd' hQ'
    obtain ⟨hless, hsmall⟩ := hlt (hQ.trans_lt hQ')
    refine ⟨‖Q + dQ‖, lam, hlam, by linarith [hd.1],
      ⟨fun _ => e, fun hlt => absurd hlt (lt_irrefl _)⟩,
      ⟨fun hle => absurd hle hless.not_ge, fun _ => ⟨hb2, by linarith⟩⟩⟩
  · obtain ⟨e', he'⟩ := h'.shift_of_le (dQ := dQ') hlam hQ'
    obtain ⟨-, hb1, hb2⟩ := h.shift_of_lt hlam hσ0 hC hd hQ
    obtain ⟨hless, hsmall⟩ := hgt (hQ'.trans_lt hQ)
    refine ⟨‖Q' + dQ'‖, lam, hlam, by linarith [hd'.1],
      ⟨fun hle => absurd hle hless.not_ge, fun _ => ⟨hb2, by linarith⟩⟩,
      ⟨fun _ => e', fun hlt => absurd hlt (lt_irrefl _)⟩⟩
  · obtain ⟨hp, -, hb2⟩ := h.shift_of_lt hlam hσ0 hC hd hQ
    obtain ⟨hp', -, hb2'⟩ := h'.shift_of_lt hlam hσ0 hC hd' hQ'
    exact ⟨0, 0, le_rfl, by linarith,
      ⟨fun hle => absurd hle hp.not_ge, fun _ => ⟨hb2, by rw [zero_mul]; positivity⟩⟩,
      ⟨fun hle => absurd hle hp'.not_ge, fun _ => ⟨hb2', by rw [zero_mul]; positivity⟩⟩⟩

variable {n : ℕ}

/-- A pair respecting its height and its separation is tame. -/
theorem isPairTame_of_respectsScale {C σ lam : ℝ} {a b v v' : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : ‖v‖ ≤ C) (ha : 0 ≤ a 0) (hlam : 0 ≤ lam) (hls : lam * σ ≤ C)
    (hh : RespectsScale C σ lam (a 0) (v 0))
    (hd : RespectsScale C σ lam (EuclideanSpace.equiv (Fin (n + 1)) ℝ (b - a))
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ (v' - v))) :
    IsPairTame C a b (v, v') := by
  have hna : ‖a 0‖ = a 0 := by rw [Real.norm_eq_abs, abs_of_nonneg ha]
  refine ⟨hv, σ, lam, hlam, hls, fun h => hh.1 (hna.le.trans h), fun h => ?_, fun h => ?_,
    fun h => hd.2 h⟩
  · have h' := hh.2 (h.trans_eq hna.symm)
    rw [hna] at h'
    exact h'
  · exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective
      ((hd.1 h).trans (map_smul _ _ _).symm)

variable {k m : ℕ}

/-- The height of a point of a configuration. -/
def pointHeight (p : Fin k ⊕ Fin m) : ConfigurationVector n k m →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin (n + 1))).comp (configurationPosition p)

/-- The coordinates of the difference of two points of a configuration. -/
def pointDifference (p q : Fin k ⊕ Fin m) :
    ConfigurationVector n k m →L[ℝ] (Fin (n + 1) → ℝ) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ)).comp
    (configurationPosition q - configurationPosition p)

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup S]
  [NormedSpace ℝ S]

open scoped Classical in
/-- The leading scale of a quantity along `t ↦ M₀ b + t • M₁ s`. -/
def leadingTerm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (M₀ : B →L[ℝ] W)
    (M₁ : S →L[ℝ] W) (φ : W →L[ℝ] F) : B × S →L[ℝ] F :=
  if φ.comp M₀ = 0 then (φ.comp M₁).comp (ContinuousLinearMap.snd ℝ B S)
  else (φ.comp M₀).comp (ContinuousLinearMap.fst ℝ B S)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (M₀ : B →L[ℝ] W) (M₁ : S →L[ℝ] W)

theorem leadingTerm_of_eq_zero {φ : W →L[ℝ] F} (h : φ.comp M₀ = 0) (x : B × S) :
    leadingTerm M₀ M₁ φ x = φ (M₁ x.2) := by
  simp [leadingTerm, if_pos h]

theorem leadingTerm_of_ne_zero {φ : W →L[ℝ] F} (h : φ.comp M₀ ≠ 0) (x : B × S) :
    leadingTerm M₀ M₁ φ x = φ (M₀ x.1) := by
  simp [leadingTerm, if_neg h]

/-- An injective map commutes with the leading scale. -/
theorem leadingTerm_comp {φ : W →L[ℝ] F} (E : F →L[ℝ] G) (hE : Function.Injective E) (x : B × S) :
    leadingTerm M₀ M₁ (E.comp φ) x = E (leadingTerm M₀ M₁ φ x) := by
  by_cases h : φ.comp M₀ = 0
  · have h' : (E.comp φ).comp M₀ = 0 := by
      rw [ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_zero]
    rw [leadingTerm_of_eq_zero M₀ M₁ h', leadingTerm_of_eq_zero M₀ M₁ h]
    rfl
  · have h' : (E.comp φ).comp M₀ ≠ 0 := fun h0 => h (ContinuousLinearMap.ext fun y => hE (by
      simpa using DFunLike.congr_fun h0 y))
    rw [leadingTerm_of_ne_zero M₀ M₁ h', leadingTerm_of_ne_zero M₀ M₁ h]
    rfl

/-- A scale of the limit respects what the leading scale respects. -/
theorem respectsScale_limit {φ : W →L[ℝ] F} {C σ lam : ℝ} (hσ : 0 ≤ σ) {z ξ : B × S}
    (h : RespectsScale C σ lam (leadingTerm M₀ M₁ φ z) (leadingTerm M₀ M₁ φ ξ)) :
    RespectsScale C σ lam (φ (M₀ z.1)) (φ (M₀ ξ.1)) := by
  by_cases h0 : φ.comp M₀ = 0
  · have h1 : ∀ y, φ (M₀ y) = 0 := fun y => DFunLike.congr_fun h0 y
    rw [h1, h1]
    exact respectsScale_zero C hσ lam
  · rwa [leadingTerm_of_ne_zero M₀ M₁ h0, leadingTerm_of_ne_zero M₀ M₁ h0] at h

/-- A constant times `t` is at most a positive number for small `t`. -/
theorem eventually_mul_le {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t * K ≤ δ := by
  have h : Tendsto (fun t : ℝ => t * K) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const K
  exact (h.eventually_lt_const hδ).mono fun t ht => ht.le

/-- The scale along the family tends to the scale of the limit. -/
theorem tendsto_norm_add_smul (Q R : F) :
    Tendsto (fun t : ℝ => ‖Q + t • R‖) (𝓝[>] 0) (𝓝 ‖Q‖) := by
  have h : Continuous fun t : ℝ => ‖Q + t • R‖ := by fun_prop
  simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The shift along the family is eventually small. -/
theorem eventually_isSmallShift (Λ : ℝ) (Q R : F) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ lam ∈ Icc 0 Λ, IsSmallShift lam Q (t • R) := by
  have h1 := eventually_mul_le one_pos (Λ * ‖R‖)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Q ≠ 0 → t * (Λ * ‖R‖) ≤ ‖Q‖ ∧ t * (2 * ‖R‖) ≤ ‖Q‖ := by
    by_cases hQ : Q = 0
    · exact Eventually.of_forall fun t h => absurd hQ h
    · filter_upwards [eventually_mul_le (norm_pos_iff.2 hQ) (Λ * ‖R‖),
        eventually_mul_le (norm_pos_iff.2 hQ) (2 * ‖R‖)] with t a b _ using ⟨a, b⟩
  filter_upwards [h1, h2, eventually_mem_nhdsWithin] with t a b (ht : 0 < t) lam hlam
  have hle : lam * ‖t • R‖ ≤ t * (Λ * ‖R‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith [mul_le_mul_of_nonneg_right hlam.2 (mul_nonneg ht.le (norm_nonneg R))]
  refine ⟨hle.trans a, fun hQ => ⟨hle.trans (b hQ).1, ?_⟩⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_left_comm]
  exact (b hQ).2

/-- Two limits in strict order stay so, with the shift of the smaller below the larger. -/
theorem eventually_shift_lt {Λ : ℝ} (Q R : F) (Q' R' : G) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ lam ∈ Icc 0 Λ,
      ‖Q‖ < ‖Q'‖ → ‖Q + t • R‖ < ‖Q' + t • R'‖ ∧ lam * ‖t • R‖ ≤ ‖Q'‖ := by
  by_cases h : ‖Q‖ < ‖Q'‖
  · filter_upwards [(tendsto_norm_add_smul Q R).eventually_lt (tendsto_norm_add_smul Q' R') h,
      eventually_mul_le ((norm_nonneg Q).trans_lt h) (Λ * ‖R‖), eventually_mem_nhdsWithin]
      with t a b (ht : 0 < t) lam hlam _
    refine ⟨a, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    nlinarith [mul_le_mul_of_nonneg_right hlam.2 (mul_nonneg ht.le (norm_nonneg R))]
  · exact Eventually.of_forall fun t lam _ h' => absurd h' h

/-- A scale of the family respects what the leading scale respects on the shrinking part. -/
theorem eventually_respectsScale_shrinking {φ : W →L[ℝ] F} {z : B × S}
    (hz : φ.comp M₀ = 0 ∨ φ (M₀ z.1) ≠ 0) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (C σ lam : ℝ) (η : S), 1 ≤ C → σ ≤ K → lam * σ ≤ K → ‖η‖ ≤ K →
      (φ.comp M₀ = 0 → RespectsScale C σ lam (φ (M₁ z.2)) (φ (M₁ η))) →
      RespectsScale C (t * σ) lam (φ (M₀ z.1 + t • M₁ z.2)) (φ (t • M₁ η)) := by
  rcases hz with h0 | h0
  · filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t) C σ lam η _ _ _ _ h
    have h1 : φ (M₀ z.1) = 0 := DFunLike.congr_fun h0 z.1
    simp only [map_add, map_smul, h1, zero_add]
    exact (h h0).smul ht
  · have hpos : 0 < ‖φ (M₀ z.1)‖ := norm_pos_iff.2 h0
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_norm_add_smul (φ (M₀ z.1)) (φ (M₁ z.2))).eventually_const_lt (half_lt_self hpos),
      eventually_mul_le (half_pos hpos) K,
      eventually_mul_le (half_pos hpos) (‖φ.comp M₁‖ * K)]
      with t (ht : 0 < t) hlow h2 h3 C σ lam η hC hσ hls hη _
    simp only [map_add, map_smul]
    refine respectsScale_of_lt hC ?_ ?_ ?_
    · exact ((mul_le_mul_of_nonneg_left hσ ht.le).trans h2).trans_lt hlow
    · refine le_trans ?_ hlow.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left (((φ.comp M₁).le_opNorm η).trans
        (mul_le_mul_of_nonneg_left hη (norm_nonneg _))) ht.le).trans h3
    · rw [mul_left_comm]
      exact ((mul_le_mul_of_nonneg_left hls ht.le).trans h2).trans hlow.le

/-- Clipping the threshold to a range which contains the scale keeps it respected. -/
theorem RespectsScale.clip {C σ lam δ hi : ℝ} {Q V : F} (h : RespectsScale C σ lam Q V)
    (hC : 0 ≤ C) (hδ : 0 < δ) (h1 : δ ≤ ‖Q‖) (h2 : ‖Q‖ ≤ hi) :
    RespectsScale C (if σ < δ then 0 else min σ hi) (if σ < δ then 0 else lam) Q V := by
  split_ifs with hσ
  · refine ⟨fun h' => absurd h' (hδ.trans_le h1).not_ge, fun _ => ⟨?_, ?_⟩⟩
    · exact (h.2 (hσ.trans_le h1)).1
    · rw [zero_mul]
      positivity
  · refine ⟨fun h' => h.1 (h'.trans (min_le_left _ _)), fun h' => ?_⟩
    have hmin : min σ hi = σ := min_eq_left <| le_of_not_ge fun hle => by
      rw [min_eq_right hle] at h'
      exact h'.not_ge h2
    rw [hmin] at h' ⊢
    exact h.2 h'

variable {α : Type*} {cl : Fin k ⊕ Fin m → α} {M₀ : B →L[ℝ] ConfigurationVector n k m}
  {M₁ : S →L[ℝ] ConfigurationVector n k m}

variable (cl M₀ M₁) in
/-- The leading heights and separations of the family are nondegenerate at `z`. -/
def IsLeadingSeparated (z : B × S) : Prop :=
  (∀ v, 0 < leadingTerm M₀ M₁ (bulkHeight v) z) ∧
    ∀ pq, leadingTerm M₀ M₁ (clusterSeparation cl pq) z ≠ 0

variable (cl M₀ M₁) in
/-- The vectors respecting the leading heights and separations. -/
abbrev IsLeadingTame (C : ℝ) (z ξ : B × S) : Prop :=
  IsLinearScaleTame (fun v => leadingTerm M₀ M₁ (bulkHeight v))
    (fun pq => leadingTerm M₀ M₁ (clusterSeparation cl pq)) C z ξ

theorem pointHeight_inr (b : Fin m) : pointHeight (n := n) (k := k) (Sum.inr b) = 0 :=
  ContinuousLinearMap.ext fun x => horizontalLift_apply_zero (x.2 b)

/-- A height vanishes identically on the limit or is positive there. -/
theorem IsLeadingSeparated.height {z : B × S} (hz : IsLeadingSeparated cl M₀ M₁ z)
    (p : Fin k ⊕ Fin m) :
    (pointHeight p).comp M₀ = 0 ∨ pointHeight p (M₀ z.1) ≠ 0 := by
  by_cases h : (pointHeight p).comp M₀ = 0
  · exact Or.inl h
  rcases p with v | b
  · have h' := hz.1 v
    rw [show bulkHeight v = pointHeight (Sum.inl v) from rfl,
      leadingTerm_of_ne_zero M₀ M₁ h] at h'
    exact Or.inr h'.ne'
  · rw [pointHeight_inr, ContinuousLinearMap.zero_comp] at h
    exact absurd rfl h

/-- A separation vanishes identically on the limit or not at all there. -/
theorem IsLeadingSeparated.difference {z : B × S} (hz : IsLeadingSeparated cl M₀ M₁ z)
    {p q : Fin k ⊕ Fin m} (hpq : cl p = cl q) (hne : p ≠ q) :
    (pointDifference p q).comp M₀ = 0 ∨ pointDifference p q (M₀ z.1) ≠ 0 := by
  by_cases h : (pointDifference p q).comp M₀ = 0
  · exact Or.inl h
  refine Or.inr fun h0 => hz.2 ⟨(p, q), hpq, hne⟩ ?_
  apply (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective
  rw [map_zero, ← h0, ← leadingTerm_of_ne_zero M₀ M₁ h z]
  exact (leadingTerm_comp M₀ M₁ (EuclideanSpace.equiv (Fin (n + 1)) ℝ :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ))
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective z).symm

/-- The heights of the family are eventually nonnegative. -/
theorem IsLeadingSeparated.eventually_height_nonneg {z : B × S}
    (hz : IsLeadingSeparated cl M₀ M₁ z) (p : Fin k ⊕ Fin m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ pointHeight p (M₀ z.1 + t • M₁ z.2) := by
  rcases p with v | b
  · have h := hz.1 v
    rw [show bulkHeight v = pointHeight (Sum.inl v) from rfl] at h
    by_cases h0 : (pointHeight (Sum.inl v)).comp M₀ = 0
    · rw [leadingTerm_of_eq_zero M₀ M₁ h0] at h
      filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
      rw [map_add, map_smul, show pointHeight (Sum.inl v) (M₀ z.1) = 0 from
        DFunLike.congr_fun h0 z.1, zero_add]
      exact (mul_pos ht h).le
    · rw [leadingTerm_of_ne_zero M₀ M₁ h0] at h
      have hc : Continuous fun t : ℝ => pointHeight (Sum.inl v) (M₀ z.1 + t • M₁ z.2) := by
        fun_prop
      exact (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt
        (by simpa using h)).mono fun t ht => ht.le
  · exact Eventually.of_forall fun t => by simp [pointHeight_inr]

/-- A tame vector respects all leading scales, with threshold and factor in bounded ranges. -/
theorem IsLeadingSeparated.exists_clip {z : B × S} (hz : IsLeadingSeparated cl M₀ M₁ z) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ p, ‖leadingTerm M₀ M₁ (pointHeight p) z‖ ≤ K) ∧
      (∀ p q, cl p = cl q → p ≠ q → ‖leadingTerm M₀ M₁ (pointDifference p q) z‖ ≤ K) ∧
      ∀ ξ, IsLeadingTame cl M₀ M₁ C z ξ →
        ∃ σ lam : ℝ, 0 ≤ σ ∧ σ ≤ K ∧ 0 ≤ lam ∧ lam ≤ K ∧ lam * σ ≤ C ∧
          (∀ p, RespectsScale C σ lam (leadingTerm M₀ M₁ (pointHeight p) z)
            (leadingTerm M₀ M₁ (pointHeight p) ξ)) ∧
          ∀ p q, cl p = cl q → p ≠ q → RespectsScale C σ lam
            (leadingTerm M₀ M₁ (pointDifference p q) z)
            (leadingTerm M₀ M₁ (pointDifference p q) ξ) := by
  classical
  let h : Fin k → ℝ := fun v => leadingTerm M₀ M₁ (bulkHeight v) z
  let d : ClusterPair cl → ℝ := fun pq =>
    coordinateNorm (leadingTerm M₀ M₁ (clusterSeparation cl pq) z)
  have hh : ∀ v, 0 < h v := hz.1
  have hd : ∀ pq, 0 < d pq := fun pq => coordinateNorm_pos (hz.2 pq)
  let S₁ : ℝ := ∑ v, h v + ∑ pq, d pq
  let S₂ : ℝ := 1 + (∑ v, (h v)⁻¹ + ∑ pq, (d pq)⁻¹)
  have hS1 : (0 : ℝ) ≤ S₁ := add_nonneg (Finset.sum_nonneg fun v _ => (hh v).le)
    (Finset.sum_nonneg fun pq _ => (hd pq).le)
  have hS2 : (0 : ℝ) < S₂ := add_pos_of_pos_of_nonneg one_pos (add_nonneg
    (Finset.sum_nonneg fun v _ => (inv_pos.2 (hh v)).le)
    (Finset.sum_nonneg fun pq _ => (inv_pos.2 (hd pq)).le))
  have hlo : ∀ a : ℝ, 0 < a → a⁻¹ ≤ S₂ → S₂⁻¹ ≤ a := fun a ha h' => by
    simpa using inv_anti₀ (inv_pos.2 ha) h'
  have hvlo : ∀ v, S₂⁻¹ ≤ h v := fun v => hlo _ (hh v) (by
    have h1 := Finset.single_le_sum (f := fun v => (h v)⁻¹)
      (fun v _ => (inv_pos.2 (hh v)).le) (Finset.mem_univ v)
    have h2 : 0 ≤ ∑ pq, (d pq)⁻¹ := Finset.sum_nonneg fun pq _ => (inv_pos.2 (hd pq)).le
    linarith)
  have hdlo : ∀ pq, S₂⁻¹ ≤ d pq := fun pq => hlo _ (hd pq) (by
    have h1 := Finset.single_le_sum (f := fun pq => (d pq)⁻¹)
      (fun pq _ => (inv_pos.2 (hd pq)).le) (Finset.mem_univ pq)
    have h2 : 0 ≤ ∑ v, (h v)⁻¹ := Finset.sum_nonneg fun v _ => (inv_pos.2 (hh v)).le
    linarith)
  have hvhi : ∀ v, h v ≤ S₁ := fun v =>
    (Finset.single_le_sum (fun v _ => (hh v).le) (Finset.mem_univ v)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun pq _ => (hd pq).le))
  have hdhi : ∀ pq, d pq ≤ S₁ := fun pq =>
    (Finset.single_le_sum (fun pq _ => (hd pq).le) (Finset.mem_univ pq)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun v _ => (hh v).le))
  have hheight : ∀ v, ‖leadingTerm M₀ M₁ (pointHeight (Sum.inl v)) z‖ = h v := fun v =>
    (Real.norm_eq_abs _).trans (abs_of_pos (hh v))
  have hzero : ∀ b (x : B × S), leadingTerm M₀ M₁ (pointHeight (Sum.inr b)) x = 0 := fun b x => by
    rw [pointHeight_inr]
    simp [leadingTerm]
  have hE : ∀ (pq : ClusterPair cl) (x : B × S),
      leadingTerm M₀ M₁ (pointDifference pq.1.1 pq.1.2) x =
        EuclideanSpace.equiv (Fin (n + 1)) ℝ (leadingTerm M₀ M₁ (clusterSeparation cl pq) x) :=
    fun pq => leadingTerm_comp M₀ M₁ (EuclideanSpace.equiv (Fin (n + 1)) ℝ :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ))
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective
  refine ⟨max S₁ (|C| * S₂), le_max_of_le_left hS1, fun p => ?_, fun p q hpq hne => ?_,
    fun ξ hξ => ?_⟩
  · rcases p with v | b
    · exact (hheight v).le.trans ((hvhi v).trans (le_max_left _ _))
    · rw [hzero, norm_zero]
      exact le_max_of_le_left hS1
  · rw [hE ⟨(p, q), hpq, hne⟩]
    exact (hdhi ⟨(p, q), hpq, hne⟩).trans (le_max_left _ _)
  obtain ⟨hn, σ, lam, hlam, hls, hH, hD⟩ := hξ
  have hC : 0 ≤ C := (norm_nonneg _).trans hn
  have hδ : 0 < S₂⁻¹ := inv_pos.2 hS2
  set σ' := if σ < S₂⁻¹ then 0 else min σ S₁ with hσ'
  set lam' := if σ < S₂⁻¹ then 0 else lam with hlam'
  have hrange : 0 ≤ σ' ∧ σ' ≤ S₁ ∧ 0 ≤ lam' ∧ lam' ≤ |C| * S₂ ∧ lam' * σ' ≤ C := by
    simp only [hσ', hlam']
    split_ifs with hσ
    · exact ⟨le_rfl, hS1, le_rfl, mul_nonneg (abs_nonneg _) hS2.le, by simpa using hC⟩
    · have hσ0 : S₂⁻¹ ≤ σ := le_of_not_gt hσ
      refine ⟨le_min (hδ.le.trans hσ0) hS1, min_le_right _ _, hlam, ?_,
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hlam).trans hls⟩
      have h1 := (mul_le_mul_of_nonneg_left hσ0 hlam).trans hls
      rw [← div_eq_mul_inv, div_le_iff₀ hS2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hS2.le)
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hrange
  refine ⟨σ', lam', hr1, hr2.trans (le_max_left _ _), hr3, hr4.trans (le_max_right _ _), hr5,
    fun p => ?_, fun p q hpq hne => ?_⟩
  · rcases p with v | b
    · refine RespectsScale.clip ⟨fun h' => ?_, fun h' => ?_⟩ hC hδ ((hvlo v).trans (hheight v).ge)
        ((hheight v).le.trans (hvhi v)) <;> rw [hheight] at h'
      · exact (hH v).1 h'
      · rw [hheight]
        exact (hH v).2 h'
    · rw [hzero, hzero]
      exact respectsScale_zero C hr1 _
  · let pq : ClusterPair cl := ⟨(p, q), hpq, hne⟩
    rw [hE pq, hE pq]
    refine RespectsScale.clip ⟨fun h' => ?_, fun h' => (hD pq).2 h'⟩ hC hδ (hdlo pq) (hdhi pq)
    rw [(hD pq).1 h', map_smul]

/-- A velocity of the shrinking part respects the scales of the family for small `t`. -/
theorem IsLeadingSeparated.eventually_shrinking_tame {z : B × S}
    (hz : IsLeadingSeparated cl M₀ M₁ z) {C : ℝ} (hC : 1 ≤ C) (K : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (σ lam : ℝ) (η : S), σ ≤ K → 0 ≤ lam → lam * σ ≤ K → ‖η‖ ≤ K →
      (∀ p, (pointHeight p).comp M₀ = 0 →
        RespectsScale C σ lam (pointHeight p (M₁ z.2)) (pointHeight p (M₁ η))) →
      (∀ p q, cl p = cl q → p ≠ q → (pointDifference p q).comp M₀ = 0 →
        RespectsScale C σ lam (pointDifference p q (M₁ z.2)) (pointDifference p q (M₁ η))) →
      IsClusterTame cl ((1 + ‖horizontalProj n‖) * C) (M₀ z.1 + t • M₁ z.2) (t • M₁ η) := by
  have h1 := eventually_all.2 fun p => eventually_respectsScale_shrinking M₀ M₁ (hz.height p) K
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p q, cl p = cl q → p ≠ q →
      ∀ (C σ lam : ℝ) (η : S), 1 ≤ C → σ ≤ K → lam * σ ≤ K → ‖η‖ ≤ K →
        ((pointDifference p q).comp M₀ = 0 →
          RespectsScale C σ lam (pointDifference p q (M₁ z.2)) (pointDifference p q (M₁ η))) →
        RespectsScale C (t * σ) lam (pointDifference p q (M₀ z.1 + t • M₁ z.2))
          (pointDifference p q (t • M₁ η)) := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : cl p = cl q ∧ p ≠ q
    · exact (eventually_respectsScale_shrinking M₀ M₁ (hz.difference hpq.1 hpq.2) K).mono
        fun t ht _ _ => ht
    · exact Eventually.of_forall fun t a b => absurd ⟨a, b⟩ hpq
  filter_upwards [h1, h2, eventually_all.2 hz.eventually_height_nonneg,
    eventually_all.2 fun p : Fin k ⊕ Fin m =>
      eventually_mul_le one_pos (‖(configurationPosition p).comp M₁‖ * K),
    eventually_mul_le one_pos K, eventually_mem_nhdsWithin]
    with t a b hpos hp hK (ht : 0 < t) σ lam η hσ hlam hls hη hh hd
  have hCC : C ≤ (1 + ‖horizontalProj n‖) * C :=
    le_mul_of_one_le_left (zero_le_one.trans hC) (le_add_of_nonneg_right (norm_nonneg _))
  have hn : ∀ p, ‖configurationPosition p (t • M₁ η)‖ ≤ C := fun p => by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    refine ((mul_le_mul_of_nonneg_left ((((configurationPosition p).comp M₁).le_opNorm η).trans
      (mul_le_mul_of_nonneg_left hη (norm_nonneg _))) ht.le).trans (hp p)).trans hC
  refine ⟨norm_le_of_configurationPosition (zero_le_one.trans hC) hn, fun p q hpq hne => ?_⟩
  refine isPairTame_of_respectsScale ((hn p).trans hCC) (hpos p) hlam
    (le_trans ?_ (hC.trans hCC)) ((a p C σ lam η hC hσ hls hη (hh p)).mono hCC)
    ((b p q hpq hne C σ lam η hC hσ hls hη (hd p q hpq hne)).mono hCC)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hls ht.le).trans hK

/-- The motion of the limit, the shrinking part dilated with it, respects the scales of the family
for small `t`. -/
theorem IsLeadingSeparated.eventually_limit_tame {z : B × S}
    (hz : IsLeadingSeparated cl M₀ M₁ z) {C C' : ℝ} (hC : 0 ≤ C) (hC' : 2 * C + 2 ≤ C')
    (hM₀ : ∀ p : Fin k ⊕ Fin m, ‖(configurationPosition p).comp M₀‖ * C + 1 ≤ C') (Λ : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (σ lam : ℝ) (ξ : B), 0 ≤ σ → lam ∈ Icc 0 Λ → lam * σ ≤ C → ‖ξ‖ ≤ C →
      (∀ p, RespectsScale C σ lam (pointHeight p (M₀ z.1)) (pointHeight p (M₀ ξ))) →
      (∀ p q, cl p = cl q → p ≠ q →
        RespectsScale C σ lam (pointDifference p q (M₀ z.1)) (pointDifference p q (M₀ ξ))) →
      IsClusterTame cl ((1 + ‖horizontalProj n‖) * C') (M₀ z.1 + t • M₁ z.2)
        (M₀ ξ + (t * lam) • M₁ z.2) := by
  filter_upwards [eventually_all.2 fun p : Fin k ⊕ Fin m =>
      eventually_isSmallShift Λ (pointHeight p (M₀ z.1)) (pointHeight p (M₁ z.2)),
    eventually_all.2 fun p : Fin k ⊕ Fin m => eventually_all.2 fun q : Fin k ⊕ Fin m =>
      (eventually_isSmallShift Λ (pointDifference p q (M₀ z.1))
        (pointDifference p q (M₁ z.2))).and
      ((eventually_shift_lt (pointHeight p (M₀ z.1)) (pointHeight p (M₁ z.2))
          (pointDifference p q (M₀ z.1)) (pointDifference p q (M₁ z.2)) (Λ := Λ)).and
        (eventually_shift_lt (pointDifference p q (M₀ z.1)) (pointDifference p q (M₁ z.2))
          (pointHeight p (M₀ z.1)) (pointHeight p (M₁ z.2)) (Λ := Λ))),
    eventually_all.2 hz.eventually_height_nonneg,
    eventually_all.2 fun p : Fin k ⊕ Fin m =>
      eventually_mul_le one_pos (Λ * ‖configurationPosition p (M₁ z.2)‖),
    eventually_mem_nhdsWithin]
    with t a b hpos hp (ht : 0 < t) σ lam ξ hσ hlam hls hξ hh hd
  have hC'0 : 0 ≤ C' := by linarith
  have hCC : C' ≤ (1 + ‖horizontalProj n‖) * C' :=
    le_mul_of_one_le_left hC'0 (le_add_of_nonneg_right (norm_nonneg _))
  have heq : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (φ : ConfigurationVector n k m →L[ℝ] F),
      φ (M₀ z.1 + t • M₁ z.2) = φ (M₀ z.1) + t • φ (M₁ z.2) ∧
        φ (M₀ ξ + (t * lam) • M₁ z.2) = φ (M₀ ξ) + lam • (t • φ (M₁ z.2)) := fun φ => by
    simp [smul_smul, mul_comm]
  have hn : ∀ p, ‖configurationPosition p (M₀ ξ + (t * lam) • M₁ z.2)‖ ≤ C' := fun p => by
    refine le_trans ?_ (hM₀ p)
    rw [map_add, map_smul]
    refine (norm_add_le _ _).trans (add_le_add ((((configurationPosition p).comp M₀).le_opNorm
      ξ).trans (mul_le_mul_of_nonneg_left hξ (norm_nonneg _))) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le hlam.1), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _))
      ht.le).trans (hp p)
  refine ⟨norm_le_of_configurationPosition hC'0 hn, fun p q hpq hne => ?_⟩
  obtain ⟨b1, b2, b3⟩ := b p q
  obtain ⟨σ', lam', hlam', hls', h1, h2⟩ := exists_threshold_respectsScale hlam.1 hσ hC hls
    (hh p) (hd p q hpq hne) (a p lam hlam) (b1 lam hlam) (b2 lam hlam) (b3 lam hlam)
  rw [← (heq (pointHeight p)).1, ← (heq (pointHeight p)).2] at h1
  rw [← (heq (pointDifference p q)).1, ← (heq (pointDifference p q)).2] at h2
  exact isPairTame_of_respectsScale ((hn p).trans hCC) (hpos p) hlam'
    (hls'.trans (hC'.trans hCC)) (h1.mono (hC'.trans hCC)) (h2.mono (hC'.trans hCC))

variable (cl M₀ M₁) in
/-- **Three tame pieces.** With a constant `C'` independent of the point, for small `t` every
vector respecting the leading scales is mapped to a combination of three velocities respecting the
scales of the family, and every multiple of the dilation of the shrinking part respects them
eventually. -/
theorem exists_threePieces (C : ℝ) :
    ∃ C', ∀ z, IsLeadingSeparated cl M₀ M₁ z →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ξ, IsLeadingTame cl M₀ M₁ C z ξ →
        ∃ y₁ y₂ y₃, IsClusterTame cl C' (M₀ z.1 + t • M₁ z.2) y₁ ∧
          IsClusterTame cl C' (M₀ z.1 + t • M₁ z.2) y₂ ∧
          IsClusterTame cl C' (M₀ z.1 + t • M₁ z.2) y₃ ∧
          M₀ ξ.1 + t • M₁ ξ.2 = y₁ + y₂ - y₃) ∧
      ∀ c : ℝ, 0 ≤ c → ∀ᶠ t in 𝓝[>] (0 : ℝ),
        IsClusterTame cl C' (M₀ z.1 + t • M₁ z.2) ((c * t) • M₁ z.2) := by
  set C₁ := max C 0
  set A := ∑ p : Fin k ⊕ Fin m, ‖(configurationPosition p).comp M₀‖
  set C₂ := max (2 * C₁ + 2) (A * C₁ + 1)
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hC₂ : 2 * C₁ + 2 ≤ C₂ := le_max_left _ _
  have hA : ∀ p : Fin k ⊕ Fin m, ‖(configurationPosition p).comp M₀‖ * C₁ + 1 ≤ C₂ := fun p =>
    (add_le_add (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun p => ‖(configurationPosition p).comp M₀‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ p)) hC₁) le_rfl).trans (le_max_right _ _)
  have h1C₂ : 1 ≤ C₂ := le_trans (by linarith) hC₂
  refine ⟨(1 + ‖horizontalProj n‖) * C₂, fun z hz => ?_⟩
  obtain ⟨K, hK, hKh, hKd, hclip⟩ := hz.exists_clip C
  -- the dilations by factors up to `c`
  have hdil : ∀ c : ℝ, 0 ≤ c → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ lam ∈ Icc 0 c,
      IsClusterTame cl ((1 + ‖horizontalProj n‖) * C₂) (M₀ z.1 + t • M₁ z.2)
        ((lam * t) • M₁ z.2) := by
    intro c hc
    filter_upwards [hz.eventually_shrinking_tame h1C₂ (max K (max (c * K) (c * ‖z.2‖)))]
      with t ht lam hlam
    have e : (lam * t) • M₁ z.2 = t • M₁ (lam • z.2) := by rw [map_smul, smul_smul, mul_comm]
    rw [e]
    refine ht K lam (lam • z.2) (le_max_left _ _) hlam.1
      ((mul_le_mul_of_nonneg_right hlam.2 hK).trans (le_max_of_le_right (le_max_left _ _))) ?_
      (fun p h0 => ⟨fun _ => ?_, fun h' => ?_⟩) fun p q hpq hne h0 => ⟨fun _ => ?_, fun h' => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam.1]
      exact (mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)).trans
        (le_max_of_le_right (le_max_right _ _))
    · rw [map_smul, map_smul]
    · refine absurd h' (not_lt.2 ?_)
      simpa [leadingTerm_of_eq_zero M₀ M₁ h0] using hKh p
    · rw [map_smul, map_smul]
    · refine absurd h' (not_lt.2 ?_)
      simpa [leadingTerm_of_eq_zero M₀ M₁ h0] using hKd p q hpq hne
  refine ⟨?_, fun c hc => ?_⟩
  · filter_upwards [hz.eventually_shrinking_tame h1C₂ (max K C₁),
      hz.eventually_limit_tame hC₁ hC₂ hA K, hdil K hK] with t h2 h1 h3 ξ hξ
    obtain ⟨σ, lam, hσ0, hσK, hlam, hlamK, hls, hh, hd⟩ := hclip ξ hξ
    have hCC : C ≤ C₁ := le_max_left _ _
    have hn : ‖ξ‖ ≤ C₁ := hξ.1.trans hCC
    refine ⟨_, _, _, h1 σ lam ξ.1 hσ0 ⟨hlam, hlamK⟩ (hls.trans hCC) ((norm_fst_le ξ).trans hn)
        (fun p => respectsScale_limit M₀ M₁ hσ0 ((hh p).mono hCC))
        (fun p q hpq hne => respectsScale_limit M₀ M₁ hσ0 ((hd p q hpq hne).mono hCC)),
      h2 σ lam ξ.2 (hσK.trans (le_max_left _ _)) hlam (hls.trans (hCC.trans (le_max_right _ _)))
        ((norm_snd_le ξ).trans (hn.trans (le_max_right _ _))) (fun p h0 => ?_)
        (fun p q hpq hne h0 => ?_),
      h3 lam ⟨hlam, hlamK⟩, ?_⟩
    · have h := (hh p).mono (hCC.trans (le_trans (by linarith) hC₂))
      rwa [leadingTerm_of_eq_zero M₀ M₁ h0, leadingTerm_of_eq_zero M₀ M₁ h0] at h
    · have h := (hd p q hpq hne).mono (hCC.trans (le_trans (by linarith) hC₂))
      rwa [leadingTerm_of_eq_zero M₀ M₁ h0, leadingTerm_of_eq_zero M₀ M₁ h0] at h
    · rw [mul_comm t lam]
      abel
  · filter_upwards [hdil c hc] with t ht
    exact ht c ⟨hc, le_rfl⟩

end BVBFV
