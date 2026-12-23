/-
Uniform bounds and the Cauchy property of cut off difference quotients of a local solution.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.LocalSolution
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Difference quotients of a local solution

On a small disc the difference quotients in `t` of a local solution are bounded uniformly in the
step, by absorption.  Cutting two of them off on the half disc and absorbing again shows that
their cut off difference is small, in the values uniformly and in the first derivatives in `L^p`,
when both steps are small.
-/

open MeasureTheory Filter Set Metric
open Complex (I)
open scoped Topology ENNReal NNReal ContDiff

noncomputable section

namespace FloerAnalysis.GLUA

attribute [local instance] isAddHaarMeasure_plane

variable {d : ℕ} {p : ℝ≥0∞}
  {A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ}
  {z₀ : ℝ × ℝ} {u₀ : Fin d → ℂ} {ρ ε δ L : ℝ} {f fs ft : ℝ × ℝ → Fin d → ℂ}

/-- A continuous map on a compact set has small increments for small steps. -/
theorem exists_step_bound {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] {K : Set X}
    (hK : IsCompact K) {g : X → E} (hg : ContinuousOn g K) {η : ℝ} (hη : 0 < η) :
    ∃ τ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ τ → ‖g x - g y‖ ≤ η := by
  obtain ⟨τ, hτ, h⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.uniformContinuousOn_of_continuous hg) η hη
  exact ⟨τ, hτ, fun x hx y hy hxy => (dist_eq_norm (g x) (g y)).symm.trans_le (h x hx y hy hxy)⟩

/-- The weight that bounds the side of a difference quotient. -/
abbrev quotientWeight (z₀ : ℝ × ℝ) (ρ : ℝ) (ft : ℝ × ℝ → Fin d → ℂ) (h : ℝ) (z : ℝ × ℝ) : ℝ :=
  (closedBall z₀ ρ).indicator (fun _ => (1 : ℝ)) z + ‖ft (z + h • timeVec)‖

/-- The constant that bounds the weights in `L^p`. -/
abbrev weightBound (p : ℝ≥0∞) (z₀ : ℝ × ℝ) (ρ : ℝ) (ft : ℝ × ℝ → Fin d → ℂ) : ℝ :=
  (eLpNorm ((closedBall z₀ ρ).indicator fun _ => (1 : ℝ)) p (volume : Measure (ℝ × ℝ))).toReal +
    (eLpNorm ft p volume).toReal

/-- The weights lie in `L^p` and are bounded there independently of the step. -/
theorem memLp_quotientWeight (hp : 1 ≤ p) (hft : MemLp ft p volume) (z₀ : ℝ × ℝ) (ρ h : ℝ) :
    MemLp (quotientWeight z₀ ρ ft h) p volume ∧
      (eLpNorm (quotientWeight z₀ ρ ft h) p volume).toReal ≤ weightBound p z₀ ρ ft := by
  have h1 : MemLp ((closedBall z₀ ρ).indicator fun _ => (1 : ℝ)) p
      (volume : Measure (ℝ × ℝ)) :=
    memLp_indicator_const p measurableSet_closedBall 1
      (Or.inr (isCompact_closedBall z₀ ρ).measure_lt_top.ne)
  have h2 : MemLp (fun z => ft (z + h • timeVec)) p volume :=
    hft.comp_measurePreserving (measurePreserving_add_right volume _)
  refine ⟨h1.add h2.norm, (toReal_eLpNorm_le_add hp h1 h2.norm
    (.of_forall fun z => norm_add_le _ _)).trans (le_of_eq ?_)⟩
  rw [eLpNorm_norm, eLpNorm_comp_add hft.1]

/-- The weight is at least one plus the translated derivative on the disc. -/
theorem one_add_le_quotientWeight {z : ℝ × ℝ} (hz : z ∈ closedBall z₀ ρ) (h : ℝ) :
    1 + ‖ft (z + h • timeVec)‖ = quotientWeight z₀ ρ ft h z := by
  simp [quotientWeight, hz]

/-- The difference quotient is continuous, in `L^p`, and weakly differentiable on the plane. -/
theorem IsLocalSolution.diffQuotient_sobolev (H : IsLocalSolution p A B z₀ u₀ ρ ε δ L f fs ft)
    (h : ℝ) :
    Continuous (diffQuotient timeVec h f) ∧ MemLp (diffQuotient timeVec h f) p volume ∧
      MemLp (diffQuotient timeVec h fs) p volume ∧ MemLp (diffQuotient timeVec h ft) p volume ∧
      HasWeakPartial univ (1, 0) (diffQuotient timeVec h f) (diffQuotient timeVec h fs) ∧
      HasWeakPartial univ (0, 1) (diffQuotient timeVec h f) (diffQuotient timeVec h ft) := by
  have hmp : ∀ {g : ℝ × ℝ → Fin d → ℂ}, MemLp g p volume →
      MemLp (diffQuotient timeVec h g) p volume := fun hg =>
    ((hg.comp_measurePreserving (measurePreserving_add_right volume _)).sub hg).const_smul h⁻¹
  have hwk : ∀ {v : ℝ × ℝ} {g : ℝ × ℝ → Fin d → ℂ}, HasWeakPartial univ v f g →
      HasWeakPartial univ v (diffQuotient timeVec h f) (diffQuotient timeVec h g) := fun hg => by
    have := (((HasWeakPartial.comp_add hg (h • timeVec)).add (hg.const_smul (-1))).const_smul h⁻¹)
    refine this.congr (.of_forall fun z => ?_) (.of_forall fun z => ?_) <;>
      simp [diffQuotient, sub_eq_add_neg]
  exact ⟨((H.continuous.comp (continuous_id.add continuous_const)).sub H.continuous).const_smul h⁻¹,
    hmp (H.continuous.memLp_of_hasCompactSupport H.compactSupport), hmp H.memLp_s, hmp H.memLp_t,
    hwk H.weak_s, hwk H.weak_t⟩

/-- The cut off difference quotients, with the formula of their derivatives. -/
abbrev cutQuotientDeriv (χ : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (f g : ℝ × ℝ → Fin d → ℂ) (h : ℝ)
    (z : ℝ × ℝ) : Fin d → ℂ :=
  χ z • diffQuotient timeVec h g z + fderiv ℝ χ z v • diffQuotient timeVec h f z

/-- The slope bound of a cut-off, as used in the absorption. -/
theorem exists_slope_bound {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (δ : ℝ) : ∃ M, ∀ x, (1 + δ) * (|fderiv ℝ χ x (1, 0)| + |fderiv ℝ χ x (0, 1)|) ≤ M := by
  obtain ⟨K, hK⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  refine ⟨|1 + δ| * (2 * K), fun x => ?_⟩
  have h : ∀ v : ℝ × ℝ, ‖v‖ = 1 → |fderiv ℝ χ x v| ≤ K := fun v hv => by
    have := (fderiv ℝ χ x).le_of_opNorm_le (hK x) v
    rwa [hv, mul_one] at this
  have h1 := h (1, 0) (by simp [Prod.norm_def])
  have h2 := h (0, 1) (by simp [Prod.norm_def])
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg (fderiv ℝ χ x (0, 1))))]
  gcongr
  linarith

namespace IsLocalSolution

variable (H : IsLocalSolution p A B z₀ u₀ ρ ε δ L f fs ft)
include H

/-- Two sides of difference quotients differ, where the quotients are bounded by `M`, by the
difference of the quotients times the weight and by small terms. -/
theorem norm_quotientSide_sub_le {z : ℝ × ℝ} {r h m η M : ℝ} (hz : z ∈ closedBall z₀ r)
    (hrh : r + |h| < ρ) (hrm : r + |m| < ρ) (hh : h ≠ 0) (hm : m ≠ 0) (hη : 0 ≤ η)
    (hMh : ‖diffQuotient timeVec h f z‖ ≤ M) (hMm : ‖diffQuotient timeVec m f z‖ ≤ M)
    (hosc : ∀ X ∈ closedBall z₀ ρ ×ˢ closedBall u₀ ε,
      dist X (z, f z) ≤ max |h| |m| * (1 + M) →
      ‖fderiv ℝ A X - fderiv ℝ A (z, f z)‖ ≤ η ∧ ‖fderiv ℝ B X - fderiv ℝ B (z, f z)‖ ≤ η) :
    ‖quotientSide A B f ft h z - quotientSide A B f ft m z‖ ≤
      L * quotientWeight z₀ ρ ft h z *
        ‖diffQuotient timeVec h f z - diffQuotient timeVec m f z‖ +
      (η * (1 + M) * (quotientWeight z₀ ρ ft h z + quotientWeight z₀ ρ ft m z) +
        L * (1 + M) * ‖ft (z + h • timeVec) - ft (z + m • timeVec)‖) := by
  obtain ⟨hX, -, hb, -⟩ := H.mem_domain hz hrh
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hMh
  have hzρ : z ∈ closedBall z₀ ρ := ball_subset_closedBall hb
  have h1 := H.norm_quotientSide_sub_linearSide_le hz hrh hh hη hMh fun X hX hd =>
    hosc X hX (hd.trans (by gcongr; exact le_max_left _ _))
  have h2 := H.norm_quotientSide_sub_linearSide_le hz hrm hm hη hMm fun X hX hd =>
    hosc X hX (hd.trans (by gcongr; exact le_max_right _ _))
  rw [one_add_le_quotientWeight hzρ] at h1 h2
  set gh := ft (z + h • timeVec)
  set gm := ft (z + m • timeVec)
  set wh := diffQuotient timeVec h f z
  set wm := diffQuotient timeVec m f z
  set DA := fderiv ℝ A (z, f z) with hDA
  set DB := fderiv ℝ B (z, f z) with hDB
  have hdir : ((timeVec, wh) : (ℝ × ℝ) × (Fin d → ℂ)) - (timeVec, wm) = (0, wh - wm) := by simp
  have h0 : ‖((0, wh - wm) : (ℝ × ℝ) × (Fin d → ℂ))‖ = ‖wh - wm‖ := by simp [Prod.norm_def]
  have hsplit : linearSide A B f gh wh z - linearSide A B f gm wm z =
      DB (0, wh - wm) - DA (0, wh - wm) gh - DA (timeVec, wm) (gh - gm) := by
    simp only [linearSide, ← hDA, ← hDB, ← hdir, map_sub, sub_apply]
    abel
  have h3 : ‖linearSide A B f gh wh z - linearSide A B f gm wm z‖ ≤
      L * (1 + ‖gh‖) * ‖wh - wm‖ + L * (1 + M) * ‖gh - gm‖ := by
    rw [hsplit]
    obtain ⟨bA, bB⟩ := H.bound _ hX
    have hwm : ‖((timeVec, wm) : (ℝ × ℝ) × (Fin d → ℂ))‖ ≤ 1 + M := by
      simp [Prod.norm_def, timeVec]; constructor <;> linarith
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    have t1 := ContinuousLinearMap.le_of_opNorm_le _ bB (0, wh - wm)
    have t2 := ContinuousLinearMap.le_of_opNorm_le _
      (ContinuousLinearMap.le_of_opNorm_le _ bA (0, wh - wm)) gh
    have t3 := ContinuousLinearMap.le_of_opNorm_le _
      ((ContinuousLinearMap.le_of_opNorm_le _ bA (timeVec, wm)).trans
        (mul_le_mul_of_nonneg_left hwm H.bound_nonneg)) (gh - gm)
    rw [h0] at t1 t2
    rw [← hDA] at t2 t3
    rw [← hDB] at t1
    nlinarith
  rw [show 1 + ‖gh‖ = quotientWeight z₀ ρ ft h z from one_add_le_quotientWeight hzρ h] at h3
  have e : quotientSide A B f ft h z - quotientSide A B f ft m z =
      (quotientSide A B f ft h z - linearSide A B f gh wh z) +
      (linearSide A B f gh wh z - linearSide A B f gm wm z) -
      (quotientSide A B f ft m z - linearSide A B f gm wm z) := by abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

/-- On a small disc the difference quotients are bounded independently of the step. -/
theorem exists_quotient_bound {C : ℝ} (hC : IsAbsorptionConstant p d C)
    (hC0 : 0 ≤ C) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hδ : C * δ ≤ 1 / 4) {r : ℝ} (hr : 0 < r)
    (hrρ : 2 * r < ρ)
    (hsmall : C * r ^ (1 - 2 / p.toReal) * (L * weightBound p z₀ ρ ft) ≤ 1 / 4) :
    ∃ M, 0 ≤ M ∧ ∀ h : ℝ, h ≠ 0 → |h| ≤ r → ∀ z ∈ closedBall z₀ (r / 2),
      ‖diffQuotient timeVec h f z‖ ≤ M := by
  set χ : ContDiffBump z₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨S, hS⟩ := exists_slope_bound χ.contDiff χ.hasCompactSupport δ
  have hρ' := Real.rpow_nonneg hr.le (1 - 2 / p.toReal)
  have hS0 : 0 ≤ S := le_trans
    (mul_nonneg (by linarith [H.delta_nonneg]) (by positivity)) (hS 0)
  refine ⟨|C * r ^ (1 - 2 / p.toReal) *
    (L * weightBound p z₀ ρ ft + S * (eLpNorm ft p volume).toReal)|, abs_nonneg _,
    fun h hh hhr z hz => ?_⟩
  obtain ⟨hw, hwp, hws, hwt, hwws, hwwt⟩ := H.diffQuotient_sobolev h
  obtain ⟨hk, hkn⟩ := memLp_quotientWeight hp H.memLp_t z₀ ρ h
  have hn : (eLpNorm (fun z => L * quotientWeight z₀ ρ ft h z) p volume).toReal ≤
      L * weightBound p z₀ ρ ft := by
    rw [toReal_eLpNorm_const_mul H.bound_nonneg]
    exact mul_le_mul_of_nonneg_left hkn H.bound_nonneg
  have hR : ∀ᵐ z, z ∈ closedBall z₀ r → diffQuotient timeVec h fs z +
      A (z, f z) (diffQuotient timeVec h ft z) = quotientSide A B f ft h z ∧
      ‖quotientSide A B f ft h z‖ ≤
        |L * quotientWeight z₀ ρ ft h z| * ‖diffQuotient timeVec h f z‖ +
          |L * quotientWeight z₀ ρ ft h z| := by
    filter_upwards [H.quotient_equation (r := r) (h := h) (by linarith)] with z hzq hzr
    refine ⟨hzq hzr, (H.norm_quotientSide_le hzr (by linarith) hh).trans ?_⟩
    rw [one_add_le_quotientWeight (ρ := ρ) (closedBall_subset_closedBall (by linarith) hzr)]
    nlinarith [le_abs_self (L * quotientWeight z₀ ρ ft h z),
      norm_nonneg (diffQuotient timeVec h f z)]
  obtain ⟨-, -, -, -, hb, -, -⟩ := H.exists_bound_cut hC hC0 hp hr (by linarith) hδ χ.contDiff
    χ.tsupport_eq.le (fun x => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one) hS hw hwp hws hwt
    hwws hwwt (hk.const_mul L) (hk.const_mul L) (le_trans (by gcongr) hsmall) hR
  have h1 := hb z
  rw [χ.one_of_mem_closedBall hz, one_smul] at h1
  refine h1.trans (le_trans ?_ (le_abs_self _))
  have h2 : (eLpNorm (diffQuotient timeVec h f) p volume).toReal ≤ (eLpNorm ft p volume).toReal :=
    ENNReal.toReal_mono H.memLp_t.eLpNorm_lt_top.ne
      (eLpNorm_diffQuotient_le hp hp' H.continuous H.compactSupport H.memLp_t H.weak_t h)
  exact mul_le_mul_of_nonneg_left (add_le_add hn (mul_le_mul_of_nonneg_left h2 hS0))
    (mul_nonneg hC0 hρ')

/-- Cut off difference quotients of small steps are close, in the values and in the derivatives. -/
theorem cutQuotient_cauchy {C : ℝ} (hC : IsAbsorptionConstant p d C)
    (hC0 : 0 ≤ C) (hp : 1 ≤ p) (hp' : p ≠ ⊤) (hexp : 0 ≤ 1 - 2 / p.toReal) (hδ : C * δ ≤ 1 / 4)
    {r : ℝ} (hr : 0 < r) (hrρ : 2 * r < ρ)
    (hsmall : C * r ^ (1 - 2 / p.toReal) * (L * weightBound p z₀ ρ ft) ≤ 1 / 4)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ h : ℝ, h ≠ 0 → |h| ≤ r → ∀ z ∈ closedBall z₀ (r / 2),
      ‖diffQuotient timeVec h f z‖ ≤ M)
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ closedBall z₀ (r / 2))
    (hχ1 : ∀ x, |χ x| ≤ 1) {e : ℝ} (he : 0 < e) :
    ∃ τ > 0, τ ≤ r ∧ ∀ h m : ℝ, h ≠ 0 → m ≠ 0 → |h| ≤ τ → |m| ≤ τ →
      (∀ z, ‖χ z • diffQuotient timeVec h f z - χ z • diffQuotient timeVec m f z‖ ≤ e) ∧
      (eLpNorm (cutQuotientDeriv χ (1, 0) f fs h - cutQuotientDeriv χ (1, 0) f fs m) p
        volume).toReal ≤ e ∧
      (eLpNorm (cutQuotientDeriv χ (0, 1) f ft h - cutQuotientDeriv χ (0, 1) f ft m) p
        volume).toReal ≤ e := by
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall z₀ _).of_isClosed_subset (isClosed_tsupport χ) hχs
  obtain ⟨S, hS⟩ := exists_slope_bound hχ hχc δ
  have hS0 : 0 ≤ S := le_trans
    (mul_nonneg (by linarith [H.delta_nonneg]) (by positivity)) (hS 0)
  have hL := H.bound_nonneg
  set W := weightBound p z₀ ρ ft
  have hW : 0 ≤ W := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  set α := (r / 2) ^ (1 - 2 / p.toReal)
  have hα : 0 ≤ α := Real.rpow_nonneg (by linarith) _
  set Q := C * (α + 1) + 1
  have hQ : 0 < Q := by positivity
  obtain ⟨η, hη, hηQ⟩ : ∃ η > 0, Q * (η * (1 + M) * (2 * W)) ≤ e / 2 :=
    ⟨e / (2 * (Q * (1 + M) * (2 * W) + 1)), by positivity, by
      rw [show Q * (e / (2 * (Q * (1 + M) * (2 * W) + 1)) * (1 + M) * (2 * W)) =
        e / 2 * ((Q * (1 + M) * (2 * W)) / (Q * (1 + M) * (2 * W) + 1)) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))⟩
  have hPc : IsCompact (closedBall z₀ ρ ×ˢ closedBall u₀ ε) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨τ₁, hτ₁, hτA⟩ := exists_step_bound hPc (E := (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ]
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) H.continuous_deriv.1 hη
  obtain ⟨τ₂, hτ₂, hτB⟩ := exists_step_bound hPc (E := (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ]
    (Fin d → ℂ)) H.continuous_deriv.2 hη
  have hcont : Continuous fun h : ℝ => h • timeVec := by fun_prop
  have ha : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      L * (1 + M) * (eLpNorm (fun z => ft (z + h • timeVec) - ft z) p volume).toReal +
        S * (eLpNorm (fun z => diffQuotient timeVec h f z - ft z) p volume).toReal ≤
      e / (4 * Q) := by
    have t1 : Tendsto (fun h : ℝ => eLpNorm (fun z => ft (z + h • timeVec) - ft z) p volume)
        (𝓝[≠] 0) (𝓝 0) := (tendsto_eLpNorm_comp_add_sub hp hp' H.memLp_t).comp
      ((by simpa using hcont.tendsto 0 : Tendsto (fun h : ℝ => h • timeVec) (𝓝 0) (𝓝 0)).mono_left
        nhdsWithin_le_nhds)
    have t2 := tendsto_eLpNorm_diffQuotient_sub hp hp' H.continuous H.compactSupport H.memLp_t
      H.weak_t
    have t3 := (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t1).const_mul (L * (1 + M))).add
      (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t2).const_mul S)
    exact t3.eventually_le_const (by simpa using div_pos he (by positivity : (0 : ℝ) < 4 * Q))
  obtain ⟨τ₃, hτ₃, hτ⟩ := Metric.mem_nhdsWithin_iff.1 ha
  refine ⟨min (min r (τ₃ / 2)) (min τ₁ τ₂ / (1 + M)),
    lt_min (lt_min hr (by positivity)) (div_pos (lt_min hτ₁ hτ₂) (by positivity)),
    (min_le_left _ _).trans (min_le_left _ _), fun h m hh hm hhτ hmτ => ?_⟩
  have hhr : |h| ≤ r := hhτ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmr : |m| ≤ r := hmτ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsm : ∀ {x : ℝ}, x ≠ 0 → |x| ≤ min (min r (τ₃ / 2)) (min τ₁ τ₂ / (1 + M)) →
      L * (1 + M) * (eLpNorm (fun z => ft (z + x • timeVec) - ft z) p volume).toReal +
        S * (eLpNorm (fun z => diffQuotient timeVec x f z - ft z) p volume).toReal ≤
      e / (4 * Q) := fun {x} hx hxτ => hτ ⟨by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith [hxτ.trans ((min_le_left _ _).trans (min_le_right r (τ₃ / 2)))], hx⟩
  obtain ⟨hw₁, hwp₁, hws₁, hwt₁, hwws₁, hwwt₁⟩ := H.diffQuotient_sobolev h
  obtain ⟨hw₂, hwp₂, hws₂, hwt₂, hwws₂, hwwt₂⟩ := H.diffQuotient_sobolev m
  obtain ⟨hk₁, hkn₁⟩ := memLp_quotientWeight hp H.memLp_t z₀ ρ h
  obtain ⟨hk₂, hkn₂⟩ := memLp_quotientWeight hp H.memLp_t z₀ ρ m
  have hg : ∀ x : ℝ, MemLp (fun z => ft (z + x • timeVec)) p volume := fun x =>
    H.memLp_t.comp_measurePreserving (measurePreserving_add_right volume _)
  set G₁ : ℝ × ℝ → ℝ := fun z =>
    η * (1 + M) * (quotientWeight z₀ ρ ft h z + quotientWeight z₀ ρ ft m z)
  set G₂ : ℝ × ℝ → ℝ := fun z => L * (1 + M) * ‖ft (z + h • timeVec) - ft (z + m • timeVec)‖
  have hG₁ : MemLp G₁ p volume := (hk₁.add hk₂).const_mul _
  have hG₂ : MemLp G₂ p volume := ((hg h).sub (hg m)).norm.const_mul _
  have hR : ∀ᵐ z, z ∈ closedBall z₀ (r / 2) →
      (diffQuotient timeVec h fs z - diffQuotient timeVec m fs z) +
        A (z, f z) (diffQuotient timeVec h ft z - diffQuotient timeVec m ft z) =
        quotientSide A B f ft h z - quotientSide A B f ft m z ∧
      ‖quotientSide A B f ft h z - quotientSide A B f ft m z‖ ≤
        |L * quotientWeight z₀ ρ ft h z| *
          ‖diffQuotient timeVec h f z - diffQuotient timeVec m f z‖ + |G₁ z + G₂ z| := by
    filter_upwards [H.quotient_equation (r := r / 2) (h := h) (by linarith),
      H.quotient_equation (r := r / 2) (h := m) (by linarith)] with z e₁ e₂ hz
    refine ⟨by rw [map_sub, ← e₁ hz, ← e₂ hz]; abel, ?_⟩
    refine (H.norm_quotientSide_sub_le hz (by linarith) (by linarith) hh hm hη.le
      (hM h hh hhr z hz) (hM m hm hmr z hz) fun X hX hd => ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (le_abs_self _))
    obtain ⟨hY, -⟩ := H.mem_domain hz (show r / 2 + |h| < ρ by linarith)
    have hd' : dist X (z, f z) ≤ min τ₁ τ₂ := hd.trans (by
      rw [← le_div_iff₀ (by positivity)]
      exact max_le (hhτ.trans (min_le_right _ _)) (hmτ.trans (min_le_right _ _)))
    exact ⟨hτA X hX _ hY (hd'.trans (min_le_left _ _)),
      hτB X hX _ hY (hd'.trans (min_le_right _ _))⟩
  have hks : C * (r / 2) ^ (1 - 2 / p.toReal) *
      (eLpNorm (fun z => L * quotientWeight z₀ ρ ft h z) p volume).toReal ≤ 1 / 4 := by
    refine le_trans ?_ hsmall
    rw [toReal_eLpNorm_const_mul hL]
    gcongr
    linarith
  obtain ⟨-, -, -, -, hb, hbs, hbt⟩ := H.exists_bound_cut hC hC0 hp (half_pos hr) (by linarith) hδ
    hχ hχs hχ1 hS (hw₁.sub hw₂) (hwp₁.sub hwp₂) (hws₁.sub hws₂) (hwt₁.sub hwt₂)
    ((hwws₁.add (hwws₂.const_smul (-1))).congr (.of_forall fun z => by simp [sub_eq_add_neg])
      (.of_forall fun z => by simp [sub_eq_add_neg]))
    ((hwwt₁.add (hwwt₂.const_smul (-1))).congr (.of_forall fun z => by simp [sub_eq_add_neg])
      (.of_forall fun z => by simp [sub_eq_add_neg]))
    (hk₁.const_mul L) (hG₁.add hG₂) hks hR
  set N := (eLpNorm (fun z => G₁ z + G₂ z) p volume).toReal + S * (eLpNorm (fun z =>
    diffQuotient timeVec h f z - diffQuotient timeVec m f z) p volume).toReal
  have hN : Q * N ≤ e := by
    have a1 : (eLpNorm (fun z => G₁ z + G₂ z) p volume).toReal ≤ η * (1 + M) * (2 * W) +
        L * (1 + M) * ((eLpNorm (fun z => ft (z + h • timeVec) - ft z) p volume).toReal +
          (eLpNorm (fun z => ft (z + m • timeVec) - ft z) p volume).toReal) := by
      refine (toReal_eLpNorm_le_add hp hG₁ hG₂ (.of_forall fun z => norm_add_le _ _)).trans ?_
      simp only [G₁, G₂]
      rw [toReal_eLpNorm_const_mul (by positivity), toReal_eLpNorm_const_mul (by positivity),
        eLpNorm_norm]
      gcongr
      · refine (toReal_eLpNorm_le_add hp hk₁ hk₂ (.of_forall fun z => norm_add_le _ _)).trans ?_
        linarith
      · exact toReal_eLpNorm_le_add hp ((hg h).sub H.memLp_t) ((hg m).sub H.memLp_t)
          (.of_forall fun z => norm_sub_le_norm_sub_add_norm_sub _ (ft z) _ |>.trans_eq
            (by simp [norm_sub_rev (ft z)]))
    have a2 : (eLpNorm (fun z => diffQuotient timeVec h f z - diffQuotient timeVec m f z) p
        volume).toReal ≤
        (eLpNorm (fun z => diffQuotient timeVec h f z - ft z) p volume).toReal +
        (eLpNorm (fun z => diffQuotient timeVec m f z - ft z) p volume).toReal :=
      toReal_eLpNorm_le_add hp (hwp₁.sub H.memLp_t) (hwp₂.sub H.memLp_t)
        (.of_forall fun z => norm_sub_le_norm_sub_add_norm_sub _ (ft z) _ |>.trans_eq
          (by simp [norm_sub_rev (ft z)]))
    have a3 := mul_le_mul_of_nonneg_left a2 hS0
    have a4 := hsm hh hhτ
    have a5 := hsm hm hmτ
    have a6 : Q * (e / (4 * Q)) = e / 4 := by field_simp
    have a7 := mul_le_mul_of_nonneg_left (add_le_add a4 a5) hQ.le
    have a8 := mul_le_mul_of_nonneg_left (add_le_add a1 a3) hQ.le
    linarith
  have hN0 : 0 ≤ N := by positivity
  have hQ1 : C * N ≤ Q * N := mul_le_mul_of_nonneg_right (by nlinarith) hN0
  refine ⟨fun z => ?_, ?_, ?_⟩
  · rw [← smul_sub]
    exact (hb z).trans ((mul_le_mul_of_nonneg_right (by nlinarith) hN0).trans hN)
  · refine le_trans (le_of_eq ?_) (hbs.trans (hQ1.trans hN))
    congr 2
    funext z
    simp only [Pi.sub_apply, cutQuotientDeriv, smul_sub]
    abel
  · refine le_trans (le_of_eq ?_) (hbt.trans (hQ1.trans hN))
    congr 2
    funext z
    simp only [Pi.sub_apply, cutQuotientDeriv, smul_sub]
    abel

end IsLocalSolution

end FloerAnalysis.GLUA
