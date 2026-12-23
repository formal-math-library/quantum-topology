/-
Weighted bounds on the first derivatives of solutions of systems of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracSystem.Garding
import Canon.Lemmas.Analysis.NahmPole.WeightedEstimate

/-!
# Weighted bounds on first derivatives

For a system `∑ i, a i ∂ᵢ` of Dirac type with coefficients that are smooth up to `t = 0`, the
derivatives of a function supported in `t > 0` are bounded in `t ^ s` times square mean by the
image in the same weight and the function with one power of `t` less: apply the inequality of
Gårding to `t ^ s • u`.  Together with the inequality at a pole this gives the weighted edge
Sobolev norm of first order.

## Main results

* `NahmPole.exists_sum_integral_weight_fderiv_le`: the bound.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A power of the normal coordinate times a function supported in `t > 0` keeps its
differentiability. -/
theorem contDiff_weight_smul {t : E →L[ℝ] ℝ} {u : E → F} {n : ℕ∞} (hu : ContDiff ℝ n u)
    (ht : ∀ x ∈ tsupport u, 0 < t x) (s : ℝ) : ContDiff ℝ n fun x => t x ^ s • u x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport u
  · exact (contDiffAt_weight t s (ht x hx)).smul hu.contDiffAt
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp [hy]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a weighted function. -/
theorem fderiv_weight_smul {t : E →L[ℝ] ℝ} {u : E → F} (hu : ContDiff ℝ 1 u) (s : ℝ) {x : E}
    (hx : 0 < t x) (w : E) :
    fderiv ℝ (fun y => t y ^ s • u y) x w =
      t x ^ s • fderiv ℝ u x w + (s * t x ^ (s - 1) * t w) • u x := by
  rw [show fderiv ℝ (fun y => t y ^ s • u y) x = _ from
    ((hasFDerivAt_weight t s hx).smul (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  simp [mul_assoc]

/-- **Weighted first derivatives.**  On functions supported in a compact set and in `t > 0`, a
system of Dirac type bounds the first derivatives in `t ^ (2 s)` times square mean up to the
function in `t ^ (2 s - 2)`. -/
theorem exists_sum_integral_weight_fderiv_le (t : E →L[ℝ] ℝ) {K : Set E} (hK : IsCompact K)
    (v : ι → E) {a : ι → E → F →L[ℝ] F} {B : ι → ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ}
    (ha : ∀ i, Continuous (a i))
    (hab : ∀ i j x p q, ⟪a i x p, a j x q⟫ = ⟪p, B i j x q⟫)
    (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (hG : ∀ i j, ContDiff ℝ 1 (G i j))
    (hBG : ∀ i j x, B i j x + B j i x = (2 * G i j x) • ContinuousLinearMap.id ℝ F)
    {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ K, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → F, ContDiff ℝ 2 u → tsupport u ⊆ K →
      (∀ x ∈ tsupport u, 0 < t x) →
        ∑ i, ∫ x, t x ^ (2 * s) * ‖fderiv ℝ u x (v i)‖ ^ 2 ∂μ ≤
          C * (∫ x, t x ^ (2 * s) * ‖∑ i, a i x (fderiv ℝ u x (v i))‖ ^ 2 ∂μ) +
            C * ∫ x, t x ^ (2 * s - 2) * ‖u x‖ ^ 2 ∂μ := by
  obtain ⟨C₀, hC₀, hGd⟩ :=
    DiracSystem.exists_sum_integral_sq_le (μ := μ) hK v hab hB hG hBG hc hpos
  have cb : Continuous fun x => ∑ i, |s * t (v i)| * ‖a i x‖ :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (ha i).norm
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn cb.continuousOn
  obtain ⟨D₀, hD₀⟩ := hK.exists_bound_of_continuousOn t.continuous.continuousOn
  set M := max M₀ 0
  set D := max D₀ 0
  set L := ∑ i, (s * t (v i)) ^ 2
  refine ⟨max (8 / c) (4 / c * (2 * M ^ 2 + C₀ * D ^ 2) + 2 * L),
    le_max_of_le_left (by positivity), fun u hu hsK ht => ?_⟩
  have hs : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport u).trans hsK)
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  set w : E → F := fun x => t x ^ s • u x with hw_def
  have hw : ContDiff ℝ 2 w := contDiff_weight_smul (n := 2) hu ht s
  have hwK : tsupport w ⊆ K := by
    refine (closure_mono ?_).trans hsK
    exact fun x hx => by contrapose! hx; simp [hw_def, Function.notMem_support.1 hx]
  set P : E → F := fun x => ∑ i, a i x (fderiv ℝ u x (v i))
  set Q : E → F := fun x => ∑ i, a i x (fderiv ℝ w x (v i))
  set N : E → ℝ := fun x => t x ^ (2 * s - 2) * ‖u x‖ ^ 2
  set D' : ι → E → ℝ := fun i x => t x ^ (2 * s) * ‖fderiv ℝ u x (v i)‖ ^ 2
  have cw : ∀ r : ℝ, ∀ x, 0 < t x → ContinuousAt (fun y => t y ^ r) x := fun r x hx =>
    (hasFDerivAt_weight t r hx).continuousAt
  have cd : ∀ i, Continuous fun x => fderiv ℝ u x (v i) := fun i =>
    (hu.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have cdw : ∀ i, Continuous fun x => fderiv ℝ w x (v i) := fun i =>
    (hw.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have cP : Continuous P := continuous_finsetSum _ fun i _ => (ha i).clm_apply (cd i)
  have cQ : Continuous Q := continuous_finsetSum _ fun i _ => (ha i).clm_apply (cdw i)
  have z : ∀ x ∉ tsupport u, u x = 0 ∧ w x = 0 ∧ (∀ i, fderiv ℝ u x (v i) = 0) ∧
      ∀ i, fderiv ℝ w x (v i) = 0 := fun x hx => by
    have hxw : x ∉ tsupport w := fun h => hx (closure_mono (fun y hy => by
      contrapose! hy; simp [hw_def, Function.notMem_support.1 hy]) h)
    exact ⟨image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hxw,
      fun i => by simp [fderiv_of_notMem_tsupport ℝ hx],
      fun i => by simp [fderiv_of_notMem_tsupport ℝ hxw]⟩
  have iN : Integrable N μ := integrable_of_support hs ht
    (fun x hx => (cw _ x hx).mul (hu.continuous.norm.pow 2).continuousAt)
    fun x hx => by simp [N, (z x hx).1]
  have iD : ∀ i, Integrable (D' i) μ := fun i => integrable_of_support hs ht
    (fun x hx => (cw _ x hx).mul ((cd i).norm.pow 2).continuousAt)
    fun x hx => by simp [D', (z x hx).2.2.1]
  have iP : Integrable (fun x => t x ^ (2 * s) * ‖P x‖ ^ 2) μ := integrable_of_support hs ht
    (fun x hx => (cw _ x hx).mul (cP.norm.pow 2).continuousAt)
    fun x hx => by simp [P, (z x hx).2.2.1]
  have iQ : Integrable (fun x => ‖Q x‖ ^ 2) μ := integrable_of_support hs ht
    (fun x _ => (cQ.norm.pow 2).continuousAt) fun x hx => by simp [Q, (z x hx).2.2.2]
  have iw : Integrable (fun x => ‖w x‖ ^ 2) μ := integrable_of_support hs ht
    (fun x _ => (hw.continuous.norm.pow 2).continuousAt) fun x hx => by simp [(z x hx).2.1]
  have iDw : ∀ i, Integrable (fun x => ‖fderiv ℝ w x (v i)‖ ^ 2) μ := fun i =>
    integrable_of_support hs ht (fun x _ => ((cdw i).norm.pow 2).continuousAt)
      fun x hx => by simp [(z x hx).2.2.2]
  have hpt : ∀ x, (‖Q x‖ ^ 2 ≤ 2 * (t x ^ (2 * s) * ‖P x‖ ^ 2) + 2 * M ^ 2 * N x) ∧
      ‖w x‖ ^ 2 ≤ D ^ 2 * N x ∧
      ∀ i, D' i x ≤ 2 * ‖fderiv ℝ w x (v i)‖ ^ 2 + 2 * (s * t (v i)) ^ 2 * N x := by
    intro x
    by_cases hx : x ∈ tsupport u
    · have hT := ht x hx
      have e2 : t x ^ (2 * s) = (t x ^ s) ^ 2 := by
        rw [sq, ← Real.rpow_add hT]; ring_nf
      have e1 : t x ^ (2 * s - 2) = (t x ^ (s - 1)) ^ 2 := by
        rw [sq, ← Real.rpow_add hT]; ring_nf
      have hp := Real.rpow_pos_of_pos hT s
      have hp1 := Real.rpow_pos_of_pos hT (s - 1)
      have hd := fun i => fderiv_weight_smul hu1 s hT (v i)
      have sq2 : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := fun p q => by
        nlinarith [sq_nonneg (p - q)]
      refine ⟨?_, ?_, fun i => ?_⟩
      · have eQ : Q x = t x ^ s • P x + ∑ i, (s * t x ^ (s - 1) * t (v i)) • a i x (u x) := by
          simp [Q, P, hw_def, hd, map_add, map_smul, Finset.sum_add_distrib, Finset.smul_sum]
        have hr : ‖∑ i, (s * t x ^ (s - 1) * t (v i)) • a i x (u x)‖ ≤
            M * (t x ^ (s - 1) * ‖u x‖) := by
          calc _ ≤ ∑ i, |s * t (v i)| * ‖a i x‖ * (t x ^ (s - 1) * ‖u x‖) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
                rw [norm_smul, Real.norm_eq_abs, mul_right_comm, abs_mul, abs_of_pos hp1]
                calc _ ≤ |s * t (v i)| * t x ^ (s - 1) * (‖a i x‖ * ‖u x‖) := by
                      gcongr; exact (a i x).le_opNorm _
                  _ = _ := by ring
            _ ≤ M * (t x ^ (s - 1) * ‖u x‖) := by
                rw [← Finset.sum_mul]
                gcongr
                exact ((le_abs_self _).trans (hM₀ x (hsK hx))).trans (le_max_left _ _)
        have hb : ‖Q x‖ ≤ t x ^ s * ‖P x‖ + M * (t x ^ (s - 1) * ‖u x‖) := by
          rw [eQ]
          refine (norm_add_le _ _).trans (add_le_add ?_ hr)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]
        simp only [N, e1, e2]
        refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ((sq2 _ _).trans (le_of_eq ?_))
        ring
      · have hTD : t x ≤ D :=
          ((le_abs_self _).trans (hD₀ x (hsK hx))).trans (le_max_left _ _)
        have e : ‖w x‖ = t x * (t x ^ (s - 1) * ‖u x‖) := by
          rw [hw_def, norm_smul, Real.norm_eq_abs, abs_of_pos hp, ← mul_assoc, mul_comm (t x),
            ← Real.rpow_add_one hT.ne']
          ring_nf
        simp only [N, e1, e]
        calc (t x * (t x ^ (s - 1) * ‖u x‖)) ^ 2 = t x ^ 2 * ((t x ^ (s - 1)) ^ 2 * ‖u x‖ ^ 2) := by
              ring
          _ ≤ _ := by gcongr
      · have hb : t x ^ s * ‖fderiv ℝ u x (v i)‖ ≤
            ‖fderiv ℝ w x (v i)‖ + |s * t (v i)| * (t x ^ (s - 1) * ‖u x‖) := by
          have e : ‖t x ^ s • fderiv ℝ u x (v i)‖ ≤ ‖fderiv ℝ w x (v i)‖ +
              ‖(s * t x ^ (s - 1) * t (v i)) • u x‖ := by
            rw [eq_sub_of_add_eq (hd i).symm]
            exact norm_sub_le _ _
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp] at e
          refine e.trans (le_of_eq ?_)
          rw [mul_right_comm s, abs_mul, abs_of_pos hp1]
          ring
        simp only [D', N, e1, e2, ← mul_pow]
        refine (pow_le_pow_left₀ (by positivity) hb 2).trans ((sq2 _ _).trans (le_of_eq ?_))
        rw [mul_pow, sq_abs]
        ring
    · simp [N, D', Q, P, (z x hx).1, (z x hx).2.1, (z x hx).2.2.1, (z x hx).2.2.2]
  have k1 : ∫ x, ‖Q x‖ ^ 2 ∂μ ≤
      2 * (∫ x, t x ^ (2 * s) * ‖P x‖ ^ 2 ∂μ) + 2 * M ^ 2 * ∫ x, N x ∂μ := by
    have := integral_mono iQ ((iP.const_mul 2).add (iN.const_mul (2 * M ^ 2))) fun x => (hpt x).1
    simp only [Pi.add_apply] at this
    rwa [integral_add (iP.const_mul 2) (iN.const_mul _), integral_const_mul,
      integral_const_mul] at this
  have k2 : ∫ x, ‖w x‖ ^ 2 ∂μ ≤ D ^ 2 * ∫ x, N x ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono iw (iN.const_mul _) fun x => (hpt x).2.1
  have k3 : ∑ i, ∫ x, D' i x ∂μ ≤
      2 * (∑ i, ∫ x, ‖fderiv ℝ w x (v i)‖ ^ 2 ∂μ) + 2 * L * ∫ x, N x ∂μ := by
    simp only [L, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := integral_mono (iD i) (((iDw i).const_mul 2).add
      (iN.const_mul (2 * (s * t (v i)) ^ 2))) fun x => (hpt x).2.2 i
    simp only [Pi.add_apply] at this
    rwa [integral_add ((iDw i).const_mul 2) (iN.const_mul _), integral_const_mul,
      integral_const_mul] at this
  have k0 : c / 2 * ∑ i, ∫ x, ‖fderiv ℝ w x (v i)‖ ^ 2 ∂μ ≤
      ∫ x, ‖Q x‖ ^ 2 ∂μ + C₀ * ∫ x, ‖w x‖ ^ 2 ∂μ := hGd w hw hwK
  have k4 : ∑ i, ∫ x, ‖fderiv ℝ w x (v i)‖ ^ 2 ∂μ ≤
      2 / c * (2 * (∫ x, t x ^ (2 * s) * ‖P x‖ ^ 2 ∂μ) +
        (2 * M ^ 2 + C₀ * D ^ 2) * ∫ x, N x ∂μ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left k2 hC₀]
  have hN0 : 0 ≤ ∫ x, N x ∂μ := integral_nonneg fun x => by
    by_cases hx : x ∈ tsupport u
    · have := ht x hx; positivity
    · simp [N, (z x hx).1]
  have hP0 : 0 ≤ ∫ x, t x ^ (2 * s) * ‖P x‖ ^ 2 ∂μ := integral_nonneg fun x => by
    by_cases hx : x ∈ tsupport u
    · have := ht x hx; positivity
    · simp [P, (z x hx).2.2.1]
  calc ∑ i, ∫ x, D' i x ∂μ
      ≤ 2 * (2 / c * (2 * (∫ x, t x ^ (2 * s) * ‖P x‖ ^ 2 ∂μ) +
          (2 * M ^ 2 + C₀ * D ^ 2) * ∫ x, N x ∂μ)) + 2 * L * ∫ x, N x ∂μ := by linarith
    _ = 8 / c * (∫ x, t x ^ (2 * s) * ‖P x‖ ^ 2 ∂μ) +
          (4 / c * (2 * M ^ 2 + C₀ * D ^ 2) + 2 * L) * ∫ x, N x ∂μ := by ring
    _ ≤ _ := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _

end NahmPole
