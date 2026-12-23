/-
Peak sections at a point of a contact submanifold of a Euclidean space.
-/
import Canon.Lemmas.ContactOpenBook.Bounds
import Canon.Lemmas.ContactOpenBook.ScaledBound
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Peaks

At a point `p` of the manifold the peak of parameter `k` is a Gaussian in the tangent coordinates
`(τ, ζ)` at the scale `1 / √k`, with a phase that follows the contact form to second order, cut
off at the radius `ℓ / √k`.  A term is a peak times `c₁ + c₂ √k ζ`.  Multiplied by the inverse
of the phase at a point `q`, a term has a bound at the scale that is polynomial in `ℓ`.

## Main results

* `ContactOpenBook.Ambient.term_eq_zero`: terms vanish far from their centre.
* `ContactOpenBook.Ambient.Bounds.isScaledBound_gauge_term`: the bound at the scale.
-/

open scoped ContDiff ComplexConjugate
open Set Metric

noncomputable section

namespace ContactOpenBook

/-- A smooth function that is one up to `1` and zero from `4` on. -/
def cutoff (x : ℝ) : ℝ := Real.smoothTransition ((4 - x) / 3)

/-- The cut-off is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 3)

/-- The cut-off is one up to `1`. -/
theorem cutoff_eq_one {x : ℝ} (h : x ≤ 1) : cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off is zero from `4` on. -/
theorem cutoff_eq_zero {x : ℝ} (h : 4 ≤ x) : cutoff x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

namespace Ambient

variable {N : ℕ} (A : Ambient N)

/-- The phase: a primitive of the one-form to second order at `p`. -/
def phase (p y : Space N) : ℝ := A.a p (y - p) + fderiv ℝ A.a p (y - p) (y - p) / 2

/-- A quarter of the squared length of the tangent coordinates. -/
def weight (p y : Space N) : ℝ := (‖A.zeta p (y - p)‖ ^ 2 + A.tau p (y - p) ^ 2) / 4

/-- The Gaussian with its phase. -/
def gaussian (k : ℝ) (p y : Space N) : ℂ :=
  Complex.exp (-((k * A.weight p y : ℝ) : ℂ) + ((k * A.phase p y : ℝ) : ℂ) * Complex.I)

/-- The peak: the Gaussian cut off at the radius `ℓ / √k`. -/
def peak (k ℓ : ℝ) (p y : Space N) : ℂ :=
  A.gaussian k p y * (cutoff (k * ‖y - p‖ ^ 2 / ℓ ^ 2) : ℂ)

/-- A term: the peak times a complex affine function of the rescaled coordinate of the plane. -/
def term (k ℓ : ℝ) (p : Space N) (c : ℂ × ℂ) (y : Space N) : ℂ :=
  (c.1 + c.2 * ((√k : ℂ) * A.zeta p (y - p))) * A.peak k ℓ p y

/-- A function multiplied by the inverse of the phase at `q`. -/
def gauge (k : ℝ) (q : Space N) (S : Space N → ℂ) (y : Space N) : ℂ :=
  Complex.exp (-((k * A.phase q y : ℝ) : ℂ) * Complex.I) * S y

/-- The phase is smooth. -/
theorem contDiff_phase (p : Space N) : ContDiff ℝ ∞ (A.phase p) :=
  ((A.a p).contDiff.comp (contDiff_id.sub contDiff_const)).add
    ((((fderiv ℝ A.a p).contDiff.comp (contDiff_id.sub contDiff_const)).clm_apply
      (contDiff_id.sub contDiff_const)).div_const 2)

/-- The weight is smooth. -/
theorem contDiff_weight (p : Space N) : ContDiff ℝ ∞ (A.weight p) :=
  (((A.zeta p).contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ |>.add
    (((A.tau p).contDiff.comp (contDiff_id.sub contDiff_const)).pow 2)).div_const 4

/-- The Gaussian is smooth. -/
theorem contDiff_gaussian (k : ℝ) (p : Space N) : ContDiff ℝ ∞ (A.gaussian k p) :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (A.contDiff_weight p))).neg.add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (A.contDiff_phase p))).mul
        contDiff_const))

/-- The argument of the cut-off is smooth. -/
theorem contDiff_cutoff_arg (k ℓ : ℝ) (p : Space N) :
    ContDiff ℝ ∞ fun y : Space N => cutoff (k * ‖y - p‖ ^ 2 / ℓ ^ 2) :=
  contDiff_cutoff.comp
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const _)

/-- The peak is smooth. -/
theorem contDiff_peak (k ℓ : ℝ) (p : Space N) : ContDiff ℝ ∞ (A.peak k ℓ p) :=
  (A.contDiff_gaussian k p).mul (Complex.ofRealCLM.contDiff.comp (contDiff_cutoff_arg k ℓ p))

/-- A term is smooth. -/
theorem contDiff_term (k ℓ : ℝ) (p : Space N) (c : ℂ × ℂ) : ContDiff ℝ ∞ (A.term k ℓ p c) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_const.mul
    ((A.zeta p).contDiff.comp (contDiff_id.sub contDiff_const))))).mul (A.contDiff_peak k ℓ p)

/-- The Gaussian has norm `exp (-k weight)`. -/
theorem norm_gaussian (k : ℝ) (p y : Space N) :
    ‖A.gaussian k p y‖ = Real.exp (-(k * A.weight p y)) := by
  simp [gaussian, Complex.norm_exp]

/-- Terms vanish far from their centres. -/
theorem term_eq_zero {k ℓ : ℝ} (hℓ : 0 < ℓ) {p y : Space N} (h : 4 * ℓ ^ 2 ≤ k * ‖y - p‖ ^ 2)
    (c : ℂ × ℂ) : A.term k ℓ p c y = 0 := by
  simp [term, peak, cutoff_eq_zero ((le_div_iff₀ (by positivity)).2 h)]

/-- The phase at `p` minus the phase at `q`, expanded at `q`. -/
theorem mul_phase_sub {k : ℝ} (hk : 0 ≤ k) (p q y : Space N) :
    k * A.phase p y - k * A.phase q y = k * A.a p (q - p) +
      (√k • ((√k • (A.a p - A.a q)) (y - q)) +
        ((1 / 2 : ℝ) • ∑ i, (√k • EuclideanSpace.proj i (y - p)) *
            (√k • fderiv ℝ A.a p (EuclideanSpace.single i 1) (y - p)) +
          (-(1 / 2) : ℝ) • ∑ i, (√k • EuclideanSpace.proj i (y - q)) *
            (√k • fderiv ℝ A.a q (EuclideanSpace.single i 1) (y - q)))) := by
  have hQ : ∀ (L : Space N →L[ℝ] Space N →L[ℝ] ℝ) (h : Space N),
      L h h = ∑ i, EuclideanSpace.proj i h * L (EuclideanSpace.single i 1) h := fun L h => by
    conv_lhs => arg 1; arg 2; rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr h]
    simp [sum_apply]
  have hs : ∀ u v : ℝ, (√k • u) * (√k • v) = k * (u * v) := fun u v => by
    rw [smul_eq_mul, smul_eq_mul, mul_mul_mul_comm, Real.mul_self_sqrt hk]
  simp only [hs, ← Finset.mul_sum, ← hQ, phase]
  rw [smul_apply, sub_apply, smul_smul, Real.mul_self_sqrt hk]
  simp only [smul_eq_mul]
  rw [show A.a p (y - q) = A.a p (y - p) - A.a p (q - p) by rw [← map_sub,
      sub_sub_sub_cancel_right]]
  ring

/-- The weight as a product of rescaled coordinates. -/
theorem mul_weight {k : ℝ} (hk : 0 ≤ k) (p y : Space N) :
    ((k * A.weight p y : ℝ) : ℂ) = (1 / 4 : ℝ) • ((√k • A.zeta p (y - p)) *
      Complex.conjCLE (√k • A.zeta p (y - p)) +
        Complex.ofRealCLM ((√k • A.tau p (y - p)) * (√k • A.tau p (y - p)))) := by
  have h : ((√k : ℂ) * (√k : ℂ)) = (k : ℂ) := by exact_mod_cast Real.mul_self_sqrt hk
  simp only [weight, Complex.real_smul, smul_eq_mul, Complex.ofRealCLM_apply, Complex.sq_norm,
    Complex.conjCLE_apply, map_mul, Complex.conj_ofReal]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  linear_combination (-(1 / 4 : ℂ) * (conj (A.zeta p (y - p)) * A.zeta p (y - p) +
    (A.tau p (y - p) : ℂ) ^ 2)) * h

namespace Bounds

variable {A} {C δ : ℝ} (hB : A.Bounds C δ)
include hB

omit hB in
/-- A point near `q` is near a point `p` near `q`. -/
theorem norm_sub_le_of_mem_ball {k ℓ : ℝ} (hℓ : 2 ≤ ℓ) {p q y : Space N}
    (hpq : ‖p - q‖ ≤ 3 * ℓ / √k) (hy : y ∈ ball q (2 / √k)) : ‖y - p‖ ≤ 5 * ℓ / √k := by
  calc ‖y - p‖ ≤ ‖y - q‖ + ‖q - p‖ := norm_sub_le_norm_sub_add_norm_sub y q p
    _ ≤ 2 / √k + 3 * ℓ / √k := add_le_add (by rw [← dist_eq_norm]; exact (mem_ball.1 hy).le)
        (by rwa [norm_sub_rev])
    _ ≤ 5 * ℓ / √k := by rw [← add_div]; gcongr; linarith

/-- The second-order part of a phase is bounded at the scale. -/
theorem isScaledBound_quadratic {k R : ℝ} (hk : 0 < k) (hR : 1 ≤ R) {U : Set (Space N)}
    (hUo : IsOpen U)
    {r : Space N} (hr : r ∈ A.carrier) (hU : ∀ y ∈ U, ‖y - r‖ ≤ R / √k) :
    IsScaledBound k (4 * N * C * R ^ 2) U fun y => ∑ i, (√k • EuclideanSpace.proj i (y - r)) *
      (√k • fderiv ℝ A.a r (EuclideanSpace.single i 1) (y - r)) := by
  refine (IsScaledBound.sum hUo Finset.univ (b := fun _ => 4 * (1 * R) * (C * R)) fun i _ =>
    (IsScaledBound.linear_sub (EuclideanSpace.proj i : Space N →L[ℝ] ℝ) ?_ hR hk hU).mul hUo
      (IsScaledBound.linear_sub (fderiv ℝ A.a r (EuclideanSpace.single i 1)) ?_ hR hk hU)).mono
        (le_of_eq ?_)
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact PiLp.norm_apply_le v i
  · exact ((fderiv ℝ A.a r).le_opNorm _).trans (by simpa using hB.fderiv_a_le r hr)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- The weight is bounded at the scale. -/
theorem isScaledBound_weight {k R : ℝ} (hk : 0 < k) (hR : 1 ≤ R) {U : Set (Space N)}
    (hUo : IsOpen U)
    {r : Space N} (hr : r ∈ A.carrier) (hU : ∀ y ∈ U, ‖y - r‖ ≤ R / √k) :
    IsScaledBound k (5 * C ^ 6 * R ^ 2) U fun y => ((k * A.weight r y : ℝ) : ℂ) := by
  have hC : (0 : ℝ) ≤ C := le_trans zero_le_one hB.one_le
  have hZ := IsScaledBound.linear_sub (A.zeta r) (hB.norm_zeta_le hr) hR hk hU
  have hZc := IsScaledBound.linear_sub ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (A.zeta r))
    (K := 2 * C ^ 3) (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      simpa using (A.zeta r).le_of_opNorm_le (hB.norm_zeta_le hr) v) hR hk hU
  have hτ := IsScaledBound.linear_sub (A.tau r) (hB.norm_tau_le hr) hR hk hU
  refine ((((hZ.mul hUo hZc).add hUo ((hτ.mul hUo hτ).clm_comp hUo Complex.ofRealCLM)).const_smul
    hUo (1 / 4)).congr hUo fun y _ => ?_).mono ?_
  · rw [A.mul_weight hk.le]
    simp
  · rw [Complex.ofRealCLM_norm, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h4 : C ^ 4 * R ^ 2 ≤ C ^ 6 * R ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB.one_le (by norm_num)) (sq_nonneg R)
    nlinarith

/-- The exponent of a peak in a gauge, without its constant, is bounded at the scale by a multiple
of `ℓ ^ 2`. -/
theorem exists_isScaledBound_exponent :
    ∃ K, 1 ≤ K ∧ ∀ k ℓ : ℝ, 1 ≤ k → 2 ≤ ℓ → 5 * ℓ / √k ≤ δ → ∀ p ∈ A.carrier, ∀ q ∈ A.carrier,
      ‖p - q‖ ≤ 3 * ℓ / √k → IsScaledBound k (K * ℓ ^ 2) (ball q (2 / √k)) fun y =>
        -((k * A.weight p y : ℝ) : ℂ) +
          ((k * A.phase p y - k * A.phase q y - k * A.a p (q - p) : ℝ) : ℂ) * Complex.I := by
  have hC := hB.one_le
  have hC0 : 0 ≤ C := by linarith
  refine ⟨125 * C ^ 6 + 24 * C + 232 * N * C, ?_, ?_⟩
  · have : 0 ≤ (N : ℝ) * C := by positivity
    linarith [pow_nonneg hC0 6]
  intro k ℓ hk hℓ hδ p hp q hq hpq
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  set U := ball q (2 / √k) with hU
  have hUo : IsOpen U := isOpen_ball
  have hUq : ∀ y ∈ U, ‖y - q‖ ≤ 2 / √k := fun y hy => by
    rw [← dist_eq_norm]; exact (mem_ball.1 hy).le
  have hUp : ∀ y ∈ U, ‖y - p‖ ≤ 5 * ℓ / √k := fun y hy => norm_sub_le_of_mem_ball hℓ hpq hy
  have hR : (1 : ℝ) ≤ 5 * ℓ := by linarith
  have hlinK : ‖√k • (A.a p - A.a q)‖ ≤ 3 * C * ℓ := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    calc √k * ‖A.a p - A.a q‖ ≤ √k * (C * ‖p - q‖) := mul_le_mul_of_nonneg_left (hB.a_sub q hq p
          (hpq.trans (le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hδ))) hs.le
      _ ≤ √k * (C * (3 * ℓ / √k)) := by gcongr
      _ = 3 * C * ℓ := by field_simp
  have hlin := IsScaledBound.linear_sub (√k • (A.a p - A.a q)) hlinK one_le_two hk0 hUq
  have hQ := ((hB.isScaledBound_quadratic hk0 hR hUo hp hUp).const_smul hUo (1 / 2)).add hUo
    ((hB.isScaledBound_quadratic hk0 one_le_two hUo hq hUq).const_smul hUo (-(1 / 2)))
  have hphase := ((hlin.add hUo hQ).clm_comp hUo Complex.ofRealCLM).mul hUo
    (IsScaledBound.const Complex.I)
  refine ((((hB.isScaledBound_weight hk0 hR hUo hp hUp).const_smul hUo (-1)).add hUo
    hphase).congr hUo fun y _ => ?_).mono ?_
  · show _ = (-1 : ℝ) • _ + _ * Complex.I
    rw [A.mul_phase_sub hk0.le p q y, add_sub_cancel_left, neg_one_smul]
    rfl
  · rw [Complex.ofRealCLM_norm, Complex.norm_I, abs_neg, abs_neg, abs_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have e1 : C * ℓ ≤ C * ℓ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hC0
    have e2 : (N : ℝ) * C ≤ N * C * ℓ ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
    linarith

omit hB in
/-- The cut-off of a peak is bounded at the scale. -/
theorem exists_isScaledBound_cutoff :
    ∃ K, 1 ≤ K ∧ ∀ k ℓ : ℝ, 1 ≤ k → 2 ≤ ℓ → ∀ p q : Space N, ‖p - q‖ ≤ 3 * ℓ / √k →
      IsScaledBound k K (ball q (2 / √k)) fun y =>
        ((cutoff (k * ‖y - p‖ ^ 2 / ℓ ^ 2) : ℝ) : ℂ) := by
  have hcut : ContDiff ℝ ∞ fun x : ℝ => (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (cutoff x) :=
    Complex.ofRealCLM.contDiff.comp contDiff_cutoff
  obtain ⟨Cφ, hCφ⟩ : ∃ Cφ : ℝ, ∀ x : ℝ, |x| ≤ 100 * N + 1 → ∀ i ≤ 2,
      ‖iteratedFDeriv ℝ i (fun x : ℝ => (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (cutoff x)) x‖ ≤ Cφ := by
    have h : ∀ i : ℕ, ∃ M, ∀ x ∈ Icc (-(100 * N + 1 : ℝ)) (100 * N + 1),
        ‖iteratedFDeriv ℝ i (fun x : ℝ => (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) (cutoff x)) x‖ ≤ M :=
      fun i => isCompact_Icc.exists_bound_of_continuousOn
        (hcut.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
    choose M hM using h
    refine ⟨max (M 0) (max (M 1) (M 2)), fun x hx i hi => (hM i x (abs_le.1 hx)).trans ?_⟩
    interval_cases i <;> simp
  refine ⟨max 1 (2 * Cφ * (100 * N + 1) ^ 2), le_max_left _ _, ?_⟩
  intro k ℓ hk hℓ p q hpq
  have hk0 : 0 < k := by linarith
  set U := ball q (2 / √k) with hU
  have hUo : IsOpen U := isOpen_ball
  have hUp : ∀ y ∈ U, ‖y - p‖ ≤ 5 * ℓ / √k := fun y hy => norm_sub_le_of_mem_ball hℓ hpq hy
  have hlin : ∀ i : Fin N, IsScaledBound k (1 * (5 * ℓ)) U fun y =>
      √k • (EuclideanSpace.proj i : Space N →L[ℝ] ℝ) (y - p) := fun i =>
    IsScaledBound.linear_sub _ (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact PiLp.norm_apply_le v i) (by linarith) hk0 hUp
  have hsum := (IsScaledBound.sum hUo Finset.univ fun i _ => (hlin i).mul hUo (hlin i)).const_smul
    hUo (ℓ ^ 2)⁻¹
  have harg : IsScaledBound k (100 * N + 1) U fun y => k * ‖y - p‖ ^ 2 / ℓ ^ 2 := by
    refine (hsum.congr hUo fun y _ => ?_).mono ?_
    · simp only [smul_eq_mul, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
        PiLp.proj_apply, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
      rw [Real.sq_sqrt hk0.le, mul_comm]
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_inv,
        abs_of_pos (show (0 : ℝ) < ℓ ^ 2 by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith [mul_nonneg (sq_nonneg ℓ) (show (0 : ℝ) ≤ 1 by norm_num)]
  refine ((harg.comp hUo hcut fun y hy i hi =>
    hCφ _ (by rw [← Real.norm_eq_abs]; exact harg.norm_le hy)
        i hi).congr hUo fun y _ => rfl).mono ?_
  rw [max_eq_right (show (1 : ℝ) ≤ 100 * N + 1 by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith)]
  exact le_max_right _ _

/-- **Terms are bounded at the scale in the gauge of a nearby point**, polynomially in `ℓ`. -/
theorem isScaledBound_gauge_term :
    ∃ K, 1 ≤ K ∧ ∀ k ℓ : ℝ, 1 ≤ k → 2 ≤ ℓ → 5 * ℓ / √k ≤ δ → ∀ p ∈ A.carrier, ∀ q ∈ A.carrier,
      ‖p - q‖ ≤ 3 * ℓ / √k → ∀ c : ℂ × ℂ,
        IsScaledBound k (K * ℓ ^ 5 * ‖c‖) (ball q (2 / √k)) (A.gauge k q (A.term k ℓ p c)) := by
  obtain ⟨K₁, hK₁, hE⟩ := hB.exists_isScaledBound_exponent
  obtain ⟨K₂, hK₂, hφ⟩ := exists_isScaledBound_cutoff (N := N)
  have hC := hB.one_le
  refine ⟨max 1 (4 * (41 * C ^ 3) * (4 * (4 * (2 * K₁ ^ 2)) * K₂)), le_max_left _ _, ?_⟩
  intro k ℓ hk hℓ hδ p hp q hq hpq c
  have hk0 : 0 < k := by linarith
  set U := ball q (2 / √k) with hU
  have hUo : IsOpen U := isOpen_ball
  have hUp : ∀ y ∈ U, ‖y - p‖ ≤ 5 * ℓ / √k := fun y hy => norm_sub_le_of_mem_ball hℓ hpq hy
  have hexp := (hE k ℓ hk hℓ hδ p hp q hq hpq).cexp hUo fun y _ => by
    have : 0 ≤ k * A.weight p y := mul_nonneg hk0.le (by unfold weight; positivity)
    simp
    linarith
  have hpoly := (IsScaledBound.const (k := k) (U := U) c.1).add hUo
    ((IsScaledBound.const (k := k) (U := U) c.2).mul hUo
      (IsScaledBound.linear_sub (A.zeta p) (hB.norm_zeta_le hp) (by linarith) hk0 hUp))
  have hall := hpoly.mul hUo ((((IsScaledBound.const (k := k) (U := U)
    (Complex.exp (((k * A.a p (q - p) : ℝ) : ℂ) * Complex.I))).mul hUo hexp).mul hUo
      (hφ k ℓ hk hℓ p q hpq)))
  refine (hall.congr hUo fun y _ => ?_).mono ?_
  · simp only [gauge, term, peak, gaussian, Complex.real_smul]
    rw [← Complex.exp_add (((k * A.a p (q - p) : ℝ) : ℂ) * Complex.I)]
    have he : Complex.exp (-((k * A.phase q y : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((k * A.weight p y : ℝ) : ℂ) + ((k * A.phase p y : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((k * A.a p (q - p) : ℝ) : ℂ) * Complex.I +
          (-((k * A.weight p y : ℝ) : ℂ) +
          ((k * A.phase p y - k * A.phase q y - k * A.a p (q - p) : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← he]
    ring
  · have hc1 : ‖c.1‖ ≤ ‖c‖ := norm_fst_le c
    have hc2 : ‖c.2‖ ≤ ‖c‖ := norm_snd_le c
    have h1 : max 1 (K₁ * ℓ ^ 2) = K₁ * ℓ ^ 2 := max_eq_right (by nlinarith)
    have hC3 : (1 : ℝ) ≤ C ^ 3 := one_le_pow₀ hC
    have h2 : ‖c.1‖ + 4 * ‖c.2‖ * (2 * C ^ 3 * (5 * ℓ)) ≤ 41 * C ^ 3 * ℓ * ‖c‖ := by
      have := mul_le_mul hc2 le_rfl (by positivity : (0 : ℝ) ≤ C ^ 3 * ℓ) (norm_nonneg c)
      have : ‖c.1‖ ≤ C ^ 3 * ℓ * ‖c‖ := hc1.trans (le_mul_of_one_le_left (norm_nonneg c)
        (by nlinarith))
      nlinarith
    simp only [Complex.norm_exp_ofReal_mul_I, h1]
    calc 4 * (‖c.1‖ + 4 * ‖c.2‖ * (2 * C ^ 3 * (5 * ℓ))) *
          (4 * (4 * 1 * (2 * (K₁ * ℓ ^ 2) ^ 2)) * K₂)
        ≤ 4 * (41 * C ^ 3 * ℓ * ‖c‖) * (4 * (4 * 1 * (2 * (K₁ * ℓ ^ 2) ^ 2)) * K₂) := by
          gcongr
      _ = 4 * (41 * C ^ 3) * (4 * (4 * (2 * K₁ ^ 2)) * K₂) * ℓ ^ 5 * ‖c‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end Bounds

end Ambient

end ContactOpenBook
