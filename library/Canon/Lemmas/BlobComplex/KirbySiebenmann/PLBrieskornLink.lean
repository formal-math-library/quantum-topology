/-
The piecewise-linear link of a Brieskorn singularity.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.PLPower
import Canon.Manifold3.Brieskorn
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The piecewise-linear Brieskorn manifolds

For the piecewise-linear powers the cone `∑ cᵢ zᵢ^pᵢ = 0` in `ℂ³` is a polyhedron.  A power and the
piecewise-linear power with the same exponent are coverings of the plane that differ by a
homeomorphism of the source.  So the links of the two cones are homeomorphic.

## Main results

* `PLTopology.exists_mul_plPow_eq_pow`: the homeomorphism of the plane.
* `PLTopology.nonempty_homeomorph_brieskornLink`: the links.
-/

open Complex Set Filter Function Topology
open scoped Real

noncomputable section

namespace PLTopology

theorem exists_eq_squareNorm_mul_squarePoint (z : ℂ) :
    ∃ s, z = squareNorm z * squarePoint s := by
  rcases le_total 0 z.re with h | h
  · exact ⟨_, eq_squarePolar (n := 0) (by simpa using h)⟩
  · exact ⟨_, eq_squarePolar (n := 2) (by simpa using h)⟩

theorem continuous_squarePoint : Continuous squarePoint := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have h := (isPLOn_squarePolar (⌈|s|⌉₊ + 1)).1.comp (f := fun t : ℝ => ((1 : ℝ), t))
    (Continuous.continuousOn (by fun_prop)) fun t (ht : |t| ≤ _) => ⟨zero_le_one, ht⟩
  have h1 : {t : ℝ | |t| ≤ (⌈|s|⌉₊ + 1 : ℕ) * 1} ∈ 𝓝 s := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const
      (show |s| < (⌈|s|⌉₊ + 1 : ℕ) * 1 by push_cast; linarith [Nat.le_ceil |s|])] with t ht
    exact ht.le
  simpa [squarePolar, Function.comp_def] using h.continuousAt h1

theorem squarePoint_ne_zero (s : ℝ) : squarePoint s ≠ 0 := fun h => by
  simpa [h, squareNorm] using squareNorm_squarePoint s

theorem exists_eq_add_of_squarePoint_eq {s t : ℝ} (h : squarePoint s = squarePoint t) :
    ∃ n : ℤ, s = t + 4 * n := by
  obtain ⟨m, hm⟩ := exists_squareArg_mul_squarePoint one_pos s
  obtain ⟨n, hn⟩ := exists_squareArg_mul_squarePoint one_pos t
  rw [h] at hm
  exact ⟨m - n, by push_cast; linarith⟩

/-! ### The round angle -/

/-- The round angle stays less than a quarter turn from the angle on the square. -/
private theorem re_squarePoint_mul_exp_pos (s : ℝ) :
    0 < (squarePoint s * exp (-(π / 2 * s : ℝ) * I)).re := by
  have h1 : squarePoint s * exp (-(π / 2 * s : ℝ) * I) =
      ⟨1 - Int.fract s, Int.fract s⟩ * exp (-(π / 2 * Int.fract s : ℝ) * I) := by
    have h2 : (s : ℂ) = (⌊s⌋ : ℤ) + (Int.fract s : ℝ) := by
      exact_mod_cast (Int.floor_add_fract s).symm
    have h3 : exp (-(π / 2 * s : ℝ) * I) =
        (I ^ ⌊s⌋)⁻¹ * exp (-(π / 2 * Int.fract s : ℝ) * I) := by
      rw [← zpow_neg, show (I : ℂ) ^ (-⌊s⌋) = exp ((-⌊s⌋ : ℤ) * (π / 2 * I)) by
        rw [exp_int_mul, exp_pi_div_two_mul_I], ← exp_add]
      push_cast
      rw [h2]
      ring_nf
    have := zpow_ne_zero ⌊s⌋ I_ne_zero
    rw [squarePoint, h3]
    field_simp
  have ht := Int.fract_nonneg s
  have ht' := Int.fract_lt_one s
  generalize Int.fract s = t at *
  have h2 : 0 < Real.cos (π / 2 * t) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have h3 : 0 ≤ Real.sin (π / 2 * t) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by have := Real.pi_pos; positivity) (by nlinarith [Real.pi_pos])
  rw [h1, exp_mul_I, cos_neg, sin_neg, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_re, add_re, ofReal_re, neg_re, I_re, mul_zero, ofReal_im, I_im, neg_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add, neg_zero]
  nlinarith [mul_pos (sub_pos.2 ht') h2, mul_nonneg ht h3]

/-- **The round angle** of a point of the square as a function of its angle on the square. -/
private theorem exists_roundAngle :
    ∃ e : ℝ ≃ₜ ℝ, (∀ s (n : ℤ), e (s + 4 * n) = e s + n * (2 * π)) ∧
      ∀ s, squarePoint s = ‖squarePoint s‖ * exp (e s * I) := by
  let g : ℝ → ℂ := fun s => squarePoint s * exp (-(π / 2 * s : ℝ) * I)
  let f : ℝ → ℝ := fun s => π / 2 * s + arg (g s)
  have h1 (s : ℝ) : squarePoint s = ‖squarePoint s‖ * exp (f s * I) := by
    have h : ‖g s‖ = ‖squarePoint s‖ := by
      simp only [g]
      rw [norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
    have h2 : squarePoint s = g s * exp ((π / 2 * s : ℝ) * I) := by
      simp only [g]
      rw [mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
    conv_lhs => rw [h2, ← norm_mul_exp_arg_mul_I (g s), h, mul_assoc, ← exp_add, ← add_mul]
    simp only [f]
    rw [ofReal_add, add_comm]
  have h2 (s : ℝ) (n : ℤ) : f (s + 4 * n) = f s + n * (2 * π) := by
    have h : g (s + 4 * n) = g s := by
      simp only [g]
      rw [squarePoint_add_four_mul, show -((π / 2 * (s + 4 * n) : ℝ) : ℂ) * I =
        -(π / 2 * s : ℝ) * I + (-n : ℤ) * (2 * π * I) by push_cast; ring, exp_add,
        exp_int_mul_two_pi_mul_I, mul_one]
    simp only [f]
    rw [h]
    ring
  have hg : Continuous g := continuous_squarePoint.mul (by fun_prop)
  have hf : Continuous f := (continuous_const.mul continuous_id).add <|
    continuous_iff_continuousAt.2 fun s => ContinuousAt.comp' (g := arg)
      (continuousAt_arg (.inl (re_squarePoint_mul_exp_pos s))) hg.continuousAt
  have h3 : Injective f := fun s t hst => by
    have h3 : (‖squarePoint t‖ : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (norm_ne_zero_iff.2 (squarePoint_ne_zero t))
    have h4 : squarePoint s = (‖squarePoint s‖ / ‖squarePoint t‖ : ℝ) * squarePoint t := by
      have hs := h1 s
      rw [hst] at hs
      rw [ofReal_div, div_mul_eq_mul_div, eq_div_iff h3]
      linear_combination (‖squarePoint t‖ : ℂ) * hs - ‖squarePoint s‖ * h1 t
    have h5 := congrArg squareNorm h4
    rw [squareNorm_smul (by positivity), squareNorm_squarePoint, squareNorm_squarePoint, mul_one]
      at h5
    rw [← h5, ofReal_one, one_mul] at h4
    obtain ⟨n, rfl⟩ := exists_eq_add_of_squarePoint_eq h4
    have h6 : (n : ℝ) * (2 * π) = 0 := by linarith [h2 t n]
    simp [(mul_eq_zero.1 h6).resolve_right Real.two_pi_pos.ne']
  have h4 : StrictMono f := (hf.strictMono_of_inj h3).resolve_right fun h => by
    have h5 := h (show (0 : ℝ) < 0 + 4 * (1 : ℤ) by norm_num)
    rw [h2] at h5
    norm_num at h5
    linarith [Real.pi_pos]
  have h5 : Surjective f := hf.surjective
    (tendsto_atTop_mono (fun s => add_le_add_right (neg_pi_lt_arg _).le (π / 2 * s))
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (half_pos Real.pi_pos))))
    (tendsto_atBot_mono (fun s => add_le_add_right (arg_le_pi _) (π / 2 * s))
      (tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot (half_pos Real.pi_pos))))
  exact ⟨(h4.orderIsoOfSurjective f h5).toHomeomorph, h2, h1⟩

/-! ### The homeomorphism of the plane -/

/-- **A power is a piecewise-linear power** after a homeomorphism of the plane. -/
private theorem exists_plPow_eq_pow {k : ℕ} (hk : k ≠ 0) :
    ∃ b : ℂ → ℂ, Continuous b ∧ Bijective b ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z, b (t * z) = (t ^ k : ℝ) * b z) ∧ ∀ z, plPow k (b z) = z ^ k := by
  obtain ⟨e, he, hs⟩ := exists_roundAngle
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hn (s : ℝ) : ‖squarePoint s‖ ≠ 0 := norm_ne_zero_iff.2 (squarePoint_ne_zero s)
  let c : ℝ → ℂ := fun x =>
    (‖squarePoint (e.symm (k * x))‖⁻¹ : ℝ) * squarePoint (e.symm (k * x) / k)
  have hc : Continuous c := by
    have he : Continuous fun x => e.symm (k * x) := e.symm.continuous.comp (by fun_prop)
    exact (continuous_ofReal.comp ((continuous_squarePoint.comp he).norm.inv₀ fun x => hn _)).mul
      (continuous_squarePoint.comp (he.div_const _))
  have hp : Periodic c (2 * π) := fun x => by
    have h : e.symm (k * (x + 2 * π)) = e.symm (k * x) + 4 * (k : ℤ) := by
      rw [e.symm_apply_eq, he, e.apply_symm_apply]
      push_cast
      ring
    have h' : (e.symm (k * x) + 4 * (k : ℤ)) / k = e.symm (k * x) / k + 4 * (1 : ℤ) := by
      push_cast
      field_simp
    simp only [c]
    rw [h, squarePoint_add_four_mul, h', squarePoint_add_four_mul]
  have hB : Continuous (hp.lift : Real.Angle → ℂ) := continuous_coinduced_dom.2 hc
  let b : ℂ → ℂ := fun z => (‖z‖ ^ k : ℝ) * c (arg z)
  have h1 (z : ℂ) : b z = (‖z‖ ^ k * ‖squarePoint (e.symm (k * arg z))‖⁻¹ : ℝ) *
      squarePoint (e.symm (k * arg z) / k) := by
    simp only [b, c]
    push_cast
    ring
  have h2 (z : ℂ) : plPow k (b z) = z ^ k := by
    have h := hs (e.symm (k * arg z))
    have h' := ofReal_ne_zero.2 (hn (e.symm (k * arg z)))
    rw [e.apply_symm_apply] at h
    rw [h1, plPow_mul_squarePoint k (by positivity), mul_div_cancel₀ _ hk']
    conv_rhs => rw [← norm_mul_exp_arg_mul_I z, mul_pow, ← exp_nat_mul]
    generalize ‖squarePoint (e.symm (k * arg z))‖ = r at *
    rw [h]
    push_cast
    field_simp
  refine ⟨b, continuous_iff_continuousAt.2 fun z => ?_, ⟨fun z w h => ?_, fun z => ?_⟩,
    fun t ht z => ?_, h2⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous Real.two_pi_pos.ne' hc).exists_norm_le
      have h : Tendsto (fun z : ℂ => ‖z‖ ^ k * C) (𝓝 0) (𝓝 0) := by
        have h : Continuous fun z : ℂ => ‖z‖ ^ k * C := by fun_prop
        simpa [hk] using h.tendsto 0
      rw [ContinuousAt, show b 0 = 0 by simp [b, hk]]
      exact squeeze_zero_norm (fun z => by
        simpa [b] using mul_le_mul_of_nonneg_left (hC _ (mem_range_self (arg z)))
          (pow_nonneg (norm_nonneg z) k)) h
    · exact (continuous_ofReal.comp (continuous_norm.pow k)).continuousAt.mul
        (hB.continuousAt.comp (continuousAt_arg_coe_angle hz))
  · have h3 : ‖z‖ = ‖w‖ := by
      have h3 := congrArg norm ((h2 z).symm.trans ((congrArg (plPow k) h).trans (h2 w)))
      rw [norm_pow, norm_pow] at h3
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk).1 h3
    rcases eq_or_ne z 0 with rfl | hz
    · exact (norm_eq_zero.1 (h3.symm.trans norm_zero)).symm
    rw [h1, h1] at h
    have h4 := congrArg squareNorm h
    rw [squareNorm_smul (by positivity), squareNorm_smul (by positivity), squareNorm_squarePoint,
      squareNorm_squarePoint, mul_one, mul_one] at h4
    rw [← h4] at h
    obtain ⟨n, hn⟩ := exists_eq_add_of_squarePoint_eq (mul_left_cancel₀ (ofReal_ne_zero.2
      (mul_ne_zero (pow_ne_zero k (norm_ne_zero_iff.2 hz)) (inv_ne_zero (hn _)))) h)
    have h6 : e.symm (k * arg z) = e.symm (k * arg w) + 4 * (k * n : ℤ) := by
      push_cast
      field_simp at hn
      linarith
    have h7 := he (e.symm (k * arg w)) (k * n)
    rw [← h6, e.apply_symm_apply, e.apply_symm_apply] at h7
    have h8 : arg z = arg w + n * (2 * π) := mul_left_cancel₀ hk' (by
      push_cast at h7
      linarith)
    rw [← norm_mul_exp_arg_mul_I z, ← norm_mul_exp_arg_mul_I w, h3, h8, ofReal_add, add_mul,
      exp_add, show ((n * (2 * π) : ℝ) : ℂ) * I = n * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I, mul_one]
  · rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨0, by simp [b, hk]⟩
    obtain ⟨s, hz'⟩ := exists_eq_squareNorm_mul_squarePoint z
    have hr := (squareNorm_nonneg z).lt_of_ne' (mt squareNorm_eq_zero.1 hz)
    generalize squareNorm z = r at hz' hr
    have hR : 0 < r * ‖squarePoint (k * s)‖ := mul_pos hr ((norm_nonneg _).lt_of_ne' (hn _))
    refine ⟨((r * ‖squarePoint (k * s)‖) ^ (k : ℝ)⁻¹ : ℝ) * exp ((e (k * s) / k : ℝ) * I), ?_⟩
    have h3 := arg_mul_cos_add_sin_mul_I_coe_angle (Real.rpow_pos_of_pos hR (k : ℝ)⁻¹)
      (e (k * s) / k : ℝ)
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe, ofReal_cos, ofReal_sin, ← exp_mul_I] at h3
    have h4 : c (arg (((r * ‖squarePoint (k * s)‖) ^ (k : ℝ)⁻¹ : ℝ) *
      exp ((e (k * s) / k : ℝ) * I))) = _ := congrArg (hp.lift : Real.Angle → ℂ) h3
    simp only [b]
    rw [h4, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (by positivity), Real.rpow_inv_natCast_pow hR.le hk]
    change _ * c _ = _
    simp only [c]
    rw [mul_div_cancel₀ _ hk', e.symm_apply_apply, mul_div_cancel_left₀ _ hk', ← mul_assoc,
      ← ofReal_mul, mul_inv_cancel_right₀ (hn _), ← hz']
  · rcases ht.eq_or_lt with rfl | ht
    · simp [b, hk]
    · simp only [b]
      rw [arg_real_mul z ht, norm_mul, norm_real, Real.norm_of_nonneg ht.le, mul_pow]
      push_cast
      ring

/-- **A power is a multiple of a piecewise-linear power** after a homeomorphism of the plane. -/
theorem exists_mul_plPow_eq_pow {k : ℕ} (hk : k ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    ∃ b : ℂ → ℂ, Continuous b ∧ Bijective b ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z, b (t * z) = (t ^ k : ℝ) * b z) ∧ ∀ z, c * plPow k (b z) = z ^ k := by
  obtain ⟨b, hb, hbij, ht, hp⟩ := exists_plPow_eq_pow hk
  have h : (c ^ (k⁻¹ : ℂ)) ^ k = c := cpow_nat_inv_pow c hk
  have h0 : c ^ (k⁻¹ : ℂ) ≠ 0 := fun h0 => hc (by rw [← h, h0, zero_pow hk])
  generalize c ^ (k⁻¹ : ℂ) = d at h h0
  refine ⟨fun z => b (z / d), hb.comp (continuous_id.div_const d), hbij.comp
    (Equiv.divRight₀ d h0).bijective,
    fun t h z => (congrArg b (mul_div_assoc _ _ _)).trans (ht t h _), fun z => ?_⟩
  rw [hp, div_pow, h, mul_div_cancel₀ _ hc]

/-! ### The links -/

/-- The scaling of `ℂ³` which multiplies `zᵢ ^ pᵢ` by `c`. -/
private def scale (p : Fin 3 → ℕ) (c : ℝ) (z : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i => (c ^ (p i : ℝ)⁻¹ : ℝ) * z i

private theorem norm_scale_lt {p : Fin 3 → ℕ} (hp : ∀ i, p i ≠ 0) {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1)
    {z : EuclideanSpace ℂ (Fin 3)} (hz : z ≠ 0) : ‖scale p c z‖ < ‖z‖ := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hz (PiLp.ext h)
  have hlt (i : Fin 3) : (c ^ (p i : ℝ)⁻¹ : ℝ) < 1 :=
    Real.rpow_lt_one h0 h1 (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (hp i))))
  have hn (i : Fin 3) : ‖scale p c z i‖ = c ^ (p i : ℝ)⁻¹ * ‖z i‖ := by
    simp only [scale]
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · rw [hn]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (hlt i).le
  · rw [hn]
    gcongr
    exact mul_lt_of_lt_one_left (norm_pos_iff.2 hj) (hlt j)

/-- **The piecewise-linear link** is homeomorphic to the Brieskorn manifold: it consists of the
points of norm one with `∑ cᵢ zᵢ ^ pᵢ = 0` for the piecewise-linear powers, in any norm of `ℂ³`. -/
theorem nonempty_homeomorph_brieskornLink {p : Fin 3 → ℕ} (hp : ∀ i, p i ≠ 0) {c : Fin 3 → ℂ}
    (hc : ∀ i, c i ≠ 0) {N : (Fin 3 → ℂ) → ℝ} (hN : Continuous N) (h0 : ∀ z, z ≠ 0 → 0 < N z)
    (h1 : ∀ (t : ℝ) z, 0 ≤ t → N (t • z) = t * N z) :
    Nonempty (Manifold3.brieskornLink p ≃ₜ
      {z : Fin 3 → ℂ | ∑ i, c i * plPow (p i) (z i) = 0 ∧ N z = 1}) := by
  choose b hb hbij hbt hbp using fun i => exists_mul_plPow_eq_pow (hp i) (hc i)
  let B : EuclideanSpace ℂ (Fin 3) → Fin 3 → ℂ := fun z i => b i (z i)
  have hB : Continuous B := continuous_pi fun i => (hb i).comp (by fun_prop)
  have hinj : Injective B := fun z w h => PiLp.ext fun i => (hbij i).1 (congrFun h i)
  have hB0 : B 0 = 0 := funext fun i => show b i 0 = 0 by simpa [hp i] using hbt i 0 le_rfl 0
  have hBpos {z} (hz : z ≠ 0) : 0 < N (B z) := h0 _ fun h => hz (hinj (h.trans hB0.symm))
  have hBs {t : ℝ} (ht : 0 ≤ t) (z) : B (scale p t z) = t • B z := funext fun i => by
    simp only [B, scale, Pi.smul_apply, real_smul]
    rw [hbt i _ (by positivity), Real.rpow_inv_natCast_pow ht (hp i)]
  have hF {t : ℝ} (ht : 0 < t) {v : Fin 3 → ℂ} (hv : ∑ i, c i * plPow (p i) (v i) = 0) :
      ∑ i, c i * plPow (p i) ((t • v) i) = 0 := by
    rw [← smul_zero t, ← hv, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, plPow_smul _ ht, mul_smul_comm]
  have hFB (z) : ∑ i, c i * plPow (p i) (B z i) = ∑ i, z i ^ p i :=
    Finset.sum_congr rfl fun i _ => hbp i _
  have hne (z : Manifold3.brieskornLink p) : z.1 ≠ 0 := fun h => by simpa [h] using z.2.1
  let f (z : Manifold3.brieskornLink p) :
      {z : Fin 3 → ℂ | ∑ i, c i * plPow (p i) (z i) = 0 ∧ N z = 1} :=
    ⟨(N (B z))⁻¹ • B z, hF (inv_pos.2 (hBpos (hne z))) ((hFB z).trans z.2.2), by
      have h := hBpos (hne z)
      rw [h1 _ _ (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne']⟩
  have hf : Continuous f := Continuous.subtype_mk (((hN.comp (hB.comp continuous_subtype_val)).inv₀
    fun z => (hBpos (hne z)).ne').smul (hB.comp continuous_subtype_val)) _
  have hlt (z w) (h : (N (B z))⁻¹ • B z = (N (B w))⁻¹ • B w) (hz : z ≠ 0) (hw : w ≠ 0)
      (hzw : N (B z) < N (B w)) : ‖z‖ < ‖w‖ := by
    have hz := hBpos hz
    have hw' := hBpos hw
    have h2 : B z = B (scale p (N (B z) / N (B w)) w) := by
      rw [hBs (by positivity), div_eq_mul_inv, mul_smul, ← h, smul_inv_smul₀ hz.ne']
    rw [hinj h2]
    exact norm_scale_lt hp (by positivity) ((div_lt_one hw').2 hzw) hw
  have hfinj : Injective f := fun z w h => by
    have h : (N (B z))⁻¹ • B z = (N (B w))⁻¹ • B w := congrArg Subtype.val h
    have h2 : ‖z.1‖ = ‖w.1‖ := z.2.1.trans w.2.1.symm
    rw [le_antisymm (not_lt.1 fun h3 => h2.not_gt (hlt w z h.symm (hne w) (hne z) h3))
      (not_lt.1 fun h3 => h2.not_lt (hlt z w h (hne z) (hne w) h3))] at h
    exact Subtype.ext (hinj (smul_right_injective _ (inv_ne_zero (hBpos (hne w)).ne') h))
  have hfsurj : Surjective f := fun ⟨v, hv, hv1⟩ => by
    choose z hz using fun i => (hbij i).2 (v i)
    let w : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 z
    have hw : B w = v := funext hz
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra! h
      have h2 := h1 0 0 le_rfl
      rw [zero_smul, zero_mul, ← hB0, ← show w = 0 from PiLp.ext h, hw, hv1] at h2
      exact one_ne_zero h2
    have hg : Continuous fun t : ℝ => ‖scale p |t| w‖ := by
      refine (Continuous.comp (PiLp.continuous_toLp 2 _) (continuous_pi fun i => ?_)).norm
      exact (continuous_ofReal.comp ((Real.continuous_rpow_const (by positivity)).comp
        continuous_abs)).mul continuous_const
    have hg0 : scale p 0 w = 0 := PiLp.ext fun i => by simp [scale, hp]
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := 1) hg ⟨0, by simp [hg0]⟩
      ⟨‖w j‖⁻¹ ^ p j, by
        refine le_trans ?_ (PiLp.norm_apply_le _ j)
        simp only [scale]
        rw [abs_of_nonneg (by positivity), Real.pow_rpow_inv_natCast (by positivity) (hp j),
          norm_mul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hj)]⟩
    have ht0 : 0 < |t| := (abs_nonneg t).lt_of_ne' fun h => by simp [h, hg0] at ht
    have ht2 : B (scale p |t| w) = |t| • v := by rw [hBs ht0.le, hw]
    refine ⟨⟨scale p |t| w, ht, ?_⟩, Subtype.ext ?_⟩
    · rw [← hFB, ht2, hF ht0 hv]
    · simp only [f]
      rw [ht2, h1 _ _ ht0.le, hv1, mul_one, inv_smul_smul₀ ht0.ne']
  have : CompactSpace (Manifold3.brieskornLink p) := isCompact_iff_compactSpace.1 <|
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 3)) 1).of_isClosed_subset
      ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)) fun z hz => mem_sphere_zero_iff_norm.2 hz.1
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfinj, hfsurj⟩) hf⟩

end PLTopology
