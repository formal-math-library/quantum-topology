/-
Many-valued holomorphic functions near a point where all values meet.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Basic
import Canon.Lemmas.EmbeddedContact.ManyValued.PowerSums
import Canon.Lemmas.EmbeddedContact.ManyValued.Similarity
import Canon.Lemmas.EmbeddedContact.ManyValued.WeakDerivative
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.ManyValued.Asymptotics.Basic
import Canon.Lemmas.EmbeddedContact.ManyValued.WeakDerivative.MemLpMul

/-!
# Asymptotics where all values meet

Let the almost complex structure be standard at the mean value of a many-valued function.  The power
sums of the differences from the mean value satisfy an equation to which the similarity principle
applies.  So the differences vanish, or look like multiples of a fractional power of the variable.

## Main results

* `EmbeddedContact.IsManyValued.exists_forall_norm_sub_le`: the asymptotics.
-/

open Complex MeasureTheory Metric Set Filter Topology
open StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {K r ρ : ℝ} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ} {v : ℂ}

namespace IsManyValued

/-- Power sums of differences from a function, times powers of the values. -/
private theorem isWeakDeriv_sum_mul (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r)
    (hρ : ρ < r) {f f' : ℂ → ℂ} (hf : IsWeakDeriv ρ v f f') (k j : ℕ) :
    IsWeakDeriv ρ v (fun x => ∑ i, (y x i - f x) ^ k * y x i ^ j) fun x =>
      ∑ i, (k * (y x i - f x) ^ (k - 1) * (y' x i v - f' x) * y x i ^ j +
        (y x i - f x) ^ k * (j * y x i ^ (j - 1) * y' x i v)) := by
  induction k generalizing j with
  | zero => simpa using h.isWeakDeriv_sum_pow hr hρ v j
  | succ k ih =>
    convert (ih (j + 1)).sub (hf.mul (ih j)) using 2 with x x
    · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases k with _ | k <;> rcases j with _ | j <;>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring

/-- Power sums of differences from a function. -/
theorem isWeakDeriv_sum_sub_pow (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r)
    (hρ : ρ < r) {f f' : ℂ → ℂ} (hf : IsWeakDeriv ρ v f f') (k : ℕ) :
    IsWeakDeriv ρ v (fun x => ∑ i, (y x i - f x) ^ k) fun x =>
      ∑ i, k * (y x i - f x) ^ (k - 1) * (y' x i v - f' x) := by
  simpa using h.isWeakDeriv_sum_mul hr hρ hf k 0

/-- The mean value. -/
theorem isWeakDeriv_mean (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r) (hρ : ρ < r)
    (v : ℂ) : IsWeakDeriv ρ v (fun x => (N : ℂ)⁻¹ * ∑ i, y x i)
      fun x => (N : ℂ)⁻¹ * ∑ i, y' x i v := by
  simpa using (IsWeakDeriv.const (N : ℂ)⁻¹).mul (h.isWeakDeriv_sum_pow hr hρ v 1)

/-- The coefficient has small mass on small discs. -/
theorem exists_lintegral_le (h : IsManyValued K (ball 0 r) g a c y y') : ∃ δ : ℝ, 0 < δ ∧
    ∀ x s, 0 < s → ∫⁻ w in ball 0 r ∩ ball x s, ENNReal.ofReal (g w) ≤
      ENNReal.ofReal ((|K| + Real.pi) * s ^ (1 + δ)) := by
  obtain ⟨δ, hδ, hK⟩ := h.exists_integral_le
  refine ⟨δ / 2, half_pos hδ, fun x s hs => ?_⟩
  set l : ℝ := s ^ (1 - δ / 2)
  have hl : 0 < l := by positivity
  have hle : ∀ w, ENNReal.ofReal (g w) ≤ ENNReal.ofReal l * ENNReal.ofReal (g w ^ 2) +
      ENNReal.ofReal l⁻¹ := fun w => by
    rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : l * g w ^ 2 + l⁻¹ - g w = l * (g w - l⁻¹ / 2) ^ 2 + 3 / 4 * l⁻¹ := by
      field_simp
      ring
    have h2 : 0 ≤ l * (g w - l⁻¹ / 2) ^ 2 + 3 / 4 * l⁻¹ := by positivity
    linarith
  have e1 : l * s ^ δ = s ^ (1 + δ / 2) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have e2 : l⁻¹ * s ^ 2 = s ^ (1 + δ / 2) := by
    rw [← Real.rpow_neg hs.le, ← Real.rpow_natCast, ← Real.rpow_add hs]
    congr 1
    push_cast
    ring
  calc _ ≤ ∫⁻ w in ball 0 r ∩ ball x s, (ENNReal.ofReal l * ENNReal.ofReal (g w ^ 2) +
          ENNReal.ofReal l⁻¹) := lintegral_mono hle
    _ ≤ ENNReal.ofReal l * ENNReal.ofReal (K * s ^ δ) +
          ENNReal.ofReal l⁻¹ * ENNReal.ofReal (Real.pi * s ^ 2) := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul _ (h.measurable_bound.pow_const 2).ennreal_ofReal, lintegral_const,
          Measure.restrict_apply_univ]
        refine add_le_add (mul_le_mul_right (hK x s hs) _) (mul_le_mul_right ?_ _)
        refine (measure_mono inter_subset_right).trans ?_
        rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hs.le,
          mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul hl.le, ← ENNReal.ofReal_mul (by positivity), mul_left_comm, e1,
          mul_left_comm, e2, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        gcongr
        exact le_abs_self K

/-- The equation for the differences from the mean value. -/
theorem norm_sub_le_mul (h : IsManyValued K (ball 0 r) g a c y y') (hN : N ≠ 0)
    (h1 : ∀ᵐ x, x ∈ ball 0 r → ∀ v, a x ((N : ℂ)⁻¹ * ∑ i, y x i) v = I * v) :
    ∀ᵐ x, x ∈ ball 0 r → ∀ i, ‖y' x i 1 - (N : ℂ)⁻¹ * ∑ j, y' x j 1 +
      I * (y' x i I - (N : ℂ)⁻¹ * ∑ j, y' x j I)‖ ≤
        2 * (1 + K) * g x * ‖fun i => y x i - (N : ℂ)⁻¹ * ∑ j, y x j‖ := by
  filter_upwards [h1, h.apply_eq, h.norm_le] with x h1 h2 h3 hx i
  set f := (N : ℂ)⁻¹ * ∑ i, y x i
  set M := ‖fun i => y x i - f‖
  have hM : ∀ i, ‖y x i - f‖ ≤ M := fun i => norm_le_pi_norm (fun i => y x i - f) i
  have hg : 0 ≤ g x := (norm_nonneg _).trans (h3 hx ⟨0, Nat.pos_of_ne_zero hN⟩)
  have h4 : ∀ i, ‖y' x i 1 + I * y' x i I - I * c x f 1‖ ≤ (1 + K) * g x * M := fun i => by
    have h5 := h2 hx i 1
    have h6 := h1 hx 1
    have h7 : y' x i 1 + I * y' x i I - I * c x f 1 =
        I * ((c x (y x i) - c x f) 1 + y' x i ((a x f - a x (y x i)) 1)) := by
      rw [sub_apply, sub_apply, map_sub, h6, h5, mul_one]
      linear_combination (y' x i 1) * I_sq
    have h8 : ‖(c x (y x i) - c x f) 1‖ ≤ g x * M :=
      ((c x (y x i) - c x f).unit_le_opNorm 1 (by simp)).trans
        ((h.isFibred.norm_sub_le_mul x _ _).trans (mul_le_mul_of_nonneg_left (hM i) hg))
    have h9 : ‖(a x f - a x (y x i)) 1‖ ≤ K * M := by
      refine ((a x f - a x (y x i)).unit_le_opNorm 1 (by simp)).trans
        ((h.isFibred.norm_sub_le x _ _).trans ?_)
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hM i) ((norm_nonneg _).trans (h.isFibred.norm_le x f))
    have h10 : ‖y' x i ((a x f - a x (y x i)) 1)‖ ≤ g x * (K * M) :=
      ((y' x i).le_opNorm _).trans (mul_le_mul (h3 hx i) h9 (norm_nonneg _) hg)
    rw [h7, norm_mul, norm_I, one_mul]
    linarith [norm_add_le ((c x (y x i) - c x f) 1) (y' x i ((a x f - a x (y x i)) 1))]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h5 : y' x i 1 - (N : ℂ)⁻¹ * ∑ j, y' x j 1 + I * (y' x i I - (N : ℂ)⁻¹ * ∑ j, y' x j I) =
      (y' x i 1 + I * y' x i I - I * c x f 1) -
        (N : ℂ)⁻¹ * ∑ j, (y' x j 1 + I * y' x j I - I * c x f 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have h6 : ‖∑ j, (y' x j 1 + I * y' x j I - I * c x f 1)‖ ≤ N * ((1 + K) * g x * M) := by
    simpa using norm_sum_le_of_le Finset.univ fun j _ => h4 j
  have h7 : ‖(N : ℂ)⁻¹ * ∑ j, (y' x j 1 + I * y' x j I - I * c x f 1)‖ ≤ (1 + K) * g x * M := by
    rw [norm_mul, norm_inv, norm_natCast, inv_mul_le_iff₀ (by positivity)]
    exact h6
  rw [h5]
  linarith [norm_sub_le (y' x i 1 + I * y' x i I - I * c x f 1)
    ((N : ℂ)⁻¹ * ∑ j, (y' x j 1 + I * y' x j I - I * c x f 1)), h4 i]

/-- The similarity principle for powers of the power sums. -/
private theorem exists_tendsto (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r) (hN : N ≠ 0)
    (h1 : ∀ᵐ x, x ∈ ball 0 r → ∀ v, a x ((N : ℂ)⁻¹ * ∑ i, y x i) v = I * v) {E : ℂ → Fin N → ℂ}
    (hE : ∀ x k, E x k = (∑ i, (y x i - (N : ℂ)⁻¹ * ∑ j, y x j) ^ (k + 1 : ℕ)) ^
      (N.factorial / (k + 1))) : (∀ᶠ x in 𝓝 0, E x = 0) ∨ ∃ (n : ℕ) (E₀ : Fin N → ℂ), E₀ ≠ 0 ∧
        Tendsto (fun x => (x ^ n)⁻¹ • E x) (𝓝[≠] 0) (𝓝 E₀) := by
  have hρ : r / 2 < r := half_lt_self hr
  set f : ℂ → ℂ := fun x => (N : ℂ)⁻¹ * ∑ j, y x j
  set f' : ℂ → ℂ → ℂ := fun v x => (N : ℂ)⁻¹ * ∑ j, y' x j v
  set p : ℂ → Fin N → ℂ → ℂ := fun v k x => ((N.factorial / (k + 1) : ℕ) : ℂ) *
    (∑ i, (y x i - f x) ^ (k + 1 : ℕ)) ^ (N.factorial / (k + 1) - 1) *
      ∑ i, ((k + 1 : ℕ) : ℂ) * (y x i - f x) ^ (k : ℕ) * (y' x i v - f' v x)
  have hp : ∀ v k, IsWeakDeriv (r / 2) v (fun x => E x k) (p v k) := fun v k => by
    simp only [hE]
    exact (h.isWeakDeriv_sum_sub_pow hr hρ (h.isWeakDeriv_mean hr hρ v) (k + 1)).pow _
  set q : ℂ → Fin N → ℂ := fun x k => (p 1 k x + I * p I k x) / 2
  obtain ⟨δ, hδ, hgC⟩ := h.exists_lintegral_le
  obtain ⟨c₀, hc₀, hc⟩ := exists_mul_norm_pow_le N
  obtain ⟨C, hC⟩ : ∃ C, ∀ k : Fin N, ((N.factorial / (k + 1) : ℕ) : ℝ) * N ^
      (N.factorial / (k + 1) - 1) * (N * (k + 1)) ≤ C := by
    obtain ⟨C, hC⟩ := (finite_range fun k : Fin N => ((N.factorial / (k + 1) : ℕ) : ℝ) * N ^
      (N.factorial / (k + 1) - 1) * (N * (k + 1))).bddAbove
    exact ⟨C, fun k => hC ⟨k, rfl⟩⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.isFibred.norm_le 0 0)
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC ⟨0, Nat.pos_of_ne_zero hN⟩)
  refine exists_tendsto_of_norm_le (q := q) (g := fun x => C * (1 + K) * c₀⁻¹ * g x)
    (C := C * (1 + K) * c₀⁻¹ * (|K| + Real.pi)) (half_pos hr) hδ
    (continuousOn_pi.2 fun k => (hp 1 k).continuousOn.mono ball_subset_closedBall)
    (h.measurable_bound.const_mul _) ?_ ?_ (fun x s hs => ?_) fun k φ hφ hc hs => ?_
  · exact (aemeasurable_pi_iff.2 fun k => ((hp 1 k).memLp.aestronglyMeasurable.add
      ((hp I k).memLp.aestronglyMeasurable.const_mul I)).aemeasurable.div_const 2
        ).aestronglyMeasurable
  · filter_upwards [h.norm_sub_le_mul hN h1, h.norm_le] with x h2 h3 hx
    replace hx := ball_subset_ball hρ.le hx
    have hg : 0 ≤ g x := (norm_nonneg _).trans (h3 hx ⟨0, Nat.pos_of_ne_zero hN⟩)
    set M := ‖fun i => y x i - f x‖
    have hM : ∀ i, ‖y x i - f x‖ ≤ M := fun i => norm_le_pi_norm (fun i => y x i - f x) i
    have hM0 : 0 ≤ M := norm_nonneg _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    set m := N.factorial / (k + 1)
    have hm : (k + 1 : ℕ) * m = N.factorial :=
      Nat.mul_div_cancel' (Nat.dvd_factorial k.val.succ_pos k.isLt)
    have hm0 : m ≠ 0 := fun h0 => by simp [h0, eq_comm, Nat.factorial_ne_zero] at hm
    have h4 : q x k = m * (∑ i, (y x i - f x) ^ (k + 1 : ℕ)) ^ (m - 1) *
        ∑ i, ((k + 1 : ℕ) : ℂ) * (y x i - f x) ^ (k : ℕ) *
          (y' x i 1 - f' 1 x + I * (y' x i I - f' I x)) / 2 := by
      simp only [q, p]
      rw [mul_left_comm I, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, mul_div_assoc,
        Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have h5 : ‖∑ i, (y x i - f x) ^ (k + 1 : ℕ)‖ ≤ N * M ^ (k + 1 : ℕ) := by
      simpa using norm_sum_le_of_le Finset.univ fun i _ => (norm_pow (y x i - f x) (k + 1)).trans_le
        (pow_le_pow_left₀ (norm_nonneg _) (hM i) _)
    have h6 : ‖∑ i, ((k + 1 : ℕ) : ℂ) * (y x i - f x) ^ (k : ℕ) *
          (y' x i 1 - f' 1 x + I * (y' x i I - f' I x)) / 2‖ ≤
        N * ((k + 1 : ℕ) * M ^ (k : ℕ) * ((1 + K) * g x * M)) := by
      refine (norm_sum_le_of_le (n := fun _ => (k + 1 : ℕ) * M ^ (k : ℕ) * ((1 + K) * g x * M))
        Finset.univ fun i _ => ?_).trans_eq (by simp)
      have h7 : ‖y' x i 1 - f' 1 x + I * (y' x i I - f' I x)‖ ≤ 2 * (1 + K) * g x * M := h2 hx i
      rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat,
        mul_div_assoc]
      gcongr
      · exact hM i
      · linarith
    have h7 : (M ^ (k + 1 : ℕ)) ^ (m - 1) * (M ^ (k : ℕ) * M) = M ^ N.factorial := by
      rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0), ← pow_mul, hm]
    calc ‖q x k‖ ≤ m * (N * M ^ (k + 1 : ℕ)) ^ (m - 1) *
          (N * ((k + 1 : ℕ) * M ^ (k : ℕ) * ((1 + K) * g x * M))) := by
          rw [h4, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
          gcongr
      _ = m * N ^ (m - 1) * (N * (k + 1)) * ((1 + K) * g x * M ^ N.factorial) := by
          rw [← h7, mul_pow]
          push_cast
          ring
      _ ≤ C * ((1 + K) * g x * M ^ N.factorial) := by
          gcongr
          exact hC k
      _ ≤ C * ((1 + K) * g x * (c₀⁻¹ * ‖E x‖)) := by
          gcongr
          rw [le_inv_mul_iff₀ hc₀]
          exact (hc _).trans_eq (congrArg norm (funext fun k => (hE x k).symm))
      _ = _ := by ring
  · calc _ ≤ ∫⁻ w in ball 0 r ∩ ball x s, ENNReal.ofReal (C * (1 + K) * c₀⁻¹) *
          ENNReal.ofReal (g w) := by
          refine (lintegral_mono_set (inter_subset_inter_left _ (ball_subset_ball hρ.le))).trans_eq
            (lintegral_congr fun w => ENNReal.ofReal_mul (by positivity))
      _ ≤ _ := by
          rw [lintegral_const_mul _ h.measurable_bound.ennreal_ofReal, mul_assoc (C * _ * _),
            ENNReal.ofReal_mul (p := C * (1 + K) * c₀⁻¹) (by positivity)]
          exact mul_le_mul_right (hgC x s hs) _
  · exact (hp 1 k).integral_mul_wirtingerBar (hp I k) hφ hc hs

/-- **Asymptotics** of a many-valued function where all values meet: the differences from the mean
value look like multiples of a power, after the substitution of a power for the variable. -/
theorem exists_forall_norm_sub_le (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r)
    (h1 : ∀ᵐ x, x ∈ ball 0 r → ∀ v, a x ((N : ℂ)⁻¹ * ∑ i, y x i) v = I * v) :
    (∀ᶠ x in 𝓝 0, ∀ i j, y x i = y x j) ∨ ∃ (n : ℕ) (d : Fin N → ℂ), (∃ i j, d i ≠ d j) ∧
      ∀ η > 0, ∀ᶠ x in 𝓝[≠] (0 : ℂ), ∃ σ : Equiv.Perm (Fin N), ∀ i,
        ‖y (x ^ N.factorial) (σ i) - (N : ℂ)⁻¹ * ∑ j, y (x ^ N.factorial) j - d i * x ^ n‖ ≤
          η * ‖x‖ ^ n := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact .inl (.of_forall fun x i => i.elim0)
  obtain ⟨c₀, hc₀, hc⟩ := exists_mul_norm_pow_le N
  set f : ℂ → ℂ := fun x => (N : ℂ)⁻¹ * ∑ j, y x j
  have hL : N.factorial ≠ 0 := N.factorial_ne_zero
  rcases h.exists_tendsto hr hN h1 (E := fun x k => (∑ i, (y x i - f x) ^ (k + 1 : ℕ)) ^
    (N.factorial / (k + 1))) (fun _ _ => rfl) with h0 | ⟨n, E₀, hE₀, hlim⟩
  · left
    filter_upwards [h0] with x hx
    have h2 := hc fun i => y x i - f x
    rw [hx, norm_zero] at h2
    have h3 : ‖fun i => y x i - f x‖ ^ N.factorial = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h2 hc₀) (by positivity)
    have h4 := norm_eq_zero.1 (eq_zero_of_pow_eq_zero h3)
    intro i j
    rw [sub_eq_zero.1 (congrFun h4 i), sub_eq_zero.1 (congrFun h4 j)]
  right
  have ht : Tendsto (fun t : ℂ => t ^ N.factorial) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine (Continuous.tendsto' (by fun_prop) _ _ ?_).mono_left nhdsWithin_le_nhds
      exact zero_pow hL
    · filter_upwards [self_mem_nhdsWithin] with t ht using pow_ne_zero _ ht
  set X : ℂ → Fin N → ℂ := fun t i => (y (t ^ N.factorial) i - f (t ^ N.factorial)) / t ^ n
  have hsum : ∀ t k, ∑ i, X t i ^ k =
      (∑ i, (y (t ^ N.factorial) i - f (t ^ N.factorial)) ^ k) / (t ^ n) ^ k := fun t k => by
    simp only [X, div_pow, Finset.sum_div]
  have hX : Tendsto (fun t (k : Fin N) => (∑ i, X t i ^ (k + 1 : ℕ)) ^ (N.factorial / (k + 1)))
      (𝓝[≠] 0) (𝓝 E₀) := by
    refine (hlim.comp ht).congr fun t => ?_
    ext k
    rw [hsum, div_pow, ← pow_mul, Nat.mul_div_cancel' (Nat.dvd_factorial k.val.succ_pos k.isLt)]
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [← pow_mul, ← pow_mul, mul_comm n, inv_mul_eq_div]
  have hm : ∀ k : Fin N, N.factorial / (k + 1) ≠ 0 := fun k =>
    (Nat.div_pos ((Nat.succ_le_of_lt k.isLt).trans N.self_le_factorial) k.val.succ_pos).ne'
  have he : ∀ k : Fin N, ∃ e, Tendsto (fun t => ∑ i, X t i ^ (k + 1 : ℕ)) (𝓝[≠] 0) (𝓝 e) :=
    fun k => by
      refine exists_tendsto_of_tendsto_pow (r := min 1 (r / 2)) (by positivity) ?_ (hm k)
        (tendsto_pi_nhds.1 hX k)
      simp only [hsum]
      have hc := (h.isWeakDeriv_sum_sub_pow hr (half_lt_self hr)
        (h.isWeakDeriv_mean hr (half_lt_self hr) 1) (k + 1)).continuousOn
      refine (hc.comp (t := closedBall 0 (r / 2)) (f := fun t : ℂ => t ^ N.factorial) (by fun_prop)
        fun t ht => ?_).div (by fun_prop) fun t ht => pow_ne_zero _ (pow_ne_zero _ ht.2)
      have h2 := mem_ball_zero_iff.1 ht.1
      rw [lt_min_iff] at h2
      rw [mem_closedBall_zero_iff, norm_pow]
      exact (pow_le_of_le_one (norm_nonneg t) h2.1.le hL).trans h2.2.le
  choose e he using he
  obtain ⟨d, hd, hlim⟩ := exists_forall_norm_sub_le_of_tendsto_sum_pow
    (B := max 1 ((‖E₀‖ + 1) / c₀)) (x := X) (by
      filter_upwards [hX.norm.eventually (gt_mem_nhds (lt_add_one _))] with t ht
      rcases le_total ‖X t‖ 1 with h2 | h2
      · exact le_max_of_le_left h2
      · refine le_max_of_le_right ((le_div_iff₀' hc₀).2 ?_)
        exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h2 hL) hc₀.le).trans
          ((hc (X t)).trans ht.le)) he
  refine ⟨n, d, ?_, fun η hη => ?_⟩
  · by_contra! hall
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have h2 : e ⟨0, Nat.pos_of_ne_zero hN⟩ = 0 := by
      refine tendsto_nhds_unique (he _) (tendsto_const_nhds.congr fun t => ?_)
      rw [hsum]
      simp [f, hN']
    have h3 : ∀ i, d i = 0 := fun i => by
      have h4 := hd ⟨0, Nat.pos_of_ne_zero hN⟩
      rw [h2] at h4
      simpa [hall _ i, hN] using h4
    refine hE₀ (funext fun k => ?_)
    rw [tendsto_nhds_unique (tendsto_pi_nhds.1 hX k) ((he k).pow _), ← hd]
    simp [h3, hm]
  · filter_upwards [hlim η hη, self_mem_nhdsWithin] with t ⟨σ, hσ⟩ ht0
    refine ⟨σ, fun i => ?_⟩
    have h2 : y (t ^ N.factorial) (σ i) - (N : ℂ)⁻¹ * ∑ j, y (t ^ N.factorial) j - d i * t ^ n =
        (X t (σ i) - d i) * t ^ n := by
      rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero n ht0)]
    rw [h2, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hσ i) (by positivity)

end IsManyValued

end EmbeddedContact
