/-
Fourier series of smooth periodic functions measured by jets.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Embedding
import Canon.Lemmas.Analysis.EllipticTorus.Periodization
import Canon.Lemmas.Analysis.EllipticTorus.PeriodicSeries
import Canon.Lemmas.Analysis.JetBoundedForm

/-!
# Fourier series and jets

The coefficients of a smooth periodic function are bounded by its jets with explicit powers of
the weight, and a form bounded by jets may be applied to the Fourier series term by term.

## Main results

* `FourierJet.exists_weight_pow_mul_norm_coeff_le`: the decay.
* `FourierJet.exists_norm_iteratedFDeriv_periodize_le`: jets of periodisations.
* `FourierJet.hasSum_apply_character`: term by term application.
-/

open EllipticTorus Filter Set
open scoped ContDiff Topology

noncomputable section

namespace FourierJet

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The jets of a directional derivative are bounded by those one order higher. -/
theorem norm_iteratedFDeriv_fderiv_apply_le {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} (hf : ContDiff ℝ ∞ f) (v : X) (j : ℕ)
    (x : X) : ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) x‖ ≤
      ‖iteratedFDeriv ℝ (j + 1) f x‖ * ‖v‖ := by
  rw [← fderiv_iteratedFDeriv_apply hf, ← norm_fderiv_iteratedFDeriv]
  exact (fderiv ℝ (iteratedFDeriv ℝ j f) x).le_opNorm v

/-- The coefficients decay as fast as the jets allow, uniformly in the function. -/
theorem exists_weight_pow_mul_norm_coeff_le (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : (ι → ℝ) → V, IsPeriodic f → ContDiff ℝ ∞ f → ∀ c : ℝ, 0 ≤ c →
      (∀ i ≤ r, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ c) →
        ∀ n, weight n ^ r * ‖coeff f n‖ ≤ C * c := by
  classical
  induction r with
  | zero =>
    exact ⟨1, zero_le_one, fun f _ _ c _ hb n => by
      rw [pow_zero, one_mul, one_mul]
      exact norm_coeff_le (fun x _ => by simpa using hb 0 le_rfl x) n⟩
  | succ r ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨C * (1 + Fintype.card ι), mul_nonneg hC0 (by positivity), fun f hf hd c hc hb n => ?_⟩
    have hder : ∀ i : ι, |(n i : ℝ)| * (weight n ^ r * ‖coeff f n‖) ≤ C * c := fun i => by
      have h := hC _ (hf.fderiv_apply (Pi.single i 1)) (contDiff_fderiv_apply hd _) c hc
        (fun j hj x => (norm_iteratedFDeriv_fderiv_apply_le hd _ j x).trans (by
          rw [show ‖(Pi.single i 1 : ι → ℝ)‖ = 1 by simp [Pi.norm_single], mul_one]
          exact hb (j + 1) (by omega) x)) n
      rw [coeff_fderiv_apply hf (hd.of_le (by simp)), norm_smul] at h
      simp only [Pi.single_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
        Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
      refine le_trans ?_ h
      calc |(n i : ℝ)| * (weight n ^ r * ‖coeff f n‖)
          ≤ 2 * Real.pi * (|(n i : ℝ)| * (weight n ^ r * ‖coeff f n‖)) :=
            le_mul_of_one_le_left (mul_nonneg (abs_nonneg _)
              (mul_nonneg (pow_nonneg (weight_pos n).le _) (norm_nonneg _)))
              (by linarith [Real.two_le_pi])
        _ = _ := by ring
    calc weight n ^ (r + 1) * ‖coeff f n‖
        = weight n ^ r * ‖coeff f n‖ + ∑ i, |(n i : ℝ)| * (weight n ^ r * ‖coeff f n‖) := by
          rw [← Finset.sum_mul, pow_succ, weight]; ring
      _ ≤ C * c + ∑ _i : ι, C * c :=
          add_le_add (hC f hf hd c hc (fun j hj x => hb j (by omega) x) n)
            (Finset.sum_le_sum fun i _ => hder i)
      _ = _ := by simp; ring

/-- The jets of the periodisation of a function supported in the open cube are those of the
function. -/
theorem exists_norm_iteratedFDeriv_periodize_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (ι → ℝ) → F} (hf : tsupport f ⊆ openCube ι) (i : ℕ) (x : ι → ℝ) :
    ∃ y, ‖iteratedFDeriv ℝ i (periodize f) x‖ ≤ ‖iteratedFDeriv ℝ i f y‖ := by
  by_cases hx : ∃ j, Int.fract (x j) = 0
  · obtain ⟨j, hj⟩ := hx
    refine ⟨x, ?_⟩
    rw [((periodize_eventuallyEq_zero hf hj).iteratedFDeriv ℝ i).eq_of_nhds,
      iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact norm_nonneg _
  · refine ⟨x - fun j => (⌊x j⌋ : ℝ), le_of_eq ?_⟩
    rw [((periodize_eventuallyEq_translate f fun j hj => hx ⟨j, hj⟩).iteratedFDeriv ℝ i).eq_of_nhds,
      iteratedFDeriv_comp_sub]

/-- **A form bounded by jets is applied to a Fourier series term by term.** -/
theorem hasSum_apply_character [CompleteSpace V] {G : Type*} [NormedAddCommGroup G]
    {Φ : ((ι → ℝ) → V) → G} {N : ℕ} {K : ℝ}
    (hadd : ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → Φ (f + g) = Φ f + Φ g)
    (hbd : ∀ f, ContDiff ℝ ∞ f → ∀ c : ℝ, 0 ≤ c →
      (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ c) → ‖Φ f‖ ≤ K * c)
    {f : (ι → ℝ) → V} (hf : IsPeriodic f) (hd : ContDiff ℝ ∞ f) :
    HasSum (fun n => Φ fun y => character n y • coeff f n) (Φ f) := by
  classical
  let t : (ι → ℤ) → (ι → ℝ) → V := fun n y => character n y • coeff f n
  have ht : ∀ n, ContDiff ℝ ∞ (t n) := fun n => (contDiff_character n).smul contDiff_const
  let A : (ι → ℤ) → ℝ := fun n => (2 * Real.pi * weight n) ^ N * ‖coeff f n‖
  have h2pi : ∀ n : ι → ℤ, 1 ≤ 2 * Real.pi * weight n := fun n =>
    one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) (one_le_weight n)
  have htA : ∀ i ≤ N, ∀ n x, ‖iteratedFDeriv ℝ i (t n) x‖ ≤ A n := fun i hi n x =>
    (norm_iteratedFDeriv_character_smul_le i n _ x).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (h2pi n) hi) (norm_nonneg _))
  have hpow : ∀ p : ℕ, Summable fun n : ι → ℤ => (2 * Real.pi * weight n) ^ p * ‖coeff f n‖ :=
    fun p => by
      obtain ⟨C, hC⟩ := EllipticTorus.exists_weight_pow_mul_norm_coeff_le
        (p + 2 * Fintype.card ι) hf hd
      refine Summable.of_nonneg_of_le (fun n => by
        have := h2pi n
        positivity) (fun n => ?_)
        (((summable_inv_weight_pow (ι := ι) le_rfl).mul_left ((2 * Real.pi) ^ p * C)))
      rw [mul_pow, mul_assoc, mul_assoc, ← div_eq_mul_inv,
        mul_le_mul_iff_of_pos_left (pow_pos Real.two_pi_pos _),
        le_div_iff₀ (pow_pos (weight_pos n) _)]
      refine le_of_eq_of_le ?_ (hC n)
      rw [pow_add]; ring
  have hA0 : ∀ n, 0 ≤ A n := fun n => by
    have := h2pi n
    positivity
  have hzero : Φ 0 = 0 := by simpa using hadd 0 0 contDiff_const contDiff_const
  have hsum : ∀ S : Finset (ι → ℤ), Φ (∑ n ∈ S, t n) = ∑ n ∈ S, Φ (t n) := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using hzero
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd _ _ (ht a) (by
        rw [show (∑ n ∈ S, t n) = fun y => ∑ n ∈ S, t n y from funext fun y => Finset.sum_apply ..]
        exact ContDiff.sum fun n _ => ht n), ih]
  have hsv : Summable fun n => ‖coeff f n‖ := by simpa using hpow 0
  have hser : ∀ y, HasSum (fun n => t n y) (f y) := fun y => by
    have hs : Summable fun n => t n y :=
      Summable.of_norm (hsv.congr fun n => by simp [t, norm_smul])
    have := hs.hasSum
    rwa [tsum_character_smul_coeff hf hd.continuous hsv y] at this
  -- what is left after a finite partial sum
  have hrem : ∀ S : Finset (ι → ℤ), ‖Φ f - ∑ n ∈ S, Φ (t n)‖ ≤
      K * ((∑' n, A n) - ∑ n ∈ S, A n) := fun S => by
    let g : (ι → ℤ) → (ι → ℝ) → V := fun n y => if n ∈ S then 0 else t n y
    let B : (ι → ℤ) → ℝ := fun n => if n ∈ S then 0 else A n
    have hg : ∀ n, ContDiff ℝ ∞ (g n) := fun n => by
      simp only [g]; split_ifs
      · exact contDiff_const
      · exact ht n
    have hgb : ∀ i, ∀ n x, ‖iteratedFDeriv ℝ i (g n) x‖ ≤
        (2 * Real.pi * weight n) ^ i * ‖coeff f n‖ := fun i n x => by
      simp only [g]; split_ifs
      · rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
        have := h2pi n
        positivity
      · exact norm_iteratedFDeriv_character_smul_le i n _ x
    have hR : ContDiff ℝ ∞ fun y => ∑' n, g n y :=
      contDiff_tsum hg (fun p _ => hpow p) fun p n x _ => hgb p n x
    have hsplit : f = (∑ n ∈ S, t n) + fun y => ∑' n, g n y := by
      funext y
      have h : HasSum (fun n => g n y) (f y - ∑ n ∈ S, t n y) := by
        refine ((hser y).sub_const (∑ n ∈ S, t n y)).congr' ?_
        filter_upwards [eventually_ge_atTop S] with T hT
        rw [← Finset.sum_sdiff hT, add_sub_cancel_right, ← Finset.sum_sdiff (f := fun n => g n y) hT,
          Finset.sum_eq_zero (s := S) (f := fun n => g n y) (fun n hn => if_pos hn), add_zero]
        exact Finset.sum_congr rfl fun n hn => (if_neg (Finset.mem_sdiff.1 hn).2).symm
      rw [Pi.add_apply, Finset.sum_apply, h.tsum_eq, add_sub_cancel]
    have hBA : HasSum B ((∑' n, A n) - ∑ n ∈ S, A n) := by
      have hA : HasSum A (∑' n, A n) := (hpow N).hasSum
      refine (hA.sub_const (∑ n ∈ S, A n)).congr' ?_
      filter_upwards [eventually_ge_atTop S] with T hT
      rw [← Finset.sum_sdiff hT, add_sub_cancel_right, ← Finset.sum_sdiff (f := B) hT,
        Finset.sum_eq_zero (s := S) (f := B) (fun n hn => if_pos hn), add_zero]
      exact Finset.sum_congr rfl fun n hn => (if_neg (Finset.mem_sdiff.1 hn).2).symm
    have hS : ContDiff ℝ ∞ (∑ n ∈ S, t n) := by
      rw [show (∑ n ∈ S, t n) = fun y => ∑ n ∈ S, t n y from funext fun y => Finset.sum_apply ..]
      exact ContDiff.sum fun n _ => ht n
    conv_lhs => rw [hsplit, hadd _ _ hS hR, hsum, add_sub_cancel_left]
    refine hbd _ hR _ (hBA.nonneg fun n => by simp only [B]; split_ifs <;> simp [hA0]) fun i hi x => ?_
    rw [iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) hg (fun p _ => hpow p) (fun p n y _ => hgb p n y)
      le_top x]
    refine tsum_of_norm_bounded hBA fun n => ?_
    simp only [g, B]
    split_ifs
    · rw [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    · exact htA i hi n x
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
    (g := fun S : Finset (ι → ℤ) => K * ((∑' n, A n) - ∑ n ∈ S, A n)) (fun _ => norm_nonneg _)
    (fun S => (norm_sub_rev _ _).trans_le (hrem S)) ?_)
  simpa [A] using ((tendsto_const_nhds (x := ∑' n, A n)).sub (hpow N).hasSum).const_mul K

end FourierJet
