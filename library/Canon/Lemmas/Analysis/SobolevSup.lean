/-
Functions with many derivatives in square mean are bounded.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The inequality of Sobolev for the sup norm

On a vector space of dimension less than `2 k` a function is bounded by its derivatives up to the
order `k` in square mean: its Fourier transform is integrable, by the inequality of Cauchy and
Schwarz with the weight `(1 + |ξ|²)ᵏ`.

## Main results

* `SchwartzMap.exists_enorm_sq_le`: Schwartz functions.
* `SobolevSup.exists_enorm_sq_le_lintegral_iteratedFDeriv`: smooth functions of compact support.
* `SobolevSup.exists_enorm_sq_le_lintegral_ball`: smooth functions on balls, with a constant that
  depends on the radius alone.
-/

open MeasureTheory Metric Module FourierTransform SchwartzMap LineDeriv
open scoped ENNReal NNReal ContDiff Topology

noncomputable section

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F]

/-- The Fourier transform of an iterated derivative along a vector. -/
theorem norm_fourier_iterate_lineDerivOp [NormedSpace ℂ F] (f : 𝓢(E, F)) (m ξ : E) (k : ℕ) :
    ‖𝓕 (∂_{m}^[k] f) ξ‖ = (2 * Real.pi * |inner ℝ ξ m|) ^ k * ‖𝓕 f ξ‖ := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have : (inner ℝ · m).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
    rw [Function.iterate_succ_apply, ih, fourier_lineDerivOp_eq]
    simp [this, norm_smul, abs_of_pos Real.pi_pos]
    ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The theorem of Plancherel with the integrals of the squares. -/
theorem lintegral_enorm_sq_fourier (f : 𝓢(E, H)) :
    ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h (g : 𝓢(E, H)) : ∫⁻ x, ‖g x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal (μ := volume) ((memLp_two_iff_integrable_sq_norm
      g.continuous.aestronglyMeasurable).1 (g.memLp 2)) (ae_of_all _ fun x => sq_nonneg _)]
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h, h, integral_norm_sq_fourier]

/-- A Schwartz function is bounded by the integral of its Fourier transform. -/
theorem enorm_le_lintegral_fourier (f : 𝓢(E, H)) (x : E) : ‖f x‖ₑ ≤ ∫⁻ ξ, ‖𝓕 f ξ‖ₑ := by
  have h : f x = 𝓕⁻ (𝓕 f) x := by rw [fourierInv_fourier_eq]
  rw [h, fourierInv_coe, Real.fourierInv_eq]
  refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun ξ => ?_)
  rw [enorm_eq_iff_norm_eq, Circle.norm_smul]

/-- **The inequality of Sobolev for the sup norm**: a function on a space of dimension less than
`2 k` is bounded by its derivatives of the order `k` along a basis in square mean. -/
theorem exists_enorm_sq_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {k : ℕ}
    (hk : finrank ℝ E < 2 * k) : ∃ C : ℝ≥0, ∀ (f : 𝓢(E, H)) (x : E), ‖f x‖ₑ ^ 2 ≤
      C * ((∫⁻ y, ‖f y‖ₑ ^ 2) + ∑ i, ∫⁻ y, ‖(∂_{b i}^[k] f) y‖ₑ ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (by omega : 0 < k)
  set W : E → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ (k + 1)
  have hW (ξ : E) : 0 < W ξ := by positivity
  have hWc : Continuous W := by fun_prop
  have hA : ∫⁻ ξ, ENNReal.ofReal (W ξ)⁻¹ ≠ ⊤ := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) (r := 2 * (k + 1 : ℕ))
      (by exact_mod_cast hk)
    refine (h.congr (ae_of_all _ fun ξ => ?_)).lintegral_lt_top.ne
    simp only [W]
    rw [neg_div, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  set A := ∫⁻ ξ, ENNReal.ofReal (W ξ)⁻¹
  set D : ℝ≥0 := (Fintype.card (Option ι)) ^ k
  have hD (ξ : E) : W ξ ≤ D * (1 + ∑ i, (|inner ℝ ξ (b i)| ^ (k + 1)) ^ 2) := by
    have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
      (f := fun o : Option ι => o.elim 1 fun i => |inner ℝ ξ (b i)| ^ 2)
      (fun o _ => by cases o <;> simp [sq_nonneg]) k
    simp only [Fintype.sum_option, Option.elim, one_pow, sq_abs, b.sum_sq_inner_left] at h
    refine h.trans_eq ?_
    simp only [D, NNReal.coe_pow, NNReal.coe_natCast, Finset.card_univ]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [← sq_abs, pow_right_comm]
  refine ⟨A.toNNReal * D, fun f x => ?_⟩
  have hm (g : 𝓢(E, H)) : Measurable fun ξ => ‖g ξ‖ₑ := g.continuous.enorm.measurable
  have h1 : (∫⁻ ξ, ‖𝓕 f ξ‖ₑ) ^ 2 ≤ A * ∫⁻ ξ, ENNReal.ofReal (W ξ) * ‖𝓕 f ξ‖ₑ ^ 2 := by
    have h := ENNReal.rpow_le_rpow (z := 2) (ENNReal.lintegral_mul_le_Lp_mul_Lq volume
      Real.HolderConjugate.two_two (f := fun ξ => ENNReal.ofReal (√(W ξ))⁻¹)
      (g := fun ξ => ENNReal.ofReal √(W ξ) * ‖𝓕 f ξ‖ₑ) (by fun_prop)
      ((by fun_prop : Measurable fun ξ => ENNReal.ofReal √(W ξ)).mul (hm _)).aemeasurable) (by simp)
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h
    norm_num at h
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · congr 1
      refine lintegral_congr fun ξ => ?_
      have := hW ξ
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
        ENNReal.ofReal_one, one_mul]
    · congr 1
      · refine lintegral_congr fun ξ => ?_
        rw [← ENNReal.ofReal_pow (by positivity), inv_pow, Real.sq_sqrt (hW ξ).le]
      · refine lintegral_congr fun ξ => ?_
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (hW ξ).le]
  have h2 (ξ : E) : ENNReal.ofReal (W ξ) * ‖𝓕 f ξ‖ₑ ^ 2 ≤
      D * (‖𝓕 f ξ‖ₑ ^ 2 + ∑ i, ‖𝓕 (∂_{b i}^[k + 1] f) ξ‖ₑ ^ 2) := by
    have h3 (i : ι) : (|inner ℝ ξ (b i)| ^ (k + 1)) ^ 2 * ‖𝓕 f ξ‖ ^ 2 ≤
        ‖𝓕 (∂_{b i}^[k + 1] f) ξ‖ ^ 2 := by
      rw [norm_fourier_iterate_lineDerivOp, ← mul_pow]
      have := Real.two_le_pi
      gcongr
      nlinarith [abs_nonneg (inner ℝ ξ (b i))]
    have h4 : W ξ * ‖𝓕 f ξ‖ ^ 2 ≤
        D * (‖𝓕 f ξ‖ ^ 2 + ∑ i, ‖𝓕 (∂_{b i}^[k + 1] f) ξ‖ ^ 2) := by
      refine (mul_le_mul_of_nonneg_right (hD ξ) (sq_nonneg _)).trans ?_
      rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
      gcongr with i
      exact h3 i
    have h5 (g : 𝓢(E, H)) : ‖g ξ‖ₑ ^ 2 = ENNReal.ofReal (‖g ξ‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp only [h5]
    rw [← ENNReal.ofReal_mul (hW ξ).le, ← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,
      ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul D.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h4
  calc ‖f x‖ₑ ^ 2 ≤ (∫⁻ ξ, ‖𝓕 f ξ‖ₑ) ^ 2 := pow_le_pow_left' (enorm_le_lintegral_fourier f x) 2
    _ ≤ A * ∫⁻ ξ, ENNReal.ofReal (W ξ) * ‖𝓕 f ξ‖ₑ ^ 2 := h1
    _ ≤ A * ∫⁻ ξ, D * (‖𝓕 f ξ‖ₑ ^ 2 + ∑ i, ‖𝓕 (∂_{b i}^[k + 1] f) ξ‖ₑ ^ 2) :=
      mul_le_mul' le_rfl (lintegral_mono h2)
    _ = _ := by
      have h3 (i : ι) := (hm (𝓕 (∂_{b i}^[k + 1] f))).pow_const 2
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left ((hm _).pow_const _),
        lintegral_finsetSum _ fun i _ => h3 i, lintegral_enorm_sq_fourier]
      simp only [lintegral_enorm_sq_fourier]
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hA, mul_assoc]

end SchwartzMap

namespace SobolevSup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The inequality of Sobolev for the sup norm** of a smooth function of compact support on a
vector space of dimension less than `2 k`. -/
theorem exists_enorm_sq_le_lintegral_iteratedFDeriv {κ : Type*} [Fintype κ] (b : Basis κ ℝ E)
    (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ} (hk : finrank ℝ E < 2 * k) :
    ∃ C : ℝ≥0, ∀ w : E → V, ContDiff ℝ ∞ w → HasCompactSupport w → ∀ x, ‖w x‖ₑ ^ 2 ≤
      C * ((∫⁻ y, ‖w y‖ₑ ^ 2 ∂μ) + ∑ i, ∫⁻ y, ‖iteratedFDeriv ℝ k w y fun _ => b i‖ₑ ^ 2 ∂μ) := by
  classical
  let L : EuclideanSpace ℝ κ ≃L[ℝ] E := (EuclideanSpace.equiv κ ℝ).trans b.equivFunL.symm
  have hL (i : κ) : L (EuclideanSpace.basisFun κ ℝ i) = b i :=
    (b.equivFun_symm_apply _).trans (by simp)
  have hr : finrank ℝ (EuclideanSpace ℝ κ) = finrank ℝ E := L.toLinearEquiv.finrank_eq
  obtain ⟨C, hC⟩ := SchwartzMap.exists_enorm_sq_le (H := ℂ) (EuclideanSpace.basisFun κ ℝ)
    (k := k) (by rwa [hr])
  set c := Measure.addHaarScalarFactor ((volume : Measure (EuclideanSpace ℝ κ)).map L) μ
  have hc (φ : E → ℝ≥0∞) : ∫⁻ y, φ (L y) = c * ∫⁻ y, φ y ∂μ := by
    have h : ∫⁻ y, φ (L y) = ∫⁻ y, φ y ∂(volume : Measure (EuclideanSpace ℝ κ)).map L :=
      (L.toHomeomorph.measurableEmbedding.lintegral_map φ).symm
    rw [h, Measure.isAddLeftInvariant_eq_smul ((volume : Measure (EuclideanSpace ℝ κ)).map L) μ,
      lintegral_smul_measure]
    rfl
  refine ⟨C * c, fun w hw hs x => ?_⟩
  obtain ⟨ℓ, hℓ, hx⟩ := exists_dual_vector'' ℝ (w x)
  let G : V →L[ℝ] ℂ := Complex.ofRealCLM.comp ℓ
  have hG (v : V) : ‖G v‖ₑ ≤ ‖v‖ₑ := enorm_le_iff_norm_le.2
    ((Complex.norm_real _).trans_le ((ℓ.le_of_opNorm_le hℓ v).trans_eq (one_mul _)))
  have hd : ContDiff ℝ ∞ (G ∘ w ∘ L) := G.contDiff.comp (hw.comp L.contDiff)
  have hcs : HasCompactSupport (G ∘ w ∘ L) :=
    (hs.comp_homeomorph L.toHomeomorph).comp_left (map_zero G)
  have h1 (i : κ) (y : EuclideanSpace ℝ κ) :
      (∂_{EuclideanSpace.basisFun κ ℝ i}^[k] (hcs.toSchwartzMap hd)) y =
        G (iteratedFDeriv ℝ k w (L y) fun _ => b i) := by
    rw [← iteratedLineDerivOp_const_eq_iter_lineDerivOp, iteratedLineDerivOp_eq_iteratedFDeriv]
    have hk : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
    refine (DFunLike.congr_fun (G.iteratedFDeriv_comp_left (hw.comp L.contDiff).contDiffAt hk)
      _).trans (congrArg G ?_)
    refine (DFunLike.congr_fun ((L : EuclideanSpace ℝ κ →L[ℝ] E).iteratedFDeriv_comp_right hw y hk)
      _).trans ?_
    exact congrArg (iteratedFDeriv ℝ k w (L y)) (funext fun _ => hL i)
  have h0 (y : EuclideanSpace ℝ κ) : hcs.toSchwartzMap hd y = G (w (L y)) := rfl
  have h := hC (hcs.toSchwartzMap hd) (L.symm x)
  simp only [h0, h1, L.apply_symm_apply] at h
  have h2 : ‖G (w x)‖ₑ = ‖w x‖ₑ := by
    rw [enorm_eq_iff_norm_eq]
    simp [G, hx]
  rw [h2] at h
  refine h.trans ((mul_le_mul' le_rfl ?_).trans_eq (by rw [ENNReal.coe_mul, mul_assoc]))
  rw [mul_add, Finset.mul_sum]
  simp only [← hc]
  gcongr <;> exact hG _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivatives of a function times a cut-off. -/
private theorem enorm_iteratedFDeriv_smul_sq_le {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) {B : ℕ → ℝ}
    (hB : ∀ j y, ‖iteratedFDeriv ℝ j φ y‖ ≤ B j) {w : E → V} {s : Set E} (hs : IsOpen s)
    (hw : ContDiffOn ℝ ∞ w s) {m k : ℕ} (hm : m ≤ k) {y : E} (hy : y ∈ s) :
    ‖iteratedFDeriv ℝ m (fun z => φ z • w z) y‖ₑ ^ 2 ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range (m + 1), m.choose i * B i) ^ 2 * (k + 1)) *
        ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j w y‖ₑ ^ 2 := by
  have h0 (j : ℕ) : 0 ≤ B j := (norm_nonneg _).trans (hB j y)
  have h := norm_iteratedFDerivWithin_smul_le hφ.contDiffOn hw hs.uniqueDiffOn hy
    (n := m) (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hs hy] at h
  have h1 : ‖iteratedFDeriv ℝ m (fun z => φ z • w z) y‖ ≤
      (∑ i ∈ Finset.range (m + 1), m.choose i * B i) *
        ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j w y‖ := by
    refine h.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul (mul_le_mul_of_nonneg_left (hB i y)
      (Nat.cast_nonneg _)) ?_ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (h0 i))
    exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j w y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
  have h2 (j : ℕ) (f : E → V) :
      ‖iteratedFDeriv ℝ j f y‖ₑ ^ 2 = ENNReal.ofReal (‖iteratedFDeriv ℝ j f y‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [h2]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_)
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq.trans_eq ?_) (sq_nonneg _)
  rw [Finset.card_range, Nat.cast_add_one]

/-- A smooth function on a ball is bounded at the centre by its derivatives in square mean. -/
theorem exists_enorm_sq_le_lintegral_ball (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ}
    (hk : finrank ℝ E < 2 * k) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0, ∀ (w : E → V) (x : E),
      ContDiffOn ℝ ∞ w (ball x r) → ‖w x‖ₑ ^ 2 ≤
        C * ∑ j ∈ Finset.range (k + 1), ∫⁻ y in ball x r, ‖iteratedFDeriv ℝ j w y‖ₑ ^ 2 ∂μ := by
  set b := finBasis ℝ E
  obtain ⟨C, hC⟩ := exists_enorm_sq_le_lintegral_iteratedFDeriv (V := V) b μ hk
  let φ : ContDiffBump (0 : E) := ⟨r / 3, r / 2, by linarith, by linarith⟩
  have hφ (j : ℕ) : ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ j φ y‖ ≤ B :=
    (φ.hasCompactSupport.iteratedFDeriv j).exists_bound_of_continuous
      (φ.contDiff.continuous_iteratedFDeriv (n := ∞) (by exact_mod_cast le_top))
  choose B hB using hφ
  have h0 {x y : E} (h : r / 2 ≤ dist y x) : φ (y - x) = 0 :=
    φ.zero_of_le_dist (by rwa [dist_zero_right, ← dist_eq_norm])
  let K : ℕ → ℝ≥0 := fun m =>
    ((∑ i ∈ Finset.range (m + 1), m.choose i * B i) ^ 2 * (k + 1)).toNNReal
  refine ⟨C * (K 0 + ∑ i, (‖b i‖₊ ^ k) ^ 2 * K k), fun w x hw => ?_⟩
  have hφx : ContDiff ℝ ∞ fun y => φ (y - x) := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  set v : E → V := fun y => φ (y - x) • w y
  have h0v {y : E} (hy : y ∉ ball x r) : v =ᶠ[𝓝 y] 0 := by
    rw [mem_ball, not_lt] at hy
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually_const_lt
      (show r / 2 < dist (id y) x by simp only [id]; linarith)] with z hz
    show φ (z - x) • w z = 0
    rw [h0 (x := x) (y := z) hz.le, zero_smul]
  have hv : ContDiff ℝ ∞ v := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ ball x r
    · exact hφx.contDiffAt.smul (hw.contDiffAt (isOpen_ball.mem_nhds hy))
    · exact (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq (h0v hy)
  have hs : HasCompactSupport v := HasCompactSupport.intro (isCompact_closedBall x r) fun y hy =>
    (h0v fun h => hy (ball_subset_closedBall h)).eq_of_nhds
  have h := hC v hv hs x
  have hx : v x = w x := by
    simp only [v, sub_self]
    rw [φ.one_of_mem_closedBall (by simp [φ.rIn_pos.le]), one_smul]
  set S : E → ℝ≥0∞ := fun y => ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j w y‖ₑ ^ 2
  have h1 {m : ℕ} (hm : m ≤ k) :
      ∫⁻ y, ‖iteratedFDeriv ℝ m v y‖ₑ ^ 2 ∂μ ≤ K m * ∫⁻ y in ball x r, S y ∂μ := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ ball x r
    · rw [Set.indicator_of_mem hy]
      refine enorm_iteratedFDeriv_smul_sq_le hφx (fun j y => ?_) isOpen_ball hw hm hy
      rw [iteratedFDeriv_comp_sub]
      exact hB j _
    · have h2 : iteratedFDeriv ℝ m v y = 0 := by
        rw [((h0v hy).iteratedFDeriv ℝ m).eq_of_nhds]
        exact congrFun iteratedFDeriv_fun_zero y
      rw [h2, ← ofReal_norm, norm_zero]
      simp
  have hS : ∫⁻ y in ball x r, S y ∂μ =
      ∑ j ∈ Finset.range (k + 1), ∫⁻ y in ball x r, ‖iteratedFDeriv ℝ j w y‖ₑ ^ 2 ∂μ := by
    refine lintegral_finsetSum' _ fun j _ => ?_
    have h2 := (hw.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
      isOpen_ball.uniqueDiffOn).congr fun y hy =>
        (iteratedFDerivWithin_of_isOpen j isOpen_ball hy).symm
    exact (h2.enorm.aemeasurable measurableSet_ball).pow_const 2
  rw [hx] at h
  rw [← hS]
  have h2 (i) : ∫⁻ y, ‖iteratedFDeriv ℝ k v y fun _ => b i‖ₑ ^ 2 ∂μ ≤
      ((‖b i‖₊ ^ k) ^ 2 * K k : ℝ≥0) * ∫⁻ y in ball x r, S y ∂μ := by
    rw [ENNReal.coe_mul, mul_assoc]
    refine le_trans ?_ (mul_le_mul' le_rfl (h1 le_rfl))
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun y => ?_
    rw [ENNReal.coe_pow, ← mul_pow]
    refine pow_le_pow_left' ?_ 2
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_comm]
    simpa using (iteratedFDeriv ℝ k v y).le_opNNNorm fun _ => b i
  have h3 : ∫⁻ y, ‖v y‖ₑ ^ 2 ∂μ ≤ K 0 * ∫⁻ y in ball x r, S y ∂μ := by
    refine le_of_eq_of_le (lintegral_congr fun y => ?_) (h1 (Nat.zero_le k))
    rw [enorm_eq_iff_norm_eq.2 (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := v) (x := y))]
  refine h.trans ((mul_le_mul' le_rfl (add_le_add h3 (Finset.sum_le_sum fun i _ => h2 i))).trans_eq
    ?_)
  rw [← Finset.sum_mul, ← add_mul, ← mul_assoc]
  push_cast
  rfl

end SobolevSup
