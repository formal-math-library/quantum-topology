/-
The Carleman estimate for first order systems of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Splitting
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A Carleman estimate

For a first order operator split along a function `t` whose tangential part is elliptic, the
weight `exp (τ (t - δ)²)` gives `τ ∫ w ‖u‖² ≤ 8 ∫ w ‖L u‖²` for large `τ`, once `|t - δ|` is
small on the support of `u`.

## Main result

* `DiracUniqueContinuation.Splitting.exists_carleman`.
-/

open MeasureTheory Set Finset
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace DiracUniqueContinuation

/-- The elementary inequality behind the Carleman estimate: two first order terms of size
`M a G` are absorbed by the elliptic term `κ c G²` at the cost of `M² a² / (κ c)`. -/
theorem two_mul_mul_le {κ c M a G : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    2 * (M * a * G) ≤ κ * (c * G ^ 2) + M ^ 2 * a ^ 2 / (κ * c) := by
  rw [← sub_nonneg]
  have h : κ * (c * G ^ 2) + M ^ 2 * a ^ 2 / (κ * c) - 2 * (M * a * G) =
      (κ * c * G - M * a) ^ 2 / (κ * c) := by
    field_simp
    ring
  rw [h]
  positivity

namespace Splitting

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : ι → E} {Ω : Set E} (P : Splitting e Ω V)

/-- The first order coefficients of the estimate are continuous. -/
theorem continuousOn_tangTerms (hΩ : IsOpen Ω) :
    ContinuousOn (fun x => ∑ j, (‖P.comm j x‖ + ‖P.antiDiv j x‖) + |P.divX x| + ‖P.divS x‖) Ω := by
  have hX := fun i j => continuousOn_dirDeriv e hΩ (P.contDiffOn_X i) j
  have hS := fun i j => continuousOn_dirDeriv e hΩ (P.contDiffOn_S i) j
  refine ((continuousOn_finsetSum _ fun j _ => ContinuousOn.add ?_ ?_).add ?_).add ?_
  · exact ((continuousOn_finsetSum _ fun i _ => (hX j i).smul (P.contDiffOn_S i).continuousOn).sub
      (continuousOn_finsetSum _ fun i _ => (P.contDiffOn_X i).continuousOn.smul (hS j i))).norm
  · exact (continuousOn_finsetSum _ fun i _ =>
      continuousOn_dirDeriv e hΩ (P.contDiffOn_antiPart j i) i).norm
  · exact (continuousOn_finsetSum _ fun i _ => hX i i).abs
  · exact (continuousOn_finsetSum _ fun i _ => hS i i).norm

/-- The pointwise inequality: up to divergences, the square of the conjugated operator controls
`τ ‖v‖²`. -/
theorem pointwise (hΩ : IsOpen Ω) {v : E → V} (hv : ContDiffOn ℝ 2 v Ω) {δ τ μ c M η : ℝ}
    {x : E} (hx : x ∈ Ω) (hc : 0 < c) (hM : 0 ≤ M) (hμ : 1 ≤ μ)
    (hμM : 8 * (Fintype.card ι : ℝ) * M ^ 2 ≤ μ * c) (hη : 32 * μ * η ^ 2 ≤ 1)
    (hτ : 32 * M ^ 2 * μ + 2 * μ ≤ τ)
    (hcomm : ∀ j, ‖P.comm j x‖ ≤ M) (hanti : ∀ j, ‖P.antiDiv j x‖ ≤ M) (hS : ‖P.divS x‖ ≤ M)
    (hell : c * ∑ i, ‖P.tangDeriv v i x‖ ^ 2 ≤ P.symbolForm v x)
    (hq : v x ≠ 0 → |P.t x - δ| ≤ η) :
    τ / 2 * ‖v x‖ ^ 2 + ∑ j, dirDeriv e (P.fluxCross v (fun y => P.t y - δ) τ j) j x +
        μ / τ * ∑ j, dirDeriv e (P.fluxSq v j) j x ≤
      ‖P.along v x + ((1 / 2) * P.divX x) • v x +
        (P.tang v x + (1 / 2 : ℝ) • P.divS x (v x) - (τ * (P.t x - δ)) • v x)‖ ^ 2 := by
  have hq1 : ContDiffOn ℝ 1 (fun y => P.t y - δ) Ω :=
    (P.contDiffOn_t.of_le one_le_two).sub contDiffOn_const
  have hqd : P.along (fun y => P.t y - δ) x = 1 := by
    rw [← P.X_t x hx]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 1
    rw [dirDeriv, dirDeriv, fderiv_sub_const]
  set T' := P.along v x + ((1 / 2) * P.divX x) • v x
  set Q := P.tang v x + (1 / 2 : ℝ) • P.divS x (v x) - (τ * (P.t x - δ)) • v x with hQ
  have hτ0 : 0 < τ := by
    have h0 : 0 ≤ M ^ 2 * μ := by positivity
    linarith
  set κ := μ / τ with hκdef
  have hκ : 0 < κ := div_pos (by linarith) hτ0
  have hκτ : κ * τ = μ := div_mul_cancel₀ μ hτ0.ne'
  have hκ2 : 2 * κ ≤ 1 := by
    have h0 : 0 ≤ M ^ 2 * μ := by positivity
    rw [hκdef, ← mul_div_assoc, div_le_one hτ0]
    linarith
  set a := ‖v x‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  set G : ι → ℝ := fun j => ‖P.tangDeriv v j x‖
  -- the first order terms
  have hfirst : ∀ (C : ι → V →L[ℝ] V), (∀ j, ‖C j‖ ≤ M) →
      |⟪v x, ∑ j, C j (P.tangDeriv v j x)⟫| ≤ ∑ j, M * a * G j := fun C hC => by
    rw [inner_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖v x‖ * ‖C j (P.tangDeriv v j x)‖ ≤ a * (M * G j) :=
          mul_le_mul_of_nonneg_left ((C j).le_of_opNorm_le (hC j) _) ha0
      _ = M * a * G j := by ring
  have h1 := abs_le.1 (hfirst (fun j => P.comm j x) hcomm)
  have h2 := abs_le.1 (hfirst (fun j => P.antiDiv j x) hanti)
  have habsorb : 2 * ∑ j, M * a * G j ≤ κ * (c * ∑ j, G j ^ 2) + τ / 8 * a ^ 2 := by
    calc 2 * ∑ j, M * a * G j ≤ ∑ j, (κ * (c * G j ^ 2) + M ^ 2 * a ^ 2 / (κ * c)) := by
          rw [mul_sum]
          exact sum_le_sum fun j _ => two_mul_mul_le hκ hc
      _ = κ * (c * ∑ j, G j ^ 2) + (Fintype.card ι : ℝ) * (M ^ 2 * a ^ 2 / (κ * c)) := by
          rw [sum_add_distrib, mul_sum, mul_sum, sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right hμM (sq_nonneg a)
          calc (Fintype.card ι : ℝ) * (M ^ 2 * a ^ 2) ≤ μ * c * a ^ 2 / 8 := by linarith
            _ = τ / 8 * a ^ 2 * (κ * c) := by rw [← hκτ]; ring
  -- the size of the tangential operator
  have hSv : ‖P.tang v x‖ ≤ ‖Q‖ + (τ * η + M) * a := by
    have hqa : |P.t x - δ| * a ≤ η * a := by
      rcases eq_or_ne (v x) 0 with h | h
      · simp [ha, h]
      · exact mul_le_mul_of_nonneg_right (hq h) ha0
    have e1 : P.tang v x =
        Q - ((1 / 2 : ℝ) • P.divS x (v x) - (τ * (P.t x - δ)) • v x) := by
      rw [hQ]; abel
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans ?_))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hτ0]
    have := (P.divS x).le_of_opNorm_le hS (v x)
    have h0 : 0 ≤ M * a := mul_nonneg hM ha0
    rw [← ha] at this ⊢
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [mul_le_mul_of_nonneg_left hqa hτ0.le]
  have hSsq : κ * ‖P.tang v x‖ ^ 2 ≤ ‖Q‖ ^ 2 + τ / 4 * a ^ 2 := by
    have hsq : ‖P.tang v x‖ ^ 2 ≤ 2 * ‖Q‖ ^ 2 + 4 * (τ * η) ^ 2 * a ^ 2 + 4 * M ^ 2 * a ^ 2 := by
      calc ‖P.tang v x‖ ^ 2 ≤ (‖Q‖ + (τ * η + M) * a) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hSv 2
        _ ≤ _ := by
            linarith [sq_nonneg (‖Q‖ - (τ * η + M) * a), sq_nonneg ((τ * η - M) * a)]
    have hA : κ * (4 * (τ * η) ^ 2) ≤ τ / 8 := by
      calc κ * (4 * (τ * η) ^ 2) = (κ * τ) * (4 * η ^ 2) * τ := by ring
        _ ≤ τ / 8 := by
            rw [hκτ]
            linarith [mul_le_mul_of_nonneg_right hη hτ0.le]
    have hB : κ * (4 * M ^ 2) ≤ τ / 8 := by
      have h0 : 0 ≤ M ^ 2 * μ := by positivity
      have hsmall : 32 * M ^ 2 * μ ≤ τ * τ := by
        linarith [mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ τ) hτ0.le]
      refine le_of_mul_le_mul_right ?_ hτ0
      calc κ * (4 * M ^ 2) * τ = (κ * τ) * (4 * M ^ 2) := by ring
        _ ≤ τ / 8 * τ := by rw [hκτ]; linarith
    have hC : κ * (2 * ‖Q‖ ^ 2) ≤ ‖Q‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hκ2 (sq_nonneg ‖Q‖)]
    linarith [mul_le_mul_of_nonneg_left hsq hκ.le,
      mul_le_mul_of_nonneg_right hA (sq_nonneg a), mul_le_mul_of_nonneg_right hB (sq_nonneg a)]
  have hcr := P.sum_cross hΩ hv hq1 τ hx
  have hsq := P.sum_norm_sq hΩ hv hx
  simp only [hqd, real_inner_self_eq_norm_sq, ← ha] at hcr
  rw [real_inner_comm] at hsq
  have hexp : ‖T' + Q‖ ^ 2 = ‖T'‖ ^ 2 + 2 * ⟪T', Q⟫ + ‖Q‖ ^ 2 := norm_add_sq_real T' Q
  have hGn : 0 ≤ ∑ j, M * a * G j := sum_nonneg fun j _ => by positivity
  have hκG : κ * ∑ j, M * a * G j ≤ ∑ j, M * a * G j :=
    mul_le_of_le_one_left hGn (by linarith)
  have h2' := mul_le_mul_of_nonneg_left h2.2 hκ.le
  have hell' := mul_le_mul_of_nonneg_left hell hκ.le
  have hτa : 0 ≤ τ * a ^ 2 := by positivity
  rw [hcr, hsq, hexp]
  linarith [sq_nonneg ‖T'‖, h1.1]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ₀ : Measure E)
  [μ₀.IsAddHaarMeasure]

/-- The Carleman estimate: if the tangential operator is elliptic on the compact set `K`, then
for large `τ` the weight `exp (τ (t - δ)²)` gives a lower bound on the operator for maps
supported in `K` where `|t - δ|` is small. -/
theorem exists_carleman (hΩ : IsOpen Ω) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {c : ℝ}
    (hc : 0 < c)
    (hell : ∀ (v : E → V), ∀ x ∈ K, c * ∑ i, ‖P.tangDeriv v i x‖ ^ 2 ≤ P.symbolForm v x) :
    ∃ η > 0, ∃ τ₀ : ℝ, ∀ τ ≥ τ₀, ∀ (δ : ℝ) (u : E → V), ContDiffOn ℝ 2 u Ω →
      (∀ x ∉ K, u x = 0) → (∀ x, u x ≠ 0 → |P.t x - δ| ≤ η) →
      τ * ∫ x, Real.exp (τ * (P.t x - δ) ^ 2) * ‖u x‖ ^ 2 ∂μ₀ ≤
        8 * ∫ x, Real.exp (τ * (P.t x - δ) ^ 2) * ‖P.along u x + P.tang u x‖ ^ 2 ∂μ₀ := by
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn ((P.continuousOn_tangTerms hΩ).mono hKΩ)
  set M := |M₀| with hMdef
  have hM : 0 ≤ M := abs_nonneg _
  have hb : ∀ x ∈ K, (∀ j, ‖P.comm j x‖ ≤ M) ∧ (∀ j, ‖P.antiDiv j x‖ ≤ M) ∧
      |P.divX x| ≤ M ∧ ‖P.divS x‖ ≤ M := fun x hx => by
    have h := (le_abs_self _).trans ((hM₀ x hx).trans (le_abs_self M₀))
    have hnn : ∀ j, 0 ≤ ‖P.comm j x‖ + ‖P.antiDiv j x‖ := fun j => by positivity
    have h0 := sum_nonneg fun j (_ : j ∈ Finset.univ) => hnn j
    have hj := fun j => single_le_sum (fun k _ => hnn k) (mem_univ j)
    refine ⟨fun j => ?_, fun j => ?_, ?_, ?_⟩
    · linarith [hj j, norm_nonneg (P.antiDiv j x), abs_nonneg (P.divX x), norm_nonneg (P.divS x)]
    · linarith [hj j, norm_nonneg (P.comm j x), abs_nonneg (P.divX x), norm_nonneg (P.divS x)]
    · linarith [norm_nonneg (P.divS x)]
    · linarith [abs_nonneg (P.divX x)]
  set μ := 8 * (Fintype.card ι : ℝ) * M ^ 2 / c + 1 with hμdef
  have hμ : 1 ≤ μ := by
    have : 0 ≤ 8 * (Fintype.card ι : ℝ) * M ^ 2 / c := by positivity
    linarith
  have hμM : 8 * (Fintype.card ι : ℝ) * M ^ 2 ≤ μ * c := by
    rw [hμdef, add_mul, div_mul_cancel₀ _ hc.ne']; linarith
  refine ⟨1 / (6 * μ), by positivity, 32 * M ^ 2 * μ + 2 * μ + 8 * M ^ 2,
    fun τ hτ δ u hu hu0 hsupp => ?_⟩
  have hη : 32 * μ * (1 / (6 * μ)) ^ 2 ≤ 1 := by
    field_simp
    nlinarith
  set q : E → ℝ := fun y => P.t y - δ with hqdef
  set w : E → ℝ := fun y => Real.exp (τ / 2 * q y ^ 2) with hwdef
  have hq2 : ContDiffOn ℝ 2 q Ω := P.contDiffOn_t.sub contDiffOn_const
  have hw : ContDiffOn ℝ 2 w Ω := (contDiffOn_const.mul (hq2.pow 2)).exp
  have hww : ∀ y, Real.exp (τ * q y ^ 2) = w y ^ 2 := fun y => by
    rw [hwdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  set v : E → V := fun y => w y • u y with hvdef
  have hv : ContDiffOn ℝ 2 v Ω := hw.smul hu
  have hv0 : ∀ x ∉ K, v x = 0 := fun x hx => by rw [hvdef]; simp [hu0 x hx]
  have hder : ∀ (f : E → V), (∀ x ∉ K, f x = 0) → ∀ x ∉ K, ∀ i, dirDeriv e f i x = 0 :=
    fun f hf x hx i => dirDeriv_eq_zero_of_eqOn_const e hK.isClosed.isOpen_compl (c := 0)
      (fun y hy => hf y hy) hx i
  -- the conjugated operator is the weighted one
  have hconj : ∀ x ∈ Ω, P.along v x + P.tang v x - (τ * q x) • v x =
      w x • (P.along u x + P.tang u x) := fun x hx => by
    have hdu := differentiableAt_of_contDiffOn hΩ (hu.of_le one_le_two) hx
    have hdw := differentiableAt_of_contDiffOn hΩ (hw.of_le one_le_two) hx
    have hdt := differentiableAt_of_contDiffOn hΩ (P.contDiffOn_t.of_le one_le_two) hx
    have hwd : ∀ i, dirDeriv e w i x = τ * q x * w x * dirDeriv e P.t i x := fun i => by
      have h := (((hdt.hasFDerivAt.sub_const δ).pow 2).const_mul (τ / 2)).exp
      rw [dirDeriv_eq e h, dirDeriv]
      simp [hwdef, hqdef]
      ring
    have hvd : ∀ i, dirDeriv e v i x =
        w x • dirDeriv e u i x + (τ * q x * w x) • (dirDeriv e P.t i x • u x) := fun i => by
      rw [show dirDeriv e v i x = _ from dirDeriv_smul e hdw hdu i, hwd, smul_smul]
    have ha : P.along v x = w x • P.along u x + (τ * q x * w x) • u x := by
      simp only [along, hvd, smul_add, sum_add_distrib, smul_sum, smul_smul]
      congr 1
      · exact sum_congr rfl fun i _ => by rw [mul_comm]
      · rw [← sum_smul]
        congr 1
        conv_rhs => rw [← mul_one (τ * q x * w x), ← P.X_t x hx, mul_sum]
        exact sum_congr rfl fun i _ => by ring
    have hs : P.tang v x = w x • P.tang u x := by
      have h0 : ∑ i, dirDeriv e P.t i x • P.S i x (u x) = 0 := by
        simpa using congrArg (fun T : V →L[ℝ] V => T (u x)) (P.S_t x hx)
      simp only [tang, hvd, map_add, map_smul, sum_add_distrib, ← smul_sum, h0, smul_zero,
        add_zero]
    rw [ha, hs, hvdef]
    module
  -- the two divergences integrate to zero
  have hq1 : ContDiffOn ℝ 1 q Ω := hq2.of_le one_le_two
  have hI1 := fun j => integral_dirDeriv_eq_zero e μ₀ hΩ hK hKΩ
    (P.contDiffOn_fluxCross hΩ hv hq1 τ j)
    (fun x hx => by simp [fluxCross, along, hv0 x hx, hder v hv0 x hx]) j
  have hI2 := fun j => integral_dirDeriv_eq_zero e μ₀ hΩ hK hKΩ (P.contDiffOn_fluxSq hΩ hv j)
    (fun x hx => by simp [fluxSq, hv0 x hx]) j
  have hτM : 8 * M ^ 2 ≤ τ := by nlinarith [sq_nonneg M]
  have hpt : ∀ x, τ / 4 * (w x ^ 2 * ‖u x‖ ^ 2) +
      (∑ j, dirDeriv e (P.fluxCross v q τ j) j x +
        μ / τ * ∑ j, dirDeriv e (P.fluxSq v j) j x) ≤
      2 * (w x ^ 2 * ‖P.along u x + P.tang u x‖ ^ 2) := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨hb1, hb2, hb3, hb4⟩ := hb x hx
      have h := P.pointwise hΩ hv (δ := δ) (η := 1 / (6 * μ)) (hKΩ hx) hc hM hμ hμM hη
        (τ := τ) (by linarith [sq_nonneg M]) hb1 hb2 hb4 (hell v x hx)
        (fun hne => hsupp x fun h0 => hne (by rw [hvdef]; simp [h0]))
      set L := P.along v x + ((1 / 2) * P.divX x) • v x +
        (P.tang v x + (1 / 2 : ℝ) • P.divS x (v x) - (τ * q x) • v x) with hL
      have hL1 : ‖L‖ ≤ ‖w x • (P.along u x + P.tang u x)‖ + M * ‖v x‖ := by
        rw [← hconj x (hKΩ hx)]
        have e1 : L = (P.along v x + P.tang v x - (τ * q x) • v x) +
            (((1 / 2) * P.divX x) • v x + (1 / 2 : ℝ) • P.divS x (v x)) := by
          rw [hL]; abel
        rw [e1]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
        rw [norm_smul ((1 / 2) * P.divX x), norm_smul (1 / 2 : ℝ), Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul]
        have := (P.divS x).le_of_opNorm_le hb4 (v x)
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have := mul_le_mul_of_nonneg_right hb3 (norm_nonneg (v x))
        linarith
      have hL2 : ‖L‖ ^ 2 ≤
          2 * ‖w x • (P.along u x + P.tang u x)‖ ^ 2 + 2 * (M ^ 2 * ‖v x‖ ^ 2) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hL1 2).trans ?_
        nlinarith [sq_nonneg (‖w x • (P.along u x + P.tang u x)‖ - M * ‖v x‖)]
      have hvn : ‖v x‖ ^ 2 = w x ^ 2 * ‖u x‖ ^ 2 := by
        rw [hvdef, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hL2
      have := mul_le_mul_of_nonneg_right hτM (sq_nonneg ‖v x‖)
      rw [← hvn]
      change τ / 2 * ‖v x‖ ^ 2 + ∑ j, dirDeriv e (P.fluxCross v q τ j) j x + _ ≤ ‖L‖ ^ 2 at h
      linarith
    · have hz1 : ∀ j, dirDeriv e (P.fluxCross v q τ j) j x = 0 := fun j =>
        dirDeriv_eq_zero_of_eqOn_const e hK.isClosed.isOpen_compl (c := 0)
          (fun y hy => by simp [fluxCross, along, hv0 y hy, hder v hv0 y hy]) hx j
      have hz2 : ∀ j, dirDeriv e (P.fluxSq v j) j x = 0 := fun j =>
        dirDeriv_eq_zero_of_eqOn_const e hK.isClosed.isOpen_compl (c := 0)
          (fun y hy => by simp [fluxSq, hv0 y hy]) hx j
      simp only [hu0 x hx, hz1, hz2, sum_const_zero, norm_zero]
      nlinarith [sq_nonneg (w x), sq_nonneg (w x * ‖P.along u x + P.tang u x‖)]
  have hwc : ContinuousOn (fun x => w x ^ 2) Ω := hw.continuousOn.pow 2
  have hiu : Integrable (fun x => τ / 4 * (w x ^ 2 * ‖u x‖ ^ 2)) μ₀ :=
    integrable_of_eq_zero_off μ₀ hΩ hK hKΩ
      (continuousOn_const.mul (hwc.mul (hu.continuousOn.norm.pow 2)))
      fun x hx => by simp [hu0 x hx]
  have hdu : ∀ i, ContinuousOn (dirDeriv e u i) Ω :=
    continuousOn_dirDeriv e hΩ (hu.of_le one_le_two)
  have hiL : Integrable (fun x => 2 * (w x ^ 2 * ‖P.along u x + P.tang u x‖ ^ 2)) μ₀ := by
    refine integrable_of_eq_zero_off μ₀ hΩ hK hKΩ
      (continuousOn_const.mul (hwc.mul (((continuousOn_finsetSum _ fun i _ =>
        (P.contDiffOn_X i).continuousOn.smul (hdu i)).add (continuousOn_finsetSum _ fun i _ =>
        (P.contDiffOn_S i).continuousOn.clm_apply (hdu i))).norm.pow 2))) fun x hx => ?_
    simp [along, tang, hder u hu0 x hx]
  have hid : Integrable (fun x => ∑ j, dirDeriv e (P.fluxCross v q τ j) j x +
      μ / τ * ∑ j, dirDeriv e (P.fluxSq v j) j x) μ₀ :=
    (integrable_finsetSum _ fun j _ => (hI1 j).1).add
      ((integrable_finsetSum _ fun j _ => (hI2 j).1).const_mul _)
  have hint := integral_mono (hiu.add hid) hiL hpt
  rw [integral_add' hiu hid, integral_add (integrable_finsetSum _ fun j _ => (hI1 j).1)
    ((integrable_finsetSum _ fun j _ => (hI2 j).1).const_mul _),
    integral_const_mul (μ / τ), integral_finsetSum _ fun j _ => (hI1 j).1,
    integral_finsetSum _ fun j _ => (hI2 j).1] at hint
  simp only [(hI1 _).2, (hI2 _).2, sum_const_zero, mul_zero, add_zero,
    integral_const_mul] at hint
  simp only [show ∀ y, P.t y - δ = q y from fun _ => rfl, hww]
  linarith

end Splitting

end DiracUniqueContinuation
