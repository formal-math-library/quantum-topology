/-
Bounds in `L^p`, `p` a power of two, for the projections onto frequencies in a half space.
-/
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Half space projections in `L^(2^k)`

For a bounded integrable `g` on a finite dimensional inner product space and an open half space
`H = {0 < ℓ}`, the Fourier integral of `g` cut off to `H` is bounded in `L^(2^(k+1))` by that of
`g`.  The case `k = 0` is Plancherel's theorem.  The induction step is Cotlar's identity: as `H`
and its complement are closed under sums, the square of the part over `H` is the part over `H` of
a product whose norm one level lower is at most `(2 X + Y) Y`.
-/

open MeasureTheory FourierTransform Convolution SchwartzMap
open scoped ENNReal NNReal

noncomputable section

namespace FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier integral of an integrable square integrable function is its `L²` Fourier
transform. -/
theorem fourier_toLp_ae_eq {g : V → ℂ} (hg : Integrable g) (hg' : MemLp g 2) :
    ((𝓕 (hg'.toLp g) : Lp (α := V) ℂ 2) : V → ℂ) =ᵐ[volume] 𝓕 g := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two) ?_ ?_
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hg).locallyIntegrable
  intro φ hφ hcs
  let ψ : 𝓢(V, ℂ) := (hcs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  have hψ : ∀ x, ψ x = (φ x : ℂ) := fun x => rfl
  have h1 := congr($(Lp.fourier_toTemperedDistribution_eq (hg'.toLp g)) ψ)
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at h1
  have h2 : (∫ x, (𝓕 ψ) x • (hg'.toLp g : V → ℂ) x) = ∫ x, (𝓕 ψ) x • g x := by
    refine integral_congr_ae ?_
    filter_upwards [hg'.coeFn_toLp] with x hx
    rw [hx]
  have h3 : (∫ x, 𝓕 (ψ : V → ℂ) x • g x) = ∫ x, ψ x • 𝓕 g x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      (μ := (volume : Measure V)) (ν := (volume : Measure V)) Real.continuous_fourierChar
      continuous_inner ψ.integrable hg
    simpa only [flip_innerₗ] using! this
  simp_rw [← Complex.coe_smul, ← hψ]
  rw [← h1, h2, SchwartzMap.fourier_coe, h3]

/-- Plancherel's theorem for an integrable square integrable function. -/
theorem eLpNorm_two_fourier {g : V → ℂ} (hg : Integrable g) (hg' : MemLp g 2) :
    eLpNorm (𝓕 g) 2 (volume : Measure V) = eLpNorm g 2 volume := by
  rw [← eLpNorm_congr_ae (fourier_toLp_ae_eq hg hg'), ← eLpNorm_congr_ae hg'.coeFn_toLp,
    ← Lp.enorm_def, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]

/-- A bounded integrable function is square integrable. -/
theorem memLp_two_of_integrable_of_bounded {g : V → ℂ} (hg : Integrable g) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) : MemLp g 2 := by
  rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
  simp_rw [sq]
  exact hg.norm.bdd_mul hg.aestronglyMeasurable.norm (.of_forall fun x => by simpa using hC x)

/-- The Fourier integral of an integrable function is bounded by its `L¹` norm. -/
theorem norm_fourier_le_integral_norm (g : V → ℂ) (w : V) : ‖𝓕 g w‖ ≤ ∫ v, ‖g v‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ g w

/-- The Fourier integral of a bounded integrable function lies in `L^q` for every finite
`q ≥ 2`. -/
theorem memLp_fourier {g : V → ℂ} (hg : Integrable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) {q : ℝ≥0∞}
    (hq : 2 ≤ q) (hq' : q ≠ ∞) : MemLp (𝓕 g) q := by
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hg
  have h2 : MemLp g 2 := memLp_two_of_integrable_of_bounded hg hC
  have hF : MemLp (𝓕 g) 2 := ⟨hc.aestronglyMeasurable, by
    rw [eLpNorm_two_fourier hg h2]
    exact h2.eLpNorm_lt_top⟩
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 hq']
  have hr : (2 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono hq' hq
  set M : ℝ≥0∞ := ENNReal.ofReal (∫ v, ‖g v‖)
  calc (∫⁻ x, ‖𝓕 g x‖ₑ ^ q.toReal)
      ≤ ∫⁻ x, M ^ (q.toReal - 2) * ‖𝓕 g x‖ₑ ^ (2 : ℝ) := by
        refine lintegral_mono fun x => ?_
        have hx : ‖𝓕 g x‖ₑ ≤ M := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_fourier_le_integral_norm g x)
        calc ‖𝓕 g x‖ₑ ^ q.toReal = ‖𝓕 g x‖ₑ ^ (q.toReal - 2) * ‖𝓕 g x‖ₑ ^ (2 : ℝ) := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num), sub_add_cancel]
          _ ≤ M ^ (q.toReal - 2) * ‖𝓕 g x‖ₑ ^ (2 : ℝ) := by
              gcongr
    _ = M ^ (q.toReal - 2) * ∫⁻ x, ‖𝓕 g x‖ₑ ^ (2 : ℝ) :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
    _ < ∞ := by
        refine ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top) ?_
        have := hF.eLpNorm_lt_top
        rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top] at this
        simpa using this

/-- The convolution of an integrable function with an integrable bounded one is integrable and
bounded. -/
theorem convolution_integrable_bounded {g h : V → ℂ} (hg : Integrable g) (hh : Integrable h)
    {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C) :
    Integrable (g ⋆[ContinuousLinearMap.mul ℂ ℂ] h) ∧
      ∀ x, ‖(g ⋆[ContinuousLinearMap.mul ℂ ℂ] h) x‖ ≤ (∫ t, ‖g t‖) * C := by
  refine ⟨hg.integrable_convolution _ hh, fun x => ?_⟩
  rw [convolution_def]
  refine (norm_integral_le_of_norm_le (hg.norm.mul_const C) (.of_forall fun t => ?_)).trans
    (le_of_eq (integral_mul_const C _))
  simpa using mul_le_mul_of_nonneg_left (hC (x - t)) (norm_nonneg (g t))

/-- The convolution of two functions that vanish off a set closed under sums vanishes off it. -/
theorem convolution_eq_zero_of_notMem {g h : V → ℂ} {s : Set V}
    (hs : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) {x : V} (hx : x ∉ s) :
    (s.indicator g ⋆[ContinuousLinearMap.mul ℂ ℂ] s.indicator h) x = 0 := by
  rw [convolution_def]
  refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
  by_cases ht : t ∈ s
  · have : x - t ∉ s := fun h' => hx (by simpa using hs t ht _ h')
    simp [this]
  · simp [ht]

/-- From a bound for the projection onto the half space in `L^p` follows one in `L^(2p)`. -/
theorem eLpNorm_fourier_halfSpace_le_double {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞) {A : ℝ≥0}
    (ℓ : V →L[ℝ] ℝ)
    (ih : ∀ g : V → ℂ, Integrable g → (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) →
      eLpNorm (𝓕 ({ξ | 0 < ℓ ξ}.indicator g)) p (volume : Measure V) ≤
        A * eLpNorm (𝓕 g) p volume)
    {g : V → ℂ} (hg : Integrable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    eLpNorm (𝓕 ({ξ | 0 < ℓ ξ}.indicator g)) (2 * p) (volume : Measure V) ≤
      (2 * A + 1 : ℝ≥0) * eLpNorm (𝓕 g) (2 * p) volume := by
  set H : Set V := {ξ | 0 < ℓ ξ} with hHdef
  have hH : MeasurableSet H := (isOpen_lt continuous_const ℓ.continuous).measurableSet
  set gp := H.indicator g with hgp
  set gn := Hᶜ.indicator g with hgn
  have ip : Integrable gp := hg.indicator hH
  have iN : Integrable gn := hg.indicator hH.compl
  have bp : ∀ x, ‖gp x‖ ≤ C := fun x => (norm_indicator_le_norm_self g x).trans (hC x)
  have bn : ∀ x, ‖gn x‖ ≤ C := fun x => (norm_indicator_le_norm_self g x).trans (hC x)
  obtain ⟨ipp, bpp⟩ := convolution_integrable_bounded ip ip bp
  obtain ⟨inn, bnn⟩ := convolution_integrable_bounded iN iN bn
  set kp := gp ⋆[ContinuousLinearMap.mul ℂ ℂ] gp
  set kn := gn ⋆[ContinuousLinearMap.mul ℂ ℂ] gn
  have hind : H.indicator (kp - kn) = kp := by
    funext x
    by_cases hx : x ∈ H
    · have : kn x = 0 := convolution_eq_zero_of_notMem (s := Hᶜ) (fun a ha b hb => by
        simp only [Set.mem_compl_iff, hHdef, Set.mem_ofPred_eq, map_add, not_lt] at ha hb ⊢
        linarith) (by simpa using hx)
      simp [hx, this]
    · have : kp x = 0 := convolution_eq_zero_of_notMem (s := H) (fun a ha b hb => by
        simp only [hHdef, Set.mem_ofPred_eq, map_add] at ha hb ⊢
        linarith) hx
      simp [hx, this]
  have hsum : ∀ w, 𝓕 g w = 𝓕 gp w + 𝓕 gn w := by
    intro w
    have h : 𝓕 gp w + 𝓕 gn w = 𝓕 (gp + gn) w :=
      (congrFun (VectorFourier.fourierIntegral_add (L := innerₗ V)
        (μ := (volume : Measure V)) Real.continuous_fourierChar continuous_inner ip iN) w).symm
    rw [h, hgp, hgn, Set.indicator_self_add_compl H g]
  have hK : 𝓕 (kp - kn) = fun w => (2 * 𝓕 gp w - 𝓕 g w) * 𝓕 g w := by
    funext w
    have h : 𝓕 (kp - kn) w + 𝓕 kn w = 𝓕 (kp - kn + kn) w :=
      (congrFun (VectorFourier.fourierIntegral_add (L := innerₗ V)
        (μ := (volume : Measure V)) Real.continuous_fourierChar continuous_inner
        (ipp.sub inn) inn) w).symm
    rw [sub_add_cancel] at h
    have hp2 : 𝓕 kp w = 𝓕 gp w * 𝓕 gp w := Real.fourier_mul_convolution_eq ip ip w
    have hn2 : 𝓕 kn w = 𝓕 gn w * 𝓕 gn w := Real.fourier_mul_convolution_eq iN iN w
    rw [hp2, hn2] at h
    rw [hsum w]
    linear_combination h
  have h2p : (2 : ℝ≥0∞) ≤ 2 * p :=
    le_mul_of_one_le_right' (le_trans one_le_two hp)
  have h2p' : 2 * p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp'
  have mX := memLp_fourier ip bp h2p h2p'
  have mY := memLp_fourier hg hC h2p h2p'
  have key : eLpNorm (fun w => 𝓕 gp w * 𝓕 gp w) p (volume : Measure V) ≤
      A * eLpNorm (fun w => (2 * 𝓕 gp w - 𝓕 g w) * 𝓕 g w) p volume := by
    have h := ih (kp - kn) (ipp.sub inn) ⟨_, fun x =>
      (norm_sub_le _ _).trans (add_le_add (bpp x) (bnn x))⟩
    rw [hind, hK] at h
    have hp2 : 𝓕 kp = fun w => 𝓕 gp w * 𝓕 gp w :=
      funext fun w => Real.fourier_mul_convolution_eq ip ip w
    rwa [hp2] at h
  have hsq : eLpNorm (fun w => 𝓕 gp w * 𝓕 gp w) p (volume : Measure V) =
      eLpNorm (𝓕 gp) (2 * p) volume ^ (2 : ℝ) := by
    rw [← eLpNorm_norm, mul_comm 2 p, ← ENNReal.ofReal_ofNat 2, ← eLpNorm_norm_rpow _ two_pos]
    congr 1
    funext w
    simp [sq]
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rw [← two_mul, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have hprod : eLpNorm (fun w => (2 * 𝓕 gp w - 𝓕 g w) * 𝓕 g w) p (volume : Measure V) ≤
      (2 * eLpNorm (𝓕 gp) (2 * p) volume + eLpNorm (𝓕 g) (2 * p) volume) *
        eLpNorm (𝓕 g) (2 * p) volume := by
    refine (eLpNorm_smul_le_mul_eLpNorm mY.1
      ((mX.const_mul 2).sub mY).1 (p := 2 * p) (q := 2 * p)).trans ?_
    gcongr
    refine (eLpNorm_sub_le (mX.const_mul 2).1 mY.1 (one_le_two.trans h2p)).trans ?_
    gcongr
    refine (eLpNorm_const_smul_le (c := (2 : ℂ)) (f := 𝓕 gp)).trans ?_
    simp [← ofReal_norm]
  have hXY := key.trans (mul_le_mul' le_rfl hprod)
  rw [hsq, ENNReal.rpow_two] at hXY
  obtain ⟨X, hX⟩ : ∃ X : ℝ≥0, eLpNorm (𝓕 gp) (2 * p) (volume : Measure V) = X :=
    ⟨_, (ENNReal.coe_toNNReal mX.eLpNorm_lt_top.ne).symm⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ≥0, eLpNorm (𝓕 g) (2 * p) (volume : Measure V) = Y :=
    ⟨_, (ENNReal.coe_toNNReal mY.eLpNorm_lt_top.ne).symm⟩
  rw [hX, hY] at hXY ⊢
  norm_cast at hXY ⊢
  by_contra hlt
  push Not at hlt
  have h1 : (X : ℝ) ^ 2 ≤ A * ((2 * X + Y) * Y) := mod_cast hXY
  have h2 : (2 * A + 1) * Y < (X : ℝ) := mod_cast hlt
  have h3 : 0 < (X : ℝ) := lt_of_le_of_lt (by positivity) h2
  nlinarith [mul_lt_mul_of_pos_left h2 h3, mul_le_mul_of_nonneg_right h2.le Y.coe_nonneg,
    mul_nonneg A.coe_nonneg (mul_self_nonneg (Y : ℝ)), mul_self_nonneg (Y : ℝ)]

/-- The projection onto an open half space of frequencies is bounded in `L^(2^(k+1))`, uniformly in
the half space. -/
theorem exists_eLpNorm_fourier_halfSpace_le (k : ℕ) :
    ∃ A : ℝ≥0, ∀ (ℓ : V →L[ℝ] ℝ) (g : V → ℂ), Integrable g → (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) →
      eLpNorm (𝓕 ({ξ | 0 < ℓ ξ}.indicator g)) (2 ^ (k + 1)) (volume : Measure V) ≤
        A * eLpNorm (𝓕 g) (2 ^ (k + 1)) volume := by
  induction k with
  | zero =>
    refine ⟨1, fun ℓ g hg ⟨C, hC⟩ => ?_⟩
    have hH : MeasurableSet {ξ : V | 0 < ℓ ξ} :=
      (isOpen_lt continuous_const ℓ.continuous).measurableSet
    have h2 := memLp_two_of_integrable_of_bounded hg hC
    simp only [zero_add, pow_one, ENNReal.coe_one, one_mul]
    rw [eLpNorm_two_fourier (hg.indicator hH) (h2.indicator hH), eLpNorm_two_fourier hg h2]
    exact eLpNorm_indicator_le g
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih
    refine ⟨2 * A + 1, fun ℓ g hg ⟨C, hC⟩ => ?_⟩
    have := eLpNorm_fourier_halfSpace_le_double (p := 2 ^ (k + 1))
      (le_self_pow₀ one_le_two k.succ_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ℓ
      (fun g hg hC => hA ℓ g hg hC) hg hC
    rwa [← pow_succ'] at this

end FloerAnalysis
