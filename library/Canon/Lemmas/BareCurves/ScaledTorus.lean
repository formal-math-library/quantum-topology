/-
The ends of the deformed conormals of knots, at the scale of the distance.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalEnd

/-!
# The ends of deformed conormals

Near a point far out we move a deformed conormal back by the Liouville flow. When the point goes to
infinity, this part of the torus tends to a part of the conormal of the knot, with its derivatives.

## Main definitions

* `BareCurves.scaledTorus`: the torus near a point, at the scale of the distance.
* `BareCurves.coneTorus`: the conormal near a point.

## Main results

* `BareCurves.tendsto_scaledTorus`: the limit.
-/

open ConifoldTransition Filter Set SkeinCount Topology
open Supplements (IsTorusDeformation)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

/-- The torus `F` near its point `p`, moved back by the Liouville flow. -/
def scaledTorus (F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (p : ℝ × ℂ)
    (y : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  liouvilleFlow (-Real.log ‖p.2‖)
    (F (p.1 + y.1, p.2 * Complex.exp (y.2.2 + y.2.1 * Complex.I)))

/-- The shifted conormal `F` near its point with the angle `q.1` and the direction `q.2.1`, where
the shift is multiplied by `q.2.2`. -/
def coneTorus (F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (q : ℝ × ℂ × ℝ)
    (y : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  ((F (q.1 + y.1, 0)).1, q.2.2 • (F (q.1 + y.1, 0)).2 +
    ((F (q.1 + y.1, q.2.1 * Complex.exp (y.2.2 + y.2.1 * Complex.I))).2 - (F (q.1 + y.1, 0)).2))

/-- A shifted conormal is a cone up to the shift. -/
theorem scaledTorus_displacedTorus {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)} {c : ℝ} {p : ℝ × ℂ}
    (hp : p.2 ≠ 0) : scaledTorus (displacedTorus γ T e₁ e₂ c) p =
      coneTorus (displacedTorus γ T e₁ e₂ c) (p.1, (‖p.2‖⁻¹ : ℝ) • p.2, ‖p.2‖⁻¹) := by
  funext y
  refine Prod.ext rfl ?_
  have h1 : Real.exp (-Real.log ‖p.2‖) = ‖p.2‖⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (norm_pos_iff.2 hp)]
  simp only [scaledTorus, coneTorus, liouvilleFlow, displacedTorus, h1, smul_mul_assoc]
  generalize p.2 * Complex.exp (y.2.2 + y.2.1 * Complex.I) = z
  simp only [Complex.smul_re, Complex.smul_im, Complex.zero_re, Complex.zero_im, zero_smul,
    add_zero, smul_eq_mul]
  module

/-- The deformed torus comes close to the shifted conormal, with all derivatives. -/
theorem exists_norm_iteratedFDeriv_sub_le (δ : ℝ) (C : ℕ → ℝ) (k : ℕ) : ∃ K, ∀ {η : (Fin 3 → ℝ) ×
      (Fin 2 → Fin 2 → ℂ) → ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)},
    IsTorusDeformation η γ δ C F → ∀ p : ℝ × ℂ, Real.exp 1 ≤ ‖p.2‖ → ∀ y, ‖y‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (fun y => scaledTorus (F 1) p y - scaledTorus (F 0) p y) y‖ ≤
        K * Real.exp (-δ * Real.log ‖p.2‖) := by
  let Λ (y : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _) + Real.exp y.2.2 •
      (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hΛ : ContDiff ℝ ∞ Λ := contDiff_const.add (contDiff_snd.snd.exp.smul contDiff_const)
  obtain ⟨A, hA0, hA⟩ := (DerivBoundOn.of_isCompact (N := k) isOpen_univ hΛ.contDiffOn
    (isCompact_closedBall 0 1) (subset_univ _)).exists_le fun _ _ => zero_le_one
  refine ⟨∑ i ∈ Finset.range (k + 1), k.choose i * A * (|C (k - i)| * Real.exp |δ|),
    fun {η γ F} h p hp y hy => ?_⟩
  have hp0 : p.2 ≠ 0 := norm_pos_iff.1 ((Real.exp_pos 1).trans_le hp)
  let x₀ : ℝ × ℝ × ℝ := (p.1, p.2.arg, Real.log ‖p.2‖)
  let E (x : ℝ × ℝ × ℝ) := liouvilleFlow (-x.2.2)
    (F 1 (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
      F 0 (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))
  have hE : ContDiff ℝ ∞ E := by
    have hp : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) :=
      contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const)).cexp
    have hd := ((h.isProperSolidTorus 1 (by simp)).1.comp hp).sub
      ((h.isProperSolidTorus 0 (by simp)).1.comp hp)
    exact hd.fst.prodMk (contDiff_snd.snd.neg.exp.smul hd.snd)
  have h1 : (fun y => scaledTorus (F 1) p y - scaledTorus (F 0) p y) =
      fun y => Λ y (E (x₀ + y)) := by
    funext y
    have h2 : p.2 * Complex.exp (y.2.2 + y.2.1 * Complex.I) =
        Complex.exp ((x₀ + y).2.2 + (x₀ + y).2.1 * Complex.I) := by
      conv_lhs => rw [← Complex.exp_log hp0, ← Complex.exp_add, Complex.log]
      congr 1
      simp [x₀]
      ring
    have h3 : Real.exp (-Real.log ‖p.2‖) = Real.exp y.2.2 * Real.exp (-(x₀ + y).2.2) := by
      rw [← Real.exp_add]
      congr 1
      simp [x₀]
    simp only [scaledTorus, h2]
    refine Prod.ext ?_ ?_
    · simp [Λ, E, liouvilleFlow, x₀]
    · simp only [liouvilleFlow, h3, Λ, E, mul_smul]
      simp [x₀, smul_sub]
  rw [h1]
  have hE' : ContDiff ℝ ∞ fun y => E (x₀ + y) := hE.comp (contDiff_const.add contDiff_id)
  refine (norm_iteratedFDeriv_clm_apply hΛ hE' y (mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h3 := hA i hik y (mem_closedBall_zero_iff.2 hy)
  have hy2 : |y.2.2| ≤ 1 := (norm_snd_le y.2).trans ((norm_snd_le y).trans hy)
  rw [iteratedFDeriv_comp_add_left]
  have h4 := h.norm_le (k - i) 1 (by simp) (x₀ + y).1 (x₀ + y).2.1 (x₀ + y).2.2 ?_
  · have h5 : Real.exp (-δ * (x₀ + y).2.2) ≤ Real.exp |δ| * Real.exp (-δ * Real.log ‖p.2‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h5 : -δ * y.2.2 ≤ |δ| * 1 := (le_abs_self _).trans (by rw [abs_mul, abs_neg]; gcongr)
      simp only [Prod.snd_add, x₀]
      linarith
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) (h4.trans
      (mul_le_mul (le_abs_self _) h5 (Real.exp_pos _).le (abs_nonneg _))) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  · simp only [Prod.snd_add, x₀]
    linarith [(abs_le.1 hy2).1, (Real.le_log_iff_exp_le (norm_pos_iff.2 hp0)).2 hp]

/-- The scaled torus is smooth. -/
theorem contDiff_scaledTorus {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiff ℝ ∞ F) (p : ℝ × ℂ) : ContDiff ℝ ∞ (scaledTorus F p) := by
  have h1 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ =>
      F (p.1 + y.1, p.2 * Complex.exp (y.2.2 + y.2.1 * Complex.I)) :=
    hF.comp ((contDiff_const.add contDiff_fst).prodMk (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const)).cexp))
  exact h1.fst.prodMk (h1.snd.const_smul _)

variable {F : ℝ → ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- The conormals depend smoothly on all parameters. -/
theorem contDiff_coneTorus (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => F q.1 q.2.1 q.2.2) :
    ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℂ × ℝ) × ℝ × ℝ × ℝ => coneTorus (F q.1.1 0) q.1.2 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℂ × ℝ) × ℝ × ℝ × ℝ => F q.1.1 0 (q.1.2.1 + q.2.1, 0) :=
    hF.comp (contDiff_fst.fst.prodMk (contDiff_const.prodMk
      ((contDiff_fst.snd.fst.add contDiff_snd.fst).prodMk contDiff_const)))
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℂ × ℝ) × ℝ × ℝ × ℝ => F q.1.1 0 (q.1.2.1 + q.2.1,
      q.1.2.2.1 * Complex.exp (q.2.2.2 + q.2.2.1 * Complex.I)) :=
    hF.comp (contDiff_fst.fst.prodMk (contDiff_const.prodMk
      ((contDiff_fst.snd.fst.add contDiff_snd.fst).prodMk (contDiff_fst.snd.snd.fst.mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd.snd).add
          ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd.fst).mul contDiff_const)).cexp))))
  exact h1.fst.prodMk ((contDiff_fst.snd.snd.snd.smul h1.snd).add (h2.snd.sub h1.snd))

variable {η : ℝ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ} {C : ℕ → ℝ} {α : Type*} {l : Filter α}
  {s θ : α → ℝ} {v : α → ℂ} {y : α → ℝ × ℝ × ℝ} {s₁ θ₁ : ℝ} {u : ℂ} {y₁ : ℝ × ℝ × ℝ}

set_option maxSynthPendingDepth 3 in
/-- **The end of a deformed conormal** tends to the conormal, with two derivatives. -/
theorem tendsto_scaledTorus (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => F q.1 q.2.1 q.2.2)
    (h : ∀ s, IsTorusDeformation (η s) (γ s) δ C (F s)) (hs : Tendsto s l (𝓝 s₁))
    (hθ : Tendsto θ l (𝓝 θ₁)) (hv : Tendsto (fun i => ‖v i‖) l atTop)
    (hu : Tendsto (fun i => (‖v i‖⁻¹ : ℝ) • v i) l (𝓝 u)) (hy : Tendsto y l (𝓝 y₁))
    (hy1 : ∀ᶠ i in l, ‖y i‖ ≤ 1) :
    Tendsto (fun i => scaledTorus (F (s i) 1) (θ i, v i) (y i)) l
        (𝓝 (coneTorus (F s₁ 0) (θ₁, u, 0) y₁)) ∧
      Tendsto (fun i => fderiv ℝ (scaledTorus (F (s i) 1) (θ i, v i)) (y i)) l
        (𝓝 (fderiv ℝ (coneTorus (F s₁ 0) (θ₁, u, 0)) y₁)) ∧
      Tendsto (fun i => fderiv ℝ (fderiv ℝ (scaledTorus (F (s i) 1) (θ i, v i))) (y i)) l
        (𝓝 (fderiv ℝ (fderiv ℝ (coneTorus (F s₁ 0) (θ₁, u, 0))) y₁)) := by
  let K (q : ℝ × ℝ × ℂ × ℝ) : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    coneTorus (F q.1 0) q.2
  have hK := contDiff_coneTorus hF
  have hK1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℂ × ℝ) × ℝ × ℝ × ℝ => fderiv ℝ (K q.1) q.2 :=
    ContDiff.fderiv (f := fun q => K q.1) (hK.comp (contDiff_fst.fst.prodMk contDiff_snd))
      contDiff_snd (by simp)
  have hK2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ × ℂ × ℝ) × ℝ × ℝ × ℝ => fderiv ℝ (fderiv ℝ (K q.1)) q.2 :=
    ContDiff.fderiv (f := fun q => fderiv ℝ (K q.1))
      (hK1.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)
  let q (i : α) : (ℝ × ℝ × ℂ × ℝ) × ℝ × ℝ × ℝ :=
    ((s i, θ i, (‖v i‖⁻¹ : ℝ) • v i, ‖v i‖⁻¹), y i)
  have hq : Tendsto q l (𝓝 ((s₁, θ₁, u, 0), y₁)) :=
    (hs.prodMk_nhds (hθ.prodMk_nhds (hu.prodMk_nhds
      (tendsto_inv_atTop_zero.comp hv)))).prodMk_nhds hy
  let d (i : α) (y : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    scaledTorus (F (s i) 1) (θ i, v i) y - scaledTorus (F (s i) 0) (θ i, v i) y
  have hve := hv.eventually_ge_atTop (Real.exp 1)
  have hd (k : ℕ) : Tendsto (fun i => ‖iteratedFDeriv ℝ k (d i) (y i)‖) l (𝓝 0) := by
    obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_sub_le δ C k
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _)
      (g := fun i => A * Real.exp (-δ * Real.log ‖v i‖)) ?_ ?_
    · filter_upwards [hve, hy1] with i hi hi' using hA (h (s i)) (θ i, v i) hi (y i) hi'
    · have h1 := Real.tendsto_exp_atBot.comp ((Real.tendsto_log_atTop.comp
        hv).const_mul_atTop_of_neg (neg_neg_of_pos (h 0).rate_pos))
      simpa using h1.const_mul A
  have hs (i : α) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ContDiff ℝ ∞ (scaledTorus (F (s i) u) (θ i, v i)) :=
    contDiff_scaledTorus ((h (s i)).isProperSolidTorus u hu).1 _
  have hdc (i : α) : ContDiff ℝ ∞ (d i) := (hs i 1 (by simp)).sub (hs i 0 (by simp))
  have hKc (i : α) : ContDiff ℝ ∞ (K (q i).1) := hK.comp (contDiff_const.prodMk contDiff_id)
  have hc : ∀ᶠ i in l, scaledTorus (F (s i) 1) (θ i, v i) = fun y => K (q i).1 y + d i y := by
    filter_upwards [hve] with i hi
    obtain ⟨T, N, N', c, -, -, -, h0⟩ := (h (s i)).exists_isKnotFrame
    have h1 : K (q i).1 = scaledTorus (F (s i) 0) (θ i, v i) := by
      simp only [K, q, h0]
      exact (scaledTorus_displacedTorus (p := (θ i, v i))
        (norm_pos_iff.1 ((Real.exp_pos 1).trans_le hi))).symm
    funext y
    rw [h1]
    exact (add_sub_cancel _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hK.continuous.tendsto _).comp hq
    have h2 : Tendsto (fun i => d i (y i)) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_iteratedFDeriv_zero] using hd 0
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hc] with i hi
    rw [hi]
    rfl
  · have h1 := (hK1.continuous.tendsto _).comp hq
    have h2 : Tendsto (fun i => fderiv ℝ (d i) (y i)) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_iteratedFDeriv_one] using hd 1
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hc] with i hi
    rw [hi, fderiv_fun_add ((hKc i).differentiable (by simp) _)
      ((hdc i).differentiable (by simp) _)]
    rfl
  · have h1 := (hK2.continuous.tendsto _).comp hq
    have h2 : Tendsto (fun i => fderiv ℝ (fderiv ℝ (d i)) (y i)) l (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (hd 2).congr fun i => ?_
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hc] with i hi
    have h4 : fderiv ℝ (fun y => K (q i).1 y + d i y) =
        fun y => fderiv ℝ (K (q i).1) y + fderiv ℝ (d i) y := funext fun y =>
      fderiv_fun_add ((hKc i).differentiable (by simp) _) ((hdc i).differentiable (by simp) _)
    rw [hi, h4, fderiv_fun_add
      (((hKc i).fderiv_right (m := ∞) (by simp)).differentiable (by simp) _)
      (((hdc i).fderiv_right (m := ∞) (by simp)).differentiable (by simp) _)]
    rfl

/-- Without the shift the limit is the conormal. -/
theorem coneTorus_displacedTorus {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)} (c θ : ℝ) (u : ℂ) :
    coneTorus (displacedTorus γ T e₁ e₂ c) (θ, u, 0) = fun y => displacedTorus γ T e₁ e₂ 0
      (θ + y.1, u * Complex.exp (y.2.2 + y.2.1 * Complex.I)) := by
  funext y
  refine Prod.ext rfl ?_
  simp only [coneTorus, displacedTorus]
  generalize u * Complex.exp (y.2.2 + y.2.1 * Complex.I) = z
  simp
  module

section Limit

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
  {δ : ℝ} {C : ℕ → ℝ} {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
  (h : IsTorusDeformation η γ δ C F) (θ : ℝ) {u : ℂ}

include h

/-- The limit consists of covectors that are not zero. -/
theorem coneTorus_mem (hu : u ≠ 0) (y : ℝ × ℝ × ℝ) :
    coneTorus (F 0) (θ, u, 0) y ∈ cotangentSphere ∧ (coneTorus (F 0) (θ, u, 0) y).2 ≠ 0 := by
  obtain ⟨T, N, N', c, -, hF, -, h0⟩ := h.exists_isKnotFrame
  rw [h0, coneTorus_displacedTorus]
  refine ⟨⟨(hF.inner_table _).1, (hF.inner_combination _ 0 _ _).1⟩, fun h1 => ?_⟩
  have h2 := hF.norm_sq_displacedTorus_snd 0 (θ + y.1, u * Complex.exp (y.2.2 + y.2.1 * Complex.I))
  rw [h1, norm_zero, zero_pow two_ne_zero, zero_add] at h2
  exact pow_ne_zero 2 (norm_ne_zero_iff.2 (mul_ne_zero hu (Complex.exp_ne_zero _))) h2.symm

/-- The length of the covectors. -/
theorem norm_coneTorus_snd : ‖(coneTorus (F 0) (θ, u, 0) 0).2‖ = ‖u‖ := by
  obtain ⟨T, N, N', c, -, hF, -, h0⟩ := h.exists_isKnotFrame
  rw [h0, coneTorus_displacedTorus]
  have h2 := hF.norm_sq_displacedTorus_snd 0 (θ, u)
  rw [zero_pow two_ne_zero, zero_add] at h2
  simpa using (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- The limit is an immersion. -/
theorem injective_fderiv_coneTorus (hu : u ≠ 0) :
    Function.Injective (fderiv ℝ (coneTorus (F 0) (θ, u, 0)) 0) := by
  obtain ⟨T, N, N', c, -, hF, -, h0⟩ := h.exists_isKnotFrame
  rw [h0, coneTorus_displacedTorus]
  let A : ℝ × ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) + Complex.I • Complex.ofRealCLM.comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have h1 (y : ℝ × ℝ × ℝ) : A y = y.2.2 + y.2.1 * Complex.I := by simp [A, mul_comm]
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ => u * Complex.exp (y.2.2 + y.2.1 * Complex.I))
      (u • A) 0 := by
    have h3 := (A.hasFDerivAt (x := 0)).cexp.const_mul u
    simpa [h1] using h3
  have h3 : HasFDerivAt (fun y : ℝ × ℝ × ℝ =>
      (θ + y.1, u * Complex.exp (y.2.2 + y.2.1 * Complex.I)))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (u • A)) 0 :=
    (hasFDerivAt_fst.const_add θ).prodMk h2
  have h4 := ((hF.contDiff_displacedTorus 0).differentiable (by simp) _).hasFDerivAt.comp 0 h3
  rw [show fderiv ℝ (fun y : ℝ × ℝ × ℝ => displacedTorus γ T N N' 0
    (θ + y.1, u * Complex.exp (y.2.2 + y.2.1 * Complex.I))) 0 = _ from h4.fderiv]
  refine (hF.injective_fderiv_displacedTorus 0 _).comp
    ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
  obtain ⟨h5, h6⟩ := Prod.mk_eq_zero.1 hy
  have h7 : A y = 0 := (smul_eq_zero.1 h6).resolve_left hu
  rw [h1] at h7
  refine Prod.ext h5 (Prod.ext ?_ ?_)
  · simpa using congrArg Complex.im h7
  · simpa using congrArg Complex.re h7

/-- The limit determines the point. -/
theorem coneTorus_eq {θ' : ℝ} {u' : ℂ}
    (h1 : coneTorus (F 0) (θ', u', 0) 0 = coneTorus (F 0) (θ, u, 0) 0) :
    u' = u ∧ ∃ k : ℤ, θ' - θ = k * (2 * Real.pi) := by
  obtain ⟨T, N, N', c, -, hF, -, h0⟩ := h.exists_isKnotFrame
  rw [h0, coneTorus_displacedTorus, coneTorus_displacedTorus] at h1
  simpa using (hF.displacedTorus_eq h1).2

end Limit

end BareCurves
