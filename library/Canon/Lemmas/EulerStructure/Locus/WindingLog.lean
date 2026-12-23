/-
Logarithms of functions without zeros on solid and punctured solid tori.
-/
import Canon.Lemmas.EulerStructure.Turns
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Logarithms on solid tori

A continuous function without zeros on the solid torus, in the coordinates `(t, z)` of period
`2π` in `t`, is `e^{imt}` times an exponential; on the punctured solid torus it is
`e^{imt} z^d` times an exponential.

## Main results

* `SmoothEulerStructure.Locus.exists_log_solid`, `SmoothEulerStructure.Locus.exists_log_punctured`:
  the logarithms.
* `SmoothEulerStructure.Locus.degree_eq_one`: the exponent `d` is one when on one circle the
  quotient of the function by `z` stays in a slit plane.
* `SmoothEulerStructure.Locus.exponent_eq`: the exponent `m` is read on any longitude.
-/

open Set Filter Topology Complex

noncomputable section

namespace SmoothEulerStructure.Locus

/-- Two continuous logarithms of one function differ by a constant. -/
private theorem sub_eq_sub {W : Type*} [TopologicalSpace W] [PreconnectedSpace W] {ℓ ℓ' : W → ℂ}
    (hℓ : Continuous ℓ) (hℓ' : Continuous ℓ') (h : ∀ x, exp (ℓ x) = exp (ℓ' x)) (x y : W) :
    ℓ x - ℓ' x = ℓ y - ℓ' y := by
  have e := eq_of_exp_eq hℓ (hℓ'.add continuous_const)
    (fun w => by
      show _ = exp (ℓ' w + (ℓ y - ℓ' y))
      rw [exp_add, exp_sub, h y, div_self (exp_ne_zero _), mul_one]; exact h w) y
    (by show ℓ y = ℓ' y + (ℓ y - ℓ' y); ring)
  have ex : ℓ x = ℓ' x + (ℓ y - ℓ' y) := congrFun e x
  linear_combination ex

/-- A function without zeros on `ℝ × ℂ` has a logarithm, and its periods are periods of the
logarithm up to `2πi ℤ`. -/
private theorem exists_log_cover {H : ℝ × ℂ → ℂ} (hH : Continuous H) (h0 : ∀ p, H p ≠ 0) :
    ∃ G : ℝ × ℂ → ℂ, Continuous G ∧ (∀ p, exp (G p) = H p) ∧
      ∀ v, (∀ p, H (p + v) = H p) → ∃ m : ℤ, ∀ p, G (p + v) = G p + m * (2 * Real.pi * I) := by
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun p => (⟨H p, h0 p⟩ : {z : ℂ // z ≠ 0}), hH.subtype_mk _⟩ (0 : ℝ × ℂ) (log (H 0))
    (Subtype.ext (exp_log (h0 0)))
  have hGe : ∀ p, exp (G p) = H p := fun p => congrArg Subtype.val (congrFun hG p)
  refine ⟨G, G.continuous, hGe, fun v hv => ?_⟩
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (show exp (G (0 + v)) = exp (G 0) by
    rw [hGe, hGe, hv])
  refine ⟨m, fun p => ?_⟩
  have := sub_eq_sub (G.continuous.comp (continuous_id.add continuous_const)) G.continuous
    (fun q => by show exp (G (q + v)) = _; rw [hGe, hGe, hv]) p 0
  have e : G (p + v) - G p = G (0 + v) - G 0 := this
  rw [hm] at e
  linear_combination e

/-- **Logarithms on solid tori.** -/
theorem exists_log_solid {h : ℝ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ContinuousOn h {p | ‖p.2‖ ≤ ρ}) (h0 : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ ρ → h p ≠ 0)
    (hper : ∀ t z, h (t + 2 * Real.pi, z) = h (t, z)) :
    ∃ (m : ℤ) (Φ : ℝ × ℂ → ℂ), ContinuousOn Φ {p | ‖p.2‖ ≤ ρ} ∧
      (∀ t z, Φ (t + 2 * Real.pi, z) = Φ (t, z)) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ ρ → h p = exp (m * p.1 * I) * exp (Φ p) := by
  set r : ℂ → ℂ := fun z => ((ρ / max ρ ‖z‖ : ℝ) : ℂ) * z with hr
  have hrc : Continuous r := (continuous_ofReal.comp (continuous_const.div
    (continuous_const.max continuous_norm) fun z => (lt_max_of_lt_left hρ).ne')).mul continuous_id
  have hrn : ∀ z, ‖r z‖ ≤ ρ := fun z => by
    have h1 : 0 < max ρ ‖z‖ := lt_max_of_lt_left hρ
    rw [hr]
    simp only [norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg hρ.le h1.le)]
    rw [div_mul_eq_mul_div, div_le_iff₀ h1]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le
  have hri : ∀ z : ℂ, ‖z‖ ≤ ρ → r z = z := fun z hz => by
    rw [hr]
    simp [max_eq_left hz, hρ.ne']
  obtain ⟨G, hGc, hGe, hGp⟩ := exists_log_cover
    (H := fun p : ℝ × ℂ => h (p.1, r p.2))
    (hc.comp_continuous (continuous_fst.prodMk (hrc.comp continuous_snd)) fun p => hrn p.2)
    fun p => h0 _ (hrn p.2)
  obtain ⟨m, hm⟩ := hGp (2 * Real.pi, 0) fun p => by
    show h (p.1 + 2 * Real.pi, r (p.2 + 0)) = _
    rw [add_zero, hper]
  refine ⟨m, fun p => G p - m * p.1 * I, (hGc.sub (by fun_prop)).continuousOn, fun t z => ?_,
    fun p hp => ?_⟩
  · have e := hm (t, z)
    simp only [Prod.mk_add_mk, add_zero] at e ⊢
    rw [e]
    push_cast
    ring
  · rw [← exp_add, show (m : ℂ) * p.1 * I + (G p - m * p.1 * I) = G p by ring, hGe, hri p.2 hp]

/-- **Logarithms on punctured solid tori.** -/
theorem exists_log_punctured {h : ℝ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ContinuousOn h {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ ρ})
    (h0 : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ ρ → h p ≠ 0)
    (hper : ∀ t z, h (t + 2 * Real.pi, z) = h (t, z)) :
    ∃ (m d : ℤ) (Φ : ℝ × ℂ → ℂ), ContinuousOn Φ {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ ρ} ∧
      (∀ t z, Φ (t + 2 * Real.pi, z) = Φ (t, z)) ∧
      ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ ρ → h p = exp (m * p.1 * I) * p.2 ^ d * exp (Φ p) := by
  set b : ℂ → ℂ := fun ζ => exp (⟨min ζ.re (Real.log ρ), ζ.im⟩ : ℂ) with hb
  have hbc : Continuous b := continuous_exp.comp
    (equivRealProdCLM.symm.continuous.comp
      ((continuous_re.min continuous_const).prodMk continuous_im))
  have hbn : ∀ ζ, b ζ ≠ 0 ∧ ‖b ζ‖ ≤ ρ := fun ζ => ⟨exp_ne_zero _, by
    rw [hb, norm_exp]
    exact (Real.exp_le_exp.2 (min_le_right _ _)).trans_eq (Real.exp_log hρ)⟩
  have hbi : ∀ ζ : ℂ, ζ.re ≤ Real.log ρ → b ζ = exp ζ := fun ζ hζ => by
    simp only [hb, min_eq_left hζ]
  obtain ⟨G, hGc, hGe, hGp⟩ := exists_log_cover
    (H := fun p : ℝ × ℂ => h (p.1, b p.2))
    (hc.comp_continuous (continuous_fst.prodMk (hbc.comp continuous_snd)) fun p => hbn p.2)
    fun p => h0 _ (hbn p.2).1 (hbn p.2).2
  obtain ⟨m, hm⟩ := hGp (2 * Real.pi, 0) fun p => by
    show h (p.1 + 2 * Real.pi, b (p.2 + 0)) = _
    rw [add_zero, hper]
  obtain ⟨d, hd⟩ := hGp (0, 2 * Real.pi * I) fun p => by
    show h (p.1 + 0, b (p.2 + 2 * Real.pi * I)) = _
    rw [add_zero]
    congr 2
    simp only [hb, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
      im_ofNat, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
    refine exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    apply Complex.ext <;> simp
  set F : ℝ × ℂ → ℂ := fun p => G p - m * p.1 * I - d * p.2 with hF
  have hF1 : ∀ (t : ℝ) (ζ : ℂ), F (t + 2 * Real.pi, ζ) = F (t, ζ) := fun t ζ => by
    have e := hm (t, ζ)
    simp only [hF, Prod.mk_add_mk, add_zero] at e ⊢
    rw [e]
    push_cast
    ring
  have hF2 : ∀ (t : ℝ) (ζ : ℂ) (k : ℤ), F (t, ζ + k * (2 * Real.pi * I)) = F (t, ζ) :=
    fun t ζ k => Function.Periodic.int_mul (f := fun ζ => F (t, ζ)) (fun ξ => by
      simp only [hF]
      have e := hd (t, ξ)
      simp only [Prod.mk_add_mk, add_zero] at e
      rw [e]
      ring) k ζ
  have hFc : Continuous F := by fun_prop
  refine ⟨m, d, fun p => F (p.1, log p.2), ?_, fun t z => hF1 t _, fun p hp hpρ => ?_⟩
  · rintro ⟨t₀, z₀⟩ ⟨hz, -⟩
    -- near `z₀` another branch of the logarithm is continuous
    set L : ℂ → ℂ := fun w => log (w / z₀) + log z₀ with hL
    have hLc : ContinuousAt (fun p : ℝ × ℂ => F (p.1, L p.2)) (t₀, z₀) := by
      refine hFc.continuousAt.comp (continuousAt_fst.prodMk ?_)
      refine ((continuousAt_clog ?_).comp (continuousAt_snd.div_const z₀)).add continuousAt_const
      simp [div_self hz]
    refine (hLc.congr ?_).continuousWithinAt
    filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hz)]
      with ⟨t, w⟩ hw
    have hw' : w ≠ 0 := hw
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (show exp (L w) = exp (log w) by
      rw [hL, exp_add, exp_log (div_ne_zero hw' hz), exp_log hz, exp_log hw',
        div_mul_cancel₀ _ hz])
    show F (t, L w) = F (t, log w)
    rw [hk, hF2]
  · have hlog : (log p.2).re ≤ Real.log ρ := by
      rw [log_re]
      exact Real.log_le_log (norm_pos_iff.2 hp) hpρ
    conv_lhs => rw [show p = (p.1, b (log p.2)) by rw [hbi _ hlog, exp_log hp]]
    rw [← hGe (p.1, log p.2), show p.2 ^ d = exp (d * log p.2) by
      rw [exp_int_mul, exp_log hp], ← exp_add, ← exp_add]
    simp only [hF]
    congr 1
    ring

/-- **The winding about the core.**  If on one circle around the core the quotient of the function
by `z` lies in a turned slit plane, the exponent of `z` is one. -/
theorem degree_eq_one {m d : ℤ} {Φ h : ℝ × ℂ → ℂ} {ρ ε t₀ : ℝ} {c : ℂ}
    (hΦ : ContinuousOn Φ {p | p.2 ≠ 0 ∧ ‖p.2‖ ≤ ρ}) (hε : 0 < ε) (hερ : ε ≤ ρ) (hc : c ≠ 0)
    (hh : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ ρ → h p = exp (m * p.1 * I) * p.2 ^ d * exp (Φ p))
    (hslit : ∀ z : ℂ, ‖z‖ = ε → h (t₀, z) / (c * z) ∈ slitPlane) : d = 1 := by
  set z : ℝ → ℂ := fun θ => ε * exp (θ * I) with hz
  have hzn : ∀ θ, ‖z θ‖ = ε := fun θ => by
    simp [hz, norm_exp_ofReal_mul_I, abs_of_pos hε]
  have hz0 : ∀ θ, z θ ≠ 0 := fun θ => norm_pos_iff.1 ((hzn θ).symm ▸ hε)
  have hzc : Continuous z := by fun_prop
  have hzper : ∀ θ, z (θ + 2 * Real.pi) = z θ := fun θ => by
    simp only [hz]
    congr 1
    push_cast
    rw [add_mul]
    exact exp_periodic _
  set q : ℝ → ℂ := fun θ => h (t₀, z θ) / (c * z θ) with hq
  have hqval : ∀ θ, q θ = exp (m * t₀ * I) * z θ ^ d * exp (Φ (t₀, z θ)) / (c * z θ) := fun θ => by
    simp only [hq]
    rw [hh _ (hz0 θ) ((hzn θ).trans_le hερ)]
  have hzmem : ∀ θ, ((t₀, z θ) : ℝ × ℂ) ∈ {p : ℝ × ℂ | p.2 ≠ 0 ∧ ‖p.2‖ ≤ ρ} := fun θ =>
    ⟨hz0 θ, (hzn θ).trans_le hερ⟩
  have hΦc : Continuous fun θ => Φ (t₀, z θ) :=
    hΦ.comp_continuous (continuous_const.prodMk hzc) hzmem
  have hqc : Continuous q := by
    rw [funext hqval]
    exact ((continuous_const.mul (hzc.zpow₀ d fun θ => Or.inl (hz0 θ))).mul
      (continuous_exp.comp hΦc)).div (continuous_const.mul hzc) fun θ => mul_ne_zero hc (hz0 θ)
  -- two logarithms of one function
  set ℓ : ℝ → ℂ := fun θ => log (q θ) with hℓ
  set ℓ' : ℝ → ℂ := fun θ =>
    m * t₀ * I + Φ (t₀, z θ) + (d - 1) * (Real.log ε + θ * I) - log c with hℓ'
  have hℓc : Continuous ℓ := hqc.clog fun θ => hslit _ (hzn θ)
  have hℓ'c : Continuous ℓ' :=
    ((continuous_const.add hΦc).add (by fun_prop)).sub continuous_const
  have heq : ∀ θ, exp (ℓ θ) = exp (ℓ' θ) := fun θ => by
    have hexp : exp ((d - 1 : ℂ) * (Real.log ε + θ * I)) = z θ ^ (d - 1) := by
      rw [show (d - 1 : ℂ) = ((d - 1 : ℤ) : ℂ) by push_cast; ring, exp_int_mul, exp_add,
        ← ofReal_exp, Real.exp_log hε]
    show exp (log (q θ)) = exp (m * t₀ * I + Φ (t₀, z θ) + (d - 1) * (Real.log ε + θ * I) - log c)
    rw [exp_log (slitPlane_ne_zero (hslit _ (hzn θ))), hh _ (hz0 θ) ((hzn θ).trans_le hερ), exp_sub, exp_add, exp_add, exp_log hc,
      hexp, zpow_sub_one₀ (hz0 θ)]
    field_simp
  have hs := sub_eq_sub hℓc hℓ'c heq (2 * Real.pi) 0
  have hz2 : z (2 * Real.pi) = z 0 := by simpa using hzper 0
  have e : ℓ (2 * Real.pi) = ℓ 0 := by simp only [hℓ, hq, hz2]
  rw [e] at hs
  simp only [hℓ', hz2] at hs
  push_cast at hs
  have h2 : ((d : ℂ) - 1) * (2 * Real.pi * I) = 0 := by linear_combination -hs
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact_mod_cast sub_eq_zero.1 h3
  · exact absurd h3 two_pi_I_ne_zero

/-- **The winding along a longitude.**  A continuous logarithm of the function along one
longitude grows by `2πim` over a period. -/
theorem exponent_eq {m : ℤ} {Ψ f ℓ : ℝ → ℂ} (hΨ : Continuous Ψ) (hℓ : Continuous ℓ)
    (hΨp : ∀ t, Ψ (t + 2 * Real.pi) = Ψ t) (hf : ∀ t, f t = exp (m * t * I) * exp (Ψ t))
    (hℓe : ∀ t, exp (ℓ t) = f t) :
    ℓ (2 * Real.pi) - ℓ 0 = m * (2 * Real.pi * I) := by
  have hs := sub_eq_sub hℓ ((by fun_prop : Continuous fun t : ℝ => m * t * I + Ψ t))
    (fun t => by rw [hℓe, hf, exp_add]) (2 * Real.pi) 0
  have h := hΨp 0
  rw [zero_add] at h
  rw [h] at hs
  push_cast at hs
  linear_combination hs

end SmoothEulerStructure.Locus
