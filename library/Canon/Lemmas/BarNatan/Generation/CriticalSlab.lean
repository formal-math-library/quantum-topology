/-
The part of a cobordism about a critical level in normal form.
-/
import Canon.Lemmas.BarNatan.Generation.Elementary
import Canon.Lemmas.BarNatan.Generation.Freeze
import Canon.Lemmas.BarNatan.Generation.Slab

/-!
# Slabs about one critical point

Let a cobordism have one critical point at the heights near `t₀`, in normal form.  After an isotopy
its part about this height is a saddle, a birth or a death.

## Main results

* `BarNatan.DiskCob3.IsNormalAt.exists_elementary_slab`
-/

open Set Metric Topology Filter CategoryTheory
open scoped ContDiff

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (mem_solidCylinder)
open Real (smoothTransition)

variable {B : Set ℂ} {r ε : ℝ} {F : ℂ × ℝ → ℝ} {q : ℂ → ℝ} {c : ℝ} {z₀ ρ : ℂ} {t₀ e ρ₀ ε₀ : ℝ}

/-- The real part of a multiple of the square is a quadratic function. -/
theorem isQuadratic_re {μ : ℂ} (hμ : μ ≠ 0) : IsQuadratic fun v => (μ * v ^ 2).re where
  contDiff := Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow 2))
  smul s v := by
    rw [Complex.real_smul, mul_pow, ← Complex.ofReal_pow, mul_left_comm, Complex.re_ofReal_mul]
  fderiv_ne_zero v hv h := by
    have h1 : HasFDerivAt (fun v : ℂ => (μ * v ^ 2).re)
        (Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (μ * (2 * v))))) v := by
      have h2 : HasDerivAt (fun v : ℂ => μ * v ^ 2) (μ * (2 * v)) v := by
        simpa using (hasDerivAt_pow 2 v).const_mul μ
      refine (Complex.reCLM.hasFDerivAt.comp v
        (h2.hasFDerivAt.restrictScalars ℝ)).congr_fderiv ?_
      ext
      simp
      ring
    have h2 := DFunLike.congr_fun (h1.fderiv.symm.trans h) (μ * (2 * v))⁻¹
    have h3 : μ * (2 * v) ≠ 0 := mul_ne_zero hμ (mul_ne_zero two_ne_zero hv)
    change ((μ * (2 * v)) * (μ * (2 * v))⁻¹).re = 0 at h2
    rw [mul_inv_cancel₀ h3, Complex.one_re] at h2
    exact one_ne_zero h2

/-- A multiple of the square of the norm is a quadratic function. -/
theorem isQuadratic_norm {ν : ℝ} (hν : ν ≠ 0) : IsQuadratic fun v => ν * ‖v‖ ^ 2 where
  contDiff := contDiff_const.mul (contDiff_norm_sq ℝ)
  smul s v := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  fderiv_ne_zero v hv h := by
    have h1 := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul ν).fderiv
    have h2 := DFunLike.congr_fun (h1.symm.trans h) v
    have h3 : ν * (2 * ‖v‖ ^ 2) = 0 := by simpa using h2
    exact mul_ne_zero hν (mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))) h3

/-- Near the level the frozen function is read at the heights `t₀ + β (t - t₀)`. -/
theorem freeze_of_le (he : 0 < e) {z : ℂ} {t : ℝ} (h : |t - t₀| ≤ e) :
    freeze F z₀ ρ t₀ e 1 (z, t) = F (z, t₀ + bump ρ (z - z₀) * (t - t₀)) := by
  simp [freeze, window_of_le he h]

theorem IsNormalAt.isRegularLevel_freeze (h : IsNormalAt F q c z₀ t₀ ρ₀ ε₀) (hρ : ρ ≠ 0)
    (hρ₀ : ‖ρ‖ < ρ₀) {t : ℝ} (ht : |t - t₀| < ε₀) (ht₀ : t ≠ t₀) :
    IsRegularLevel (freeze F z₀ ρ t₀ e 1) t := by
  intro z h0
  by_cases hz : z = z₀
  · subst hz
    rw [h.freeze_centre ((norm_nonneg ρ).trans_lt hρ₀) ht] at h0
    exact absurd h0 (mul_ne_zero h.ne_zero (sub_ne_zero.2 ht₀))
  · exact h.fderiv_freeze_ne_zero hρ hρ₀ ⟨zero_le_one, le_rfl⟩ ht hz h0

theorem IsNormalAt.isDefining_freeze (h : IsNormalAt F q c z₀ t₀ ρ₀ ε₀) (hF : IsDefining B r ε F)
    (hρ : ρ ≠ 0) (hρ₀ : ‖ρ‖ < ρ₀) (he : 0 < e) (heε : 2 * e ≤ ε₀) {δ : ℝ} (hδ : 0 < δ)
    (hδε : δ ≤ ε) (h0 : 2 * e + δ ≤ t₀) (h1 : t₀ + 2 * e + δ ≤ 1) :
    IsDefining B r δ (freeze F z₀ ρ t₀ e 1) where
  finite := hF.finite
  subset_sphere := hF.subset_sphere
  lt_one := hF.lt_one
  pos := hδ
  contDiff := (contDiff_freeze hF.contDiff).comp (contDiff_prodMk_right 1)
  regular _ hp := h.fderiv_freeze_ne_zero' hF.contDiff hF.regular hρ hρ₀ he heε
    ⟨zero_le_one, le_rfl⟩ hp
  wall z _ hz := hF.wall z _ hz
  top z t ht := by
    rw [freeze_of_lt he (by rw [abs_of_pos (by linarith)]; linarith),
      freeze_of_lt he (by rw [abs_of_pos (by linarith)]; linarith)]
    exact hF.top z t (by linarith)
  bottom z t ht := by
    rw [freeze_of_lt he (by rw [abs_of_neg (by linarith)]; linarith),
      freeze_of_lt he (by rw [abs_of_neg (by linarith)]; linarith)]
    exact hF.bottom z t (by linarith)

/-- Over the disc about the critical point the part of the frozen surface about the critical level
is given by the quadratic function. -/
theorem IsNormalAt.isPiece_freeze (h : IsNormalAt F q c z₀ t₀ ρ₀ ε₀)
    (hρ : ρ ≠ 0) (hρ₀ : ‖ρ‖ < ρ₀) (hz₀ : ‖z₀‖ + ‖ρ‖ < 1) (he : 0 < e) (heε : e < ε₀)
    {f : ℂ × ℝ → ℝ} (hf : ∀ w u, q (ρ * w) + c * (smoothTransition (1 - 2 * ‖w‖ ^ 2) *
      (e * ramp (-1) 1 u)) = 0 ↔ f (w, u) = 0) :
    IsPiece z₀ ρ f {z | ‖z‖ ≤ 1 ∧ freeze F z₀ ρ t₀ e 1 (z, t₀ + e) = 0}
      (zeroSurface fun p => freeze F z₀ ρ t₀ e 1 (p.1, ramp (t₀ - e) (t₀ + e) p.2)) := by
  have hramp : ∀ u, ramp (t₀ - e) (t₀ + e) u = t₀ + e * ramp (-1) 1 u := fun u => by
    simp only [ramp]
    ring
  have habs : ∀ u, |e * ramp (-1) 1 u| ≤ e := fun u => by
    have h1 := Real.smoothTransition.nonneg (3 * u - 1)
    have h2 := Real.smoothTransition.le_one (3 * u - 1)
    rw [abs_mul, abs_of_pos he]
    refine mul_le_of_le_one_right he.le (abs_le.2 ?_)
    simp only [ramp]
    constructor <;> linarith
  have key : ∀ z u, freeze F z₀ ρ t₀ e 1 (z, ramp (t₀ - e) (t₀ + e) u) =
      F (z, t₀ + bump ρ (z - z₀) * (e * ramp (-1) 1 u)) := fun z u => by
    rw [hramp, freeze_of_le he (by rw [add_sub_cancel_left]; exact habs u), add_sub_cancel_left]
  refine ⟨hρ, hz₀, fun w u hw hu => ?_, fun z u hz hu => ?_⟩
  · have hw1 : ‖ρ * w‖ ≤ ‖ρ‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hw
    have h1 : ‖z₀ + ρ * w‖ ≤ 1 := (norm_add_le _ _).trans (by linarith)
    have h2 : |t₀ + bump ρ (z₀ + ρ * w - z₀) * (e * ramp (-1) 1 u) - t₀| < ε₀ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (bump_nonneg _ _)]
      exact ((mul_le_of_le_one_left (abs_nonneg _) (bump_le_one _ _)).trans (habs u)).trans_lt heε
    rw [← hf, zeroSurface]
    simp only [mem_ofPred_eq]
    rw [key, h.eq _ _ (by rw [add_sub_cancel_left]; linarith) h2, add_sub_cancel_left,
      add_sub_cancel_left, mem_solidCylinder, and_iff_right ⟨h1, hu⟩, bump,
      mul_div_cancel_left₀ _ hρ]
  · have e1 := freeze_of_le (F := F) (z₀ := z₀) (ρ := ρ) (t₀ := t₀) he (z := z) (t := t₀ + e)
      (by rw [add_sub_cancel_left, abs_of_pos he])
    have hu' : 0 ≤ u ∧ u ≤ 1 := hu
    simp only [zeroSurface, mem_ofPred_eq]
    rw [key, e1, bump_of_le hρ hz, zero_mul, zero_mul, mem_solidCylinder, and_iff_left hu']

/-- **Slabs about a critical point.**  Let the surface have one critical point at the heights near
`t₀`, in normal form.  An isotopy near this height makes the part of the surface between two levels
about `t₀` a saddle, a birth or a death. -/
theorem IsNormalAt.exists_elementary_slab (h : IsNormalAt F q c z₀ t₀ ρ₀ ε₀)
    (hF : IsDefining B r ε F) (hρ₀ : 0 < ρ₀) (hε₀ : 0 < ε₀) (hz₀ : ‖z₀‖ < 1) (h0 : 0 < t₀)
    (h1 : t₀ < 1) (hq : (∃ μ : ℂ, μ ≠ 0 ∧ q = fun v => (μ * v ^ 2).re) ∨
      ∃ ν : ℝ, ν ≠ 0 ∧ q = fun v => ν * ‖v‖ ^ 2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (G : ℂ × ℝ → ℝ) (e δ : ℝ), 0 < e ∧ 2 * e < κ ∧ 2 * e + δ < t₀ ∧ t₀ + 2 * e + δ < 1 ∧
      ∃ hG : IsDefining B r δ G, Isotopic (zeroSurface F) (zeroSurface G) ∧
        (∀ z t, 2 * e ≤ |t - t₀| → G (z, t) = F (z, t)) ∧
        (∀ t, |t - t₀| < 2 * e → t ≠ t₀ → IsRegularLevel G t) ∧
        ∀ (ha : IsRegularLevel G (t₀ - e)) (hb : IsRegularLevel G (t₀ + e)) (hab : t₀ - e < t₀ + e),
          elementary B (hG.slab ha hb hab) := by
  -- the disc about the critical point
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℂ, σ ≠ 0 ∧ ∀ l : ℝ, 0 < l → ∀ (C : Set (ℂ × ℝ)) (S : Set ℂ),
      (∀ f : ℂ × ℝ → ℝ, (∀ w u, q (l * σ * w) + c * (smoothTransition (1 - 2 * ‖w‖ ^ 2) *
        (l ^ 2 * ramp (-1) 1 u)) = 0 ↔ f (w, u) = 0) → IsPiece z₀ (l * σ) f S C) →
      ∀ {T T' : DiskCob3 B} (hC : IsCobordism T T' C), T.curve = S →
        elementary B (homMk C hC) := by
    rcases hq with ⟨μ, hμ, rfl⟩ | ⟨ν, hν, rfl⟩
    · obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (-(c : ℂ) / μ) two_pos
      have hσ0 : σ ≠ 0 := by
        rintro rfl
        have : -(c : ℂ) / μ ≠ 0 := div_ne_zero (neg_ne_zero.2 (by exact_mod_cast h.ne_zero)) hμ
        exact this (by rw [← hσ]; simp)
      refine ⟨σ, hσ0, fun l hl C S hf T T' hC hTS => .saddle hC (hTS ▸ hf _ fun w u => ?_)⟩
      have e1 : μ * (l * σ * w) ^ 2 = ((-(c * l ^ 2) : ℝ) : ℂ) * w ^ 2 := by
        have : μ * σ ^ 2 = -c := by rw [hσ]; field_simp
        push_cast
        linear_combination (l : ℂ) ^ 2 * w ^ 2 * this
      dsimp only
      rw [e1, Complex.re_ofReal_mul, crossingFun]
      have e2 : -(c * l ^ 2) * (w ^ 2).re + c * (smoothTransition (1 - 2 * ‖w‖ ^ 2) *
          (l ^ 2 * ramp (-1) 1 u)) = -(c * l ^ 2) * ((w ^ 2).re -
            ramp (-1) 1 u * smoothTransition (1 - 2 * ‖w‖ ^ 2)) := by ring
      rw [e2, mul_eq_zero, or_iff_right (neg_ne_zero.2 (mul_ne_zero h.ne_zero (by positivity)))]
    · have hpos : 0 < |c / ν| := abs_pos.2 (div_ne_zero h.ne_zero hν)
      refine ⟨(Real.sqrt |c / ν| : ℝ), by exact_mod_cast (Real.sqrt_pos.2 hpos).ne',
        fun l hl C S hf T T' hC hTS => ?_⟩
      have e1 : ∀ w : ℂ, ‖(l : ℂ) * (Real.sqrt |c / ν| : ℝ) * w‖ ^ 2 = l ^ 2 * |c / ν| * ‖w‖ ^ 2 :=
        fun w => by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow,
            Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hpos.le]
      have hne : c * l ^ 2 ≠ 0 := mul_ne_zero h.ne_zero (by positivity)
      rcases lt_or_gt_of_ne (div_ne_zero h.ne_zero hν) with hs | hs
      · refine .death hC (hTS ▸ hf _ fun w u => ?_)
        have e2 : ν * (l ^ 2 * |c / ν| * ‖w‖ ^ 2) + c * (smoothTransition (1 - 2 * ‖w‖ ^ 2) *
            (l ^ 2 * ramp (-1) 1 u)) = -(c * l ^ 2) * (‖w‖ ^ 2 -
              ramp (-1) 1 u * smoothTransition (1 - 2 * ‖w‖ ^ 2)) := by
          rw [abs_of_neg hs]
          field_simp
          ring
        dsimp only
        rw [e1, e2, extremumFun, mul_eq_zero, or_iff_right (neg_ne_zero.2 hne)]
      · refine .birth hC (hTS ▸ hf _ fun w u => ?_)
        have e2 : ν * (l ^ 2 * |c / ν| * ‖w‖ ^ 2) + c * (smoothTransition (1 - 2 * ‖w‖ ^ 2) *
            (l ^ 2 * ramp (-1) 1 u)) = (c * l ^ 2) * (‖w‖ ^ 2 -
              ramp 1 (-1) u * smoothTransition (1 - 2 * ‖w‖ ^ 2)) := by
          rw [abs_of_pos hs, show ramp 1 (-1) u = -ramp (-1) 1 u by simp only [ramp]; ring]
          field_simp
          ring
        dsimp only
        rw [e1, e2, extremumFun, mul_eq_zero, or_iff_right hne]
  -- a small disc and a small height
  obtain ⟨l, hl, hl1, hl2, hl3, hl4, hl5, hl6⟩ : ∃ l : ℝ, 0 < l ∧ l * ‖σ‖ < ρ₀ ∧
      ‖z₀‖ + l * ‖σ‖ < 1 ∧ 2 * l ^ 2 < ε₀ ∧ 2 * l ^ 2 < κ ∧ 2 * l ^ 2 < t₀ ∧
        t₀ + 2 * l ^ 2 < 1 := by
    have hc : ∀ (f : ℝ → ℝ) (y : ℝ), Continuous f → f 0 < y → ∀ᶠ l in 𝓝[>] (0 : ℝ), f l < y :=
      fun f y hf h => (hf.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    obtain ⟨l, h⟩ := (((((((hc (fun l => l * ‖σ‖) ρ₀ (by fun_prop) (by simpa using hρ₀)).and
      (hc (fun l => ‖z₀‖ + l * ‖σ‖) 1 (by fun_prop) (by simpa using hz₀))).and
      (hc (fun l => 2 * l ^ 2) ε₀ (by fun_prop) (by simpa using hε₀))).and
      (hc (fun l => 2 * l ^ 2) κ (by fun_prop) (by simpa using hκ))).and
      (hc (fun l => 2 * l ^ 2) t₀ (by fun_prop) (by simpa using h0))).and
      (hc (fun l => t₀ + 2 * l ^ 2) 1 (by fun_prop) (by simpa using h1))).and
      self_mem_nhdsWithin).exists
    exact ⟨l, h.2, h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩
  have he : 0 < l ^ 2 := by positivity
  have hρ : (l * σ : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hl.ne') hσ0
  have hρn : ‖(l * σ : ℂ)‖ = l * ‖σ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  obtain ⟨δ, hδ, hδε, hδ0, hδ1⟩ : ∃ δ > 0, δ ≤ ε ∧ 2 * l ^ 2 + δ < t₀ ∧ t₀ + 2 * l ^ 2 + δ < 1 := by
    refine ⟨min ε (min (t₀ - 2 * l ^ 2) (1 - t₀ - 2 * l ^ 2) / 2), lt_min hF.pos
      (half_pos (lt_min (by linarith) (by linarith))), min_le_left _ _, ?_, ?_⟩
    · linarith [min_le_right ε (min (t₀ - 2 * l ^ 2) (1 - t₀ - 2 * l ^ 2) / 2),
        min_le_left (t₀ - 2 * l ^ 2) (1 - t₀ - 2 * l ^ 2)]
    · linarith [min_le_right ε (min (t₀ - 2 * l ^ 2) (1 - t₀ - 2 * l ^ 2) / 2),
        min_le_right (t₀ - 2 * l ^ 2) (1 - t₀ - 2 * l ^ 2)]
  refine ⟨freeze F z₀ (l * σ) t₀ (l ^ 2) 1, l ^ 2, δ, he, hl4, hδ0, hδ1,
    h.isDefining_freeze hF hρ (by rwa [hρn]) he hl3.le hδ hδε hδ0.le hδ1.le,
    h.isotopic_freeze hF hρ (by rwa [hρn]) he hl3.le hl5 hl6,
    fun z t ht => freeze_of_lt he (by linarith), fun t ht ht0 =>
      h.isRegularLevel_freeze hρ (by rwa [hρn]) (ht.trans hl3) ht0, fun ha hb hab => ?_⟩
  exact hσ l hl _ _ (fun f hf => h.isPiece_freeze hρ (by rwa [hρn]) (by rwa [hρn]) he (by linarith)
    hf) _ rfl

end BarNatan.DiskCob3
