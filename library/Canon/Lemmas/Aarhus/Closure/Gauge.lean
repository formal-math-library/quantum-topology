/-
Polar coordinates around a rounded rectangle, and the turns of paths around it.
-/
import Canon.Lemmas.Aarhus.Closure.HalfPlane
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.ProjIcc

/-!
# Rounded rectangles and turns

The square `|re|, |im| ≤ 1` is rounded to the set on which `gauge k w = re ^ (2k) + im ^ (2k)` is
at most `1`. The logarithm of the gauge and a continuous argument are polar coordinates around
it, so two paths outside it with the same ends and the same turn are joined by a family of paths
outside it.

* `Aarhus.Closure.gauge`, `Aarhus.Closure.polar`: the gauge and the inverse of the coordinates.
* `Aarhus.Closure.frame`: the affine chart of the plane taking a rectangle to the square.
* `Aarhus.Closure.IsTurn w m`: during `[π, 2π]` the path `w` winds `m` times more than the
  principal arguments of its ends say; it exists, is unique, and does not change along homotopies
  which keep the ends in the lower and in the upper half plane.
-/

open Set Filter Topology Complex
open scoped ContDiff Real

noncomputable section

namespace Aarhus.Closure

/-- The gauge of the square rounded with the exponent `2 k`. -/
def gauge (k : ℕ) (w : ℂ) : ℝ := w.re ^ (2 * k) + w.im ^ (2 * k)

theorem contDiff_gauge (k : ℕ) : ContDiff ℝ ∞ (gauge k) :=
  (Complex.reCLM.contDiff.pow _).add (Complex.imCLM.contDiff.pow _)

theorem gauge_pos (k : ℕ) {w : ℂ} (hw : w ≠ 0) : 0 < gauge k w := by
  have h1 : 0 ≤ w.re ^ (2 * k) := (even_two_mul k).pow_nonneg _
  have h2 : 0 ≤ w.im ^ (2 * k) := (even_two_mul k).pow_nonneg _
  by_cases hre : w.re = 0
  · have him : w.im ≠ 0 := fun him => hw (Complex.ext hre him)
    exact add_pos_of_nonneg_of_pos h1 ((even_two_mul k).pow_pos him)
  · exact add_pos_of_pos_of_nonneg ((even_two_mul k).pow_pos hre) h2

theorem gauge_real_mul (k : ℕ) (r : ℝ) (w : ℂ) :
    gauge k (r * w) = r ^ (2 * k) * gauge k w := by
  simp [gauge, mul_pow, mul_add]

/-- Outside the square the gauge exceeds `1`. -/
theorem one_lt_gauge {k : ℕ} (hk : k ≠ 0) {w : ℂ} (hw : 1 < |w.re| ∨ 1 < |w.im|) :
    1 < gauge k w := by
  have h1 : 0 ≤ w.re ^ (2 * k) := (even_two_mul k).pow_nonneg _
  have h2 : 0 ≤ w.im ^ (2 * k) := (even_two_mul k).pow_nonneg _
  have hne : 2 * k ≠ 0 := mul_ne_zero two_ne_zero hk
  rcases hw with hw | hw
  · have := one_lt_pow₀ hw hne
    rw [(even_two_mul k).pow_abs] at this
    exact lt_add_of_lt_of_nonneg this h2
  · have := one_lt_pow₀ hw hne
    rw [(even_two_mul k).pow_abs] at this
    exact lt_add_of_nonneg_of_lt h1 this

/-- Well inside the square the gauge is below `1` for a large exponent. -/
theorem gauge_lt_one {k : ℕ} {w : ℂ} {ρ : ℝ} (hρ : ρ ^ (2 * k) < 1 / 2) (h1 : |w.re| ≤ ρ)
    (h2 : |w.im| ≤ ρ) : gauge k w < 1 := by
  have e1 := pow_le_pow_left₀ (abs_nonneg _) h1 (2 * k)
  have e2 := pow_le_pow_left₀ (abs_nonneg _) h2 (2 * k)
  rw [(even_two_mul k).pow_abs] at e1 e2
  unfold gauge
  linarith

/-- The point with logarithmic gauge `ℓ` in the direction `θ`. -/
def polar (k : ℕ) (ℓ θ : ℝ) : ℂ :=
  (Real.exp ((ℓ - Real.log (gauge k (Complex.exp (θ * I)))) / (2 * k)) : ℝ) * Complex.exp (θ * I)

theorem gauge_polar {k : ℕ} (hk : k ≠ 0) (ℓ θ : ℝ) : gauge k (polar k ℓ θ) = Real.exp ℓ := by
  have hg := gauge_pos k (Complex.exp_ne_zero (θ * I))
  have hk' : (2 * (k : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hk)
  rw [polar, gauge_real_mul, ← Real.exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ hk', Real.exp_sub, Real.exp_log hg, div_mul_cancel₀ _ hg.ne']

/-- The coordinates of a point given by a logarithm give the point back. -/
theorem polar_eq {k : ℕ} (hk : k ≠ 0) {w L : ℂ} (hL : Complex.exp L = w) :
    polar k (Real.log (gauge k w)) L.im = w := by
  have hg := gauge_pos k (Complex.exp_ne_zero (L.im * I))
  have hw : w = (Real.exp L.re : ℝ) * Complex.exp (L.im * I) := by
    rw [← hL, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have hk' : (2 * (k : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hk)
  conv_rhs => rw [hw]
  rw [polar, hw, gauge_real_mul, Real.log_mul (pow_ne_zero _ (Real.exp_ne_zero _)) hg.ne',
    Real.log_pow, Real.log_exp, add_sub_cancel_right, Nat.cast_mul, Nat.cast_two,
    mul_div_cancel_left₀ _ hk']

theorem contDiff_polar (k : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => polar k q.1 q.2 := by
  have he : ContDiff ℝ ∞ fun q : ℝ × ℝ => Complex.exp (q.2 * I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.log (gauge k (Complex.exp (q.2 * I))) :=
    ((contDiff_gauge k).comp he).log fun q => (gauge_pos k (Complex.exp_ne_zero _)).ne'
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_fst.sub hl).div_const _).exp).mul he

/-- A continuous logarithm of a smooth path is smooth. -/
theorem contDiffAt_log_path {w L : ℝ → ℂ} {t : ℝ} (hw : ContDiffAt ℝ ∞ w t)
    (hL : ContinuousAt L t) (he : ∀ᶠ s in 𝓝 t, Complex.exp (L s) = w s) :
    ContDiffAt ℝ ∞ L t := by
  have het := he.self_of_nhds
  have hsmooth : ContDiffAt ℝ ∞ (fun s => L t + Complex.log (Complex.exp (-L t) * w s)) t := by
    refine contDiffAt_const.add ?_
    have h1 : Complex.exp (-L t) * w t ∈ slitPlane := by
      rw [← het, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      exact Complex.one_mem_slitPlane
    exact ((Complex.contDiffAt_log h1).restrict_scalars ℝ).comp t (contDiffAt_const.mul hw)
  refine hsmooth.congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ s in 𝓝 t, (L s - L t).im ∈ Ioo (-π) π :=
    (Complex.continuous_im.continuousAt.comp (hL.sub continuousAt_const)).eventually_mem
      (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [he, hnear] with s hs hn
  rw [← hs, ← Complex.exp_add, neg_add_eq_sub, Complex.log_exp hn.1 hn.2.le, add_sub_cancel]

/-- Two continuous logarithms on a connected set of times that agree once agree. -/
theorem eqOn_of_exp_eqOn {S : Set ℝ} (hS : IsPreconnected S) {L L' : ℝ → ℂ}
    (hL : ContinuousOn L S) (hL' : ContinuousOn L' S)
    (he : EqOn (fun t => Complex.exp (L t)) (fun t => Complex.exp (L' t)) S) {t₀ : ℝ}
    (ht₀ : t₀ ∈ S) (h₀ : L t₀ = L' t₀) : EqOn L L' S := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  intro t ht
  exact congrFun (eq_of_exp_eq (hL.domRestrict) (hL'.domRestrict) (fun a => he a.2)
    ⟨t₀, ht₀⟩ h₀) ⟨t, ht⟩

/-- `m` is the turn of the path `w` during `[π, 2π]`. -/
def IsTurn (w : ℝ → ℂ) (m : ℤ) : Prop :=
  ∃ L : ℝ → ℂ, ContinuousOn L (Icc π (2 * π)) ∧
    EqOn (fun t => Complex.exp (L t)) w (Icc π (2 * π)) ∧ L π = Complex.log (w π) ∧
    L (2 * π) = Complex.log (w (2 * π)) + m * (2 * π * I)

/-- A nowhere vanishing continuous family of paths has a continuous logarithm. -/
theorem exists_log_family {w : ℝ → ℝ → ℂ}
    (hw : ContinuousOn (fun q : ℝ × ℝ => w q.1 q.2) (Icc 0 1 ×ˢ Icc π (2 * π)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc π (2 * π), w s t ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc π (2 * π), Complex.exp (L (s, t)) = w s t) ∧
      L (0, π) = Complex.log (w 0 π) := by
  have hπ : π ≤ 2 * π := by linarith [Real.pi_pos]
  set P : ℝ × ℝ → ℝ × ℝ := fun q =>
    ((projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ), (projIcc π (2 * π) hπ q.2 : ℝ)) with hP
  have hPc : Continuous P :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hPm : ∀ q, P q ∈ Icc (0 : ℝ) 1 ×ˢ Icc π (2 * π) := fun q =>
    ⟨(projIcc _ _ zero_le_one q.1).2, (projIcc _ _ hπ q.2).2⟩
  have hne : ∀ q, w (P q).1 (P q).2 ≠ 0 := fun q => h0 _ (hPm q).1 _ (hPm q).2
  have hP0 : P (0, π) = (0, π) := by simp [hP]
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun q : ℝ × ℝ => ⟨w (P q).1 (P q).2, hne q⟩,
      (hw.comp_continuous hPc hPm).subtype_mk _⟩ : C(ℝ × ℝ, {z : ℂ // z ≠ 0}))
    (0, π) (Complex.log (w 0 π)) (Subtype.ext (by
      show Complex.exp (Complex.log (w 0 π)) = w (P (0, π)).1 (P (0, π)).2
      rw [hP0, Complex.exp_log (h0 0 ⟨le_rfl, zero_le_one⟩ π ⟨le_rfl, hπ⟩)]))
  refine ⟨L, L.continuous, fun s hs t ht => ?_, hL0⟩
  have e := congrArg Subtype.val (congrFun hL (s, t))
  simp only [Function.comp_apply, ContinuousMap.coe_mk, hP, projIcc_of_mem zero_le_one hs,
    projIcc_of_mem hπ ht] at e
  exact e

/-- A path that avoids the origin has a turn. -/
theorem exists_isTurn {w : ℝ → ℂ} (hw : ContinuousOn w (Icc π (2 * π)))
    (h0 : ∀ t ∈ Icc π (2 * π), w t ≠ 0) : ∃ m, IsTurn w m := by
  obtain ⟨L, hL, he, hL0⟩ := exists_log_family (w := fun _ t => w t)
    (hw.comp continuousOn_snd fun q hq => hq.2) fun _ _ => h0
  have hπ : π ≤ 2 * π := by linarith [Real.pi_pos]
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((he 0 h00 (2 * π) ⟨hπ, le_rfl⟩).trans (Complex.exp_log (h0 _ ⟨hπ, le_rfl⟩)).symm)
  exact ⟨m, fun t => L (0, t), (hL.comp (continuous_const.prodMk continuous_id)).continuousOn,
    fun t ht => he 0 h00 t ht, hL0, hm⟩

/-- The turn of a path is unique. -/
theorem IsTurn.unique {w : ℝ → ℂ} {m m' : ℤ} (h : IsTurn w m) (h' : IsTurn w m') : m = m' := by
  obtain ⟨L, hL, he, hL0, hL1⟩ := h
  obtain ⟨L', hL', he', hL0', hL1'⟩ := h'
  have hπ : π ≤ 2 * π := by linarith [Real.pi_pos]
  have e := eqOn_of_exp_eqOn isPreconnected_Icc hL hL' (he.trans he'.symm) ⟨le_rfl, hπ⟩
    (hL0.trans hL0'.symm) (show 2 * π ∈ Icc π (2 * π) from ⟨hπ, le_rfl⟩)
  rw [hL1, hL1'] at e
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero (add_left_cancel e)

/-- The turn is the same along a family of paths whose ends stay in the two half planes. -/
theorem IsTurn.of_family {w : ℝ → ℝ → ℂ} {m : ℤ}
    (hw : ContinuousOn (fun q : ℝ × ℝ => w q.1 q.2) (Icc 0 1 ×ˢ Icc π (2 * π)))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc π (2 * π), w s t ≠ 0)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, (w s π).im < 0) (ht : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (w s (2 * π)).im)
    (hm : IsTurn (w 0) m) : IsTurn (w 1) m := by
  obtain ⟨L, hL, he, hL0⟩ := exists_log_family hw h0
  have hπ : π ≤ 2 * π := by linarith [Real.pi_pos]
  have hπm : π ∈ Icc π (2 * π) := ⟨le_rfl, hπ⟩
  have h2π : 2 * π ∈ Icc π (2 * π) := ⟨hπ, le_rfl⟩
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcol : ∀ t ∈ Icc π (2 * π), ContinuousOn (fun s => w s t) (Icc 0 1) := fun t ht' =>
    hw.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, ht'⟩
  have hLc : ∀ t, Continuous fun s => L (s, t) := fun t =>
    hL.comp (continuous_id.prodMk continuous_const)
  have hbot : EqOn (fun s => L (s, π)) (fun s => Complex.log (w s π)) (Icc 0 1) :=
    eqOn_of_exp_eqOn isPreconnected_Icc (hLc π).continuousOn
      ((hcol π hπm).clog fun s hs => Or.inr (hb s hs).ne)
      (fun s hs => (he s hs π hπm).trans (Complex.exp_log (h0 s hs π hπm)).symm) h00 hL0
  obtain ⟨L₀, hL₀, he₀, hL₀0, hL₀1⟩ := hm
  have hfirst : L (0, 2 * π) = Complex.log (w 0 (2 * π)) + m * (2 * π * I) := by
    rw [← hL₀1]
    exact eqOn_of_exp_eqOn isPreconnected_Icc
      (hL.comp (continuous_const.prodMk continuous_id)).continuousOn hL₀
      (fun t ht' => (he 0 h00 t ht').trans (he₀ ht').symm) hπm (hL0.trans hL₀0.symm) h2π
  have htop : EqOn (fun s => L (s, 2 * π))
      (fun s => Complex.log (w s (2 * π)) + m * (2 * π * I)) (Icc 0 1) :=
    eqOn_of_exp_eqOn isPreconnected_Icc (hLc _).continuousOn
      (((hcol _ h2π).clog fun s hs => Or.inr (ht s hs).ne').add continuousOn_const)
      (fun s hs => by
        show Complex.exp (L (s, 2 * π)) = Complex.exp (_ + _)
        rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          Complex.exp_log (h0 s hs _ h2π), he s hs _ h2π]) h00 hfirst
  exact ⟨fun t => L (1, t), (hL.comp (continuous_const.prodMk continuous_id)).continuousOn,
    fun t ht' => he 1 h01 t ht', hbot h01, htop h01⟩

/-- A path in the right half plane has turn `0`. -/
theorem isTurn_zero_of_re_pos {w : ℝ → ℂ} (hw : ContinuousOn w (Icc π (2 * π)))
    (hre : ∀ t ∈ Icc π (2 * π), 0 < (w t).re) : IsTurn w 0 :=
  ⟨fun t => Complex.log (w t), hw.clog fun t ht => Or.inl (hre t ht),
    fun t ht => Complex.exp_log fun h => (hre t ht).ne' (by rw [h]; rfl), rfl, by simp⟩

/-- A path in the left half plane that starts below and ends above the axis has turn `-1`. -/
theorem isTurn_neg_one_of_re_neg {w : ℝ → ℂ} (hw : ContinuousOn w (Icc π (2 * π)))
    (hre : ∀ t ∈ Icc π (2 * π), (w t).re < 0) (hb : (w π).im < 0) (ht : 0 < (w (2 * π)).im) :
    IsTurn w (-1) := by
  have hne : ∀ t ∈ Icc π (2 * π), w t ≠ 0 := fun t ht' h => (hre t ht').ne (by rw [h]; rfl)
  have hlog : ∀ z : ℂ, z ≠ 0 → Complex.log (-z) = (Real.log ‖z‖ : ℝ) + (arg (-z) : ℝ) * I :=
    fun z _ => by rw [Complex.log, norm_neg]
  refine ⟨fun t => Complex.log (-w t) - π * I,
    (hw.neg.clog fun t ht' => Or.inl (by simpa using hre t ht')).sub continuousOn_const,
    fun t ht' => ?_, ?_, ?_⟩
  · show Complex.exp (_ - _) = _
    rw [Complex.exp_sub, Complex.exp_log (neg_ne_zero.2 (hne t ht')), Complex.exp_pi_mul_I]
    ring
  · show Complex.log (-w π) - π * I = _
    rw [hlog _ (hne π ⟨le_rfl, by linarith [Real.pi_pos]⟩),
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hb, Complex.log]
    push_cast
    ring
  · show Complex.log (-w (2 * π)) - π * I = _
    rw [hlog _ (hne _ ⟨by linarith [Real.pi_pos], le_rfl⟩),
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos ht, Complex.log]
    push_cast
    ring

/-- The affine chart taking the rectangle `[l, r] × [-δ, h + δ]` to the square. -/
def frame (l r h δ : ℝ) (q : ℝ × ℝ) : ℂ :=
  ((2 * q.1 - l - r) / (r - l) : ℝ) + ((2 * q.2 - h) / (h + 2 * δ) : ℝ) * I

/-- The inverse of `frame`. -/
def unframe (l r h δ : ℝ) (w : ℂ) : ℝ × ℝ :=
  (((r - l) * w.re + l + r) / 2, ((h + 2 * δ) * w.im + h) / 2)

theorem frame_re (l r h δ : ℝ) (q : ℝ × ℝ) :
    (frame l r h δ q).re = (2 * q.1 - l - r) / (r - l) := by
  simp only [frame, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
  ring

theorem frame_im (l r h δ : ℝ) (q : ℝ × ℝ) :
    (frame l r h δ q).im = (2 * q.2 - h) / (h + 2 * δ) := by
  simp only [frame, add_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]
  ring

theorem contDiff_frame (l r h δ : ℝ) : ContDiff ℝ ∞ (frame l r h δ) :=
  (Complex.ofRealCLM.contDiff.comp
    ((((contDiff_const.mul contDiff_fst).sub contDiff_const).sub contDiff_const).div_const _)).add
    ((Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.mul contDiff_snd).sub contDiff_const).div_const _)).mul contDiff_const)

theorem contDiff_unframe (l r h δ : ℝ) : ContDiff ℝ ∞ (unframe l r h δ) :=
  ((((contDiff_const.mul Complex.reCLM.contDiff).add contDiff_const).add contDiff_const).div_const
    _).prodMk (((contDiff_const.mul Complex.imCLM.contDiff).add contDiff_const).div_const _)

variable {l r h δ : ℝ}

theorem unframe_frame (hlr : l < r) (hh : 0 < h + 2 * δ) (q : ℝ × ℝ) :
    unframe l r h δ (frame l r h δ q) = q := by
  rw [unframe, frame_re, frame_im, mul_div_cancel₀ _ (sub_pos.2 hlr).ne',
    mul_div_cancel₀ _ hh.ne']
  exact Prod.ext (by ring) (by ring)

theorem frame_unframe (hlr : l < r) (hh : 0 < h + 2 * δ) (w : ℂ) :
    frame l r h δ (unframe l r h δ w) = w := by
  refine Complex.ext ?_ ?_
  · rw [frame_re, unframe, div_eq_iff (sub_pos.2 hlr).ne']
    ring
  · rw [frame_im, unframe, div_eq_iff hh.ne']
    ring

/-- Outside the rectangle the gauge exceeds `1`. -/
theorem one_lt_gauge_frame {k : ℕ} (hk : k ≠ 0) (hlr : l < r) (hh : 0 < h + 2 * δ) {q : ℝ × ℝ}
    (hq : ¬(q.1 ∈ Icc l r ∧ q.2 ∈ Icc (-δ) (h + δ))) : 1 < gauge k (frame l r h δ q) := by
  refine one_lt_gauge hk ?_
  rw [frame_re, frame_im, abs_div, abs_div, abs_of_pos (sub_pos.2 hlr), abs_of_pos hh,
    one_lt_div (sub_pos.2 hlr), one_lt_div hh, lt_abs, lt_abs]
  by_contra hcon
  push Not at hcon
  exact hq ⟨⟨by linarith [hcon.1.2], by linarith [hcon.1.1]⟩,
    by linarith [hcon.2.2], by linarith [hcon.2.1]⟩

/-- For a large exponent the gauge is below `1` on a vertical segment inside the rectangle. -/
theorem eventually_gauge_frame_lt {x : ℝ} (hx : x ∈ Ioo l r) (hh : 0 < h) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ z ∈ Icc (-(δ / 2)) (h + δ / 2), gauge k (frame l r h δ (x, z)) < 1 := by
  have hlr : l < r := hx.1.trans hx.2
  set ρ := max (|2 * x - l - r| / (r - l)) ((h + δ) / (h + 2 * δ)) with hρ
  have hρ1 : ρ < 1 := max_lt
    ((div_lt_one (sub_pos.2 hlr)).2 (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    ((div_lt_one (by linarith)).2 (by linarith))
  have hρ0 : 0 ≤ ρ := le_max_of_le_right (by positivity)
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
    (tendsto_atTop_mono (fun k : ℕ => show k ≤ 2 * k by omega) tendsto_id)).eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)] with k hk z hz
  refine gauge_lt_one hk ?_ ?_
  · rw [frame_re, abs_div, abs_of_pos (sub_pos.2 hlr)]
    exact le_max_left _ _
  · rw [frame_im, abs_div, abs_of_pos (show (0 : ℝ) < h + 2 * δ by linarith)]
    refine le_trans ?_ (le_max_right _ _)
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (by linarith)

end Aarhus.Closure

end
