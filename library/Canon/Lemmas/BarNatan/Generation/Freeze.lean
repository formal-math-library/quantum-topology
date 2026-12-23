/-
Making a cobordism vertical near a critical level, off the critical point.
-/
import Canon.Lemmas.BarNatan.Generation.ZeroSurface

/-!
# Freezing a cobordism near a critical level

Let the surface `F = 0` have one critical point at the heights near `t₀`, and let `F` be a quadratic
function plus a multiple of the height near it.  Reading `F` at heights closer to `t₀` makes the
surface vertical near this level, off a small disc about the critical point.

## Main definitions

* `BarNatan.DiskCob3.freeze F z₀ ρ t₀ e s`: the function `F`, read at heights closer to `t₀`.

## Main results

* `BarNatan.DiskCob3.IsNormalAt.fderiv_freeze_ne_zero`: its only critical point near the level.
* `BarNatan.DiskCob3.IsNormalAt.isotopic_freeze`: the isotopy.
-/

open Set Metric Topology Filter
open scoped ContDiff

noncomputable section

namespace BarNatan.DiskCob3

open Real (smoothTransition)

variable {B : Set ℂ} {r ε : ℝ} {F : ℂ × ℝ → ℝ} {q : ℂ → ℝ} {c : ℝ}

/-- The smooth function `q` of the plane is homogeneous of degree two, without critical points
except the origin. -/
structure IsQuadratic (q : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ q
  smul : ∀ (s : ℝ) (v : ℂ), q (s • v) = s ^ 2 * q v
  fderiv_ne_zero : ∀ v, v ≠ 0 → fderiv ℝ q v ≠ 0

theorem IsQuadratic.zero (hq : IsQuadratic q) : q 0 = 0 := by
  simpa using hq.smul 0 0

theorem IsQuadratic.fderiv_apply_self (hq : IsQuadratic q) (v : ℂ) :
    fderiv ℝ q v v = 2 * q v := by
  have h1 : HasDerivAt (fun s : ℝ => s • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hd : HasFDerivAt q (fderiv ℝ q v) ((1 : ℝ) • v) := by
    rw [one_smul]
    exact (hq.contDiff.differentiable (by simp) v).hasFDerivAt
  have h2 := hd.comp_hasDerivAt 1 h1
  have h3 : HasDerivAt (fun s : ℝ => s ^ 2 * q v) (2 * q v) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (q v)
  have h4 : (q ∘ fun s : ℝ => s • v) = fun s : ℝ => s ^ 2 * q v := funext fun s => hq.smul s v
  rw [h4] at h2
  exact h2.unique h3

/-- The function that is positive in the disc with the centre `0` and the radius `‖ρ‖ / √2`. -/
def bump (ρ v : ℂ) : ℝ := smoothTransition (1 - 2 * ‖v / ρ‖ ^ 2)

theorem contDiff_bump (ρ : ℂ) : ContDiff ℝ ∞ (bump ρ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
    ((contDiff_norm_sq ℝ).comp (contDiff_id.div_const ρ))))

theorem bump_zero (ρ : ℂ) : bump ρ 0 = 1 := by
  simp [bump, Real.smoothTransition.one]

theorem bump_nonneg (ρ v : ℂ) : 0 ≤ bump ρ v := Real.smoothTransition.nonneg _

theorem bump_le_one (ρ v : ℂ) : bump ρ v ≤ 1 := Real.smoothTransition.le_one _

theorem bump_of_le {ρ v : ℂ} (hρ : ρ ≠ 0) (h : ‖ρ‖ ≤ ‖v‖) : bump ρ v = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ ‖v / ρ‖ := by rwa [norm_div, le_div_iff₀ (norm_pos_iff.2 hρ), one_mul]
  nlinarith

/-- The function does not grow away from the centre. -/
theorem fderiv_bump_apply_self_nonpos (ρ v : ℂ) : fderiv ℝ (bump ρ) v v ≤ 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hd : HasFDerivAt (bump ρ) (fderiv ℝ (bump ρ) v) ((1 : ℝ) • v) := by
    rw [one_smul]
    exact ((contDiff_bump ρ).differentiable (by simp) v).hasFDerivAt
  have h2 := hd.comp_hasDerivAt 1 h1
  have h3 : HasDerivAt (fun s : ℝ => 1 - 2 * (s ^ 2 * ‖v / ρ‖ ^ 2)) (-(4 * ‖v / ρ‖ ^ 2)) 1 := by
    refine ((((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖v / ρ‖ ^ 2)).const_mul 2).const_sub
      1).congr_deriv ?_
    simp
    ring
  have h4 : HasDerivAt smoothTransition (deriv smoothTransition (1 - 2 * ‖v / ρ‖ ^ 2))
      (1 - 2 * (1 ^ 2 * ‖v / ρ‖ ^ 2)) := by
    rw [one_pow, one_mul]
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h5 := h4.comp 1 h3
  have h6 : (bump ρ ∘ fun s : ℝ => s • v) =
      smoothTransition ∘ fun s : ℝ => 1 - 2 * (s ^ 2 * ‖v / ρ‖ ^ 2) := funext fun s => by
    simp only [Function.comp_apply, bump, smul_div_assoc, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
  rw [h6] at h2
  rw [h2.unique h5]
  exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
    (neg_nonpos.2 (by positivity))

/-- A quadratic function plus a function that does not grow away from the centre and has one sign
has no critical zero except the centre. -/
theorem IsQuadratic.fderiv_add_bump_ne_zero (hq : IsQuadratic q) {ρ v : ℂ} (hv : v ≠ 0) {k a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : q v + k * (a + b * bump ρ v) = 0) :
    fderiv ℝ (fun w => q w + k * (a + b * bump ρ w)) v ≠ 0 := by
  have hd : fderiv ℝ (fun w => q w + k * (a + b * bump ρ w)) v =
      fderiv ℝ q v + (k * b) • fderiv ℝ (bump ρ) v := by
    have h1 := (hq.contDiff.differentiable (by simp) v).hasFDerivAt
    have h2 := ((contDiff_bump ρ).differentiable (by simp) v).hasFDerivAt
    refine (h1.add (((h2.const_mul b).const_add a).const_mul k)).fderiv.trans ?_
    rw [smul_smul]
  intro h
  rw [hd] at h
  have h1 := DFunLike.congr_fun h v
  rw [add_apply, smul_apply, hq.fderiv_apply_self, smul_eq_mul, zero_apply] at h1
  have h2 := fderiv_bump_apply_self_nonpos ρ v
  have h3 := bump_nonneg ρ v
  have h4 : k * (2 * (a + b * bump ρ v) - b * fderiv ℝ (bump ρ) v v) = 0 := by
    linear_combination 2 * h0 - h1
  have h5 : (k * b) • fderiv ℝ (bump ρ) v = 0 := by
    rcases mul_eq_zero.1 h4 with hk | h6
    · rw [hk, zero_mul, zero_smul]
    · have h7 : 0 ≤ b * bump ρ v := mul_nonneg hb h3
      have h8 : b * fderiv ℝ (bump ρ) v v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb h2
      have h9 : b * bump ρ v = 0 := by linarith
      rcases mul_eq_zero.1 h9 with hb0 | hb0
      · rw [hb0, mul_zero, zero_smul]
      · have : IsLocalMin (bump ρ) v := Eventually.of_forall fun w => by
          rw [hb0]
          exact bump_nonneg ρ w
        rw [this.fderiv_eq_zero, smul_zero]
  rw [h5, add_zero] at h
  exact hq.fderiv_ne_zero v hv h

/-- The function that is `1` at the heights nearer than `e` to `t₀` and `0` at the heights farther
than `2 e`. -/
def window (t₀ e t : ℝ) : ℝ := smoothTransition (2 - ((t - t₀) / e) ^ 2)

theorem contDiff_window (t₀ e : ℝ) : ContDiff ℝ ∞ (window t₀ e) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    (((contDiff_id.sub contDiff_const).div_const e).pow 2))

theorem window_of_le {t₀ e t : ℝ} (he : 0 < e) (h : |t - t₀| ≤ e) : window t₀ e t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ((t - t₀) / e) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    exact sq_le_sq.2 (by rwa [abs_of_pos he])
  linarith

theorem window_of_lt {t₀ e t : ℝ} (he : 0 < e) (h : 3 / 2 * e < |t - t₀|) : window t₀ e t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ ((t - t₀) / e) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity), ← sq_abs (t - t₀)]
    nlinarith
  linarith

/-- The function `F`, read at heights that are closer to `t₀`, for points off a disc about `z₀` and
near the height `t₀`. -/
def freeze (F : ℂ × ℝ → ℝ) (z₀ ρ : ℂ) (t₀ e s : ℝ) (p : ℂ × ℝ) : ℝ :=
  F (p.1, t₀ + (1 - s * window t₀ e p.2 * (1 - bump ρ (p.1 - z₀))) * (p.2 - t₀))

/-- Near the height `t₀` the function `F` has at most one critical zero, at `z₀`, and near it `F` is
the quadratic function `q` plus `c` times the height. -/
structure IsNormalAt (F : ℂ × ℝ → ℝ) (q : ℂ → ℝ) (c : ℝ) (z₀ : ℂ) (t₀ ρ₀ ε₀ : ℝ) : Prop where
  isQuadratic : IsQuadratic q
  ne_zero : c ≠ 0
  eq : ∀ z t, ‖z - z₀‖ < ρ₀ → |t - t₀| < ε₀ → F (z, t) = q (z - z₀) + c * (t - t₀)
  fderiv_ne_zero : ∀ z t, |t - t₀| < ε₀ → z ≠ z₀ → F (z, t) = 0 →
    fderiv ℝ (fun w => F (w, t)) z ≠ 0

variable {z₀ ρ : ℂ} {t₀ e s ρ₀ ε₀ : ℝ}

theorem contDiff_freeze (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => freeze F z₀ ρ t₀ e p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => window t₀ e p.2.2 :=
    (contDiff_window t₀ e).comp (contDiff_snd.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℝ) => bump ρ (p.2.1 - z₀) :=
    (contDiff_bump ρ).comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)
  exact hF.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_const.add
    ((contDiff_const.sub ((contDiff_fst.mul h1).mul (contDiff_const.sub h2))).mul
      ((contDiff_snd.comp contDiff_snd).sub contDiff_const))))

theorem freeze_zero (p : ℂ × ℝ) : freeze F z₀ ρ t₀ e 0 p = F p := by
  simp [freeze]

/-- Away from the level nothing changes. -/
theorem freeze_of_lt (he : 0 < e) {z : ℂ} {t : ℝ} (h : 3 / 2 * e < |t - t₀|) :
    freeze F z₀ ρ t₀ e s (z, t) = F (z, t) := by
  simp [freeze, window_of_lt he h]

/-- Near the level the new heights are also near. -/
theorem abs_mul_lt (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ} {t : ℝ} (h : |t - t₀| < ε₀) :
    |t₀ + (1 - s * window t₀ e t * (1 - bump ρ (z - z₀))) * (t - t₀) - t₀| < ε₀ := by
  have h1 : 0 ≤ window t₀ e t := Real.smoothTransition.nonneg _
  have h2 : window t₀ e t ≤ 1 := Real.smoothTransition.le_one _
  have h3 := bump_nonneg ρ (z - z₀)
  have h4 := bump_le_one ρ (z - z₀)
  have h5 : 0 ≤ s * window t₀ e t := mul_nonneg hs.1 h1
  have h6 : s * window t₀ e t ≤ 1 := mul_le_one₀ hs.2 h1 h2
  have h7 : 0 ≤ s * window t₀ e t * (1 - bump ρ (z - z₀)) := mul_nonneg h5 (by linarith)
  have h8 : s * window t₀ e t * (1 - bump ρ (z - z₀)) ≤ 1 :=
    mul_le_one₀ h6 (by linarith) (by linarith)
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt h

/-- Near the level, the frozen function has no critical zero except the centre. -/
theorem IsNormalAt.fderiv_freeze_ne_zero (h : IsNormalAt F q c z₀ t₀ ρ₀ ε₀)
    (hρ : ρ ≠ 0) (hρ₀ : ‖ρ‖ < ρ₀) (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ} {t : ℝ} (ht : |t - t₀| < ε₀)
    (hz : z ≠ z₀) (h0 : freeze F z₀ ρ t₀ e s (z, t) = 0) :
    fderiv ℝ (fun w => freeze F z₀ ρ t₀ e s (w, t)) z ≠ 0 := by
  have h1 : 0 ≤ window t₀ e t := Real.smoothTransition.nonneg _
  have h2 : window t₀ e t ≤ 1 := Real.smoothTransition.le_one _
  have h5 : 0 ≤ s * window t₀ e t := mul_nonneg hs.1 h1
  have h6 : s * window t₀ e t ≤ 1 := mul_le_one₀ hs.2 h1 h2
  rcases lt_or_ge ‖z - z₀‖ ρ₀ with hz' | hz'
  · have e1 : ∀ w, ‖w - z₀‖ < ρ₀ → freeze F z₀ ρ t₀ e s (w, t) = q (w - z₀) + c * (t - t₀) *
        ((1 - s * window t₀ e t) + s * window t₀ e t * bump ρ (w - z₀)) := fun w hw => by
      rw [freeze, h.eq w _ hw (abs_mul_lt hs ht)]
      ring
    have e2 : (fun w => freeze F z₀ ρ t₀ e s (w, t)) =ᶠ[𝓝 z] fun w => q (w - z₀) +
        c * (t - t₀) * ((1 - s * window t₀ e t) + s * window t₀ e t * bump ρ (w - z₀)) := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun w : ℂ => ‖w - z₀‖)
        continuous_const).mem_nhds hz'] with w hw
      exact e1 w hw
    rw [e2.fderiv_eq, fderiv_comp_sub (f := fun v => q v + c * (t - t₀) *
      ((1 - s * window t₀ e t) + s * window t₀ e t * bump ρ v))]
    exact h.isQuadratic.fderiv_add_bump_ne_zero (sub_ne_zero.2 hz) (by linarith) h5
      ((e1 z hz').symm.trans h0)
  · have hlt : ‖ρ‖ < ‖z - z₀‖ := hρ₀.trans_le hz'
    have e1 : ∀ w, ‖ρ‖ < ‖w - z₀‖ → freeze F z₀ ρ t₀ e s (w, t) =
        F (w, t₀ + (1 - s * window t₀ e t * (1 - 0)) * (t - t₀)) := fun w hw => by
      rw [freeze, bump_of_le hρ hw.le]
    have e2 : (fun w => freeze F z₀ ρ t₀ e s (w, t)) =ᶠ[𝓝 z]
        fun w => F (w, t₀ + (1 - s * window t₀ e t * (1 - 0)) * (t - t₀)) := by
      filter_upwards [(isOpen_lt continuous_const
        (by fun_prop : Continuous fun w : ℂ => ‖w - z₀‖)).mem_nhds hlt] with w hw
      exact e1 w hw
    rw [e2.fderiv_eq]
    refine h.fderiv_ne_zero z _ ?_ hz ((e1 z hlt).symm.trans h0)
    have := abs_mul_lt (e := e) (ρ := ρ) (z := z) (z₀ := z₀) hs ht
    rwa [bump_of_le hρ hlt.le] at this

/-- At the centre the frozen function is `c` times the height. -/
theorem IsNormalAt.freeze_centre (h : IsNormalAt F q c z₀ t₀ ρ₀ ε₀) (hρ₀ : 0 < ρ₀) {t : ℝ}
    (ht : |t - t₀| < ε₀) : freeze F z₀ ρ t₀ e s (z₀, t) = c * (t - t₀) := by
  have h0 : t₀ + (1 - s * window t₀ e t * (1 - bump ρ (z₀ - z₀))) * (t - t₀) = t := by
    rw [sub_self, bump_zero]
    ring
  rw [freeze]
  simp only
  rw [h0, h.eq z₀ t (by rwa [sub_self, norm_zero]) ht, sub_self, h.isQuadratic.zero, zero_add]

/-- The frozen functions have regular zeros. -/
theorem IsNormalAt.fderiv_freeze_ne_zero' (h : IsNormalAt F q c z₀ t₀ ρ₀ ε₀) (hF : ContDiff ℝ ∞ F)
    (hreg : ∀ p, F p = 0 → fderiv ℝ F p ≠ 0) (hρ : ρ ≠ 0) (hρ₀ : ‖ρ‖ < ρ₀) (he : 0 < e)
    (heε : 2 * e ≤ ε₀) (hs : s ∈ Icc (0 : ℝ) 1) {p : ℂ × ℝ} (h0 : freeze F z₀ ρ t₀ e s p = 0) :
    fderiv ℝ (freeze F z₀ ρ t₀ e s) p ≠ 0 := by
  obtain ⟨z, t⟩ := p
  have hd : Differentiable ℝ (freeze F z₀ ρ t₀ e s) :=
    ((contDiff_freeze (z₀ := z₀) (ρ := ρ) (t₀ := t₀) (e := e) hF).comp
      (contDiff_prodMk_right s)).differentiable (by simp)
  rcases lt_or_ge |t - t₀| (2 * e) with ht | ht
  · have ht' := ht.trans_le heε
    by_cases hz : z = z₀
    · subst hz
      rw [h.freeze_centre ((norm_nonneg ρ).trans_lt hρ₀) ht'] at h0
      intro hfd
      have e1 : (fun u : ℝ => freeze F z ρ t₀ e s (z, u)) =ᶠ[𝓝 t] fun u => c * (u - t₀) := by
        filter_upwards [(isOpen_lt (by fun_prop : Continuous fun u : ℝ => |u - t₀|)
          continuous_const).mem_nhds ht'] with u hu
        exact h.freeze_centre ((norm_nonneg ρ).trans_lt hρ₀) hu
      have e2 := (hd (z, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
      rw [hfd] at e2
      have e3 : HasDerivAt (fun u => c * (u - t₀)) c t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul c
      exact h.ne_zero ((e3.congr_of_eventuallyEq e1).unique e2)
    · intro hfd
      have := h.fderiv_freeze_ne_zero (e := e) hρ hρ₀ hs ht' hz h0
      rw [fderiv_level (hd _), hfd] at this
      exact this rfl
  · have e1 : freeze F z₀ ρ t₀ e s =ᶠ[𝓝 (z, t)] F := by
      filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun p : ℂ × ℝ =>
        |p.2 - t₀|)).mem_nhds (show 3 / 2 * e < |t - t₀| by linarith)] with p hp
      exact freeze_of_lt he hp
    rw [e1.fderiv_eq]
    exact hreg _ ((e1.eq_of_nhds).symm.trans h0)

/-- The frozen function defines an isotopic surface. -/
theorem IsNormalAt.isotopic_freeze (h : IsNormalAt F q c z₀ t₀ ρ₀ ε₀) (hF : IsDefining B r ε F)
    (hρ : ρ ≠ 0) (hρ₀ : ‖ρ‖ < ρ₀) (he : 0 < e) (heε : 2 * e ≤ ε₀) (h0 : 2 * e < t₀)
    (h1 : t₀ + 2 * e < 1) :
    Isotopic (zeroSurface F) (zeroSurface (freeze F z₀ ρ t₀ e 1)) := by
  have := isotopic_zeroSurface (F := freeze F z₀ ρ t₀ e) (contDiff_freeze hF.contDiff)
    (K := closedBall 0 r ×ˢ Icc (t₀ - 2 * e) (t₀ + 2 * e))
    ((isCompact_closedBall _ _).prod isCompact_Icc) (fun ⟨z, t⟩ ⟨hz, ht⟩ => mem_openCylinder.2
      ⟨(mem_closedBall_zero_iff.1 hz).trans_lt hF.lt_one, by linarith [ht.1], by linarith [ht.2]⟩)
    (fun s _ ⟨z, t⟩ hp => ?_) fun s hs p hp =>
      h.fderiv_freeze_ne_zero' hF.contDiff hF.regular hρ hρ₀ he heε hs hp
  · rwa [show freeze F z₀ ρ t₀ e 0 = F from funext freeze_zero] at this
  · rw [freeze_zero]
    by_cases hz : r < ‖z‖
    · exact (hF.wall z _ hz).trans (hF.wall z _ hz).symm
    · rw [freeze_of_lt he]
      by_contra! ht
      refine hp ⟨mem_closedBall_zero_iff.2 (not_lt.1 hz), ?_⟩
      have := abs_le.1 ht
      constructor <;> linarith

end BarNatan.DiskCob3
