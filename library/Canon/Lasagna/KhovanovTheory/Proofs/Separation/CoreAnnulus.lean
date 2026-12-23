/-
The annulus that a pushed copy of a core cuts out of a smaller ball.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.CoreCurve
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.CoreInBall
import Canon.Lemmas.Lasagna.RibbonAnnulus
import Canon.Lemmas.Lasagna.TwoHandle.Cores

/-!
# The annulus of a pushed core

Let a copy of the core of a handle be pushed along a straightening whose tilted disc is ribbon,
and let a diagram in the ball through its points of depth `1/2`, scaled to the unit ball, have
the pushed copy from there to the inner sphere as surface.  Then the diagram is a ribbon annulus
from the cable of the tube to that of the thinned standard tube.

## Main results

* `Kirby.ExoticTrace.Straightening.isRibbonAnnulus_of_carrier`
-/

open Set Metric Function Filter Lasagna
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.ExoticTrace.Straightening

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {n : ℤ} (P : Straightening T n)

/-- A point with the angle `θ`. -/
theorem norm_real_mul_exp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖(r : ℂ) * Circle.exp θ‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- A tube at the argument of a point with the angle `θ`. -/
theorem apply_arg_real_mul_exp {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (S : Knot.Tube L) {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : ℂ) :
    S 0 (Complex.arg ((r : ℂ) * Circle.exp θ), b) = S 0 (θ, b) := by
  rw [Complex.arg_real_mul _ hr, S.apply_arg_exp]

/-- A multiple of one unit vector is one of another with the same positive factor only if the
vectors agree. -/
theorem eq_of_pos_smul_eq {t t' : ℝ} {p q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (ht : 0 < t)
    (h' : 0 ≤ t') (h : t • (p : EuclideanSpace ℝ (Fin 4)) = t' • (q : EuclideanSpace ℝ (Fin 4))) :
    p = q := by
  have e := congrArg norm h
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
    Real.norm_of_nonneg ht.le, Real.norm_of_nonneg h'] at e
  rw [← e] at h
  exact Subtype.ext (smul_right_injective _ ht.ne' h)

/-- **The pushed core is a ribbon annulus.** -/
theorem isRibbonAnnulus_of_carrier (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)} (a : Strand k) (hk : ∀ a', a' = a)
    (hrib : ∀ z, z ≠ 0 → ‖z‖ < 1 → IsRibbonAt (fun y => P.disc (tilt P.width n a.point y)) z)
    {ρ₀ c : ℝ} (hρ₀ : ρ₀ = (√(1 + ‖P.width • a.point‖ ^ 2))⁻¹ / 2) (hc0 : 0 < c) (hc1 : c < 1)
    (hcd : depth P.scale c = 1 / 2)
    {E : Diagram (fun _ : Unit => cable T k)
      (cable ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne') k)}
    (hball : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (E.ball ()).toFun p = (P.scale / (2 * ρ₀)) • p)
    (hcar : E.surface.carrier =
      (fun w => ρ₀⁻¹ • P.toBall (w, a.point)) '' {w | ‖w‖ ∈ Icc c (3 / 2)}) :
    E.IsRibbonAnnulus := by
  have hs := P.scale_pos
  have hs1 := P.scale_lt_one
  have hsw := P.mul_scale
  have hw2 := P.width_le
  have hb := a.norm_point_lt
  obtain ⟨hμ0, hμ1⟩ := inv_sqrt_mem (P.width • a.point)
  have hμ := P.four_fifths_lt_inv_sqrt hb
  set b := a.point
  set μ := (√(1 + ‖P.width • b‖ ^ 2))⁻¹
  have hρ : 0 < ρ₀ := by linarith
  have hρ2 : 2 / 5 < ρ₀ := by linarith
  set r := P.scale / (2 * ρ₀) with hr
  have hr0 : 0 < r := by positivity
  have hsr : ρ₀ * r = P.scale / 2 := by rw [hr]; field_simp
  have hr1 : r < 1 / 4 := by
    rw [hr, div_lt_iff₀ (by positivity)]
    linarith
  have hcabK : ∀ p, p ∈ (cable T k).carrier ↔ ∃ θ : ℝ, p = T 0 (θ, b) := fun p => by
    rw [mem_carrier_cable]
    exact ⟨fun ⟨a', t, e⟩ => ⟨t, by rw [e, hk a', Subsingleton.elim a.1 0]⟩,
      fun ⟨θ, e⟩ => ⟨a, θ, by rw [e, Subsingleton.elim a.1 0]⟩⟩
  have hcabM : ∀ p, p ∈ (cable ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne') k).carrier ↔
      ∃ θ : ℝ, p = Knot.SphereTube.tube n 0 (θ, P.width • b) := fun p => by
    rw [mem_carrier_cable]
    simp only [Knot.Tube.scale_apply, ← Complex.real_smul]
    exact ⟨fun ⟨a', t, e⟩ => ⟨t, by rw [e, hk a', Subsingleton.elim a.1 0]⟩,
      fun ⟨θ, e⟩ => ⟨a, θ, by rw [e, Subsingleton.elim a.1 0]⟩⟩
  -- the points over the annulus
  have hA : ∀ w : ℂ, ‖w‖ ∈ Icc c (3 / 2) → depth P.scale ‖w‖ ≤ 1 / 2 ∧ ‖w‖ < 2 := fun w hw => by
    have h2 : ‖w‖ < 2 := hw.2.trans_lt (by norm_num)
    exact ⟨hcd ▸ (strictAntiOn_depth hs hs1).antitoneOn (show c ∈ Iio 2 by simp; linarith) h2 hw.1,
      h2⟩
  have hdeep : ∀ w : ℂ, depth P.scale ‖w‖ ≤ 1 / 2 → ‖w‖ < 2 →
      1 / 4 < depth P.scale ‖w‖ →
      P.toBall (w, b) = (depth P.scale ‖w‖ * μ) •
        (Knot.SphereTube.tube n 0 (Complex.arg w, P.width • b) : EuclideanSpace ℝ (Fin 4)) :=
    fun w h h2 h4 => P.toBall_eq_rounded (q := (w, b)) (h.trans_lt (by norm_num)) h4 h2 hb
  have hout : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ < 2 → P.toBall (w, b) = (P.scale * (2 - ‖w‖)) •
      (T 0 (Complex.arg w, b) : EuclideanSpace ℝ (Fin 4)) := fun w h1 h2 => by
    rw [P.toBall_of_ge h1 h2 hb, smul_smul]
  refine ⟨r, ⟨hr0, hr1.trans (by norm_num)⟩, hball, ⟨min (r / 2) (1 / 8), by positivity,
    fun p => ⟨fun t ht => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩⟩⟩,
    c, 3 / 2, fun w => ρ₀⁻¹ • P.toBall (w, b), hc0, by linarith, hcar, fun w hw v hv e => ?_,
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · intro hp
    obtain ⟨w, hw, e⟩ := hcar ▸ hp
    obtain ⟨hd, h2⟩ := hA w hw
    have hte : P.toBall (w, b) = (ρ₀ * t) • (p : EuclideanSpace ℝ (Fin 4)) := by
      rw [mul_smul, ← e, smul_inv_smul₀ hρ.ne']
    have htp : 0 < ρ₀ * t := mul_pos hρ (hr0.trans_le ht.1)
    have h1 : 1 ≤ ‖w‖ := by
      by_contra h1
      have := (P.toBall_spec hT (q := (w, b)) (hd.trans_lt (by norm_num)) h2 hb).2.2.2
        (not_le.1 h1).le
      rw [hte, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg htp.le] at this
      have : ρ₀ * t ≤ ρ₀ * (r + r / 2) := mul_le_mul_of_nonneg_left
        (ht.2.trans (add_le_add le_rfl (min_le_left _ _))) hρ.le
      nlinarith
    refine (hcabK p).2 ⟨Complex.arg w, eq_of_pos_smul_eq (t' := P.scale * (2 - ‖w‖)) htp
      (mul_nonneg hs.le (by linarith)) ?_⟩
    rw [← hte, hout w h1 h2]
  · intro hp
    obtain ⟨θ, rfl⟩ := (hcabK p).1 hp
    have hts : ρ₀ * t ≤ P.scale := by
      have : ρ₀ * t ≤ ρ₀ * (r + r / 2) := mul_le_mul_of_nonneg_left
        (ht.2.trans (add_le_add le_rfl (min_le_left _ _))) hρ.le
      linarith
    have hts' : P.scale / 2 ≤ ρ₀ * t := hsr ▸ mul_le_mul_of_nonneg_left ht.1 hρ.le
    have hm1 : 1 ≤ 2 - ρ₀ * t / P.scale := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hs]
      linarith
    have hm2 : 2 - ρ₀ * t / P.scale ≤ 3 / 2 := by
      rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ hs]
      linarith
    have hn := norm_real_mul_exp (r := 2 - ρ₀ * t / P.scale) (by linarith) θ
    rw [hcar]
    refine ⟨((2 - ρ₀ * t / P.scale : ℝ) : ℂ) * Circle.exp θ,
      by simp only [mem_ofPred_eq, hn]; exact ⟨by linarith, hm2⟩, ?_⟩
    simp only
    rw [hout _ (by rw [hn]; exact hm1) (by rw [hn]; linarith), hn,
      apply_arg_real_mul_exp T (by linarith), sub_sub_cancel, mul_div_cancel₀ _ hs.ne', smul_smul,
      inv_mul_cancel_left₀ hρ.ne']
  · intro hp
    obtain ⟨w, hw, e⟩ := hcar ▸ hp
    obtain ⟨hd, h2⟩ := hA w hw
    have hte : P.toBall (w, b) = (ρ₀ * t) • (p : EuclideanSpace ℝ (Fin 4)) := by
      rw [mul_smul, ← e, smul_inv_smul₀ hρ.ne']
    have ht' : 7 / 8 ≤ t := le_trans (by linarith [min_le_right (r / 2) (1 / 8 : ℝ)]) ht.1
    have htp : 0 < ρ₀ * t := mul_pos hρ (by linarith)
    have h4 : 1 / 4 < depth P.scale ‖w‖ := by
      by_contra h4
      have := P.norm_toBall_lt_third (q := (w, b)) h2 hb (not_lt.1 h4)
      rw [hte, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg htp.le] at this
      nlinarith
    refine (hcabM p).2 ⟨Complex.arg w, eq_of_pos_smul_eq (t' := depth P.scale ‖w‖ * μ) htp
      (mul_nonneg (by linarith) hμ0.le) ?_⟩
    rw [← hte, hdeep w hd h2 h4]
  · intro hp
    obtain ⟨θ, rfl⟩ := (hcabM p).1 hp
    have ht' : 7 / 8 ≤ t := le_trans (by linarith [min_le_right (r / 2) (1 / 8 : ℝ)]) ht.1
    obtain ⟨m, hm, hmd⟩ := intermediate_value_Icc' hc1.le
      (contDiff_depth P.scale).continuous.continuousOn
      (show t / 2 ∈ Icc (depth P.scale 1) (depth P.scale c) by
        rw [hcd, depth_of_ge _ le_rfl]
        constructor <;> linarith [ht.2])
    have hn := norm_real_mul_exp (r := m) (hc0.le.trans hm.1) θ
    rw [hcar]
    refine ⟨(m : ℂ) * Circle.exp θ,
      by simp only [mem_ofPred_eq, hn]; exact ⟨hm.1, by linarith [hm.2]⟩, ?_⟩
    simp only
    rw [hdeep _ (by rw [hn, hmd]; linarith [ht.2]) (by rw [hn]; linarith [hm.2])
      (by rw [hn, hmd]; linarith), hn, hmd, apply_arg_real_mul_exp _ (hc0.trans_le hm.1), smul_smul]
    congr 1
    rw [show μ = 2 * ρ₀ by linarith]
    field_simp
  · exact congrArg Prod.fst (P.injOn_toBall
      ⟨show depth P.scale ‖w‖ < 1 by linarith [(hA w hw).1],
        HandleChart.mem_handleDomain (hA w hw).2 hb⟩
      ⟨show depth P.scale ‖v‖ < 1 by linarith [(hA v hv).1],
        HandleChart.mem_handleDomain (hA v hv).2 hb⟩
      (smul_right_injective _ (inv_ne_zero hρ.ne') e))
  · simp only [hdeep w (by rw [hw, hcd]) (by rw [hw]; linarith) (by rw [hw, hcd]; norm_num),
      norm_smul, norm_eq_of_mem_sphere, mul_one, hw, hcd]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hρ₀]
    field_simp
  · simp only [hout w (by rw [hw]; norm_num) (by rw [hw]; norm_num), norm_smul,
      norm_eq_of_mem_sphere, mul_one, hw]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hr]
    field_simp
    ring
  · obtain ⟨hd, h2⟩ := hA w hw
    have hd1 : depth P.scale ‖w‖ < 1 := hd.trans_lt (by norm_num)
    obtain ⟨hcd', hi⟩ := P.contDiffAt_toBall_copy hT hd1 h2 hb
    refine ⟨hcd'.const_smul ρ₀⁻¹, ?_, fun h0 => ?_⟩
    · rw [fderiv_fun_const_smul (hcd'.differentiableAt (by simp))]
      exact (smul_right_injective _ (inv_ne_zero hρ.ne')).comp hi
    have e : (fun z => ‖ρ₀⁻¹ • P.toBall (z, b)‖ ^ 2) =
        fun z => (ρ₀⁻¹ ^ 2) • ‖P.toBall (z, b)‖ ^ 2 := by
      funext z
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    have e1 : fderiv ℝ (fun z => ‖ρ₀⁻¹ • P.toBall (z, b)‖ ^ 2) =
        (ρ₀⁻¹ ^ 2) • fderiv ℝ (fun z => ‖P.toBall (z, b)‖ ^ 2) := by
      rw [e]
      exact fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ) (f := fun z => ‖P.toBall (z, b)‖ ^ 2) _
    rw [e1, Pi.smul_apply, smul_eq_zero] at h0
    obtain ⟨hinj, v, hv⟩ := P.injective_and_exists_neg_of_fderiv_eq_zero hrib hd1 h2 hb
      (h0.resolve_left (by positivity))
    rw [e1, fderiv_const_smul (((hcd'.norm_sq ℝ).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 _root_.le_top)).differentiableAt one_ne_zero)]
    refine ⟨fun u u' huu => hinj (smul_right_injective _ (by positivity : ρ₀⁻¹ ^ 2 ≠ 0) huu),
      v, ?_⟩
    simp only [smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (by positivity) hv

end Kirby.ExoticTrace.Straightening

end
