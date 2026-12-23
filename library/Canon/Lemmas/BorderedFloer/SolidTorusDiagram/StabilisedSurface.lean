/-
The complements of the curves of a diagram of the solid torus with an α-circle.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.StabilisedCurves
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The complements of the curves of the stabilised diagram

Without the α-circle the wall of the tunnel falls into two collars of its mouths, which fill the
mouths except for their centres; so the complement of the α-circle and the loops is an open square
without two points.  In the complement of the β-circles every point can be moved up the wall, then
turned away from the tunnel.

## Main results

* `BorderedFloer.BorderedDiagramTest.isConnected_sdiff_stabilisedA`: the α-circle and the loops do
  not separate the surface.
* `BorderedFloer.BorderedDiagramTest.isConnected_sdiff_stabilisedB`: nor do the β-circles.
-/

open Set Topology Metric

namespace BorderedFloer.BorderedDiagramTest

open SolidTorus

noncomputable section

/-! ### The complement of the α-circle and the loops -/

open Classical in
/-- The two mouths of the tunnel, without their centres, stretched over its wall, without the
α-circle. -/
def unroll (p : Space) : Space :=
  if 1 / 4 ≤ ‖ringCoord p - 1‖ then p
  else ringPoint (1 + (ringCoord p - 1) / ‖ringCoord p - 1‖ / 4)
    (4 * ‖ringCoord p - 1‖ * ordinate p)

/-- On the old surface the mouths are at the heights one and minus one. -/
theorem abs_ordinate_mouth {p : Space} (hp : p ∈ surface) (h : ‖ringCoord p - 1‖ ≤ 1 / 4) :
    |ordinate p| = 1 := by
  have h1 := abscissa_tunnel h
  have h2 : ‖(p.1 : ℂ)‖ = 1 := le_antisymm hp.2 hp.1
  rw [norm_eq_max] at h2
  rcases max_choice |abscissa p| |ordinate p| with h3 | h3 <;> rw [h3] at h2
  · exact absurd h2 h1.ne
  · exact h2

theorem norm_direction {q : ℂ} (hq : q ≠ 1) : ‖(q - 1) / ‖q - 1‖‖ = 1 := by
  have := norm_pos_iff.2 (sub_ne_zero.2 hq)
  rw [norm_div, Complex.norm_real, norm_norm, div_self this.ne']

theorem continuousOn_unroll : ContinuousOn unroll (surface ∩ {p | ringCoord p ≠ 1}) := by
  classical
  have hq := continuous_ringCoord.sub (continuous_const (y := (1 : ℂ)))
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_if_le continuous_const (hq.norm.comp continuous_subtype_val)
    continuous_subtype_val.continuousOn ?_ fun p hp => ?_
  · refine ContinuousOn.comp (g := fun p => ringPoint
      (1 + (ringCoord p - 1) / ‖ringCoord p - 1‖ / 4) (4 * ‖ringCoord p - 1‖ * ordinate p))
      (t := {p | ringCoord p ≠ 1}) ?_
      continuous_subtype_val.continuousOn fun p _ => p.2.2
    refine continuousOn_ringPoint (continuousOn_const.add ((hq.continuousOn.div
      (Complex.continuous_ofReal.comp hq.norm).continuousOn fun p hp => ?_).div_const 4))
      ((continuous_const.mul hq.norm).mul continuous_ordinate).continuousOn
      fun p hp => (near_one (norm_direction hp).le).2.2
    simpa [sub_eq_zero] using hp
  · have hx := (abs_lt.1 (abscissa_tunnel (p := p) hp.ge)).1.le
    change (p : Space) = ringPoint _ _
    rw [← hp]
    rw [show 1 + (ringCoord p - 1) / ((1 / 4 : ℝ) : ℂ) / 4 = ringCoord p by push_cast; ring,
      show 4 * (1 / 4) * ordinate p = ordinate p by ring, ringPoint_ringCoord hx]

/-- The points of the wall. -/
theorem coords_unroll {p : Space} (h1 : ringCoord p ≠ 1) (hy : |ordinate p| = 1)
    (h : ‖ringCoord p - 1‖ < 1 / 4) :
    ringCoord (unroll p) = 1 + (ringCoord p - 1) / ‖ringCoord p - 1‖ / 4 ∧
      ordinate (unroll p) = 4 * ‖ringCoord p - 1‖ * ordinate p ∧ |ordinate (unroll p)| < 1 := by
  obtain ⟨h2, h3, -⟩ := near_one (norm_direction h1).le
  have hn := norm_nonneg (ringCoord p - 1)
  have h4 : |4 * ‖ringCoord p - 1‖ * ordinate p| < 1 := by
    rw [abs_mul, hy, mul_one, abs_of_nonneg (by positivity)]
    linarith
  have h5 : |4 * ‖ringCoord p - 1‖ * ordinate p| ≤ 2 := h4.le.trans one_le_two
  have h6 := (abscissa_ringPoint (q := 1 + (ringCoord p - 1) / ‖ringCoord p - 1‖ / 4)
    (by linarith) (by linarith) h5).2
  simp only [unroll, if_neg (not_le.2 h)]
  exact ⟨ringCoord_ringPoint (by linarith) (by linarith) h5, h6, by rwa [h6]⟩

theorem image_unroll : unroll '' ((surface \ solidA) ∩ {p | ringCoord p ≠ 1}) =
    stabilisedSurface \ stabilisedA := by
  have hloop : ∀ p, p ∈ solidA ↔ ∃ s, p ∈ range (solidLoop s) := fun p => by simp [solidA]
  ext p
  constructor
  · rintro ⟨p, ⟨⟨hp, hA⟩, h1⟩, rfl⟩
    rw [hloop] at hA
    by_cases h : 1 / 4 ≤ ‖ringCoord p - 1‖
    · simp only [unroll, if_pos h]
      refine ⟨⟨Or.inl hp.1, hp.2, h⟩, fun h2 => ?_⟩
      obtain ⟨h3, h4⟩ := ((mem_stabilisedA p).1 h2).resolve_right hA
      have := abs_ordinate_mouth hp h3.le
      rw [h4, abs_zero] at this
      exact zero_ne_one this
    · rw [not_le] at h
      have hy := abs_ordinate_mouth hp h.le
      obtain ⟨h2, h3, h4⟩ := coords_unroll h1 hy h
      have h5 : ‖ringCoord (unroll p) - 1‖ = 1 / 4 := by
        rw [h2, add_sub_cancel_left, norm_div, norm_direction h1, Complex.norm_ofNat]
      refine ⟨⟨Or.inr h5.le, (mem_core_iff _).1.2 ⟨(abscissa_tunnel h5.le).le, h4.le⟩, h5.ge⟩,
        fun h6 => ?_⟩
      rcases (mem_stabilisedA _).1 h6 with h6 | ⟨s, u, h6⟩
      · rw [h3] at h6
        have h7 := norm_pos_iff.2 (sub_ne_zero.2 h1)
        have h8 := abs_pos.1 (hy.symm ▸ one_pos)
        exact mul_ne_zero (by positivity) h8 h6.2
      · have := far_solidLoop s u
        rw [h6, h5] at this
        norm_num at this
  · rintro ⟨⟨h1, h2, h3⟩, hA⟩
    rw [mem_stabilisedA, not_or] at hA
    by_cases hc : p ∈ collar
    · exact ⟨p, ⟨⟨⟨hc, h2⟩, fun h => hA.2 ((hloop p).1 h)⟩, fun h => by
        rw [h, sub_self, norm_zero] at h3; linarith⟩, if_pos h3⟩
    have h4 : ‖ringCoord p - 1‖ = 1 / 4 := le_antisymm (h1.resolve_left hc) h3
    have hx := (abs_lt.1 (abscissa_tunnel h4.le)).1.le
    rw [(mem_core_iff p).2, not_or, not_le, not_le] at hc
    obtain ⟨r, σ, hr, hσ, hrσ⟩ : ∃ r σ : ℝ, 0 < r ∧ |σ| = 1 ∧ ordinate p = r * σ := by
      have hy := abs_pos.2 fun h => hA.1 ⟨h4, h⟩
      exact ⟨|ordinate p|, ordinate p / |ordinate p|, hy, by rw [abs_div, abs_abs, div_self hy.ne'],
        by field_simp⟩
    have hr1 : r < 1 := by
      have := hc.2
      rwa [hrσ, abs_mul, hσ, mul_one, abs_of_pos hr] at this
    have hq : ‖(r : ℂ) * (ringCoord p - 1)‖ = r / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, h4]
      ring
    have hσ2 : |σ| ≤ 2 := hσ.le.trans one_le_two
    obtain ⟨n1, n2, -⟩ := near_one (z := 4 * (r * (ringCoord p - 1))) (by
      rw [norm_mul, hq, Complex.norm_ofNat]; linarith)
    rw [mul_div_cancel_left₀ _ (by norm_num)] at n1 n2
    have e2 := (abscissa_ringPoint (q := 1 + r * (ringCoord p - 1)) (by linarith) (by linarith)
      hσ2).2
    have e3 := ringCoord_ringPoint (q := 1 + r * (ringCoord p - 1)) (by linarith) (by linarith) hσ2
    let p' := ringPoint (1 + r * (ringCoord p - 1)) σ
    have e4 : ‖ringCoord p' - 1‖ = r / 4 := by rw [e3, add_sub_cancel_left, hq]
    have e5 : p' ∈ surface := ⟨(mem_core_iff _).2.2 (Or.inr (e2 ▸ hσ.ge)),
      (mem_core_iff _).1.2 ⟨(abscissa_tunnel (by linarith)).le, e2 ▸ hσ.le⟩⟩
    refine ⟨p', ⟨⟨e5, fun h => ?_⟩, fun h => ?_⟩, ?_⟩
    · obtain ⟨s, u, hu⟩ := (hloop p').1 h
      have := far_solidLoop s u
      rw [hu, e4] at this
      linarith
    · rw [h, sub_self, norm_zero] at e4
      linarith
    · simp only [unroll, if_neg (show ¬ 1 / 4 ≤ ‖ringCoord p' - 1‖ by rw [e4]; linarith)]
      rw [e4, e3, add_sub_cancel_left, e2]
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [show 1 + r * (ringCoord p - 1) / ((r / 4 : ℝ) : ℂ) / 4 = ringCoord p by
          push_cast; field_simp; ring,
        show 4 * (r / 4) * σ = ordinate p by rw [hrσ]; ring, ringPoint_ringCoord hx]

/-- The surface without the loops and the centres of the mouths is connected. -/
theorem isConnected_sdiff_centres : IsConnected ((surface \ solidA) ∩ {p | ringCoord p ≠ 1}) := by
  let ψ : ℂ → Space := fun z => torusMap ⟨Real.sigmoid z.re, Real.sigmoid z.im⟩
  have hψ : Continuous ψ := continuous_torusMap.comp
    (Complex.equivRealProdCLM.symm.continuous.comp (f := fun z : ℂ =>
      (Real.sigmoid z.re, Real.sigmoid z.im))
      ((continuous_sigmoid.comp Complex.continuous_re).prodMk
        (continuous_sigmoid.comp Complex.continuous_im)))
  have hrange : range ψ = surface \ solidA := by
    rw [surface_sdiff_solidA, ← Real.range_sigmoid]
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨⟨z.re, rfl⟩, z.im, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨⟨x, hx⟩, y, hy⟩, rfl⟩
      exact ⟨⟨x, y⟩, by simp only [ψ, hx, hy]⟩
  have hinj : Function.Injective ψ := fun z w h => by
    have h1 : ∀ x y : ℝ, |Real.sigmoid x - Real.sigmoid y| < 1 := fun x y => abs_lt.2
      ⟨by linarith [Real.sigmoid_pos x, Real.sigmoid_lt_one y],
        by linarith [Real.sigmoid_pos y, Real.sigmoid_lt_one x]⟩
    have h2 := eq_of_torusMap (h1 _ _) (h1 _ _) (Subtype.ext h)
    exact Complex.ext (Real.sigmoid_injective (congrArg Complex.re h2))
      (Real.sigmoid_injective (congrArg Complex.im h2))
  have hfin : (ψ ⁻¹' {p | ringCoord p = 1}).Countable := by
    refine (((toFinite {ringPoint 1 1, ringPoint 1 (-1)}).preimage hinj.injOn).subset
      fun z hz => ?_).countable
    have h1 : ringCoord (ψ z) = 1 := hz
    have h2 : ‖ringCoord (ψ z) - 1‖ ≤ 1 / 4 := by rw [h1, sub_self, norm_zero]; norm_num
    have h3 := ringPoint_ringCoord (abs_lt.1 (abscissa_tunnel h2)).1.le
    rw [mem_preimage, ← h3, h1]
    rcases (abs_eq zero_le_one).1 (abs_ordinate_mouth (torusMap _).2 h2) with h | h <;>
      simp [ψ, h]
  have := (hfin.isConnected_compl_of_one_lt_rank (by simp)).image ψ hψ.continuousOn
  convert this using 1
  rw [← hrange]
  ext p
  constructor
  · rintro ⟨⟨z, rfl⟩, h⟩
    exact ⟨z, h, rfl⟩
  · rintro ⟨z, h, rfl⟩
    exact ⟨⟨z, rfl⟩, h⟩

/-- The α-circle and the loops do not separate the surface. -/
theorem isConnected_sdiff_stabilisedA : IsConnected (stabilisedSurface \ stabilisedA) := by
  rw [← image_unroll]
  exact isConnected_sdiff_centres.image unroll
    (continuousOn_unroll.mono fun p hp => ⟨hp.1.1, hp.2⟩)

/-! ### The complement of the β-circles -/

/-- The point of the old surface with two given angles. -/
def anglePoint (a b : ℝ) : Space := polar ⟨1, zero_le_one, one_le_two⟩ (Circle.exp a) (Circle.exp b)

theorem anglePoint_mem (a b : ℝ) : anglePoint a b ∈ surface := by
  simp [anglePoint, surface, collar, core, norm_polar]

/-- The distance from the centre of the tunnel decreases with the real part of the angle. -/
theorem tunnel_mono {p : Space} {v : Circle} (h : (v : ℂ).re ≤ (p.2 : ℂ).re) :
    ‖ringCoord p - 1‖ ≤ ‖ringCoord (p.1, v) - 1‖ := by
  have key : ∀ v : Circle, ‖ringCoord (p.1, v) - 1‖ ^ 2 =
      ringRadius (abscissa p) ^ 2 + 1 - 2 * ringRadius (abscissa p) * (v : ℂ).re := fun v => by
    have h1 := Complex.sq_norm (v : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h1
    rw [Complex.sq_norm, Complex.normSq_apply]
    change ((ringRadius (abscissa p) * v - 1 : ℂ)).re * ((ringRadius (abscissa p) * v - 1 : ℂ)).re +
      ((ringRadius (abscissa p) * v - 1 : ℂ)).im * ((ringRadius (abscissa p) * v - 1 : ℂ)).im = _
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.one_re, Complex.one_im]
    linear_combination -ringRadius (abscissa p) ^ 2 * h1
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [key v]
  refine (key p.2).trans_le ?_
  nlinarith [ringRadius_pos (abscissa p)]

/-- A segment of angles is a path. -/
theorem joinedIn_anglePoint {F : Set Space} {a b a' b' : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, anglePoint (a + t * (a' - a)) (b + t * (b' - b)) ∈ F) :
    JoinedIn F (anglePoint a b) (anglePoint a' b') := by
  refine JoinedIn.ofLine (f := fun t => anglePoint (a + t * (a' - a)) (b + t * (b' - b)))
    (continuous_polar continuous_const (by fun_prop) (by fun_prop)).continuousOn
    (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

theorem mem_sdiff_stabilisedB {p : Space} (h1 : p ∈ surface) (h2 : 1 / 4 ≤ ‖ringCoord p - 1‖)
    (h3 : p.2 ≠ -1) (h4 : p.2 = 1 → -7 / 11 < abscissa p) :
    p ∈ stabilisedSurface \ stabilisedB := by
  refine ⟨⟨Or.inl h1.1, h1.2, h2⟩, fun h => ?_⟩
  rcases ((mem_stabilisedB p).1 h).2 with h | ⟨h, h'⟩
  · exact h3 h
  · exact absurd (h4 h) (not_lt.2 h')

theorem exp_ne_neg_one {b : ℝ} (hb : |b| < Real.pi) : Circle.exp b ≠ -1 := fun h => by
  have h1 := Circle.arg_exp (abs_lt.1 hb).1 (abs_lt.1 hb).2.le
  rw [h, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one] at h1
  linarith [(abs_lt.1 hb).2]

theorem anglePoint_mem_far {a b : ℝ} (hb : |b| < Real.pi)
    (h : 0 ≤ abscissa (anglePoint a b) ∨ Real.cos b ≤ 0) :
    anglePoint a b ∈ stabilisedSurface \ stabilisedB := by
  have hre : ((anglePoint a b).2 : ℂ).re = Real.cos b := by
    simp [anglePoint, polar, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  refine mem_sdiff_stabilisedB (anglePoint_mem a b) ?_ (exp_ne_neg_one hb) fun h1 => ?_
  · by_contra! h1
    have h2 := near_tunnel (h1.trans (by norm_num))
    rw [hre] at h2
    rcases h with h | h <;> linarith
  · rw [h1, Circle.coe_one, Complex.one_re] at hre
    rcases h with h | h <;> linarith

/-- On the old surface the complement of the β-circles is joined. -/
theorem joinedIn_base {a b : ℝ} (hb : |b| < Real.pi)
    (h : anglePoint a b ∈ stabilisedSurface \ stabilisedB) :
    JoinedIn (stabilisedSurface \ stabilisedB) (anglePoint a b) (anglePoint 0 0) := by
  have hpi := Real.pi_pos
  obtain ⟨σ, hσ, hσb⟩ : ∃ σ : ℝ, |σ| = 1 ∧ b = σ * |b| := by
    rcases le_total 0 b with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  have hcos : ∀ x, Real.cos (σ * x) = Real.cos x := fun x => by
    rw [← Real.cos_abs (σ * x), abs_mul, hσ, one_mul, Real.cos_abs]
  have hlt : ∀ x, 0 ≤ x → x < Real.pi → |σ * x| < Real.pi := fun x h0 h1 => by
    rwa [abs_mul, hσ, one_mul, abs_of_nonneg h0]
  have h0 := abs_nonneg b
  refine (joinedIn_anglePoint (a' := a) (b' := σ * (Real.pi / 2)) fun t ht => ?_).trans
    ((joinedIn_anglePoint (a' := 0) (b' := σ * (Real.pi / 2)) fun t ht => ?_).trans
      (joinedIn_anglePoint fun t ht => ?_))
  · obtain ⟨c, hc, hbc⟩ : ∃ c, c = |b| + t * (Real.pi / 2 - |b|) ∧
        b + t * (σ * (Real.pi / 2) - b) = σ * c := ⟨_, rfl, by linear_combination (1 - t) * hσb⟩
    rw [sub_self, mul_zero, add_zero, hbc]
    rcases le_total (Real.pi / 2) |b| with h2 | h2
    · have h3 : Real.pi / 2 ≤ c := by nlinarith [ht.2]
      have h4 : c ≤ |b| := by nlinarith [ht.1]
      exact anglePoint_mem_far (hlt c (by linarith) (by linarith)) (Or.inr (by
        rw [hcos]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le h3 (by linarith)))
    · have h3 : |b| ≤ c := by nlinarith [ht.1]
      have h4 : c ≤ Real.pi / 2 := by nlinarith [ht.2]
      have hv : ∀ x, (Circle.exp x : ℂ).re = Real.cos x := fun x => by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      refine mem_sdiff_stabilisedB (anglePoint_mem _ _) (h.1.2.2.trans (tunnel_mono
        (p := anglePoint a b) (v := Circle.exp (σ * c)) ?_))
        (exp_ne_neg_one (hlt c (by linarith) (by linarith))) fun h5 => ?_
      · change (Circle.exp (σ * c) : ℂ).re ≤ (Circle.exp b : ℂ).re
        rw [hv, hv, hcos, ← Real.cos_abs b]
        exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h3
      · have h6 := hv (σ * c)
        rw [show Circle.exp (σ * c) = 1 from h5, hcos, Circle.coe_one, Complex.one_re] at h6
        have h7 := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h6.symm
        have h8 : b = 0 := abs_nonpos_iff.1 (h7 ▸ h3)
        by_contra! h9
        exact h.2 ((mem_stabilisedB _).2 ⟨h.1, Or.inr ⟨by simp [anglePoint, polar, h8], h9⟩⟩)
  · rw [sub_self, mul_zero, add_zero]
    exact anglePoint_mem_far (hlt _ (by linarith) (by linarith)) (Or.inr (by
      rw [hcos, Real.cos_pi_div_two]))
  · have h1 : σ * (Real.pi / 2) + t * (0 - σ * (Real.pi / 2)) = σ * ((1 - t) * (Real.pi / 2)) := by
      ring
    rw [h1, sub_self, mul_zero, add_zero]
    refine anglePoint_mem_far (hlt _ (by nlinarith [ht.2]) (by nlinarith [ht.1]))
      (Or.inl (abscissa_nonneg ?_))
    simp [anglePoint, polar]

/-- The β-circles do not separate the surface. -/
theorem isConnected_sdiff_stabilisedB : IsConnected (stabilisedSurface \ stabilisedB) := by
  have hold : ∀ p ∈ surface, p ∈ stabilisedSurface \ stabilisedB →
      JoinedIn (stabilisedSurface \ stabilisedB) p (anglePoint 0 0) := fun p hp hF => by
    have h1 : anglePoint (p.1 : ℂ).arg (p.2 : ℂ).arg = p := by
      refine Prod.ext (Subtype.ext ?_) (Circle.exp_arg _)
      have h2 := Complex.norm_mul_exp_arg_mul_I (p.1 : ℂ)
      rwa [show ‖(p.1 : ℂ)‖ = 1 from le_antisymm hp.2 hp.1] at h2
    rw [← h1] at hF ⊢
    refine joinedIn_base (abs_lt.2 ⟨(Complex.arg_mem_Ioc _).1,
      (Complex.arg_mem_Ioc _).2.lt_of_ne fun h => ?_⟩) hF
    refine hF.2 ((mem_stabilisedB _).2 ⟨hF.1, Or.inl ?_⟩)
    refine Circle.ext ?_
    change (Circle.exp _ : ℂ) = _
    rw [h, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]
  refine IsPathConnected.isConnected ⟨anglePoint 0 0, anglePoint_mem_far (by simp [Real.pi_pos])
    (Or.inl (abscissa_nonneg (by simp [anglePoint, polar]))), fun p hF => JoinedIn.symm ?_⟩
  by_cases hc : p ∈ collar
  · exact hold p ⟨hc, hF.1.2.1⟩ hF
  -- on the wall go up
  have h1 := hF.1.1.resolve_left hc
  obtain ⟨hx, hy⟩ := (mem_core_iff p).1.1 hF.1.2.1
  have hmem : ∀ y, |y| ≤ 1 → atHeight p y ∈ stabilisedSurface \ stabilisedB := fun y hy => by
    obtain ⟨e1, e2, e3⟩ := coords_atHeight p (hy.trans one_le_two)
    have h2 : atHeight p y ∈ stabilisedSurface := ⟨Or.inr (e3 ▸ h1),
      (mem_core_iff _).1.2 ⟨by rwa [e1], by rwa [e2]⟩, e3 ▸ hF.1.2.2⟩
    refine ⟨h2, fun h3 => hF.2 ((mem_stabilisedB p).2 ⟨hF.1, ?_⟩)⟩
    rw [← e1]
    exact ((mem_stabilisedB _).1 h3).2
  have h2 : atHeight p 1 ∈ collar := (mem_core_iff _).2.2 (Or.inr
    (by rw [(coords_atHeight p (by norm_num)).2.1, abs_one]))
  have h3 := hmem 1 (by simp)
  refine (JoinedIn.ofLine (f := fun t => atHeight p (ordinate p + t * (1 - ordinate p)))
    (continuous_atHeight.comp (f := fun t : ℝ => (p, ordinate p + t * (1 - ordinate p)))
      (by fun_prop)).continuousOn (by simp [atHeight_ordinate]) (by simp) ?_).trans
    (hold _ ⟨h2, h3.1.2.1⟩ h3)
  rintro _ ⟨t, ht, rfl⟩
  rw [abs_le] at hy
  exact hmem _ (abs_le.2 ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)

end

end BorderedFloer.BorderedDiagramTest
