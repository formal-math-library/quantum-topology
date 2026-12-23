/-
The cores of the handles closed up through the centre of the polygon.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.PolygonCharts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Closed up cores

The axis of the strip across a side, read through the cotangent of half the angle, is a loop at
the centre of the polygon.  Near the centre it is the flat function `expNegInvGlue` along each of
the two radii, so it is smooth there as well, with velocity zero only at the centre.

## Main definitions

* `BorderedFloer.PointedMatchedCircle.coreTime`: the cotangent of half the angle.
* `BorderedFloer.PointedMatchedCircle.coreFlat`: the loop in the disc near the centre.
* `BorderedFloer.PointedMatchedCircle.coreLoop`: the loops.

## Main results

* `BorderedFloer.PointedMatchedCircle.coreLoop_eq_coreFlat`, `continuous_coreLoop`.
* `BorderedFloer.PointedMatchedCircle.coreLoop_injective`, `matching_eq_of_coreLoop_eq`.
* `BorderedFloer.PointedMatchedCircle.mem_range_coreLoop`: their points.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex Function

noncomputable section

namespace BorderedFloer.PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The cotangent of half the angle of a point of the circle. -/
def coreTime (u : Circle) : ℝ :=
  (u : ℂ).im / (1 - (u : ℂ).re)

/-- The two radii of a pair, run through by the tangent of half the angle, flat at zero. -/
def coreFlat (p : Fin (4 * k)) (u : Circle) : ℂ :=
  (expNegInvGlue ((u : ℂ).im / (1 + (u : ℂ).re)) : ℂ) * exp ((midAngle (Z.partner p) : ℂ) * I) +
    (expNegInvGlue (-((u : ℂ).im / (1 + (u : ℂ).re))) : ℂ) * exp ((midAngle p : ℂ) * I)

open scoped Classical in
/-- The loop of the core across the side `p`, at the centre at the parameter one. -/
def coreLoop (p : Fin (4 * k)) (u : Circle) : Z.Surface :=
  if u = 1 then Z.planePoint 0 else Z.sideMap p (coreTime u)

theorem normSq_circle (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe u
  rw [normSq_apply] at h
  linarith

theorem re_lt_one {u : Circle} (hu : u ≠ 1) : (u : ℂ).re < 1 := by
  by_contra h
  have h1 := normSq_circle u
  have hre : (u : ℂ).re = 1 := by nlinarith [sq_nonneg ((u : ℂ).im), not_lt.1 h]
  have him : (u : ℂ).im = 0 := by rw [hre] at h1; nlinarith
  exact hu (Circle.ext (Complex.ext (by simpa using hre) (by simpa using him)))

theorem coreTime_exp (θ : ℝ) :
    coreTime (Circle.exp θ) = Real.sin θ / (1 - Real.cos θ) := by
  rw [coreTime, Circle.coe_exp, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

/-- The two radii of a pair at the middle of their sides. -/
theorem sectorPoint_ofReal (p : Fin (4 * k)) (s : ℝ) :
    sectorPoint p (s : ℂ) = (Real.exp s : ℂ) * exp ((midAngle p : ℂ) * I) := by
  rw [sectorPoint, Complex.exp_add, ofReal_exp]

/-- Near the centre, away from the parameter minus one, the loop is the flat one. -/
theorem coreLoop_eq_coreFlat (p : Fin (4 * k)) {u : Circle} (hu : -1 < (u : ℂ).re) :
    Z.coreLoop p u = Z.planePoint (Z.coreFlat p u) := by
  rcases eq_or_ne u 1 with rfl | h1
  · simp [coreLoop, coreFlat, expNegInvGlue.zero]
  have hlt := re_lt_one h1
  have hn := normSq_circle u
  rw [coreLoop, if_neg h1]
  have hkey : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 = 1 → -1 < x → x < 1 → 0 < y →
      Real.exp (-(y / (1 - x))) = expNegInvGlue (y / (1 + x)) := fun {x y} h hx hx' hy => by
    rw [expNegInvGlue, if_neg (not_le.2 (div_pos hy (by linarith)))]
    congr 1
    have : (1 : ℝ) - x ≠ 0 := by linarith
    have : (1 : ℝ) + x ≠ 0 := by linarith
    field_simp
    nlinarith
  rcases lt_trichotomy (u : ℂ).im 0 with him | him | him
  · have ht : coreTime u < 0 := div_neg_of_neg_of_pos him (by linarith)
    rw [sideMap, if_pos (by simpa using ht.le), sectorPoint_ofReal]
    refine congrArg Z.planePoint ?_
    rw [coreFlat, expNegInvGlue.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg him.le (by linarith)), ofReal_zero, zero_mul, zero_add]
    congr 2
    rw [← neg_div, ← hkey (x := (u : ℂ).re) (y := -(u : ℂ).im) (by linarith) hu hlt
      (by linarith), coreTime, neg_div, neg_neg]
  · exfalso
    rw [him] at hn
    nlinarith
  · have ht : 0 < coreTime u := div_pos him (by linarith)
    rw [sideMap, if_neg (by simpa using ht), ← ofReal_neg, sectorPoint_ofReal]
    refine congrArg Z.planePoint ?_
    rw [coreFlat, expNegInvGlue.zero_of_nonpos
      (neg_nonpos.2 (div_pos him (by linarith)).le), ofReal_zero, zero_mul, add_zero]
    congr 2
    rw [← hkey hn hu hlt him, coreTime]

/-- The flat loop is smooth away from the parameter minus one. -/
theorem contMDiffAt_coreFlat (p : Fin (4 * k)) {u : Circle} (hu : -1 < (u : ℂ).re) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Z.coreFlat p) u := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hg : ContDiffAt ℝ ∞ (fun w : ℂ => (expNegInvGlue (w.im / (1 + w.re)) : ℂ) *
      exp ((midAngle (Z.partner p) : ℂ) * I) +
      (expNegInvGlue (-(w.im / (1 + w.re))) : ℂ) * exp ((midAngle p : ℂ) * I)) (u : ℂ) := by
    have hq : ContDiffAt ℝ ∞ (fun w : ℂ => w.im / (1 + w.re)) (u : ℂ) :=
      imCLM.contDiff.contDiffAt.div (contDiffAt_const.add reCLM.contDiff.contDiffAt)
        (by show (1 : ℝ) + (u : ℂ).re ≠ 0; linarith)
    exact ((ofRealCLM.contDiff.contDiffAt.comp _ (expNegInvGlue.contDiff.contDiffAt.comp _ hq)).mul
      contDiffAt_const).add ((ofRealCLM.contDiff.contDiffAt.comp _
        (expNegInvGlue.contDiff.contDiffAt.comp _ hq.neg)).mul contDiffAt_const)
  exact hg.contMDiffAt.comp u (contMDiff_coe_sphere u)

/-- The flat loop lies in the closed unit disc. -/
theorem norm_coreFlat_lt_one (p : Fin (4 * k)) (u : Circle) : ‖Z.coreFlat p u‖ < 1 := by
  have hb : ∀ x : ℝ, expNegInvGlue x < 1 := fun x => by
    rcases le_or_gt x 0 with h | h
    · rw [expNegInvGlue.zero_of_nonpos h]; exact one_pos
    · rw [expNegInvGlue, if_neg (not_le.2 h)]
      exact Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 (inv_pos.2 h))
  set x := (u : ℂ).im / (1 + (u : ℂ).re)
  rcases le_total x 0 with h | h
  · rw [coreFlat, expNegInvGlue.zero_of_nonpos h, ofReal_zero, zero_mul, zero_add, norm_mul,
      norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (expNegInvGlue.nonneg _)]
    exact hb _
  · rw [coreFlat, expNegInvGlue.zero_of_nonpos (neg_nonpos.2 h), ofReal_zero, zero_mul, add_zero,
      norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (expNegInvGlue.nonneg _)]
    exact hb _

/-- Two points of the axes of strips are equal only on one pair, at one place on each axis. -/
theorem matching_eq_of_sideMap_eq {p q : Fin (4 * k)} {a b : ℝ}
    (h : Z.sideMap p a = Z.sideMap q b) :
    Z.matching p = Z.matching q ∧ (p = q → a = b) := by
  by_cases h0 : |a| ≤ Real.log 2 ∧ |b| ≤ Real.log 2
  · have ha := ofReal_mem_sideBox p h0.1
    have hb := ofReal_mem_sideBox q h0.2
    refine ⟨by_contra fun hne => disjoint_left.1 (Z.disjoint_range_sideEmb hne)
      ⟨⟨_, ha⟩, rfl⟩ ⟨⟨_, hb⟩, h.symm⟩, ?_⟩
    rintro rfl
    exact Complex.ofReal_inj.1 <| congrArg Subtype.val
      ((Z.isOpenEmbedding_sideEmb p).injective (a₁ := ⟨_, ha⟩) (a₂ := ⟨_, hb⟩) h)
  -- one of the points is inside the disc
  have hval : ∀ (r : Fin (4 * k)) (s : ℝ), Z.sideMap r s =
      Z.planePoint ((Real.exp (-|s|) : ℂ) *
        exp ((midAngle (if s ≤ 0 then r else Z.partner r) : ℂ) * I)) := fun r s => by
    by_cases hs : s ≤ 0
    · rw [sideMap, if_pos (by simpa using hs), if_pos hs, abs_of_nonpos hs, neg_neg,
        sectorPoint_ofReal]
    · rw [sideMap, if_neg (by simpa using hs), if_neg hs, abs_of_pos (not_le.1 hs), ← ofReal_neg,
        sectorPoint_ofReal]
  have hnorm : ∀ (r : Fin (4 * k)) (s : ℝ),
      ‖(Real.exp (-|s|) : ℂ) * exp ((midAngle r : ℂ) * I)‖ = Real.exp (-|s|) := fun r s => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  have hle : ∀ s : ℝ, Real.exp (-|s|) ≤ 1 := fun s =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg s))
  rw [hval, hval] at h
  have he : (Real.exp (-|a|) : ℂ) * exp ((midAngle (if a ≤ 0 then p else Z.partner p) : ℂ) * I) =
      (Real.exp (-|b|) : ℂ) * exp ((midAngle (if b ≤ 0 then q else Z.partner q) : ℂ) * I) := by
    have hlt : ∀ {s : ℝ}, Real.log 2 < |s| → Real.exp (-|s|) < 1 := fun hs =>
      Real.exp_lt_one_iff.2 (by linarith [Real.log_pos one_lt_two])
    rcases not_and_or.1 h0 with h' | h'
    · exact Z.eq_of_planePoint_eq ((hnorm _ a).trans_lt (hlt (not_le.1 h')))
        ((hnorm _ b).trans_le (hle b)) h
    · exact (Z.eq_of_planePoint_eq ((hnorm _ b).trans_lt (hlt (not_le.1 h')))
        ((hnorm _ a).trans_le (hle a)) h.symm).symm
  have habs : |a| = |b| := by
    have := congrArg norm he
    rw [hnorm, hnorm, Real.exp_eq_exp] at this
    linarith
  rw [habs] at he
  have hdir := mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') he
  have hside : ∀ r : Fin (4 * k), exp ((midAngle r : ℂ) * I) = sidePoint r (1 / 2) := fun r => by
    rw [midAngle, sidePoint]
    push_cast
    ring_nf
  rw [hside, hside] at hdir
  have hpq := (eq_of_sidePoint_eq (by norm_num) (by norm_num) hdir).1
  refine ⟨?_, ?_⟩
  · have := congrArg Z.matching hpq
    split_ifs at this <;> simpa [Z.matching_partner] using this
  · rintro rfl
    split_ifs at hpq with ha hb hb
    · rwa [abs_of_nonpos ha, abs_of_nonpos hb, neg_inj] at habs
    · exact absurd hpq.symm (Z.partner_ne p)
    · exact absurd hpq (Z.partner_ne p)
    · rwa [abs_of_pos (not_le.1 ha), abs_of_pos (not_le.1 hb)] at habs

/-- The cotangent of half the angle takes every value once away from the parameter one. -/
theorem injOn_coreTime : InjOn coreTime {(1 : Circle)}ᶜ := by
  intro u hu u' hu' h
  have hx := re_lt_one hu
  have hx' := re_lt_one hu'
  have hn := normSq_circle u
  have hn' := normSq_circle u'
  set t := coreTime u
  have hy : (u : ℂ).im = t * (1 - (u : ℂ).re) := (div_mul_cancel₀ _ (by linarith)).symm
  have hy' : (u' : ℂ).im = t * (1 - (u' : ℂ).re) := by
    rw [h]; exact (div_mul_cancel₀ _ (by linarith)).symm
  have h1 : t ^ 2 * (1 - (u : ℂ).re) = 1 + (u : ℂ).re :=
    mul_right_cancel₀ (show (1 : ℝ) - (u : ℂ).re ≠ 0 by linarith) (by rw [hy] at hn; linarith)
  have h1' : t ^ 2 * (1 - (u' : ℂ).re) = 1 + (u' : ℂ).re :=
    mul_right_cancel₀ (show (1 : ℝ) - (u' : ℂ).re ≠ 0 by linarith) (by rw [hy'] at hn'; linarith)
  have hre : (u : ℂ).re = (u' : ℂ).re := by nlinarith
  exact Circle.ext (Complex.ext hre (by rw [hy, hy', hre]))

theorem exists_coreTime_eq (t : ℝ) : ∃ u : Circle, u ≠ 1 ∧ coreTime u = t := by
  have ht : (0 : ℝ) < t ^ 2 + 1 := by positivity
  let z : ℂ := ⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, normSq_apply]
    simp only [z]
    field_simp
    ring
  refine ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, fun h => ?_, ?_⟩
  · have := congrArg (fun u : Circle => (u : ℂ).re) h
    simp [z] at this
    rw [div_eq_one_iff_eq ht.ne'] at this
    linarith
  · show (2 * t / (t ^ 2 + 1)) / (1 - (t ^ 2 - 1) / (t ^ 2 + 1)) = t
    field_simp
    ring

/-- The loop is injective. -/
theorem coreLoop_injective (p : Fin (4 * k)) : Injective (Z.coreLoop p) := by
  intro u u' h
  have hc : ∀ {u : Circle}, u ≠ 1 → Z.coreLoop p u ≠ Z.planePoint 0 := fun {u} hu h => by
    rw [coreLoop, if_neg hu, sideMap] at h
    split_ifs at h with hs
    all_goals
      have h0 := Z.eq_of_planePoint_eq (z := 0) (by simp)
        (by rw [norm_sectorPoint, Real.exp_le_one_iff]
            first | exact hs | (rw [neg_re]; linarith [not_le.1 hs])) h.symm
      exact Complex.exp_ne_zero _ h0.symm
  by_cases h1 : u = 1 <;> by_cases h1' : u' = 1
  · rw [h1, h1']
  · rw [h1, coreLoop, if_pos rfl] at h; exact absurd h.symm (hc h1')
  · rw [h1', show Z.coreLoop p 1 = Z.planePoint 0 from if_pos rfl] at h; exact absurd h (hc h1)
  · rw [coreLoop, coreLoop, if_neg h1, if_neg h1'] at h
    exact injOn_coreTime h1 h1' ((Z.matching_eq_of_sideMap_eq h).2 rfl)

/-- Loops meet only at the centre, unless they are of one pair. -/
theorem matching_eq_of_coreLoop_eq {p q : Fin (4 * k)} {u u' : Circle} (hu : u ≠ 1)
    (hu' : u' ≠ 1) (h : Z.coreLoop p u = Z.coreLoop q u') : Z.matching p = Z.matching q := by
  rw [coreLoop, coreLoop, if_neg hu, if_neg hu'] at h
  exact (Z.matching_eq_of_sideMap_eq h).1

/-- The points of a loop: the centre and the two radii of its pair. -/
theorem mem_range_coreLoop (p : Fin (4 * k)) (x : Z.Surface) :
    x ∈ range (Z.coreLoop p) ↔ x = Z.planePoint 0 ∨ ∃ (q : Fin (4 * k)) (r : ℝ),
      Z.matching q = Z.matching p ∧ r ∈ Ioc (0 : ℝ) 1 ∧
        x = Z.planePoint ((r : ℂ) * exp ((midAngle q : ℂ) * I)) := by
  constructor
  · rintro ⟨u, rfl⟩
    by_cases h1 : u = 1
    · exact .inl (if_pos h1)
    refine .inr ?_
    rw [coreLoop, if_neg h1, sideMap]
    split_ifs with hs
    · exact ⟨p, Real.exp (coreTime u), rfl, ⟨Real.exp_pos _, Real.exp_le_one_iff.2
        (by simpa using hs)⟩, by rw [sectorPoint_ofReal]⟩
    · refine ⟨Z.partner p, Real.exp (-coreTime u), Z.matching_partner p, ⟨Real.exp_pos _,
        Real.exp_le_one_iff.2 (by simpa using (not_le.1 hs).le)⟩, ?_⟩
      rw [← ofReal_neg, sectorPoint_ofReal]
  · rintro (rfl | ⟨q, r, hq, hr, rfl⟩)
    · exact ⟨1, if_pos rfl⟩
    have hl : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2
    rcases Z.eq_or_eq_partner hq with rfl | rfl
    · obtain ⟨u, hu, ht⟩ := exists_coreTime_eq (Real.log r)
      refine ⟨u, ?_⟩
      rw [coreLoop, if_neg hu, ht, sideMap, if_pos (by simpa using hl), sectorPoint_ofReal,
        Real.exp_log hr.1]
    · obtain ⟨u, hu, ht⟩ := exists_coreTime_eq (-Real.log r)
      refine ⟨u, ?_⟩
      rw [coreLoop, if_neg hu, ht, sideMap]
      rcases hl.eq_or_lt with h0 | h0
      · have hr1 : r = 1 := by rw [← Real.exp_log hr.1, h0, Real.exp_zero]
        subst hr1
        rw [if_pos (by simp), sectorPoint_ofReal]
        have h' := Z.planePoint_sectorPoint_neg (p := p) (w := 0)
          (by simpa using ofReal_mem_sideBox (k := k) p (s := 0) (by simp [Real.log_nonneg]))
        simpa [Real.exp_zero, sectorPoint] using h'
      · rw [if_neg (by simpa using h0), ← ofReal_neg, neg_neg, sectorPoint_ofReal,
          Real.exp_log hr.1]

/-- The loop is continuous. -/
theorem continuous_coreLoop (p : Fin (4 * k)) : Continuous (Z.coreLoop p) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  by_cases hu : -1 < (u : ℂ).re
  · have h1 : ContinuousAt Z.planePoint (Z.coreFlat p u) :=
      Z.continuousOn_planePoint.continuousAt (Metric.closedBall_mem_nhds_of_mem
        (mem_ball_zero_iff.2 (Z.norm_coreFlat_lt_one p u)))
    refine (h1.comp (Z.contMDiffAt_coreFlat p hu).continuousAt).congr ?_
    filter_upwards [(isOpen_lt continuous_const
      (continuous_re.comp continuous_subtype_val)).mem_nhds hu] with v hv
    exact (Z.coreLoop_eq_coreFlat p hv).symm
  · have hn := normSq_circle u
    have hre : (u : ℂ).re = -1 := by nlinarith [sq_nonneg ((u : ℂ).im), not_lt.1 hu]
    have h0 : coreTime u = 0 := by
      have : (u : ℂ).im = 0 := by rw [hre] at hn; nlinarith
      simp [coreTime, this]
    have hmem : ((coreTime u : ℝ) : ℂ) ∈ sideBox k :=
      ofReal_mem_sideBox p (by rw [h0, abs_zero]; exact (Real.log_nonneg one_le_two))
    have hs : ContinuousAt (Z.sideMap p) (coreTime u : ℂ) :=
      (continuousOn_iff_continuous_domRestrict.2 (Z.continuous_sideEmb p)).continuousAt
        (((isOpen_lt continuous_re.abs continuous_const).inter
          (isOpen_lt continuous_im.abs continuous_const)).mem_nhds hmem)
    have hne : u ≠ 1 := fun e => by simp [e] at hre; norm_num at hre
    have ht : ContinuousAt coreTime u :=
      ((continuous_im.comp continuous_subtype_val).continuousAt).div
        (continuous_const.sub (continuous_re.comp continuous_subtype_val)).continuousAt
        (by show (1 : ℝ) - (u : ℂ).re ≠ 0; rw [hre]; norm_num)
    refine (hs.comp (f := fun v => ((coreTime v : ℝ) : ℂ))
      (continuous_ofReal.continuousAt.comp ht)).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with v hv
    exact (if_neg hv).symm

/-- Away from the parameter one the cotangent is smooth and regular. -/
theorem hasDerivAt_coreTime {u : Circle} (hu : u ≠ 1) :
    ∃ d : ℝ, d < 0 ∧ HasDerivAt (fun θ : ℝ => coreTime (u * Circle.exp θ)) d 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = u := ⟨_, Circle.exp_arg u⟩
  have hc : Real.cos a < 1 := by
    have := re_lt_one hu
    rwa [Circle.coe_exp, exp_ofReal_mul_I_re] at this
  refine ⟨-(1 / (1 - Real.cos a)), neg_neg_iff_pos.2 (by positivity), ?_⟩
  have hd : HasDerivAt (fun θ => Real.sin θ / (1 - Real.cos θ)) (-(1 / (1 - Real.cos a))) a := by
    refine ((Real.hasDerivAt_sin a).div ((Real.hasDerivAt_cos a).const_sub 1)
      (by linarith)).congr_deriv ?_
    have : (1 - Real.cos a) ≠ 0 := by linarith
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq a]
  rw [← add_zero a] at hd
  simpa only [← Circle.exp_add, coreTime_exp, add_zero] using hd.comp_const_add a 0

end BorderedFloer.PointedMatchedCircle
