/-
The seams and the boundary circles of the standard pair of pants as classes of paths.
-/
import Canon.Lemmas.FundamentalGroup.OuterAut
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Canon.Lemmas.Port.Topology.InjectiveUnion
import Canon.Lemmas.Surface.HalfTwistModel
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# Paths of the standard pair of pants

The closed standard pair of pants has three marked points, the lowest points of its circles, three
straight seams between them, and three loops, once counterclockwise along each circle.  The seams
bound a triangle, and the loop of the outer circle is the product of those of the holes, carried
there along the seams.

The pair of pants is cut into halves by the vertical line between the holes.  Each half, slit along
the real axis on one side of its hole, can be contracted; so paths in one of these four pieces are
homotopic if they have the same ends.

## Main definitions

* `AdditionalLemmas.Lego.PantsPaths.closedPants`, with the points `left`, `right`, `outer`.
* `leftRight`, `leftOuter`, `rightOuter`: the seams.
* `leftLoop`, `rightLoop`, `outerLoop`: the circles.

## Main results

* `AdditionalLemmas.Lego.PantsPaths.mk_leftRight_trans`: the triangle.
* `AdditionalLemmas.Lego.PantsPaths.mk_outerLoop`: the outer circle.
-/

open Metric Set Surface Surface.Planar
open Complex hiding mk
open Path.Homotopic.Quotient (mk)
open scoped ComplexConjugate

noncomputable section

namespace AdditionalLemmas.Lego.PantsPaths

/-- The closed standard pair of pants. -/
abbrev closedPants : Set ℂ :=
  holedDisc 2 pantsHoles

variable {a ε z : ℂ}

theorem mem_closedPants : z ∈ closedPants ↔ ‖z‖ ≤ 2 ∧ 1 / 2 ≤ ‖z + 1‖ ∧ 1 / 2 ≤ ‖z - 1‖ := by
  simp [holedDisc, pantsHoles, dist_eq_norm]

theorem norm_centre (ha : a = 1 ∨ a = -1) : ‖a‖ = 1 ∧ a * a = 1 := by
  rcases ha with rfl | rfl <;> simp

/-- Points near a hole. -/
theorem mem_of_near (ha : a = 1 ∨ a = -1) (h1 : 1 / 2 ≤ ‖z - a‖) (h2 : ‖z - a‖ ≤ 3 / 5) :
    z ∈ closedPants := by
  have h3 := norm_add_le (z - a) a
  have h4 := norm_sub_norm_le (2 * a) (-(z - a))
  rw [sub_add_cancel, (norm_centre ha).1] at h3
  rw [norm_neg, norm_mul, norm_ofNat, (norm_centre ha).1, show 2 * a - -(z - a) = z + a by ring]
    at h4
  rcases ha with rfl | rfl
  · exact mem_closedPants.2 ⟨by linarith, by linarith, h1⟩
  · rw [← sub_eq_add_neg] at h4
    exact mem_closedPants.2 ⟨by linarith, by rwa [sub_neg_eq_add] at h1, by linarith⟩

/-- Points near the outer circle. -/
theorem mem_of_far (h1 : 8 / 5 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) : z ∈ closedPants := by
  have h3 := norm_sub_norm_le z (-1)
  have h4 := norm_sub_norm_le z 1
  rw [norm_neg, norm_one, sub_neg_eq_add] at h3
  rw [norm_one] at h4
  exact mem_closedPants.2 ⟨h2, by linarith, by linarith⟩

/-! ### Pieces that can be contracted -/

/-- Paths in a contractible part of the pair of pants are homotopic. -/
theorem homotopic_of_contractibleSpace {s : Set ℂ} [ContractibleSpace s] (hs : s ⊆ closedPants)
    {p q : closedPants} {γ δ : Path p q} (hγ : ∀ t, (γ t : ℂ) ∈ s) (hδ : ∀ t, (δ t : ℂ) ∈ s) :
    γ.Homotopic δ := by
  have hp : (p : ℂ) ∈ s := γ.source ▸ hγ 0
  have hq : (q : ℂ) ∈ s := γ.target ▸ hγ 1
  let γ' : Path (⟨p, hp⟩ : s) ⟨q, hq⟩ := Port.pathInSet (γ.map continuous_subtype_val) hγ
  let δ' : Path (⟨p, hp⟩ : s) ⟨q, hq⟩ := Port.pathInSet (δ.map continuous_subtype_val) hδ
  exact (SimplyConnectedSpace.paths_homotopic γ' δ').map ⟨Set.inclusion hs, continuous_inclusion _⟩

/-- The half of the closed standard pair of pants around the hole with centre `a = ±1`, slit along
the real axis from this hole in the direction `-ε`. -/
def slitHalf (a ε : ℂ) : Set ℂ :=
  {z | ‖z‖ ≤ 2 ∧ 1 / 2 ≤ ‖z - a‖ ∧ 0 ≤ (a * z).re ∧ ε * (z - a) ∈ slitPlane}

theorem slitHalf_subset (ha : a = 1 ∨ a = -1) : slitHalf a ε ⊆ closedPants := by
  rintro z ⟨h0, h1, h2, -⟩
  have h3 : 1 / 2 ≤ ‖z + a‖ := by
    have h := re_le_norm (a * (z + a))
    rw [norm_mul, (norm_centre ha).1, one_mul, mul_add, (norm_centre ha).2, add_re, one_re] at h
    linarith
  rcases ha with rfl | rfl
  · exact mem_closedPants.2 ⟨h0, h3, h1⟩
  · exact mem_closedPants.2 ⟨h0, by rwa [sub_neg_eq_add] at h1, by rwa [← sub_eq_add_neg] at h3⟩

/-- A slit half contains, with each point, those between it and the hole. -/
theorem add_mul_mem_slitHalf (ha : a = 1 ∨ a = -1) (hz : z ∈ slitHalf a ε) {c : ℝ} (h0 : 0 < c)
    (h1 : c ≤ 1) (h : 1 / 2 ≤ c * ‖z - a‖) : a + c * (z - a) ∈ slitHalf a ε := by
  obtain ⟨z0, -, z2, z3⟩ := hz
  obtain ⟨a0, a1⟩ := norm_centre ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := norm_add_le (((1 - c : ℝ) : ℂ) * a) (c * z)
    rw [norm_mul, norm_mul, norm_real, norm_real, a0, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonneg (sub_nonneg.2 h1)] at h
    rw [show a + c * (z - a) = ((1 - c : ℝ) : ℂ) * a + c * z by push_cast; ring]
    nlinarith
  · rwa [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg h0.le]
  · rw [show a * (a + c * (z - a)) = ((1 - c : ℝ) : ℂ) * (a * a) + c * (a * z) by push_cast; ring,
      a1, mul_one, add_re, ofReal_re, re_ofReal_mul]
    nlinarith
  · rw [add_sub_cancel_left, show ε * (c * (z - a)) = c * (ε * (z - a)) by ring]
    rw [mem_slitPlane_iff, re_ofReal_mul, im_ofReal_mul]
    exact (mem_slitPlane_iff.1 z3).imp (mul_pos h0) (mul_ne_zero h0.ne')

/-- Points of the circle of the hole. -/
theorem add_mem_slitHalf (ha : a = 1 ∨ a = -1) {w : ℂ} (hw : ‖w‖ = 1 / 2)
    (h : ε * w ∈ slitPlane) : a + w ∈ slitHalf a ε := by
  obtain ⟨a0, a1⟩ := norm_centre ha
  refine ⟨(norm_add_le _ _).trans (by rw [a0, hw]; norm_num), by rw [add_sub_cancel_left, hw], ?_,
    by rwa [add_sub_cancel_left]⟩
  have h := (abs_le.1 (abs_re_le_norm (a * w))).1
  rw [norm_mul, a0, hw] at h
  rw [mul_add, a1, add_re, one_re]
  linarith

theorem half_exp_mem_slitPlane {θ : ℝ} (h : θ ∈ Ioo (-Real.pi) Real.pi) :
    ((1 / 2 : ℝ) : ℂ) * exp (θ * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff_arg, exp_mul_I, arg_mul_cos_add_sin_mul_I (by norm_num) ⟨h.1, h.2.le⟩]
  exact ⟨h.2.ne, by rw [← exp_mul_I]; exact mul_ne_zero (by norm_num) (exp_ne_zero _)⟩

/-- A slit half can be contracted: first radially to the circle of the hole, then along it. -/
theorem contractibleSpace_slitHalf (ha : a = 1 ∨ a = -1) (hε : ε = 1 ∨ ε = -1) :
    ContractibleSpace (slitHalf a ε) := by
  obtain ⟨e0, e1⟩ := norm_centre hε
  have hne (z : slitHalf a ε) : ‖(z : ℂ) - a‖ ≠ 0 := by
    have := z.2.2.1
    positivity
  -- the factor by which the distance from the centre changes in the first step
  let c : unitInterval × slitHalf a ε → ℝ := fun q => 1 - q.1 + q.1 * (1 / 2 / ‖(q.2 : ℂ) - a‖)
  have hc : Continuous c := by
    have : Continuous fun q : unitInterval × slitHalf a ε => 1 / 2 / ‖(q.2 : ℂ) - a‖ :=
      continuous_const.div (by fun_prop) fun q => hne q.2
    fun_prop
  have hc1 (q) : 0 < c q ∧ c q ≤ 1 ∧ 1 / 2 ≤ c q * ‖(q.2 : ℂ) - a‖ := by
    have h1 := q.2.2.2.1
    have h2 : 1 / 2 / ‖(q.2 : ℂ) - a‖ ≤ 1 := by
      rwa [div_le_one₀ (by positivity)]
    have h3 : 0 < 1 / 2 / ‖(q.2 : ℂ) - a‖ := by positivity
    have h4 := q.1.2.1
    have h5 := q.1.2.2
    refine ⟨?_, ?_, ?_⟩
    · rcases h5.lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)
      · simp only [c, h]
        linarith
    · simp only [c]
      nlinarith
    · rw [show c q * ‖(q.2 : ℂ) - a‖ = (1 - q.1) * ‖(q.2 : ℂ) - a‖ + q.1 * (1 / 2) by
        simp only [c]
        have := hne q.2
        field_simp]
      nlinarith
  let f : C(slitHalf a ε, slitHalf a ε) := ⟨fun z => ⟨a + c (1, z) * (z - a),
    add_mul_mem_slitHalf ha z.2 (hc1 _).1 (hc1 (1, z)).2.1 (hc1 (1, z)).2.2⟩, by fun_prop⟩
  have hf (z) : (f z : ℂ) = a + ε * (((1 / 2 : ℝ) : ℂ) * exp (arg (ε * (z - a)) * I)) := by
    have h := norm_mul_exp_arg_mul_I (ε * ((z : ℂ) - a))
    rw [norm_mul, e0, one_mul] at h
    have h' : exp (arg (ε * ((z : ℂ) - a)) * I) = (ε * (z - a)) / ‖(z : ℂ) - a‖ := by
      rw [eq_div_iff (by exact_mod_cast hne z), mul_comm, h]
    rw [h']
    change a + ((c (1, z) : ℝ) : ℂ) * ((z : ℂ) - a) = _
    simp only [c]
    push_cast
    linear_combination (-(1 / 2) * ((z : ℂ) - a) / ‖(z : ℂ) - a‖) * e1
  have harg (z : slitHalf a ε) : arg (ε * (z - a)) ∈ Ioo (-Real.pi) Real.pi :=
    ⟨neg_pi_lt_arg _, (arg_le_pi _).lt_of_ne (mem_slitPlane_iff_arg.1 z.2.2.2.2).1⟩
  have hmem (q : unitInterval × slitHalf a ε) :
      a + ε * (((1 / 2 : ℝ) : ℂ) * exp (((1 - q.1) * arg (ε * (q.2 - a)) : ℝ) * I)) ∈
        slitHalf a ε := by
    refine add_mem_slitHalf ha ?_ ?_
    · rw [norm_mul, e0, norm_mul, norm_exp_ofReal_mul_I]
      norm_num
    · rw [← mul_assoc, e1, one_mul]
      refine half_exp_mem_slitPlane ?_
      have h1 := harg q.2
      have h2 := q.1.2.1
      have h3 := q.1.2.2
      have h4 := Real.pi_pos
      constructor <;> nlinarith [h1.1, h1.2]
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨a + ε * ((1 / 2 : ℝ) : ℂ), ?_⟩, ContinuousMap.Homotopic.trans (g := f) ⟨{
    toFun := fun q => ⟨a + c q * (q.2 - a),
      add_mul_mem_slitHalf ha q.2.2 (hc1 q).1 (hc1 q).2.1 (hc1 q).2.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (by simp [c])
    map_one_left := fun z => rfl }⟩ ⟨{
    toFun := fun q => ⟨_, hmem q⟩
    continuous_toFun := ?_
    map_zero_left := fun z => Subtype.ext (by simp [hf])
    map_one_left := fun z => Subtype.ext (by simp) }⟩⟩
  · refine add_mem_slitHalf ha ?_ ?_
    · rw [norm_mul, e0, norm_real]
      norm_num
    · rw [← mul_assoc, e1, one_mul]
      exact ofReal_mem_slitPlane.2 (by norm_num)
  · have : Continuous fun q : unitInterval × slitHalf a ε => arg (ε * (q.2 - a)) :=
      continuous_iff_continuousAt.2 fun q => (continuousAt_arg q.2.2.2.2.2).comp
        (f := fun q : unitInterval × slitHalf a ε => ε * ((q.2 : ℂ) - a)) (by fun_prop)
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- Two paths in one slit half of the pair of pants are homotopic. -/
theorem homotopic_of_mem_slitHalf (ha : a = 1 ∨ a = -1) (hε : ε = 1 ∨ ε = -1)
    {p q : closedPants} {γ δ : Path p q} (hγ : ∀ t, (γ t : ℂ) ∈ slitHalf a ε)
    (hδ : ∀ t, (δ t : ℂ) ∈ slitHalf a ε) : γ.Homotopic δ :=
  have := contractibleSpace_slitHalf ha hε
  homotopic_of_contractibleSpace (slitHalf_subset ha) hγ hδ

/-! ### Points, seams and arcs -/

/-- The lowest point of the left hole. -/
def left : closedPants :=
  ⟨leftPoint, PantsModel.carrier_eq.subset (PantsModel.vertex_mem (by simp))⟩

/-- The lowest point of the right hole. -/
def right : closedPants :=
  ⟨rightPoint, PantsModel.carrier_eq.subset (PantsModel.vertex_mem (by simp))⟩

/-- The lowest point of the outer circle. -/
def outer : closedPants :=
  ⟨outerPoint, PantsModel.carrier_eq.subset (PantsModel.vertex_mem (by simp))⟩

/-- Complex conjugation on the pair of pants. -/
def reflect : C(closedPants, closedPants) :=
  ⟨fun z => ⟨conj (z : ℂ), by
    obtain ⟨h0, h1, h2⟩ := mem_closedPants.1 z.2
    rw [← norm_conj] at h0 h1 h2
    exact mem_closedPants.2 ⟨h0, by simpa using h1, by simpa using h2⟩⟩, by fun_prop⟩

theorem coe_left : (left : ℂ) = -1 - I / 2 := rfl

theorem coe_right : (right : ℂ) = 1 - I / 2 := rfl

theorem coe_outer : (outer : ℂ) = -2 * I := rfl

theorem coe_reflect_left : (reflect left : ℂ) = -1 + I / 2 := by
  change conj leftPoint = _
  simp [leftPoint, map_ofNat, neg_div]

theorem coe_reflect_right : (reflect right : ℂ) = 1 + I / 2 := by
  change conj rightPoint = _
  simp [rightPoint, map_ofNat, neg_div]

theorem coe_reflect_outer : (reflect outer : ℂ) = 2 * I := by
  change conj outerPoint = _
  simp [outerPoint, map_ofNat]

theorem norm_left : ‖(left : ℂ) - -1‖ = 1 / 2 := by
  rw [coe_left, show -1 - I / 2 - -1 = -(I / 2) by ring]
  simp

theorem norm_right : ‖(right : ℂ) - 1‖ = 1 / 2 := by
  rw [coe_right, show 1 - I / 2 - 1 = -(I / 2) by ring]
  simp

theorem norm_outer : ‖(outer : ℂ)‖ = 2 := by
  rw [coe_outer]
  simp

/-- A straight seam as a path. -/
def seam {p q : closedPants} (h : IsPantsArc (segment ℝ (p : ℂ) q) p q) : Path p q :=
  Port.pathInSet (Path.segment (p : ℂ) q) fun t => PantsModel.carrier_eq.subset
    ((PantsModel.isPantsArc_subset h (PantsModel.carrier_eq.superset p.2)
      (PantsModel.carrier_eq.superset q.2)).1 (Path.range_segment (p : ℂ) q ▸ mem_range_self t))

theorem seam_apply {p q : closedPants} (h : IsPantsArc (segment ℝ (p : ℂ) q) p q)
    (t : unitInterval) : (seam h t : ℂ) = (1 - t : ℝ) * p + (t : ℝ) * q := by
  change Path.segment (p : ℂ) q t = _
  rw [Path.segment_apply, AffineMap.lineMap_apply_module, real_smul, real_smul]

/-- The seam from the left hole to the right one. -/
def leftRight : Path left right :=
  seam isPantsArc_leftRight

/-- The seam from the left hole to the outer circle. -/
def leftOuter : Path left outer :=
  seam isPantsArc_leftOuter

/-- The seam from the right hole to the outer circle. -/
def rightOuter : Path right outer :=
  seam isPantsArc_rightOuter

theorem leftRight_im (t : unitInterval) : (leftRight t : ℂ).im = -1 / 2 := by
  have h : (leftRight t : ℂ) = (1 - t : ℝ) * leftPoint + (t : ℝ) * rightPoint :=
    seam_apply (p := left) (q := right) isPantsArc_leftRight t
  rw [h]
  simp [leftPoint, rightPoint]
  ring

theorem leftOuter_re_im (t : unitInterval) :
    (leftOuter t : ℂ).re = t - 1 ∧ (leftOuter t : ℂ).im = -(1 + 3 * t) / 2 := by
  have h : (leftOuter t : ℂ) = (1 - t : ℝ) * leftPoint + (t : ℝ) * outerPoint :=
    seam_apply (p := left) (q := outer) isPantsArc_leftOuter t
  rw [h]
  simp [leftPoint, outerPoint]
  ring

theorem rightOuter_re_im (t : unitInterval) :
    (rightOuter t : ℂ).re = 1 - t ∧ (rightOuter t : ℂ).im = -(1 + 3 * t) / 2 := by
  have h : (rightOuter t : ℂ) = (1 - t : ℝ) * rightPoint + (t : ℝ) * outerPoint :=
    seam_apply (p := right) (q := outer) isPantsArc_rightOuter t
  rw [h]
  simp [rightPoint, outerPoint]
  ring

/-- The arc from `p` to `q` through the angle `θ` on a circle about `c`. -/
def arc (c : ℂ) (θ : ℝ) {p q : closedPants} (h : sphere c ‖(p : ℂ) - c‖ ⊆ closedPants)
    (hq : c + (p - c) * exp (θ * I) = q) : Path p q :=
  Port.pathInSet { toFun := fun t => c + (p - c) * exp ((θ * t : ℝ) * I)
                   continuous_toFun := by fun_prop
                   source' := by simp
                   target' := by simpa using hq } fun t => h (by
    rw [mem_sphere_iff_norm]
    change ‖c + (p - c) * exp ((θ * t : ℝ) * I) - c‖ = _
    rw [add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one])

theorem arc_apply (c : ℂ) (θ : ℝ) {p q : closedPants} (h : sphere c ‖(p : ℂ) - c‖ ⊆ closedPants)
    (hq : c + (p - c) * exp (θ * I) = q) (t : unitInterval) :
    (arc c θ h hq t : ℂ) = c + (p - c) * exp ((θ * t : ℝ) * I) :=
  rfl

/-- Two arcs of the same angle one after the other. -/
theorem arc_trans_arc (c : ℂ) (θ : ℝ) {p q r : closedPants}
    (h : sphere c ‖(p : ℂ) - c‖ ⊆ closedPants) (h' : sphere c ‖(q : ℂ) - c‖ ⊆ closedPants)
    (hq : c + (p - c) * exp (θ * I) = q) (hr : c + (q - c) * exp (θ * I) = r)
    (hr' : c + (p - c) * exp ((2 * θ : ℝ) * I) = r) :
    (arc c θ h hq).trans (arc c θ h' hr) = arc c (2 * θ) h hr' := by
  ext t
  rw [Path.trans_apply]
  split_ifs with ht
  · simp only [arc_apply]
    rw [mul_left_comm, mul_assoc]
  · simp only [arc_apply]
    rw [← hq, add_sub_cancel_left, mul_assoc, ← exp_add]
    congr 3
    push_cast
    ring

theorem sphere_subset (ha : a = 1 ∨ a = -1) {r : ℝ} (hr : r = 1 / 2) :
    sphere a r ⊆ closedPants := fun z hz => by
  rw [mem_sphere_iff_norm, hr] at hz
  exact mem_of_near ha hz.ge (by rw [hz]; norm_num)

theorem sphere_subset_outer {r : ℝ} (hr : r = 2) : sphere (0 : ℂ) r ⊆ closedPants := fun z hz => by
  rw [mem_sphere_zero_iff_norm, hr] at hz
  exact mem_of_far (by rw [hz]; norm_num) hz.le

theorem exp_two_pi : exp ((2 * Real.pi : ℝ) * I) = 1 := by
  push_cast
  exact exp_two_pi_mul_I

/-- Once around the left hole, counterclockwise. -/
def leftLoop : Path left left :=
  arc (-1) (2 * Real.pi) (sphere_subset (.inr rfl) norm_left) (by rw [exp_two_pi]; ring)

/-- Once around the right hole, counterclockwise. -/
def rightLoop : Path right right :=
  arc 1 (2 * Real.pi) (sphere_subset (.inl rfl) norm_right) (by rw [exp_two_pi]; ring)

/-- Once along the outer circle, counterclockwise. -/
def outerLoop : Path outer outer :=
  arc 0 (2 * Real.pi) (sphere_subset_outer (by rw [sub_zero, norm_outer]))
    (by rw [exp_two_pi]; ring)

/-! ### Relations between the classes -/

theorem forall_trans_mem {s : Set ℂ} {p q r : closedPants} {γ : Path p q} {δ : Path q r}
    (hγ : ∀ t, (γ t : ℂ) ∈ s) (hδ : ∀ t, (δ t : ℂ) ∈ s) (t : unitInterval) :
    (γ.trans δ t : ℂ) ∈ s := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hγ _, hδ _]

/-- **The three seams bound a triangle.** -/
theorem mk_leftRight_trans : (mk leftRight).trans (mk rightOuter) = mk leftOuter := by
  let s : Set ℂ := closedBall 0 2 ∩ {z | z.im ≤ -1 / 2}
  have hs : Convex ℝ s := (convex_closedBall 0 2).inter (convex_halfSpace_im_le _)
  have hK : s ⊆ closedPants := fun z ⟨h0, h1⟩ => by
    rw [mem_closedBall_zero_iff] at h0
    rw [mem_ofPred_eq] at h1
    have h2 := (abs_le.1 (abs_im_le_norm (z + 1))).1
    have h3 := (abs_le.1 (abs_im_le_norm (z - 1))).1
    rw [add_im, one_im] at h2
    rw [sub_im, one_im] at h3
    exact mem_closedPants.2 ⟨h0, by linarith, by linarith⟩
  have hmem (p : closedPants) (hp : (p : ℂ).im ≤ -1 / 2) : (p : ℂ) ∈ s :=
    ⟨mem_closedBall_zero_iff.2 (mem_closedPants.1 p.2).1, hp⟩
  have := hs.contractibleSpace ⟨left, hmem left (by simp [coe_left]; norm_num)⟩
  refine Path.Homotopic.Quotient.eq.2 (homotopic_of_contractibleSpace hK
    (forall_trans_mem (fun t => hmem _ (leftRight_im t).le) fun t => hmem _ ?_) fun t => hmem _ ?_)
  · rw [(rightOuter_re_im t).2]
    linarith [t.2.1]
  · rw [(leftOuter_re_im t).2]
    linarith [t.2.1]

theorem mem_slitHalf_of_im_ne (ha : a = 1 ∨ a = -1) (hε : ε = 1 ∨ ε = -1) (hz : z ∈ closedPants)
    (h : 0 ≤ (a * z).re) (him : z.im ≠ 0) : z ∈ slitHalf a ε := by
  obtain ⟨h0, h1, h2⟩ := mem_closedPants.1 hz
  refine ⟨h0, ?_, h, mem_slitPlane_iff.2 (.inr ?_)⟩
  · rcases ha with rfl | rfl
    exacts [h2, by rwa [sub_neg_eq_add]]
  · rcases ha with rfl | rfl <;> rcases hε with rfl | rfl <;> simpa using him

theorem leftOuter_mem (hε : ε = 1 ∨ ε = -1) (t : unitInterval) :
    (leftOuter t : ℂ) ∈ slitHalf (-1) ε ∧ (reflect (leftOuter t) : ℂ) ∈ slitHalf (-1) ε := by
  obtain ⟨h1, h2⟩ := leftOuter_re_im t
  have h3 := t.2.1
  have h4 := t.2.2
  have h5 : (reflect (leftOuter t) : ℂ) = conj (leftOuter t : ℂ) := rfl
  refine ⟨mem_slitHalf_of_im_ne (.inr rfl) hε (leftOuter t).2 ?_ ?_,
    mem_slitHalf_of_im_ne (.inr rfl) hε (reflect (leftOuter t)).2 ?_ ?_⟩
  · rw [neg_one_mul, neg_re, h1]
    linarith
  · rw [h2]
    exact (by linarith : -(1 + 3 * (t : ℝ)) / 2 < 0).ne
  · rw [h5, neg_one_mul, neg_re, conj_re, h1]
    linarith
  · rw [h5, conj_im, h2]
    exact (by linarith : 0 < -(-(1 + 3 * (t : ℝ)) / 2)).ne'

theorem rightOuter_mem (hε : ε = 1 ∨ ε = -1) (t : unitInterval) :
    (rightOuter t : ℂ) ∈ slitHalf 1 ε ∧ (reflect (rightOuter t) : ℂ) ∈ slitHalf 1 ε := by
  obtain ⟨h1, h2⟩ := rightOuter_re_im t
  have h3 := t.2.1
  have h4 := t.2.2
  have h5 : (reflect (rightOuter t) : ℂ) = conj (rightOuter t : ℂ) := rfl
  refine ⟨mem_slitHalf_of_im_ne (.inl rfl) hε (rightOuter t).2 ?_ ?_,
    mem_slitHalf_of_im_ne (.inl rfl) hε (reflect (rightOuter t)).2 ?_ ?_⟩
  · rw [one_mul, h1]
    linarith
  · rw [h2]
    exact (by linarith : -(1 + 3 * (t : ℝ)) / 2 < 0).ne
  · rw [h5, one_mul, conj_re, h1]
    linarith
  · rw [h5, conj_im, h2]
    exact (by linarith : 0 < -(-(1 + 3 * (t : ℝ)) / 2)).ne'

theorem exp_mem_slitPlane (t : unitInterval) :
    -(I / 2) * exp ((Real.pi * t : ℝ) * I) ∈ slitPlane := by
  have h : -(I / 2) * exp ((Real.pi * t : ℝ) * I) =
      ((1 / 2 : ℝ) : ℂ) * exp ((Real.pi * t - Real.pi / 2 : ℝ) * I) := by
    have e : exp ((Real.pi / 2 : ℝ) * I) = I := by
      push_cast
      exact exp_pi_div_two_mul_I
    rw [ofReal_sub, sub_mul, exp_sub, e, div_I]
    push_cast
    ring
  rw [h]
  have h3 := t.2.1
  have h4 := t.2.2
  have := Real.pi_pos
  exact half_exp_mem_slitPlane ⟨by nlinarith, by nlinarith⟩

/-- A half of the circle of a hole lies in a slit half. -/
theorem arc_mem_slitHalf (ha : a = 1 ∨ a = -1) (hε : ε = 1 ∨ ε = -1) {p q : closedPants}
    (h : sphere a ‖(p : ℂ) - a‖ ⊆ closedPants) (hq : a + (p - a) * exp (Real.pi * I) = q)
    (hp : ε * (p - a) = -(I / 2)) (t : unitInterval) :
    (arc a Real.pi h hq t : ℂ) ∈ slitHalf a ε := by
  refine add_mem_slitHalf ha ?_ ?_
  · have := congrArg norm hp
    rw [norm_mul, (norm_centre hε).1, one_mul] at this
    rw [norm_mul, norm_exp_ofReal_mul_I, this]
    simp
  · rw [← mul_assoc, hp]
    exact exp_mem_slitPlane t

/-- A half of the outer circle lies in a slit half. -/
theorem outerArc_mem_slitHalf (ha : a = 1 ∨ a = -1) {p q : closedPants}
    (h : sphere 0 ‖(p : ℂ) - 0‖ ⊆ closedPants) (hq : 0 + (p - 0) * exp (Real.pi * I) = q)
    (hp : a * p = -2 * I) (t : unitInterval) :
    (arc 0 Real.pi h hq t : ℂ) ∈ slitHalf a a := by
  obtain ⟨a0, a1⟩ := norm_centre ha
  have hw : a * (arc 0 Real.pi h hq t) =
      ((4 : ℝ) : ℂ) * (-(I / 2) * exp ((Real.pi * t : ℝ) * I)) := by
    rw [arc_apply, sub_zero, zero_add, ← mul_assoc, hp]
    push_cast
    ring
  set z : ℂ := ((arc 0 Real.pi h hq t : closedPants) : ℂ)
  set w := -(I / 2) * exp ((Real.pi * t : ℝ) * I) with hw'
  have hn : ‖w‖ = 1 / 2 := by
    rw [hw', norm_mul, norm_exp_ofReal_mul_I]
    simp
  have hz : ‖z‖ = 2 := by
    have := congrArg norm hw
    rw [norm_mul, a0, one_mul, norm_mul, hn, norm_real, Real.norm_ofNat] at this
    linarith
  have hre : 0 ≤ w.re := by
    rw [hw', show -(I / 2) * exp ((Real.pi * t : ℝ) * I) =
      ((-1 / 2 : ℝ) : ℂ) * (I * exp ((Real.pi * t : ℝ) * I)) by push_cast; ring, re_ofReal_mul,
      I_mul_re, exp_ofReal_mul_I_im]
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi * t)
      (mul_nonneg Real.pi_pos.le t.2.1) (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
    linarith
  refine ⟨hz.le, ?_, ?_, ?_⟩
  · have := norm_sub_norm_le z a
    linarith
  · rw [hw, re_ofReal_mul]
    linarith
  · rw [mul_sub, a1, hw, mem_slitPlane_iff, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, one_re,
      one_im, sub_zero]
    by_cases him : w.im = 0
    · rw [← abs_re_eq_norm.2 him, abs_of_nonneg hre] at hn
      exact .inl (by linarith)
    · exact .inr (mul_ne_zero (by norm_num) him)

/-- The vertical path between the holes. -/
def middle : Path outer (reflect outer) :=
  Port.pathInSet { toFun := fun t => ((4 * t - 2 : ℝ) : ℂ) * I
                   continuous_toFun := by fun_prop
                   source' := by simp [coe_outer]
                   target' := by
                    rw [coe_reflect_outer, Set.Icc.coe_one]
                    norm_num } fun t => by
    have h3 := t.2.1
    have h4 := t.2.2
    change ((4 * t - 2 : ℝ) : ℂ) * I ∈ closedPants
    have h1 := re_le_norm (((4 * t - 2 : ℝ) : ℂ) * I + 1)
    have h2 := re_le_norm (-(((4 * t - 2 : ℝ) : ℂ) * I - 1))
    rw [norm_neg] at h2
    rw [add_re, re_ofReal_mul, I_re, mul_zero, one_re] at h1
    rw [neg_re, sub_re, re_ofReal_mul, I_re, mul_zero, one_re] at h2
    refine mem_closedPants.2 ⟨?_, by linarith, by linarith⟩
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith

theorem middle_mem (ha : a = 1 ∨ a = -1) (t : unitInterval) :
    (middle t : ℂ) ∈ slitHalf a (-a) := by
  obtain ⟨a0, a1⟩ := norm_centre ha
  obtain ⟨h0, h1, h2⟩ := mem_closedPants.1 (middle t).2
  have h : (middle t : ℂ) = ((4 * t - 2 : ℝ) : ℂ) * I := rfl
  have hre : (a * middle t).re = 0 := by
    rcases ha with rfl | rfl <;> rw [h] <;> simp
  refine ⟨h0, ?_, hre.ge, mem_slitPlane_iff.2 (.inl ?_)⟩
  · rcases ha with rfl | rfl
    exacts [h2, by rwa [sub_neg_eq_add]]
  · rw [mul_sub, neg_mul, neg_mul, a1, sub_neg_eq_add, add_re, neg_re, hre, one_re]
    norm_num

open Path.Homotopic.Quotient (eq mk_trans symm_trans_eq symm_symm_eq trans_assoc trans_symm_trans
  symm_trans_trans) in
/-- **The outer circle is the product of the two holes**, each carried to its lowest point along the
seam. -/
theorem mk_outerLoop : mk outerLoop = (mk rightOuter).symm.trans ((mk rightLoop).trans
    ((mk rightOuter).trans ((mk leftOuter).symm.trans ((mk leftLoop).trans (mk leftOuter))))) := by
  have nr : ‖(reflect right : ℂ) - 1‖ = 1 / 2 := by
    rw [coe_reflect_right, add_sub_cancel_left]
    simp
  have nl : ‖(reflect left : ℂ) - -1‖ = 1 / 2 := by
    rw [coe_reflect_left, add_sub_cancel_left]
    simp
  have no : ‖(outer : ℂ) - 0‖ = 2 := by rw [sub_zero, norm_outer]
  have no' : ‖(reflect outer : ℂ) - 0‖ = 2 := by
    rw [coe_reflect_outer]
    simp
  -- the halves of the circles
  let r₁ : Path right (reflect right) := arc 1 Real.pi (sphere_subset (.inl rfl) norm_right)
    (by rw [exp_pi_mul_I, coe_right, coe_reflect_right]; ring)
  let r₂ : Path (reflect right) right := arc 1 Real.pi (sphere_subset (.inl rfl) nr)
    (by rw [exp_pi_mul_I, coe_right, coe_reflect_right]; ring)
  let l₁ : Path left (reflect left) := arc (-1) Real.pi (sphere_subset (.inr rfl) norm_left)
    (by rw [exp_pi_mul_I, coe_left, coe_reflect_left]; ring)
  let l₂ : Path (reflect left) left := arc (-1) Real.pi (sphere_subset (.inr rfl) nl)
    (by rw [exp_pi_mul_I, coe_left, coe_reflect_left]; ring)
  let o₁ : Path outer (reflect outer) := arc 0 Real.pi (sphere_subset_outer no)
    (by rw [exp_pi_mul_I, coe_outer, coe_reflect_outer]; ring)
  let o₂ : Path (reflect outer) outer := arc 0 Real.pi (sphere_subset_outer no')
    (by rw [exp_pi_mul_I, coe_outer, coe_reflect_outer]; ring)
  have hr : mk rightLoop = (mk r₁).trans (mk r₂) :=
    congrArg mk (arc_trans_arc 1 Real.pi _ _ _ _ _).symm
  have hl : mk leftLoop = (mk l₁).trans (mk l₂) :=
    congrArg mk (arc_trans_arc (-1) Real.pi _ _ _ _ _).symm
  have ho : mk outerLoop = (mk o₁).trans (mk o₂) :=
    congrArg mk (arc_trans_arc 0 Real.pi _ _ _ _ _).symm
  have hr₂ : ∀ t, (r₂ t : ℂ) ∈ slitHalf 1 (-1) :=
    arc_mem_slitHalf (.inl rfl) (.inr rfl) _ _ (by rw [coe_reflect_right]; ring)
  -- the reflected seams
  let u : Path (reflect right) (reflect outer) := rightOuter.map reflect.continuous
  let v : Path (reflect left) (reflect outer) := leftOuter.map reflect.continuous
  have h1 : mk o₁ = (mk rightOuter).symm.trans ((mk r₁).trans (mk u)) :=
    eq.2 (homotopic_of_mem_slitHalf (.inl rfl) (.inl rfl)
      (outerArc_mem_slitHalf (.inl rfl) _ _ (by rw [coe_outer, one_mul]))
      (forall_trans_mem (fun t => (rightOuter_mem (.inl rfl) _).1)
        (forall_trans_mem (arc_mem_slitHalf (.inl rfl) (.inl rfl) _ _ (by rw [coe_right]; ring))
          fun t => (rightOuter_mem (.inl rfl) _).2)))
  have h2 : mk middle = (mk rightOuter).symm.trans ((mk r₂).symm.trans (mk u)) :=
    eq.2 (homotopic_of_mem_slitHalf (.inl rfl) (.inr rfl) (middle_mem (.inl rfl))
      (forall_trans_mem (fun t => (rightOuter_mem (.inr rfl) _).1)
        (forall_trans_mem (fun t => hr₂ (unitInterval.symm t))
          fun t => (rightOuter_mem (.inr rfl) _).2)))
  have h3 : mk middle = (mk leftOuter).symm.trans ((mk l₁).trans (mk v)) :=
    eq.2 (homotopic_of_mem_slitHalf (.inr rfl) (.inl rfl)
      (fun t => by simpa using middle_mem (.inr rfl) t)
      (forall_trans_mem (fun t => (leftOuter_mem (.inl rfl) _).1)
        (forall_trans_mem (arc_mem_slitHalf (.inr rfl) (.inl rfl) _ _ (by rw [coe_left]; ring))
          fun t => (leftOuter_mem (.inl rfl) _).2)))
  have h4 : mk o₂ = (mk v).symm.trans ((mk l₂).trans (mk leftOuter)) :=
    eq.2 (homotopic_of_mem_slitHalf (.inr rfl) (.inr rfl)
      (outerArc_mem_slitHalf (.inr rfl) _ _ (by rw [coe_reflect_outer]; ring))
      (forall_trans_mem (fun t => (leftOuter_mem (.inr rfl) _).2)
        (forall_trans_mem (arc_mem_slitHalf (.inr rfl) (.inr rfl) _ _
          (by rw [coe_reflect_left]; ring)) fun t => (leftOuter_mem (.inr rfl) _).1)))
  have hu : mk u = (mk r₂).trans ((mk rightOuter).trans (mk middle)) := by
    rw [h2, trans_symm_trans, trans_symm_trans]
  have hv : mk v = (mk l₁).symm.trans ((mk leftOuter).trans (mk middle)) := by
    rw [h3, trans_symm_trans, symm_trans_trans]
  rw [ho, h1, h4, hr, hl, hu, hv]
  simp only [symm_trans_eq, symm_symm_eq, trans_assoc, trans_symm_trans]

end AdditionalLemmas.Lego.PantsPaths
