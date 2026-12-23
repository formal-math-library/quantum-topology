/-
The one square of a meridian and a longitude on the torus of two angles.
-/
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCross
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The square of a meridian and a longitude

A meridian and a longitude of the torus of two angles cross at one point and cut the torus into
one region, an open square: the four quarters at the crossing are four corners of that region.

## Main results

* `FloerAnalysis.TorusCross.isPolygonRegion_cross`: the region is a square.
-/

open Set Topology Metric
open HeegaardFloer
open scoped Real

namespace FloerAnalysis.TorusCross

noncomputable section

open TorusCircles

/-- The angle coordinates around the crossing, on the unit disc. -/
def crossChart (a b : Circle) : OpenPartialHomeomorph (univ : Set AngleTorus) ℂ :=
  (Homeomorph.Set.univ AngleTorus).toOpenPartialHomeomorph.trans
    ((AngleTorus.chart (AngleTorus.mk a b)).trans
      (OpenPartialHomeomorph.ofSet (ball (0 : ℂ) 1) isOpen_ball))

/-- The inverse of the chart at the crossing. -/
theorem crossChart_symm (a b : Circle) (z : ℂ) :
    (((crossChart a b).symm z : (univ : Set AngleTorus)) : AngleTorus) =
      AngleTorus.mk (a * Circle.exp z.re) (b * Circle.exp z.im) :=
  AngleTorus.chart_symm_apply _ z

/-- A real number of absolute value less than one whose exponential is trivial is zero. -/
theorem exp_eq_one_iff_of_abs_lt {x : ℝ} (hx : |x| < 1) : Circle.exp x = 1 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, Circle.exp_zero]⟩
  have h0 := congrArg (fun u : Circle => (u : ℂ).arg) h
  rw [Circle.arg_exp (by linarith [abs_lt.1 hx, Real.pi_gt_three])
    (by linarith [abs_lt.1 hx, Real.pi_gt_three]), Circle.coe_one, Complex.arg_one] at h0
  exact h0

/-- The angle coordinates form a crossing chart. -/
theorem isCrossingChart_crossChart (a b : Circle) :
    Manifold3.IsCrossingChart univ (Manifold3.circleSet (meridianCurve b))
      (Manifold3.circleSet (longitudeCurve a)) (AngleTorus.mk a b) (crossChart a b) := by
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · have hsub : ball (0 : ℂ) 1 ⊆ (AngleTorus.chart (AngleTorus.mk a b)).target := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      have h1 := (Complex.abs_re_le_norm z).trans_lt hz
      have h2 := (Complex.abs_im_le_norm z).trans_lt hz
      exact ⟨⟨by change -π < z.re; linarith [abs_lt.1 h1, Real.pi_gt_three],
        by change z.re < π; linarith [abs_lt.1 h1, Real.pi_gt_three]⟩,
        ⟨by change -π < z.im; linarith [abs_lt.1 h2, Real.pi_gt_three],
        by change z.im < π; linarith [abs_lt.1 h2, Real.pi_gt_three]⟩⟩
    simpa [crossChart] using hsub
  · rw [crossChart_symm]
    simp
  · rw [mem_ball_zero_iff] at hz
    rw [crossChart_symm, mem_meridian, mem_longitude]
    constructor
    · change b * Circle.exp z.im = b ↔ z.im = 0
      rw [mul_eq_left, exp_eq_one_iff_of_abs_lt ((Complex.abs_im_le_norm z).trans_lt hz)]
    · change a * Circle.exp z.re = a ↔ z.re = 0
      rw [mul_eq_left, exp_eq_one_iff_of_abs_lt ((Complex.abs_re_le_norm z).trans_lt hz)]

/-- Away from `a` is the domain of the angle coordinate opposite to `a`. -/
theorem source_angleChart_opposite (a : Circle) :
    (AngleTorus.angleChart (a * Circle.exp π)).source = {a}ᶜ := by
  ext u
  rw [AngleTorus.mem_angleChart_source, mem_compl_singleton_iff, Complex.mem_slitPlane_iff_arg,
    and_iff_left (Circle.coe_ne_zero _), ne_eq, ne_eq, not_iff_not]
  constructor
  · intro h
    have h' := Circle.exp_arg (u / (a * Circle.exp π))
    rw [h, eq_div_iff_mul_eq', mul_comm, mul_assoc, ← Circle.exp_add, ← two_mul,
      Circle.exp_two_pi, mul_one] at h'
    exact h'.symm
  · rintro rfl
    rw [div_mul_cancel_left, Circle.coe_inv, Circle.coe_exp, Complex.exp_pi_mul_I]
    norm_num [Complex.arg_neg_one]

/-- The complement of the two circles is the domain of one chart. -/
theorem compl_cross_eq_source (a b : Circle) :
    (univ : Set AngleTorus) \ (Manifold3.circleSet (meridianCurve b) ∪
        Manifold3.circleSet (longitudeCurve a)) =
      (AngleTorus.chart (AngleTorus.mk (a * Circle.exp π) (b * Circle.exp π))).source := by
  ext q
  rw [show Manifold3.circleSet (meridianCurve b) = {q : AngleTorus | q.2 = b} from
      Set.ext fun _ => mem_meridian,
    show Manifold3.circleSet (longitudeCurve a) = {q : AngleTorus | q.1 = a} from
      Set.ext fun _ => mem_longitude]
  change _ ↔ q.1 ∈ (AngleTorus.angleChart (a * Circle.exp π)).source ∧
    q.2 ∈ (AngleTorus.angleChart (b * Circle.exp π)).source
  rw [source_angleChart_opposite, source_angleChart_opposite]
  exact ⟨fun h => ⟨fun e => h.2 (Or.inr e), fun e => h.2 (Or.inl e)⟩,
    fun h => ⟨trivial, fun e => e.elim h.2 h.1⟩⟩

/-- The complement of the two circles is preconnected. -/
theorem isPreconnected_compl_cross (a b : Circle) :
    IsPreconnected ((univ : Set AngleTorus) \ (Manifold3.circleSet (meridianCurve b) ∪
      Manifold3.circleSet (longitudeCurve a))) := by
  have heq : (univ : Set AngleTorus) \ (Manifold3.circleSet (meridianCurve b) ∪
      Manifold3.circleSet (longitudeCurve a)) =
      (({a}ᶜ : Set Circle) ×ˢ ({b}ᶜ : Set Circle)) := by
    ext q
    exact ⟨fun h => ⟨fun e => h.2 (Or.inr (mem_longitude.2 e)),
      fun e => h.2 (Or.inl (mem_meridian.2 e))⟩,
      fun h => ⟨trivial, fun e => e.elim (fun e => h.2 (mem_meridian.1 e))
        fun e => h.1 (mem_longitude.1 e)⟩⟩
  rw [heq]
  exact (isPreconnected_circle_compl a).prod (isPreconnected_circle_compl b)

/-- The complement of a meridian and a longitude is a square. -/
theorem isPolygonRegion_cross (a b : Circle) :
    Manifold3.IsPolygonRegion univ (Manifold3.circleSet (meridianCurve b))
      (Manifold3.circleSet (longitudeCurve a)) 4
      ((univ : Set AngleTorus) \ (Manifold3.circleSet (meridianCurve b) ∪
        Manifold3.circleSet (longitudeCurve a))) := by
  set U := (univ : Set AngleTorus) \ (Manifold3.circleSet (meridianCurve b) ∪
    Manifold3.circleSet (longitudeCurve a)) with hU
  have hy : AngleTorus.mk (a * Circle.exp π) (b * Circle.exp π) ∈ U := by
    rw [hU, compl_cross_eq_source]
    exact ⟨AngleTorus.self_mem_angleChart_source _, AngleTorus.self_mem_angleChart_source _⟩
  have hmem : ∀ p, p ∈ Manifold3.circleSet (meridianCurve b) ∩ Manifold3.circleSet (longitudeCurve a) ↔
      p = AngleTorus.mk a b := by
    intro p
    rw [Set.mem_inter_iff, mem_meridian, mem_longitude]
    exact ⟨fun h => Prod.ext h.2 h.1, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
  refine Manifold3.isPolygonRegion_iff_forall.2 ⟨⟨_, hy,
    ((isPreconnected_compl_cross a b).connectedComponentIn hy).symm⟩, ?_, ?_, ?_⟩
  · set e := AngleTorus.chart (AngleTorus.mk (a * Circle.exp π) (b * Circle.exp π)) with he
    have hconv : Convex ℝ e.target := by
      have : e.target = {z : ℂ | -π < z.re} ∩ {z | z.re < π} ∩
          ({z | -π < z.im} ∩ {z | z.im < π}) := by
        ext z
        rfl
      rw [this]
      exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
        ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
    have hbdd : Bornology.IsBounded e.target := by
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2 * π)).subset fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      have hz' : (-π < z.re ∧ z.re < π) ∧ (-π < z.im ∧ z.im < π) := hz
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have h1 := abs_lt.2 hz'.1
      have h2 := abs_lt.2 hz'.2
      linarith
    have hne : (interior e.target).Nonempty := by
      rw [e.open_target.interior_eq]
      exact ⟨_, e.map_source (by rw [← compl_cross_eq_source]; exact hy)⟩
    obtain ⟨h, hint, -, -⟩ :=
      exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hbdd
    rw [e.open_target.interior_eq] at hint
    exact ⟨((Homeomorph.setCongr (compl_cross_eq_source a b)).trans
      e.toHomeomorphSourceTarget).trans ((h.image e.target).trans (Homeomorph.setCongr hint))⟩
  · intro p hp
    rw [(hmem p).1 hp]
    exact ⟨_, isCrossingChart_crossChart a b⟩
  · intro c hc
    have hall : {e : ↥(Manifold3.circleSet (meridianCurve b) ∩ Manifold3.circleSet (longitudeCurve a)) ×
        ZMod 4 | cornerSet (c e.1) e.2 ⊆ U} = univ :=
      eq_univ_of_forall fun e => (hc e.1).cornerSet_subset e.2
    have : Unique ↥(Manifold3.circleSet (meridianCurve b) ∩ Manifold3.circleSet (longitudeCurve a)) :=
      ⟨⟨⟨_, (hmem _).2 rfl⟩⟩, fun p => Subtype.ext ((hmem p).1 p.2)⟩
    rw [hall, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_prod, Nat.card_unique,
      Nat.card_zmod]

end

end FloerAnalysis.TorusCross
