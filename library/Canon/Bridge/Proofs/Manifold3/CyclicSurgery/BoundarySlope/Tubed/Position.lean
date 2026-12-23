/-
A surface cut into straight position beside a new solid torus, and its tubed surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.LocalModel
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tubed surfaces in straight position

A space, thought of as a filling, is a solid part together with two pieces that meet in a
surface.  About their common boundary torus there is a chart `Circle × Circle × ℝ` whose first
factor runs along the slope of the surface, with the solid part below height `0` and each piece
above `0` over alternate intervals of the second factor, `2 * num` intervals in all.  The tubed
surface is the surface with the annuli of the first piece on the solid part; its outer side is
the solid part with the second piece.

## Main definitions

* `CyclicSurgery.TubedPosition`: the straight position.
* `CyclicSurgery.TubedPosition.surface`, `tubed`, `outer`: the surface, the tubed surface and
  its outer side.
* `CyclicSurgery.TubedPosition.angleChart`: the chart with angles as coordinates.

## Main results

* `CyclicSurgery.TubedPosition.nice_outer`, `nice_tubed`: both are locally simply connected when
  the surface and the second piece are so away from the solid part.
-/

open Set Metric Topology Real

noncomputable section

namespace CyclicSurgery

/-- A space cut into a solid part and two pieces, straight in a chart about their common
boundary torus. -/
structure TubedPosition (W : Type*) [TopologicalSpace W] where
  /-- The solid part. -/
  solid : Set W
  /-- The piece that carries the tubes. -/
  pieceOne : Set W
  /-- The other piece. -/
  pieceTwo : Set W
  isClosed_solid : IsClosed solid
  isClosed_pieceOne : IsClosed pieceOne
  isClosed_pieceTwo : IsClosed pieceTwo
  union_eq_univ : solid ∪ pieceOne ∪ pieceTwo = univ
  /-- Half the number of intervals. -/
  num : ℕ
  num_pos : 0 < num
  /-- The chart about the torus. -/
  chart : (Circle × Circle) × ℝ → W
  isOpenEmbedding_chart : IsOpenEmbedding chart
  chart_mem_solid : ∀ q, chart q ∈ solid ↔ q.2 ≤ 0
  chart_mem_pieceOne : ∀ q, chart q ∈ pieceOne ↔ 0 ≤ q.2 ∧ ((q.1.2 : ℂ) ^ num).im ≤ 0
  chart_mem_pieceTwo : ∀ q, chart q ∈ pieceTwo ↔ 0 ≤ q.2 ∧ 0 ≤ ((q.1.2 : ℂ) ^ num).im
  solid_inter : solid ∩ (pieceOne ∪ pieceTwo) ⊆ range chart

namespace TubedPosition

variable {W : Type*} [TopologicalSpace W] (P : TubedPosition W)

/-- The surface between the two pieces. -/
def surface : Set W := P.pieceOne ∩ P.pieceTwo

/-- The surface with the annuli of the first piece on the solid part. -/
def tubed : Set W := P.surface ∪ (P.pieceOne ∩ P.solid)

/-- The outer side of the tubed surface. -/
def outer : Set W := P.solid ∪ P.pieceTwo

theorem tubed_subset_outer : P.tubed ⊆ P.outer := by
  rintro x (h | h)
  exacts [.inr h.2, .inl h.2]

theorem isClosed_outer : IsClosed P.outer := P.isClosed_solid.union P.isClosed_pieceTwo

theorem isClosed_tubed : IsClosed P.tubed :=
  (P.isClosed_pieceOne.inter P.isClosed_pieceTwo).union
    (P.isClosed_pieceOne.inter P.isClosed_solid)

theorem chart_mem_outer (q : (Circle × Circle) × ℝ) :
    P.chart q ∈ P.outer ↔ q.2 ≤ 0 ∨ 0 ≤ ((q.1.2 : ℂ) ^ P.num).im := by
  rw [outer, mem_union, P.chart_mem_solid, P.chart_mem_pieceTwo]
  constructor
  · rintro (h | h)
    exacts [.inl h, .inr h.2]
  · rintro (h | h)
    · exact .inl h
    · exact (le_total q.2 0).imp id fun h' => ⟨h', h⟩

theorem chart_mem_surface (q : (Circle × Circle) × ℝ) :
    P.chart q ∈ P.surface ↔ 0 ≤ q.2 ∧ ((q.1.2 : ℂ) ^ P.num).im = 0 := by
  rw [surface, mem_inter_iff, P.chart_mem_pieceOne, P.chart_mem_pieceTwo]
  exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.1, h.2.ge⟩⟩

theorem chart_mem_tubed (q : (Circle × Circle) × ℝ) :
    P.chart q ∈ P.tubed ↔ (0 ≤ q.2 ∧ ((q.1.2 : ℂ) ^ P.num).im = 0) ∨
      (q.2 = 0 ∧ ((q.1.2 : ℂ) ^ P.num).im ≤ 0) := by
  rw [tubed, mem_union, P.chart_mem_surface, mem_inter_iff, P.chart_mem_pieceOne,
    P.chart_mem_solid]
  refine or_congr Iff.rfl ⟨fun h => ⟨le_antisymm h.2 h.1.1, h.1.2⟩,
    fun h => ⟨⟨h.1.ge, h.2⟩, h.1.le⟩⟩

/-- The height test read in the angle. -/
theorem im_exp_pow (m : ℕ) (b : ℝ) : ((Circle.exp b : ℂ) ^ m).im = sin (m * b) := by
  rw [Circle.coe_exp, ← Complex.exp_nat_mul,
    show (m : ℂ) * ((b : ℂ) * Complex.I) = ((m * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

/-- The chart with angles as coordinates. -/
def angleChart (p : ℝ × ℝ × ℝ) : W := P.chart ((Circle.exp p.1, Circle.exp p.2.1), p.2.2)

theorem continuous_angleChart : Continuous P.angleChart :=
  P.isOpenEmbedding_chart.continuous.comp (by fun_prop)

theorem angleChart_mem_outer (p : ℝ × ℝ × ℝ) :
    P.angleChart p ∈ P.outer ↔ p.2.2 ≤ 0 ∨ 0 ≤ sin (P.num * p.2.1) := by
  rw [angleChart, P.chart_mem_outer, im_exp_pow]

theorem angleChart_mem_tubed (p : ℝ × ℝ × ℝ) :
    P.angleChart p ∈ P.tubed ↔ (0 ≤ p.2.2 ∧ sin (P.num * p.2.1) = 0) ∨
      (p.2.2 = 0 ∧ sin (P.num * p.2.1) ≤ 0) := by
  rw [angleChart, P.chart_mem_tubed, im_exp_pow]

theorem exists_angleChart_eq (q : (Circle × Circle) × ℝ) :
    ∃ p, P.angleChart p = P.chart q := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective q.1.1
  obtain ⟨b, hb⟩ := Circle.exp_surjective q.1.2
  exact ⟨(a, b, q.2), by simp [angleChart, ha, hb]⟩

theorem isOpenEmbedding_angleChart_ball (p : ℝ × ℝ × ℝ) :
    IsOpenEmbedding fun x : ball p π => P.angleChart x := by
  have key : ∀ s t : ℝ, Circle.exp s = Circle.exp t → |s - t| < 2 * π → s = t := by
    intro s t hst h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hst
    rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos two_pi_pos] at h
    have h1 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right (by linarith) two_pi_pos.le
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    simpa using hk
  have hlh : IsLocalHomeomorph fun x : ℝ × ℝ × ℝ =>
      ((Circle.exp x.1, Circle.exp x.2.1), x.2.2) := by
    have h : IsOpenMap fun x : ℝ × ℝ × ℝ => ((Circle.exp x.1, Circle.exp x.2.1), x.2.2) := by
      have he := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
      exact ((he.prodMap he).prodMap IsOpenMap.id).comp
        (Homeomorph.prodAssoc ℝ ℝ ℝ).symm.isOpenMap
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ⟨ball x π,
      ball_mem_nhds x pi_pos, .of_continuous_injective_isOpenMap (by fun_prop) ?_
      (h.comp isOpen_ball.isOpenMap_subtype_val)⟩
    rintro ⟨y, hy⟩ ⟨z, hz⟩ hyz
    simp only [Prod.mk.injEq, domRestrict_apply] at hyz
    have hd : dist y z < 2 * π := by
      calc dist y z ≤ dist y x + dist z x := dist_triangle_right y z x
        _ < 2 * π := by rw [mem_ball] at hy hz; linarith
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hd
    refine Subtype.ext (Prod.ext (key _ _ hyz.1.1 (by rw [← Real.dist_eq]; exact hd.1))
      (Prod.ext (key _ _ hyz.1.2 (by rw [← Real.dist_eq]; exact hd.2.1)) hyz.2))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (P.continuous_angleChart.comp continuous_subtype_val) ?_
    ((P.isOpenEmbedding_chart.isOpenMap.comp hlh.isOpenMap).comp
      isOpen_ball.isOpenMap_subtype_val)
  rintro ⟨y, hy⟩ ⟨z, hz⟩ hyz
  have h := P.isOpenEmbedding_chart.injective hyz
  simp only [Prod.mk.injEq] at h
  have hd : dist y z < 2 * π := by
    calc dist y z ≤ dist y p + dist z p := dist_triangle_right y z p
      _ < 2 * π := by rw [mem_ball] at hy hz; linarith
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hd
  refine Subtype.ext (Prod.ext (key _ _ h.1.1 (by rw [← Real.dist_eq]; exact hd.1))
    (Prod.ext (key _ _ h.1.2 (by rw [← Real.dist_eq]; exact hd.2.1)) h.2))

end TubedPosition

/-- Near a zero of `sin (m * ·)` its sign along a segment from the zero is that at the end. -/
theorem sin_sign_segment {m : ℕ} {b₀ b t : ℝ} (h0 : sin (m * b₀) = 0) (hb : |m * (b - b₀)| < π)
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    (0 ≤ sin (m * b) → 0 ≤ sin (m * (b₀ + t * (b - b₀)))) ∧
    (sin (m * b) ≤ 0 → sin (m * (b₀ + t * (b - b₀))) ≤ 0) := by
  set x : ℝ := m * (b - b₀) with hx
  have e1 : sin (m * b) = cos (m * b₀) * sin x := by
    rw [show (m : ℝ) * b = m * b₀ + x by rw [hx]; ring, sin_add, h0, zero_mul, zero_add]
  have e2 : sin (m * (b₀ + t * (b - b₀))) = cos (m * b₀) * sin (t * x) := by
    rw [show (m : ℝ) * (b₀ + t * (b - b₀)) = m * b₀ + t * x by rw [hx]; ring, sin_add, h0,
      zero_mul, zero_add]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hb
  rw [e1, e2]
  rcases lt_trichotomy x 0 with h | h | h
  · have hs : sin x < 0 := sin_neg_of_neg_of_neg_pi_lt h hlo
    have hst : sin (t * x) < 0 := sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg ht.1 h)
      (by nlinarith [ht.2])
    constructor <;> intro hc <;> rcases le_total 0 (cos (m * b₀)) with hcs | hcs <;> nlinarith
  · simp [h]
  · have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi h hhi
    have hst : 0 < sin (t * x) := sin_pos_of_pos_of_lt_pi (mul_pos ht.1 h)
      (by nlinarith [ht.2])
    constructor <;> intro hc <;> rcases le_total 0 (cos (m * b₀)) with hcs | hcs <;> nlinarith

/-- Near a point the signs of the height and of the height test are those at the end all along
a segment from the point. -/
theorem exists_ball_signs (m : ℕ) (p : ℝ × ℝ × ℝ) :
    ∃ ε > 0, ∀ x ∈ ball p ε, ∀ t ∈ Ioc (0 : ℝ) 1,
      ((0 ≤ x.2.2 → 0 ≤ (p + t • (x - p)).2.2) ∧ (x.2.2 ≤ 0 → (p + t • (x - p)).2.2 ≤ 0)) ∧
      (0 ≤ sin (m * x.2.1) → 0 ≤ sin (m * (p + t • (x - p)).2.1)) ∧
      (sin (m * x.2.1) ≤ 0 → sin (m * (p + t • (x - p)).2.1) ≤ 0) := by
  have sign : ∀ f : ℝ × ℝ × ℝ → ℝ, Continuous f →
      ∀ᶠ y in 𝓝 p, (0 < f p → 0 < f y) ∧ (f p < 0 → f y < 0) := by
    intro f hf
    rcases lt_trichotomy (f p) 0 with h | h | h
    · filter_upwards [hf.continuousAt.eventually_lt continuousAt_const h] with y hy
      exact ⟨fun h' => absurd h' h.not_gt, fun _ => hy⟩
    · exact Filter.Eventually.of_forall fun y => by simp [h]
    · filter_upwards [continuousAt_const.eventually_lt hf.continuousAt h] with y hy
      exact ⟨fun _ => hy, fun h' => absurd h' h.not_gt⟩
  have hnear : ∀ᶠ y : ℝ × ℝ × ℝ in 𝓝 p, |(m : ℝ) * (y.2.1 - p.2.1)| < π :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using pi_pos)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (((sign (fun y => y.2.2) (by fun_prop)).and
      (sign (fun y => sin (m * y.2.1)) (by fun_prop))).and hnear)
  refine ⟨ε, hε, fun x hx t ht => ?_⟩
  have hq : p + t • (x - p) ∈ ball p ε :=
    (convex_ball p ε).add_smul_sub_mem (mem_ball_self hε) hx (Ioc_subset_Icc_self ht)
  obtain ⟨⟨hh, hs⟩, hxb⟩ := hb x hx
  obtain ⟨⟨hh', hs'⟩, -⟩ := hb _ hq
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy p.2.2 0 with h | h | h
    · exact ⟨fun h0 => absurd h0 (hh.2 h).not_ge, fun _ => (hh'.2 h).le⟩
    · have e : (p + t • (x - p)).2.2 = t * x.2.2 := by simp [h]
      rw [e]
      exact ⟨mul_nonneg ht.1.le, mul_nonpos_of_nonneg_of_nonpos ht.1.le⟩
    · exact ⟨fun _ => (hh'.1 h).le, fun h0 => absurd h0 (hh.1 h).not_ge⟩
  · rcases lt_trichotomy (sin (m * p.2.1)) 0 with h | h | h
    · exact ⟨fun h0 => absurd h0 (hs.2 h).not_ge, fun _ => (hs'.2 h).le⟩
    · exact sin_sign_segment h hxb ht
    · exact ⟨fun _ => (hs'.1 h).le, fun h0 => absurd h0 (hs.1 h).not_ge⟩

/-- The models of the outer side and of the tubed surface are cones about each of their
points. -/
theorem exists_starConvex_models (m : ℕ) (p : ℝ × ℝ × ℝ) :
    (p.2.2 ≤ 0 ∨ 0 ≤ sin (m * p.2.1) →
      ∃ ε > 0, StarConvex ℝ p ({x | x.2.2 ≤ 0 ∨ 0 ≤ sin (m * x.2.1)} ∩ ball p ε)) ∧
    ((0 ≤ p.2.2 ∧ sin (m * p.2.1) = 0) ∨ (p.2.2 = 0 ∧ sin (m * p.2.1) ≤ 0) →
      ∃ ε > 0, StarConvex ℝ p ({x | (0 ≤ x.2.2 ∧ sin (m * x.2.1) = 0) ∨
        (x.2.2 = 0 ∧ sin (m * x.2.1) ≤ 0)} ∩ ball p ε)) := by
  obtain ⟨ε, hε, hsig⟩ := exists_ball_signs m p
  have hline : ∀ x ∈ ball p ε, ∀ a b : ℝ, 0 ≤ a → 0 < b → a + b = 1 →
      a • p + b • x = p + b • (x - p) ∧ b ∈ Ioc (0 : ℝ) 1 ∧ p + b • (x - p) ∈ ball p ε := by
    intro x hx a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    exact ⟨by module, ⟨hb, by linarith⟩,
      (convex_ball p ε).add_smul_sub_mem (mem_ball_self hε) hx ⟨hb.le, by linarith⟩⟩
  constructor
  · refine fun hp => ⟨ε, hε, (starConvex_iff_forall_pos (by exact ⟨hp, mem_ball_self hε⟩)).2 ?_⟩
    rintro x ⟨hxY, hx⟩ a b ha hb hab
    obtain ⟨e, ht, hq⟩ := hline x hx a b ha.le hb hab
    rw [e]
    obtain ⟨⟨-, h2⟩, h3, -⟩ := hsig x hx b ht
    exact ⟨hxY.imp h2 h3, hq⟩
  · refine fun hp => ⟨ε, hε, (starConvex_iff_forall_pos (by exact ⟨hp, mem_ball_self hε⟩)).2 ?_⟩
    rintro x ⟨hxY, hx⟩ a b ha hb hab
    obtain ⟨e, ht, hq⟩ := hline x hx a b ha.le hb hab
    rw [e]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hsig x hx b ht
    exact ⟨hxY.imp (fun h => ⟨h1 h.1, le_antisymm (h4 h.2.le) (h3 h.2.ge)⟩)
      fun h => ⟨le_antisymm (h2 h.1.le) (h1 h.1.ge), h4 h.2⟩, hq⟩

namespace TubedPosition

variable {W : Type*} [TopologicalSpace W] (P : TubedPosition W)

/-- An interior point of a set has the small simply connected neighbourhoods it has in the
space. -/
private theorem nice_subtype {Y : Set W} {y : Y} (hy : (y : W) ∈ interior Y)
    (hW : ∀ O ∈ 𝓝 (y : W), ∃ N : Set W, IsOpen N ∧ (y : W) ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N) :
    ∀ O ∈ 𝓝 y, ∃ N : Set Y, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  intro O hO
  obtain ⟨u, hu, huO⟩ := (mem_nhds_subtype Y y O).1 hO
  obtain ⟨N, hN, hyN, hNu, hsc⟩ := hW (u ∩ interior Y)
    (Filter.inter_mem hu (isOpen_interior.mem_nhds hy))
  refine ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtype_val, hyN,
    fun z hz => huO (hNu hz).1, ?_⟩
  have : SimplyConnectedSpace N := hsc
  exact (Canon.preimageValHomeomorph fun z hz => interior_subset (hNu hz).2).symm.toHomotopyEquiv
    |>.simplyConnectedSpace

/-- A point of the chart has small simply connected neighbourhoods in the outer side. -/
theorem nice_outer_chart {q : (Circle × Circle) × ℝ} (hq : P.chart q ∈ P.outer) :
    ∀ O ∈ 𝓝 (⟨P.chart q, hq⟩ : P.outer), ∃ N : Set P.outer,
      IsOpen N ∧ ⟨P.chart q, hq⟩ ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  obtain ⟨p, hp⟩ := P.exists_angleChart_eq q
  have hq' : P.angleChart p ∈ P.outer := hp ▸ hq
  obtain ⟨ε, hε, hs⟩ := (exists_starConvex_models P.num p).1 ((P.angleChart_mem_outer p).1 hq')
  have h := exists_simplyConnected_nhd_of_starConvex isOpen_ball
    (P.isOpenEmbedding_angleChart_ball p) (mem_ball_self pi_pos) hq' ⟨ε, hε, by
      simpa only [P.angleChart_mem_outer] using hs⟩
  have e : (⟨P.angleChart p, hq'⟩ : P.outer) = ⟨P.chart q, hq⟩ := Subtype.ext hp
  rwa [e] at h

/-- A point of the chart has small simply connected neighbourhoods in the tubed surface. -/
theorem nice_tubed_chart {q : (Circle × Circle) × ℝ} (hq : P.chart q ∈ P.tubed) :
    ∀ O ∈ 𝓝 (⟨P.chart q, hq⟩ : P.tubed), ∃ N : Set P.tubed,
      IsOpen N ∧ ⟨P.chart q, hq⟩ ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  obtain ⟨p, hp⟩ := P.exists_angleChart_eq q
  have hq' : P.angleChart p ∈ P.tubed := hp ▸ hq
  obtain ⟨ε, hε, hs⟩ := (exists_starConvex_models P.num p).2 ((P.angleChart_mem_tubed p).1 hq')
  have h := exists_simplyConnected_nhd_of_starConvex isOpen_ball
    (P.isOpenEmbedding_angleChart_ball p) (mem_ball_self pi_pos) hq' ⟨ε, hε, by
      simpa only [P.angleChart_mem_tubed] using hs⟩
  have e : (⟨P.angleChart p, hq'⟩ : P.tubed) = ⟨P.chart q, hq⟩ := Subtype.ext hp
  rwa [e] at h

/-- The outer side has small simply connected neighbourhoods when the space has, and the outer
side has them along the surface away from the solid part. -/
theorem nice_outer
    (hW : ∀ x : W, ∀ O ∈ 𝓝 x, ∃ N : Set W, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (hsurf : ∀ y : P.outer, (y : W) ∈ P.surface → (y : W) ∉ range P.chart →
      ∀ O ∈ 𝓝 y, ∃ N : Set P.outer, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (y : P.outer) :
    ∀ O ∈ 𝓝 y, ∃ N : Set P.outer, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  by_cases hr : (y : W) ∈ range P.chart
  · obtain ⟨q, hq⟩ := hr
    have h : P.chart q ∈ P.outer := by rw [hq]; exact y.2
    have e : y = ⟨P.chart q, h⟩ := Subtype.ext hq.symm
    exact e ▸ P.nice_outer_chart h
  by_cases hone : (y : W) ∈ P.pieceOne
  · rcases y.2 with hs | h2
    · exact absurd (P.solid_inter ⟨hs, .inl hone⟩) hr
    · exact hsurf y ⟨hone, h2⟩ hr
  refine nice_subtype (mem_interior.2 ⟨P.pieceOneᶜ, fun z hz => ?_,
    P.isClosed_pieceOne.isOpen_compl, hone⟩) (hW y)
  rcases (P.union_eq_univ ▸ mem_univ z : z ∈ P.solid ∪ P.pieceOne ∪ P.pieceTwo) with (h | h) | h
  exacts [.inl h, absurd h hz, .inr h]

/-- The tubed surface has small simply connected neighbourhoods when it has them along the
surface away from the solid part. -/
theorem nice_tubed
    (hsurf : ∀ y : P.tubed, (y : W) ∈ P.surface → (y : W) ∉ range P.chart →
      ∀ O ∈ 𝓝 y, ∃ N : Set P.tubed, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (y : P.tubed) :
    ∀ O ∈ 𝓝 y, ∃ N : Set P.tubed, IsOpen N ∧ y ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  by_cases hr : (y : W) ∈ range P.chart
  · obtain ⟨q, hq⟩ := hr
    have h : P.chart q ∈ P.tubed := by rw [hq]; exact y.2
    have e : y = ⟨P.chart q, h⟩ := Subtype.ext hq.symm
    exact e ▸ P.nice_tubed_chart h
  rcases y.2 with h | h
  · exact hsurf y h hr
  · exact absurd (P.solid_inter ⟨h.2, .inl h.1⟩) hr

end TubedPosition

end CyclicSurgery
