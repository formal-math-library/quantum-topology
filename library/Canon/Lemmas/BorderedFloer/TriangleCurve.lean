/-
The triangle with one chord on the diagram of the solid torus with a diagonal meridian.
-/
import Canon.Lemmas.BorderedFloer.ConformalTriangle
import Canon.Lemmas.BorderedFloer.DiagonalDiagram
import Canon.Lemmas.BorderedFloer.EmbeddedCurve
import Canon.Lemmas.BorderedFloer.EmbeddedDomain
import Canon.Lemmas.BorderedFloer.TrivialStrip
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The triangle with one chord

On `diagonalTorus` the triangle with corners at the two crossings and at the puncture has one
chord, from the first point to the second.  It is the image of the closed disc under the conformal
map that takes the upper half circle to the two arcs and the lower one to the diagonal, so for
the complex structure of the torus it is a holomorphic curve.

## Main definitions

* `BorderedFloer.TriangleCurve.triangleMap`: the map of the disc.
* `BorderedFloer.TriangleCurve.structureFamily`: the complex structure of the torus.

## Main results

* `BorderedFloer.TriangleCurve.isCurve_triangle`: the curve with one chord.
* `BorderedFloer.TriangleCurve.embeddedIndex_triangle`: its embedded index is one.
-/

noncomputable section

open Set Filter HeegaardFloer HeegaardFloer.AngleTorus
open scoped Manifold ContDiff Topology Real

namespace BorderedFloer.TriangleCurve

open AnalyticDiagramTest Canon.Models Canon.Models.CayleyDisc

/-! ### The map of the plane -/

/-- The conformal map of the disc onto the triangle. -/
def lift : ℂ → ℂ := ConformalTriangle.exists_conformal.choose

theorem lift_spec : ContinuousOn lift (Metric.closedBall 0 1) ∧ InjOn lift {z | ‖z‖ ≤ 1} ∧
    DifferentiableOn ℂ lift (Metric.ball 0 1) ∧
    lift '' Metric.ball 0 1 = ConformalTriangle.openTriangle ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ (lift z).re ∧ (lift z).im ≤ 0 ∧ (lift z).re - (lift z).im ≤ π) ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im →
      (z.re ≤ 0 → (lift z).re = 0) ∧ (0 ≤ z.re → (lift z).im = 0)) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → (lift z).re - (lift z).im = π) ∧
    lift 1 = π ∧ lift Complex.I = 0 ∧ lift (-1) = -(π * Complex.I) :=
  ConformalTriangle.exists_conformal.choose_spec

theorem lift_mem {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ (lift z).re ∧ (lift z).im ≤ 0 ∧ (lift z).re - (lift z).im ≤ π :=
  lift_spec.2.2.2.2.1 z hz

/-- Only the top of the circle goes to the vertex at the puncture. -/
theorem lift_eq_zero_iff {z : ℂ} (hz : ‖z‖ ≤ 1) : lift z = 0 ↔ z = Complex.I := by
  have hI : lift Complex.I = 0 := lift_spec.2.2.2.2.2.2.2.2.1
  exact ⟨fun h => lift_spec.2.1 hz (by simp) (h.trans hI.symm), fun h => h ▸ hI⟩

/-- On the upper half circle a coordinate vanishes. -/
theorem lift_upper {z : ℂ} (hz : ‖z‖ = 1) (hy : 0 ≤ z.im) :
    (z.re ≤ 0 → (lift z).re = 0) ∧ (0 ≤ z.re → (lift z).im = 0) :=
  lift_spec.2.2.2.2.2.1 z hz hy

/-- On the lower half circle the image is on the long side. -/
theorem lift_lower {z : ℂ} (hz : ‖z‖ = 1) (hy : z.im ≤ 0) : (lift z).re - (lift z).im = π :=
  lift_spec.2.2.2.2.2.2.1 z hz hy

/-- An interior point of the disc has its image in the open triangle. -/
theorem lift_interior {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (lift z).re ∧ (lift z).im < 0 ∧ (lift z).re - (lift z).im < π :=
  lift_spec.2.2.2.1.le (mem_image_of_mem lift (mem_ball_zero_iff.2 hz))

/-- Every point of the open triangle is the image of an interior point. -/
theorem exists_lift_eq {w : ℂ} (h1 : 0 < w.re) (h2 : w.im < 0) (h3 : w.re - w.im < π) :
    ∃ z, ‖z‖ < 1 ∧ lift z = w := by
  obtain ⟨z, hz, e⟩ := lift_spec.2.2.2.1.ge (show w ∈ ConformalTriangle.openTriangle from
    ⟨h1, h2, h3⟩)
  exact ⟨z, mem_ball_zero_iff.1 hz, e⟩

theorem continuous_lift_val : Continuous fun q : CayleyDisc.Surface => lift (val q) :=
  lift_spec.1.comp_continuous continuous_val fun q => mem_closedBall_zero_iff.2 (norm_val_le q)

/-! ### The map to the torus -/

/-- The map of the disc to the triangle on the torus. -/
def triangleMap (q : CayleyDisc.Surface) : diagonalTorus.Surface := proj (lift (val q))

theorem continuous_triangleMap : Continuous triangleMap :=
  continuous_proj.comp continuous_lift_val

theorem exp_eq_exp_iff {a b : ℝ} (h : |a - b| < 2 * π) : Circle.exp a = Circle.exp b ↔ a = b := by
  refine ⟨fun he => ?_, fun he => he ▸ rfl⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  rw [abs_lt] at h
  have h0 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have h1 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
  have : m < 1 := by exact_mod_cast h0
  have : -1 < m := by exact_mod_cast h1
  obtain rfl : m = 0 := by omega
  simpa using hm

/-- The torus does not identify points of the closed triangle. -/
theorem triangleMap_injective : Function.Injective triangleMap := by
  intro p q h
  have hπ := Real.pi_pos
  obtain ⟨a1, a2, a3⟩ := lift_mem (norm_val_le p)
  obtain ⟨b1, b2, b3⟩ := lift_mem (norm_val_le q)
  refine val_injective (lift_spec.2.1 (norm_val_le p) (norm_val_le q) (Complex.ext
    ((exp_eq_exp_iff ?_).1 (congrArg Prod.fst h))
    ((exp_eq_exp_iff ?_).1 (congrArg Prod.snd h)))) <;>
    exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The top of the circle. -/
def vertex : CayleyDisc.Surface := ⟨Complex.I, mem_closedBall_zero_iff.2 (by simp)⟩

theorem val_vertex : val vertex = Complex.I := rfl

theorem norm_vertex : ‖val vertex‖ = 1 := by simp [val_vertex]

theorem triangleMap_vertex : triangleMap vertex = diagonalTorus.puncture := by
  show proj (lift Complex.I) = AngleTorus.mk 1 1
  rw [(lift_eq_zero_iff (by simp)).2 rfl]
  simp [proj]

/-- Only the top of the circle goes to the puncture. -/
theorem triangleMap_eq_puncture_iff (q : CayleyDisc.Surface) :
    triangleMap q = diagonalTorus.puncture ↔ q = vertex :=
  ⟨fun h => triangleMap_injective (h.trans triangleMap_vertex.symm),
    fun h => h ▸ triangleMap_vertex⟩

/-- The upper half circle goes to the arcs, the lower one to the diagonal. -/
theorem triangleMap_boundary {q : CayleyDisc.Surface} (hq : ‖val q‖ = 1) :
    (0 ≤ (val q).im → ∃ i, triangleMap q ∈ range (diagonalTorus.arc i)) ∧
      ((val q).im ≤ 0 → triangleMap q ∈ range (diagonalTorus.beta ⟨0, Nat.one_pos⟩)) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rcases le_total (val q).re 0 with hx | hx
    · refine ⟨(1 : Fin 2), (Set.ext_iff.1 (range_vertical 1) _).2 ?_⟩
      show Circle.exp _ = 1
      rw [(lift_upper hq hy).1 hx, Circle.exp_zero]
    · refine ⟨(0 : Fin 2), (Set.ext_iff.1 (range_horizontal 1) _).2 ?_⟩
      show Circle.exp _ = 1
      rw [(lift_upper hq hy).2 hx, Circle.exp_zero]
  · refine (Set.ext_iff.1 range_diagonal _).2 ?_
    show Circle.exp _ = Circle.exp _ * Circle.exp π
    rw [← Circle.exp_add, show (lift (val q)).re + π = (lift (val q)).im + 2 * π by
      linarith [lift_lower hq hy], Circle.periodic_exp]

/-- Interior points go into the upper triangle of the square. -/
theorem triangleMap_interior {q : CayleyDisc.Surface} (hq : ‖val q‖ < 1) :
    triangleMap q ∈ proj '' upperTriangle := by
  obtain ⟨h1, h2, h3⟩ := lift_interior hq
  refine ⟨⟨(lift (val q)).re, (lift (val q)).im + 2 * π⟩,
    ⟨h1, by simp only; linarith, by simp only; linarith⟩, ?_⟩
  simp [triangleMap, proj, Circle.periodic_exp (lift (val q)).im]

/-- Every point of the upper triangle is the image of an interior point. -/
theorem exists_triangleMap_eq {a : AngleTorus} (ha : a ∈ proj '' upperTriangle) :
    ∃ q, ‖val q‖ < 1 ∧ triangleMap q = a := by
  obtain ⟨w, ⟨h1, h2, h3⟩, rfl⟩ := ha
  obtain ⟨z, hz, he⟩ := exists_lift_eq (w := ⟨w.re, w.im - 2 * π⟩) h1 (by simp only; linarith)
    (by simp only; linarith)
  refine ⟨⟨z, mem_closedBall_zero_iff.2 hz.le⟩, hz, ?_⟩
  show proj (lift z) = _
  simp [he, proj, Circle.periodic_exp.sub_eq w.im]

/-- The complex structure of the torus, as a path of almost complex structures. -/
def structureFamily : diagonalTorus.StructureFamily :=
  fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ)

/-! ### The curve -/

open TrivialStrip (bottom top strip coord)

/-- A crossing of the diagonal with the vertical or horizontal arc is a generator. -/
theorem isGenerator_corner {a : AngleTorus} (ha : a = AngleTorus.mk 1 (Circle.exp π) ∨
    a = AngleTorus.mk (Circle.exp π) 1) : diagonalTorus.IsGenerator {a} := by
  have hb : a ∈ range diagonal := by
    rw [range_diagonal]
    rcases ha with rfl | rfl
    · exact (one_mul _).symm
    · exact (by rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi] :
        (1 : Circle) = Circle.exp π * Circle.exp π)
  refine ⟨fun b (hb' : b = a) => ?_, fun j => ?_, fun i => i.elim0,
    fun i => subsingleton_singleton.anti inter_subset_left⟩
  · subst hb'
    refine ⟨⟨?_, ?_⟩, mem_iUnion.2 ⟨(0 : Fin 1), hb⟩⟩
    · rcases ha with rfl | rfl
      · exact Or.inr (mem_iUnion.2 ⟨(1 : Fin 2), (Set.ext_iff.1 (range_vertical 1) _).2 rfl⟩)
      · exact Or.inr (mem_iUnion.2 ⟨(0 : Fin 2), (Set.ext_iff.1 (range_horizontal 1) _).2 rfl⟩)
    · rcases ha with rfl | rfl
      · exact fun h => exp_pi_ne_one (congrArg Prod.snd h)
      · exact fun h => exp_pi_ne_one (congrArg Prod.fst h)
  · exact ⟨a, ⟨rfl, hb⟩, fun _ h => h.1⟩

/-- The generator on the horizontal arc. -/
def start : diagonalTorus.Generator :=
  ⟨{AngleTorus.mk (Circle.exp π) 1}, isGenerator_corner (Or.inr rfl)⟩

/-- The generator on the vertical arc. -/
def finish : diagonalTorus.Generator :=
  ⟨{AngleTorus.mk 1 (Circle.exp π)}, isGenerator_corner (Or.inl rfl)⟩

theorem triangleMap_poles :
    triangleMap (pole true) = AngleTorus.mk (Circle.exp π) 1 ∧
      triangleMap (pole false) = AngleTorus.mk 1 (Circle.exp π) := by
  constructor
  · show proj (lift (centre true)) = _
    simp [centre, proj, lift_spec.2.2.2.2.2.2.2.1]
  · show proj (lift (centre false)) = _
    simp only [centre, Bool.false_eq_true, if_false, proj, lift_spec.2.2.2.2.2.2.2.2.2]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, neg_zero,
      sub_zero, add_zero, Circle.exp_zero]
    rw [show -π = π - 2 * π by ring, Circle.periodic_exp.sub_eq]

theorem mem_punctures {q : CayleyDisc.Surface} :
    q ∈ bottom ∪ top ↔ val q = 1 ∨ val q = -1 := by
  simp [bottom, top, ← val_injective.eq_iff, val_pole, centre, or_comm]

/-- On the boundary off the punctures, the side of the strip is read from the sign of `im`. -/
theorem strip_side {q : CayleyDisc.Surface} (hq : ‖val q‖ = 1) (hp : q ∉ bottom ∪ top) :
    ((strip 1 q).re = 1 → 0 ≤ (val q).im) ∧ ((strip 1 q).re = 0 → (val q).im ≤ 0) := by
  have him : (coord q).im = 0 := by rw [coord, im_cayley, hq]; simp
  have hre : (coord q).re = -(2 * (val q).im) / ‖1 - val q‖ ^ 2 := by
    rw [Complex.sq_norm, coord, cayley, Complex.div_re, ← add_div]
    congr 1
    simp [centre]
    ring
  have h0 : coord q ≠ 0 := fun h => hp ((TrivialStrip.coord_eq_zero_iff q).1 h)
  have hd : 0 < ‖1 - val q‖ ^ 2 := by
    refine sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => hp ?_))
    exact mem_punctures.2 (Or.inl h.symm)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have ha : (coord q).arg = π := (div_eq_one_iff_eq Real.pi_ne_zero).1 h
    have := (Complex.arg_eq_pi_iff.1 ha).1
    rw [hre, div_neg_iff] at this
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  · have ha : (coord q).arg = 0 := (div_eq_zero_iff.1 h).resolve_right Real.pi_ne_zero
    have := (Complex.arg_eq_zero_iff.1 ha).1
    rw [hre, le_div_iff₀ hd] at this
    linarith

/-- The top of the circle is at `1` on the edge of the strip. -/
theorem strip_vertex : strip 1 vertex = 1 := by
  have h : coord vertex = -1 := by
    rw [coord, cayley, val_vertex, centre, if_pos rfl,
      div_eq_iff (sub_ne_zero.2 fun h => by simpa using congrArg Complex.re h)]
    linear_combination Complex.I_sq
  apply Complex.ext <;> simp [strip, h, Complex.arg_neg_one, Real.pi_ne_zero]

/-- Off the punctures a point over an edge of the strip is on the circle. -/
theorem norm_eq_one_of_edge {q : CayleyDisc.Surface} (hp : q ∉ bottom ∪ top)
    (h : (strip 1 q).re = 1 ∨ (strip 1 q).re = 0) : ‖val q‖ = 1 := by
  have him : (coord q).im = 0 := by
    rcases h with h | h
    · exact (Complex.arg_eq_pi_iff.1 ((div_eq_one_iff_eq Real.pi_ne_zero).1 h)).2
    · exact (Complex.arg_eq_zero_iff.1 ((div_eq_zero_iff.1 h).resolve_right Real.pi_ne_zero)).2
  rw [coord, im_cayley, div_eq_zero_iff] at him
  rcases him with h' | h'
  · nlinarith [norm_nonneg (val q)]
  · refine absurd (mem_punctures.2 (Or.inl ?_)) hp
    exact (sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h'))).symm

/-- Near the top of the circle the angle in the chart at the puncture runs through the chord from
the first point to the second. -/
theorem hasChord_vertex :
    diagonalTorus.HasChord triangleMap vertex ((0 : Fin 4), (1 : Fin 4)) := by
  obtain ⟨U, hU, θ, hθ, h⟩ := EmbeddedDomain.exists_cornerAngle continuous_lift_val 0
    (u := triangleMap) (fun r => by simp [triangleMap]) (p := vertex)
    ((lift_eq_zero_iff (norm_val_le _)).2 val_vertex)
    (fun r hr he => hr (val_injective ((lift_eq_zero_iff (norm_val_le r)).1 he)))
    (fun r => ⟨(lift_mem (norm_val_le r)).1, (lift_mem (norm_val_le r)).2.1⟩)
  have ha0 : diagonalTorus.angle (0 : Fin 4) = -(π / 4) - 0 := (sub_zero _).symm
  have ha1 : diagonalTorus.angle (1 : Fin 4) = -(3 * π / 4) - 0 := (sub_zero _).symm
  refine ⟨by decide, U, hU, θ, hθ, fun r hr => ?_, fun U' hU' a ha => ?_⟩
  · rw [ha0, ha1]
    exact (h r hr).1
  let c : Icc (-1 : ℝ) 1 → CayleyDisc.Surface := fun x =>
    ⟨⟨x, √(1 - x.1 ^ 2)⟩, mem_closedBall_zero_iff.2 (le_of_eq (by
      rw [Complex.norm_def, Complex.normSq_apply,
        Real.mul_self_sqrt (by nlinarith [x.2.1, x.2.2]), ← sq, add_sub_cancel,
        Real.sqrt_one]))⟩
  have hcn : ∀ x, ‖val (c x)‖ = 1 := fun x => by
    show ‖(⟨x, √(1 - x.1 ^ 2)⟩ : ℂ)‖ = 1
    rw [Complex.norm_def, Complex.normSq_apply,
      Real.mul_self_sqrt (by nlinarith [x.2.1, x.2.2]), ← sq, add_sub_cancel, Real.sqrt_one]
  have hc : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk continuous_subtype_val (by fun_prop))
  have hc0 : c ⟨0, by norm_num⟩ = vertex :=
    val_injective (Complex.ext rfl (by simp [c, val, vertex]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hc.continuousAt.preimage_mem_nhds (hc0.symm ▸ inter_mem hU' hU))
  let δ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ ∧ δ < ε ∧ δ < 1 :=
    ⟨lt_min (half_pos hε) (by norm_num), (min_le_left _ _).trans_lt (half_lt_self hε),
      (min_le_right _ _).trans_lt (by norm_num)⟩
  have mem : ∀ x : Icc (-1 : ℝ) 1, |x.1| = δ → c x ∈
      (U' ∩ U ∩ (𝓡∂ 2).boundary CayleyDisc.Surface) \ {vertex} := fun x hx =>
    ⟨⟨hball (by simpa [Subtype.dist_eq, Real.dist_eq, hx] using hδ.2.1),
      (mem_boundary_iff _).2 (hcn x)⟩, fun h => by
        have h' : (val (c x)).re = (val vertex).re := congrArg (fun q => (val q).re) h
        rw [val_vertex, Complex.I_re] at h'
        rw [show x.1 = 0 from h', abs_zero] at hx
        exact hδ.1.ne hx⟩
  rcases ha with rfl | rfl
  · have hm := mem ⟨δ, by linarith, hδ.2.2.le⟩ (abs_of_pos hδ.1)
    exact ⟨_, hm, ((h _ ⟨hm.1.1.2, hm.2⟩).2.1
      ((lift_upper (hcn _) (Real.sqrt_nonneg _)).2 hδ.1.le)).trans ha0.symm⟩
  · have hm := mem ⟨-δ, by linarith, by linarith⟩ (by simp [abs_of_pos hδ.1])
    exact ⟨_, hm, ((h _ ⟨hm.1.1.2, hm.2⟩).2.2
      ((lift_upper (hcn _) (Real.sqrt_nonneg _)).1 (neg_nonpos.2 hδ.1.le))).trans ha1.symm⟩

/-- **The triangle is a curve with one chord.** -/
theorem isCurve_triangle :
    diagonalTorus.IsEmbeddedCurve structureFamily start finish
      [{((0 : Fin 4), (1 : Fin 4))}] bottom top {vertex} triangleMap (strip 1) where
  source := ⟨inferInstance, inferInstance⟩
  punctures := by
    refine ⟨by simp [bottom, top], ?_, ?_, ?_⟩
    · rintro q ((rfl | rfl) | rfl)
      · exact (mem_boundary_iff _).2 (norm_centre _)
      · exact (mem_boundary_iff _).2 (norm_centre _)
      · exact (mem_boundary_iff _).2 norm_vertex
    · rw [bottom, top, Set.disjoint_singleton]
      intro h
      have := congrArg val h
      norm_num [val_pole, centre] at this
    · rw [Set.disjoint_singleton_right, mem_punctures, val_vertex]
      rintro (h | h) <;> simpa using congrArg Complex.re h
  continuous := ⟨continuous_triangleMap, TrivialStrip.continuousOn_strip 1⟩
  holomorphic := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨h1, h2⟩ := EmbeddedDomain.holomorphic_proj_comp lift_spec.2.2.1 b
    exact ⟨h1.mono fun z hz => hz.1,
      fun z hz => (TrivialStrip.holomorphic_strip_one b hz.1).1.differentiableWithinAt,
      fun z hz => ⟨h2 z hz.1, Or.inr (TrivialStrip.holomorphic_strip_one b hz.1).2⟩⟩
  strip q _ := TrivialStrip.strip_re_mem 1 q
  boundary q hq := by
    have hb := (mem_boundary_iff q).1 hq.1
    have hp : q ∉ bottom ∪ top := fun h => hq.2 (Or.inl h)
    obtain ⟨h1, h2⟩ := strip_side hb hp
    obtain ⟨ha, hβ⟩ := triangleMap_boundary hb
    refine (TrivialStrip.strip_boundary 1 hq.1).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, ?_⟩
    · exact Or.inr (mem_iUnion.2 (ha (h1 h)))
    · exact mem_iUnion.2 ⟨_, hβ (h2 h)⟩
  eq_puncture_iff q := triangleMap_eq_puncture_iff q
  tendsto := TrivialStrip.tendsto_strip one_pos
  asymptotic := by
    refine ⟨⟨by simp [bottom], ?_⟩, by simp [top], ?_⟩
    · simp [bottom, start, triangleMap_poles.1]
      rfl
    · simp [top, finish, triangleMap_poles.2]
      rfl
  branchedCover := by
    refine ⟨fun q => ⟨pole true, ?_, rfl⟩, ∅, finite_empty,
      fun w hw _ => TrivialStrip.ncard_fibre one_ne_zero (Ioo_subset_Icc_self hw)⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  monotone t := by
    refine ⟨fun j => ?_, fun i => i.elim0, fun i => fun a ha b hb => ?_⟩
    · obtain ⟨q, ⟨h1, h2⟩, hu⟩ := TrivialStrip.existsUnique_strip one_ne_zero
        (show ((t : ℂ) * Complex.I).re ∈ Icc (0 : ℝ) 1 by simp)
      have he : (strip 1 q).re = 0 := by rw [h2]; simp
      have hn := norm_eq_one_of_edge h1 (Or.inr he)
      refine ⟨q, ⟨h1, h2, ?_⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩
      exact (triangleMap_boundary hn).2 ((strip_side hn h1).2 he)
    · exact TrivialStrip.injOn_strip one_ne_zero (fun h => ha.1 (Or.inl h))
        (fun h => hb.1 (Or.inl h)) (ha.2.1.trans hb.2.1.symm)
  avoids q h := by
    obtain ⟨a, ha, hc⟩ := mem_iUnion₂.1 h
    have hoff := connectedComponentIn_subset _ _ hc
    rcases (norm_val_le q).lt_or_eq with hq | hq
    · rw [compl_eq_univ_sdiff] at hc
      exact Set.disjoint_left.1 disjoint_pieces (triangleMap_interior hq)
        ((connectedComponentIn_subset_pieces a).2 (baseRay_subset_band ha) hc)
    · refine hoff ?_
      rcases le_total 0 (val q).im with hy | hy
      · exact Or.inl (Or.inr (mem_iUnion.2 ((triangleMap_boundary hq).1 hy)))
      · exact Or.inr (mem_iUnion.2 ⟨_, (triangleMap_boundary hq).2 hy⟩)
  embedded a _ b _ h := triangleMap_injective (congrArg Prod.fst h)
  chords := by
    have : Subsingleton (Fin [({((0 : Fin 4), (1 : Fin 4))} : Finset (Fin 4 × Fin 4))].length) :=
      Fin.subsingleton_iff_le_one.2 le_rfl
    refine ⟨fun _ => 0, fun _ => (⟨0, Nat.one_pos⟩, ((0 : Fin 4), (1 : Fin 4))),
      Subsingleton.strictMono _, ⟨fun q _ => by simp, fun a _ b _ _ => Subtype.ext
        (a.2.trans b.2.symm), fun l hl => ⟨⟨vertex, rfl⟩, trivial, ?_⟩⟩, fun q => ?_⟩
    · obtain ⟨i, c⟩ := l
      obtain rfl : i = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
      exact Prod.ext rfl (Finset.mem_singleton.1 hl).symm
    · obtain ⟨q, rfl⟩ := q
      exact ⟨by simp [strip_vertex], hasChord_vertex⟩
  nonempty_chords := by simp

/-! ### The index -/

/-- A crossing chart at the corner on the horizontal arc: that of the other corner with the two
angles exchanged. -/
theorem exists_crossingChart_start : ∃ c,
    Manifold3.IsCrossingChart univ diagonalTorus.alphaSet diagonalTorus.betaSet
      (AngleTorus.mk (Circle.exp π) 1) c ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Subtype.val (c.symm z) = proj ⟨π + (z.re + z.im) / 2, z.im / 2⟩ := by
  obtain ⟨c, ⟨hc1, hc2, hc3⟩, hval⟩ := exists_crossingChart
  let σ : diagonalTorus.Surface ≃ₜ diagonalTorus.Surface :=
    Homeomorph.prodComm Circle Circle
  let σ' : (univ : Set diagonalTorus.Surface) ≃ₜ (univ : Set diagonalTorus.Surface) :=
    (Homeomorph.Set.univ _).trans (σ.trans (Homeomorph.Set.univ _).symm)
  have hA : ∀ q, σ q ∈ diagonalTorus.alphaSet ↔ q ∈ diagonalTorus.alphaSet := by
    have key : ∀ q : diagonalTorus.Surface, q ∈ diagonalTorus.alphaSet ↔ q.1 = 1 ∨ q.2 = 1 := by
      intro q
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (congrArg Prod.fst h)
        · obtain ⟨i, -⟩ := mem_iUnion.1 h
          exact i.elim0
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          fin_cases i
          · exact Or.inr ((Set.ext_iff.1 (range_horizontal 1) _).1 hi)
          · exact Or.inl ((Set.ext_iff.1 (range_vertical 1) _).1 hi)
      · rintro (h | h)
        · exact Or.inr (mem_iUnion.2 ⟨(1 : Fin 2), (Set.ext_iff.1 (range_vertical 1) _).2 h⟩)
        · exact Or.inr (mem_iUnion.2 ⟨(0 : Fin 2), (Set.ext_iff.1 (range_horizontal 1) _).2 h⟩)
    exact fun q => by rw [key, key, or_comm]; rfl
  have hB : ∀ q, σ q ∈ diagonalTorus.betaSet ↔ q ∈ diagonalTorus.betaSet := by
    have key : ∀ q : diagonalTorus.Surface,
        q ∈ diagonalTorus.betaSet ↔ q.2 = q.1 * Circle.exp π := fun q => by
      refine ⟨fun h => ?_, fun h =>
        mem_iUnion.2 ⟨(0 : Fin 1), (Set.ext_iff.1 range_diagonal _).2 h⟩⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact (Set.ext_iff.1 range_diagonal _).1 hj
    have h2 : Circle.exp π * Circle.exp π = 1 := by
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
    refine fun q => ?_
    rw [key, key]
    show q.1 = q.2 * Circle.exp π ↔ _
    constructor <;> intro h <;> rw [h, mul_assoc, h2, mul_one]
  refine ⟨σ'.transOpenPartialHomeomorph c, ⟨?_, ?_, fun z hz => ?_⟩, fun z hz => ?_⟩
  · exact hc1
  · show σ.symm (Subtype.val (c.symm 0)) = _
    rw [hc2]
    rfl
  · obtain ⟨h1, h2⟩ := hc3 z hz
    show (σ.symm (Subtype.val (c.symm z)) ∈ _ ↔ _) ∧ (σ.symm (Subtype.val (c.symm z)) ∈ _ ↔ _)
    exact ⟨(hA _).trans h1, (hB _).trans h2⟩
  · show σ.symm (Subtype.val (c.symm z)) = _
    rw [hval z hz]
    rfl

open Classical in
/-- The multiplicities of the triangle. -/
def multiplicity (a : diagonalTorus.Surface) : ℤ :=
  if a ∈ proj '' upperTriangle then 1 else 0

/-- The multiplicities are those of the domain of the triangle. -/
theorem isDomain_triangle : diagonalTorus.IsDomain triangleMap multiplicity := by
  classical
  refine ⟨fun a ha b hb => ?_, ∅, countable_empty, fun a ha => ?_⟩
  · rw [compl_eq_univ_sdiff] at hb
    obtain ⟨h1, h2⟩ := connectedComponentIn_subset_pieces a
    by_cases hA : a ∈ proj '' upperTriangle
    · exact (if_pos (h1 hA hb)).trans (if_pos hA).symm
    · have hB : a ∈ proj '' (middleBand ∪ lowerTriangle) := by
        obtain ⟨z, rfl, h | h | h⟩ := exists_piece ha
        · exact absurd ⟨z, h, rfl⟩ hA
        · exact ⟨z, Or.inl h, rfl⟩
        · exact ⟨z, Or.inr h, rfl⟩
      exact (if_neg (Set.disjoint_right.1 disjoint_pieces (h2 hB hb))).trans (if_neg hA).symm
  · rw [union_empty] at ha
    by_cases hA : a ∈ proj '' upperTriangle
    · obtain ⟨q, -, hq⟩ := exists_triangleMap_eq hA
      rw [multiplicity, if_pos hA, show triangleMap ⁻¹' {a} = {q} from
        eq_singleton_iff_unique_mem.2 ⟨hq, fun r hr => triangleMap_injective (hr.trans hq.symm)⟩,
        ncard_singleton, Nat.cast_one]
    · rw [multiplicity, if_neg hA, show triangleMap ⁻¹' {a} = ∅ from
        eq_empty_of_forall_notMem fun r (hr : triangleMap r = a) => ?_, ncard_empty, Nat.cast_zero]
      subst hr
      rcases (norm_val_le r).lt_or_eq with h | h
      · exact hA (triangleMap_interior h)
      · rcases le_total 0 (val r).im with hy | hy
        · exact ha (Or.inl (Or.inr (mem_iUnion.2 ((triangleMap_boundary h).1 hy))))
        · exact ha (Or.inr (mem_iUnion.2 ⟨_, (triangleMap_boundary h).2 hy⟩))

/-- One of the four quarters at each corner is in the triangle. -/
theorem exists_quarters_corner {a : diagonalTorus.Surface} (ha : a ∈ start.1 ∪ finish.1) :
    ∃ c, Manifold3.IsCrossingChart univ diagonalTorus.alphaSet diagonalTorus.betaSet a c ∧
      ∃ q : ZMod 4 → diagonalTorus.Surface, (∀ j, q j ∈ cornerSet c j) ∧
        ∑ j, multiplicity (q j) = 1 := by
  classical
  have hπ := Real.pi_gt_three
  let w : ZMod 4 → ℂ :=
    ![⟨1 / 4, 1 / 4⟩, ⟨-(1 / 4), 1 / 4⟩, ⟨-(1 / 4), -(1 / 4)⟩, ⟨1 / 4, -(1 / 4)⟩]
  have hwn : ∀ j, ‖w j‖ < 1 := fun j => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    fin_cases j <;> norm_num [w]
  have hout : ∀ z : ℂ, z ∈ middleBand ∪ lowerTriangle → multiplicity (proj z) = 0 := fun z hz =>
    if_neg (Set.disjoint_right.1 disjoint_pieces ⟨z, hz, rfl⟩)
  have hin : ∀ z : ℂ, z ∈ upperTriangle → multiplicity (proj z) = 1 := fun z hz =>
    if_pos ⟨z, hz, rfl⟩
  have hcorner : ∀ (φ : ℂ → ℂ) (c : OpenPartialHomeomorph (univ : Set diagonalTorus.Surface) ℂ),
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Subtype.val (c.symm z) = proj (φ z)) →
      ∀ j, proj (φ (w j)) ∈ cornerSet c j := fun φ c hval j =>
    ⟨w j, ⟨hwn j, by fin_cases j <;> simp [w, ZMod.val, pow_succ],
      by fin_cases j <;> simp [w, ZMod.val, pow_succ]⟩, hval _ (mem_ball_zero_iff.2 (hwn j))⟩
  rcases ha with rfl | rfl
  · obtain ⟨c, hc, hval⟩ := exists_crossingChart_start
    refine ⟨c, hc, _, hcorner _ c hval, ?_⟩
    change (∑ j : Fin 4, _) = _
    have e0 : multiplicity (proj ⟨π + (1 / 4 + 1 / 4) / 2, 1 / 4 / 2⟩) = 0 :=
      hout _ (Or.inr ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩)
    have e1 : multiplicity (proj ⟨π + (-(1 / 4) + 1 / 4) / 2, 1 / 4 / 2⟩) = 0 :=
      hout _ (Or.inl ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
        by simp only; linarith, by simp only; linarith, by simp only; linarith⟩)
    have e2 : multiplicity (proj ⟨π + (-(1 / 4) + -(1 / 4)) / 2, -(1 / 4) / 2⟩) = 1 := by
      rw [show proj (⟨π + (-(1 / 4) + -(1 / 4)) / 2, -(1 / 4) / 2⟩ : ℂ) =
        proj ⟨π - 1 / 4, 2 * π - 1 / 8⟩ by
          simp only [proj]; congr 1
          · congr 1; ring
          · rw [← Circle.periodic_exp]; congr 1; ring]
      exact hin _ ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
    have e3 : multiplicity (proj ⟨π + (1 / 4 + -(1 / 4)) / 2, -(1 / 4) / 2⟩) = 0 := by
      rw [show proj (⟨π + (1 / 4 + -(1 / 4)) / 2, -(1 / 4) / 2⟩ : ℂ) =
        proj ⟨π, 2 * π - 1 / 8⟩ by
          simp only [proj]; congr 1
          · congr 1; ring
          · rw [← Circle.periodic_exp]; congr 1; ring]
      exact hout _ (Or.inl ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
        by simp only; linarith, by simp only; linarith, by simp only; linarith⟩)
    rw [Fin.sum_univ_four]
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) e0 e1) e2)
      e3).trans (by norm_num)
  · obtain ⟨c, hc, hval⟩ := exists_crossingChart
    refine ⟨c, hc, _, hcorner _ c hval, ?_⟩
    change (∑ j : Fin 4, _) = _
    have e0 : multiplicity (proj ⟨1 / 4 / 2, π + (1 / 4 + 1 / 4) / 2⟩) = 1 :=
      hin _ ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
    have e1 : multiplicity (proj ⟨1 / 4 / 2, π + (-(1 / 4) + 1 / 4) / 2⟩) = 0 :=
      hout _ (Or.inl ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
        by simp only; linarith, by simp only; linarith, by simp only; linarith⟩)
    have e2 : multiplicity (proj ⟨-(1 / 4) / 2, π + (-(1 / 4) + -(1 / 4)) / 2⟩) = 0 := by
      rw [show proj (⟨-(1 / 4) / 2, π + (-(1 / 4) + -(1 / 4)) / 2⟩ : ℂ) =
        proj ⟨2 * π - 1 / 8, π - 1 / 4⟩ by
          simp only [proj]; congr 1
          · rw [← Circle.periodic_exp]; congr 1; ring
          · congr 1; ring]
      exact hout _ (Or.inr ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩)
    have e3 : multiplicity (proj ⟨-(1 / 4) / 2, π + (1 / 4 + -(1 / 4)) / 2⟩) = 0 := by
      rw [show proj (⟨-(1 / 4) / 2, π + (1 / 4 + -(1 / 4)) / 2⟩ : ℂ) =
        proj ⟨2 * π - 1 / 8, π⟩ by
          simp only [proj]; congr 1
          · rw [← Circle.periodic_exp]; congr 1; ring
          · congr 1; ring]
      exact hout _ (Or.inl ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
        by simp only; linarith, by simp only; linarith, by simp only; linarith⟩)
    rw [Fin.sum_univ_four]
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) e0 e1) e2)
      e3).trans (by norm_num)

/-- The only points common to the two families are the two corners. -/
theorem mem_corners {a : diagonalTorus.Surface} (hA : a ∈ diagonalTorus.alphaSet)
    (hB : a ∈ diagonalTorus.betaSet) : a ∈ start.1 ∪ finish.1 := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hB
  have hb : a.2 = a.1 * Circle.exp π := (Set.ext_iff.1 range_diagonal _).1 hj
  have hπ : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have h1 : a.1 = 1 → a ∈ finish.1 := fun h => Prod.ext h (by rw [hb, h, one_mul]; rfl)
  have h2 : a.2 = 1 → a ∈ start.1 := fun h => Prod.ext (mul_right_cancel (b := Circle.exp π)
    (hb.symm.trans (h.trans hπ.symm))) h
  rcases hA with (h | h) | h
  · exact Or.inr (h1 (congrArg Prod.fst h))
  · obtain ⟨i, -⟩ := mem_iUnion.1 h
    exact i.elim0
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    fin_cases i
    · exact Or.inl (h2 ((Set.ext_iff.1 (range_horizontal 1) _).1 hi))
    · exact Or.inr (h1 ((Set.ext_iff.1 (range_vertical 1) _).1 hi))

/-- At a corner exactly one quarter of any crossing chart is in the triangle. -/
theorem sum_quadrantPoint {a : diagonalTorus.Surface} (ha : a ∈ start.1 ∪ finish.1)
    (h : FloerAnalysis.IsCrossing (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet) a) :
    ∑ j, multiplicity (FloerAnalysis.quadrantPoint (FloerAnalysis.crossingChart h) j) = 1 := by
  obtain ⟨c, hc, q, hq, hsum⟩ := exists_quarters_corner ha
  exact (EmbeddedDomain.sum_quadrantPoint diagonalTorus isDomain_triangle.1 hc hq h).trans hsum

/-- The open triangle is a region. -/
theorem region_triangle {x : diagonalTorus.Surface} (hx : x ∈ proj '' upperTriangle) :
    connectedComponentIn (univ \ (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet)) x =
      proj '' upperTriangle :=
  ((connectedComponentIn_subset_pieces x).1 hx).antisymm
    (((pieces_spec (Or.inl rfl)).1.isPreconnected.image _ continuous_proj.continuousOn)
      |>.subset_connectedComponentIn hx (pieces_spec (Or.inl rfl)).2)

/-- The open triangle has Euler characteristic one. -/
theorem eulerCharacteristic_triangle :
    AlgebraicTopology.eulerCharacteristic ↥(proj '' upperTriangle) = 1 := by
  have hπ := Real.pi_gt_three
  refine EmbeddedDomain.eulerCharacteristic_proj isOpen_pieces.1 (pieces_spec (Or.inl rfl)).1
    ⟨⟨1, 5⟩, by norm_num, by simp only; linarith, by
      have := Real.pi_lt_d2
      simp only; linarith⟩ fun a ha b hb h => ?_
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  exact Complex.ext
    ((exp_eq_exp_iff (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)).1 (congrArg Prod.fst h))
    ((exp_eq_exp_iff (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)).1 (congrArg Prod.snd h))

/-- The open triangle has two corners at crossings. -/
theorem cornerCount_triangle :
    FloerAnalysis.cornerCount (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet) (proj '' upperTriangle) = 2 := by
  classical
  refine (EmbeddedDomain.cornerCount_eq diagonalTorus
    {AngleTorus.mk (Circle.exp π) 1, AngleTorus.mk 1 (Circle.exp π)} 1
    (fun a hA hB => Finset.mem_insert.2 ((mem_corners hA hB).imp id Finset.mem_singleton.2))
    (fun a ha => ?_)).trans ?_
  · have ha' : a ∈ start.1 ∪ finish.1 :=
      (Finset.mem_insert.1 ha).imp id Finset.mem_singleton.1
    obtain ⟨c, hc, -⟩ := exists_quarters_corner ha'
    refine ⟨EmbeddedDomain.isCrossing_of_chart diagonalTorus hc, ?_⟩
    have hs := sum_quadrantPoint ha' (EmbeddedDomain.isCrossing_of_chart diagonalTorus hc)
    simp only [multiplicity, Finset.sum_boole] at hs
    exact Nat.cast_eq_one.1 hs
  · exact (mul_one _).trans (Finset.card_pair (α := AngleTorus) fun h =>
      exp_pi_ne_one (congrArg Prod.fst h))

/-- Near the puncture the triangle is the quadrant of the first angle positive and the second
negative. -/
theorem multiplicity_near {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    multiplicity (proj ⟨x, y⟩) = if 0 < x ∧ y < 0 then 1 else 0 := by
  classical
  have hπ := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  obtain ⟨h3, h4⟩ := abs_lt.1 hy
  have key : ∀ a b : ℝ, Circle.exp a = Circle.exp x → Circle.exp b = Circle.exp y →
      proj ⟨x, y⟩ = proj ⟨a, b⟩ := fun a b ha hb => Prod.ext ha.symm hb.symm
  have hout : ∀ z ∈ middleBand ∪ lowerTriangle, multiplicity (proj z) = 0 := fun z hz =>
    if_neg (Set.disjoint_right.1 disjoint_pieces ⟨z, hz, rfl⟩)
  rcases lt_or_gt_of_ne hx0 with hx' | hx' <;> rcases lt_or_gt_of_ne hy0 with hy' | hy'
  · rw [if_neg (fun h => by linarith [h.1]), key _ _ (Circle.periodic_exp x)
      (Circle.periodic_exp y)]
    exact hout _ (Or.inl ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
      by simp only; linarith, by simp only; linarith, by simp only; linarith⟩)
  · rw [if_neg (fun h => by linarith [h.1]), key _ _ (Circle.periodic_exp x) rfl]
    exact hout _ (Or.inr ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩)
  · rw [if_pos ⟨hx', hy'⟩, key _ _ rfl (Circle.periodic_exp y)]
    exact if_pos ⟨_, ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩, rfl⟩
  · rw [if_neg (fun h => by linarith [h.2])]
    exact hout _ (Or.inl ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
      by simp only; linarith, by simp only; linarith, by simp only; linarith⟩)

/-- Of the five sectors at the puncture only that between the first two arcs is in the
triangle. -/
theorem multiplicity_sectorPoint (j : Fin (4 * 1 + 1)) :
    multiplicity (diagonalTorus.sectorPoint j) = if (j : ℕ) = 1 then 1 else 0 := by
  have hπ := Real.pi_pos
  have key : ∀ φ ψ : ℝ,
      Complex.exp ((φ + π / 4 : ℝ) * Complex.I) = Complex.exp ((ψ : ℂ) * Complex.I) →
      Real.cos ψ ≠ 0 → Real.sin ψ ≠ 0 →
      multiplicity (diagonalTorus.endChart.symm ((1 / 2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        if 0 < Real.cos ψ ∧ Real.sin ψ < 0 then 1 else 0 := by
    intro φ ψ h hc hs
    have hw : rotation.symm ((1 / 2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
        ⟨Real.cos ψ / 2, Real.sin ψ / 2⟩ := by
      change (Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * _ = _
      rw [← Complex.exp_neg, mul_left_comm, ← Complex.exp_add,
        show -((((-(π / 4) : ℝ)) : ℂ) * Complex.I) + (φ : ℂ) * Complex.I =
          ((φ + π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, h]
      apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
    have hp : diagonalTorus.endChart.symm ((1 / 2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
        proj ⟨Real.cos ψ / 2, Real.sin ψ / 2⟩ := by
      rw [← hw]
      change AngleTorus.mk ((1 : Circle) * _) ((1 : Circle) * _) = _
      rw [one_mul, one_mul]
      rfl
    rw [hp, multiplicity_near ?_ ?_ (by simpa using hc) (by simpa using hs)]
    · have h2 : (0 : ℝ) < 2 := by norm_num
      simp only [div_pos_iff_of_pos_right h2, div_lt_iff₀ h2, zero_mul]
    · rw [abs_div, abs_two]; linarith [Real.abs_cos_le_one ψ]
    · rw [abs_div, abs_two]; linarith [Real.abs_sin_le_one ψ]
  have hper : ∀ ψ : ℝ, Complex.exp (((ψ - 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((ψ : ℂ) * Complex.I) := fun ψ => by
    rw [← Circle.coe_exp, Circle.periodic_exp.sub_eq, Circle.coe_exp]
  have cpos : ∀ {ψ : ℝ}, -(π / 2) < ψ → ψ < π / 2 → 0 < Real.cos ψ := fun h h' =>
    Real.cos_pos_of_mem_Ioo ⟨h, h'⟩
  have cneg : ∀ {ψ : ℝ}, π / 2 < ψ → ψ < π + π / 2 → Real.cos ψ < 0 :=
    fun h h' => Real.cos_neg_of_pi_div_two_lt_of_lt h h'
  unfold AnalyticBorderedDiagram.sectorPoint
  obtain ⟨j, hj⟩ := j
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · rw [key _ (π / 8) (by congr 2; norm_num [diagonalTorus, directions]; ring)
      (cpos (by linarith) (by linarith)).ne'
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne']
    rw [if_neg fun h => h.2.not_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)),
      if_neg (by norm_num)]
  · rw [key _ (-(π / 4)) (by congr 2; norm_num [diagonalTorus, directions]; ring)
      (cpos (by linarith) (by linarith)).ne'
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne]
    rw [if_pos ⟨cpos (by linarith) (by linarith),
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)⟩, if_pos rfl]
  · have hc := cneg (by linarith : π / 2 < 3 * π / 4) (by linarith)
    rw [key _ (-(3 * π / 4)) (by congr 2; norm_num [diagonalTorus, directions]; ring)
      (by rw [Real.cos_neg]; exact hc.ne)
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne]
    simp [Real.cos_neg, hc.not_gt]
  · have hc := cneg (by linarith : π / 2 < 3 * π / 4) (by linarith)
    rw [key _ (3 * π / 4)
      (by rw [← hper (3 * π / 4)]; congr 2; norm_num [diagonalTorus, directions]; ring)
      hc.ne (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne']
    simp [hc.not_gt]
  · have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith : (0 : ℝ) < 3 * π / 8) (by linarith)
    rw [key _ (3 * π / 8)
      (by rw [← hper (3 * π / 8)]; congr 2; norm_num [diagonalTorus, directions]; ring)
      (cpos (by linarith) (by linarith)).ne' hs.ne']
    simp [hs.not_gt]

/-- The Euler measure of the triangle is zero. -/
theorem eulerMeasure_triangle : diagonalTorus.eulerMeasure multiplicity = 0 := by
  classical
  have hπ := Real.pi_gt_three
  have hU : (⟨1, 5⟩ : ℂ) ∈ upperTriangle := ⟨by norm_num, by simp only; linarith, by
    have := Real.pi_lt_d2
    simp only; linarith⟩
  have hoff : FloerAnalysis.offCurves (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet) =
        univ \ (diagonalTorus.alphaSet ∪ diagonalTorus.betaSet) := by
    rw [FloerAnalysis.offCurves, (EmbeddedDomain.curveUnion_curves diagonalTorus).1,
      (EmbeddedDomain.curveUnion_curves diagonalTorus).2, compl_eq_univ_sdiff]
  rw [EmbeddedDomain.eulerMeasure_region diagonalTorus (n := multiplicity)
    (T := proj '' upperTriangle)
    ⟨proj ⟨1, 5⟩, by rw [hoff]; exact (pieces_spec (Or.inl rfl)).2 ⟨_, hU, rfl⟩,
      by rw [hoff]; exact region_triangle ⟨_, hU, rfl⟩⟩ fun _ _ => rfl]
  erw [eulerCharacteristic_triangle, cornerCount_triangle]
  rw [Fin.sum_univ_four]
  simp only [multiplicity_sectorPoint]
  norm_num

/-- The point measure at each corner is a quarter. -/
theorem pointMeasureAt_corner {a : diagonalTorus.Surface} (ha : a ∈ start.1 ∪ finish.1) :
    FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet) multiplicity a = 1 / 4 := by
  obtain ⟨c, hc, q, hq, hsum⟩ := exists_quarters_corner ha
  rw [EmbeddedDomain.pointMeasureAt_eq diagonalTorus isDomain_triangle.1 hc hq, hsum]
  norm_num

/-- **The triangle has embedded index one.** -/
theorem embeddedIndex_triangle :
    diagonalTorus.embeddedIndex start finish multiplicity [{((0 : Fin 4), (1 : Fin 4))}] = 1 := by
  rw [AnalyticBorderedDiagram.embeddedIndex, eulerMeasure_triangle,
    show twiceIotaSequence ([{((0 : Fin 4), (1 : Fin 4))}] : List (Finset (Fin 4 × Fin 4))) = -1
      by decide]
  have h1 : ∑ᶠ a ∈ start.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet) multiplicity a = 1 / 4 :=
    finsum_mem_singleton.trans (pointMeasureAt_corner (Or.inl rfl))
  have h2 : ∑ᶠ a ∈ finish.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet) multiplicity a = 1 / 4 :=
    finsum_mem_singleton.trans (pointMeasureAt_corner (Or.inr rfl))
  rw [h1, h2]
  norm_num

end BorderedFloer.TriangleCurve
