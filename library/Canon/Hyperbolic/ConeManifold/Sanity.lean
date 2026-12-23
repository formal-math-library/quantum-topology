/-
Tests for hyperbolic cone manifolds.
-/
import Canon.Hyperbolic.ConeManifold
import Canon.Hyperbolic.Manifold.Sanity
import Canon.Lemmas.Hyperbolic.ConeAngle
import Canon.Lemmas.Hyperbolic.ConeOrbifold
import Canon.Lemmas.Hyperbolic.KillingHopf
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# Tests for `Hyperbolic.IsConeManifold`

The distance function `Hyperbolic.IsConeManifold.coneDist` of the model cone: it is the distance of
a metric space for every positive cone angle, also beyond `2π`; the axis is a geodesic and `|w|` is
the distance of `(w, ζ)` from it; for the cone angle `2π` it is the hyperbolic distance in
cylindrical coordinates around the vertical axis of the upper half-space; the circle of radius `r`
about the axis has length `α sinh r`.

Examples of cone manifolds: hyperbolic space without singular locus, and its open subsets;
hyperbolic space with its vertical axis as singular locus, exactly for the cone angle `2π` along
the axis; the model cone of any positive cone angle with its axis; the disjoint union of two cone
manifolds, and so the union of two model cones of different cone angles, whose singular locus has
two components with their own cone angles; every space with a complete hyperbolic structure, with
a suitable complete distance and no singular locus; the orbit space of hyperbolic space by a
discrete group of Möbius transformations whose point stabilisers have at most two elements, with
cone angle `π` along the image of the fixed points, and among these one of finite volume whose
singular locus is not empty.  Non-examples: the model cone with its axis declared smooth, unless
the cone angle is `2π`; the union of two model cones of different cone angles with one cone angle
for both axes; the whole space as singular locus; a one-point space; a compact simply connected
space, such as the 3-sphere, for the cone angle `2π` or without singular locus.
Properties: only the cone angles at the singular points matter, and they are determined by the
distance and the singular locus; the cone angle is locally constant along the singular locus, so
constant on each of its components; a singular point is smooth exactly when its cone angle is
`2π`; when no cone angle is `2π` the singular locus is the set of the points without a
neighbourhood isometric to a ball of hyperbolic space, and a closed set, and when all are `2π` it
can be forgotten, and need not be closed; the singular locus is locally a geodesic; small spheres about every point are
non-empty and contain smooth points; invariance under isometries; the complete connected cone
manifolds without singular locus are exactly the complete hyperbolic manifolds, the orbit spaces
of hyperbolic space by groups of isometries acting freely and properly discontinuously
(Killing–Hopf).
-/

namespace Hyperbolic

open Real ComplexConjugate

section ConeDist

/-- The distance function of the model cone is the function studied in the lemma file. -/
theorem IsConeManifold.coneDist_eq_rawDist (α : ℝ) (p q : ℂ × ℝ) :
    IsConeManifold.coneDist α p q = ConeModel.rawDist α p q :=
  rfl

/-- A point of the model cone is at distance zero from itself. -/
theorem IsConeManifold.coneDist_self (α : ℝ) (p : ℂ × ℝ) : IsConeManifold.coneDist α p p = 0 :=
  ConeModel.rawDist_self α p

/-- The distance of the model cone is symmetric. -/
theorem IsConeManifold.coneDist_comm (α : ℝ) (p q : ℂ × ℝ) :
    IsConeManifold.coneDist α p q = IsConeManifold.coneDist α q p :=
  ConeModel.rawDist_comm α p q

/-- The distance of the model cone is non-negative. -/
theorem IsConeManifold.coneDist_nonneg (α : ℝ) (p q : ℂ × ℝ) :
    0 ≤ IsConeManifold.coneDist α p q :=
  ConeModel.rawDist_nonneg α p q

/-- For a positive cone angle, distinct points of the model cone have positive distance. -/
theorem IsConeManifold.coneDist_eq_zero_iff {α : ℝ} (hα : 0 < α) {p q : ℂ × ℝ} :
    IsConeManifold.coneDist α p q = 0 ↔ p = q :=
  ConeModel.rawDist_eq_zero_iff hα

/-- The triangle inequality in the model cone, for every cone angle, also beyond `2π`. -/
theorem IsConeManifold.coneDist_triangle {α : ℝ} (hα : 0 ≤ α) (p q r : ℂ × ℝ) :
    IsConeManifold.coneDist α p r ≤
      IsConeManifold.coneDist α p q + IsConeManifold.coneDist α q r :=
  ConeModel.rawDist_triangle hα p q r

/-- For a positive cone angle the model cone is a metric space: there is a metric space structure
on `ℂ × ℝ` whose distance is the distance of the model cone. -/
theorem IsConeManifold.exists_metricSpace_dist_eq_coneDist {α : ℝ} (hα : 0 < α) :
    ∃ m : MetricSpace (ℂ × ℝ), ∀ p q : ℂ × ℝ,
      @dist (ℂ × ℝ) m.toDist p q = IsConeManifold.coneDist α p q :=
  haveI : Fact (0 < α) := ⟨hα⟩
  ⟨ConeSpace.instMetricSpace (α := α), fun _ _ => rfl⟩

/-- The axis is a geodesic, parametrised by the height. -/
theorem IsConeManifold.coneDist_axis (α ζ ζ' : ℝ) :
    IsConeManifold.coneDist α ((0 : ℂ), ζ) ((0 : ℂ), ζ') = |ζ - ζ'| :=
  ConeModel.rawDist_axis α ζ ζ'

/-- The point `(w, ζ)` is at distance `|w|` from the point of the axis at its height. -/
theorem IsConeManifold.coneDist_axis_foot (α : ℝ) (w : ℂ) (ζ : ℝ) :
    IsConeManifold.coneDist α (w, ζ) ((0 : ℂ), ζ) = ‖w‖ :=
  ConeModel.rawDist_axis_foot α w ζ

/-- For the cone angle `2π` the model cone is hyperbolic space in cylindrical coordinates around
the vertical axis of the upper half-space.  The point at distance `r` from the axis, at the angle
`θ` about it and at the height `ζ` along it is `(exp ζ tanh r exp (iθ), exp ζ / cosh r)`; the
hyperbolic distance of two such points, with `r = |w|` and `θ = arg w`, is the distance of the
model cone of cone angle `2π` between the pairs `(w, ζ)`. -/
theorem IsConeManifold.dist_eq_coneDist_two_pi (p q : ℂ × ℝ) (P Q : UpperHalfSpace)
    (hPz : P.z = ((exp p.2 * tanh ‖p.1‖ : ℝ) : ℂ) * Complex.exp (Complex.arg p.1 * Complex.I))
    (hPt : P.t = exp p.2 / cosh ‖p.1‖)
    (hQz : Q.z = ((exp q.2 * tanh ‖q.1‖ : ℝ) : ℂ) * Complex.exp (Complex.arg q.1 * Complex.I))
    (hQt : Q.t = exp q.2 / cosh ‖q.1‖) :
    dist P Q = IsConeManifold.coneDist (2 * π) p q := by
  have hP : P = ConeModel.fermi p := UpperHalfSpace.ext hPz hPt
  have hQ : Q = ConeModel.fermi q := UpperHalfSpace.ext hQz hQt
  rw [hP, hQ]
  exact ConeModel.dist_fermi p q

/-- Every point of the upper half-space has such cylindrical coordinates: the hyperbolic distance
of any two points is the distance of the model cone of cone angle `2π` between cylindrical
coordinates of theirs. -/
theorem IsConeManifold.exists_dist_eq_coneDist_two_pi (P Q : UpperHalfSpace) :
    ∃ p q : ℂ × ℝ,
      P.z = ((exp p.2 * tanh ‖p.1‖ : ℝ) : ℂ) * Complex.exp (Complex.arg p.1 * Complex.I) ∧
      P.t = exp p.2 / cosh ‖p.1‖ ∧
      Q.z = ((exp q.2 * tanh ‖q.1‖ : ℝ) : ℂ) * Complex.exp (Complex.arg q.1 * Complex.I) ∧
      Q.t = exp q.2 / cosh ‖q.1‖ ∧ dist P Q = IsConeManifold.coneDist (2 * π) p q := by
  obtain ⟨p, rfl⟩ := ConeModel.fermi_surjective P
  obtain ⟨q, rfl⟩ := ConeModel.fermi_surjective Q
  exact ⟨p, q, rfl, rfl, rfl, rfl, ConeModel.dist_fermi p q⟩

/-- The circle of radius `r` about the axis of the cone of cone angle `α` has length `α sinh r`:
the perimeter of the inscribed regular `n`-gon tends to it. -/
theorem IsConeManifold.tendsto_mul_coneDist_circle {α : ℝ} (hα : 0 ≤ α) {r : ℝ} (hr : 0 ≤ r) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * IsConeManifold.coneDist α ((r : ℂ), 0)
      ((r : ℂ) * Complex.exp ((2 * π / n : ℝ) * Complex.I), 0)) Filter.atTop
      (nhds (α * sinh r)) :=
  ConeModel.tendsto_mul_rawDist_circle hα hr

end ConeDist

section ConeManifold

variable {Y : Type*} [MetricSpace Y] {Sing : Set Y} {α : Y → ℝ}

/-- The two kinds of charts of the definition are the ones studied in the lemma file. -/
theorem isConeManifold_iff_charts :
    IsConeManifold Y Sing α ↔ (∀ y, y ∉ Sing → ConeModel.HasSmoothChart Y y) ∧
      ∀ y, y ∈ Sing → 0 < α y ∧ ConeModel.HasConeChart Y Sing (α y) y :=
  Iff.rfl

/-- The cone angle at every point of the singular locus is positive. -/
theorem IsConeManifold.pos (h : IsConeManifold Y Sing α) {y : Y} (hy : y ∈ Sing) : 0 < α y :=
  (h.2 y hy).1

/-- Only the cone angles at the points of the singular locus matter: two functions that agree on
the singular locus define the same cone manifolds. -/
theorem IsConeManifold.congr {β : Y → ℝ} (hαβ : ∀ y, y ∈ Sing → α y = β y) :
    IsConeManifold Y Sing α ↔ IsConeManifold Y Sing β :=
  ⟨fun h => ⟨h.1, fun y hy => by rw [← hαβ y hy]; exact h.2 y hy⟩,
    fun h => ⟨h.1, fun y hy => by rw [hαβ y hy]; exact h.2 y hy⟩⟩

/-- Hyperbolic space is a cone manifold without singular locus, whatever function is in the place
of the cone angle. -/
theorem isConeManifold_upperHalfSpace_empty (α : UpperHalfSpace → ℝ) :
    IsConeManifold UpperHalfSpace ∅ α :=
  ⟨fun _ _ => ⟨1, one_pos, id, fun _ _ _ _ => rfl, by simp⟩,
    fun y hy => absurd hy (Set.notMem_empty y)⟩

/-- Hyperbolic space with its vertical axis as singular locus is a cone manifold exactly when the
cone angle is `2π` at every point of the axis. -/
theorem isConeManifold_upperHalfSpace_axis_iff {α : UpperHalfSpace → ℝ} :
    IsConeManifold UpperHalfSpace {p : UpperHalfSpace | p.z = 0} α ↔
      ∀ p : UpperHalfSpace, p.z = 0 → α p = 2 * π := by
  constructor
  · rintro ⟨-, h⟩ p hp
    obtain ⟨hα, ε, hε, ψ, h1, h2, h3⟩ := h p hp
    exact ConeModel.eq_two_pi_of_cone_chart_upperHalfSpace hα hε
      ((h1 _ (Metric.mem_ball_self hε)).2 hp) h2 h3
  · intro hα
    refine ⟨fun _ _ => ⟨1, one_pos, id, fun _ _ _ _ => rfl, by simp⟩, fun y hy => ?_⟩
    rw [hα y hy]
    exact ⟨by positivity, ConeModel.exists_cone_chart_upperHalfSpace y⟩

/-- The model cone of cone angle `α` with its axis is a cone manifold of cone angle `α` along the
axis: so is every metric space with coordinates `(w, ζ)`, onto `ℂ × ℝ`, in which the distance is
the distance of the model cone, the singular locus being the set of the points with `w = 0`. -/
theorem isConeManifold_of_coords {α : ℝ} (hα : 0 < α) (c : Y → ℂ × ℝ)
    (hc : Function.Surjective c)
    (hd : ∀ y y' : Y, dist y y' = IsConeManifold.coneDist α (c y) (c y')) :
    IsConeManifold Y {y | (c y).1 = 0} fun _ => α := by
  have : Fact (0 < α) := ⟨hα⟩
  obtain ⟨e, he⟩ := ConeSpace.exists_isometryEquiv c hc hd
  have himg : e '' ConeSpace.axis α = {y | (c y).1 = 0} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      show (c (e p)).1 = 0
      rw [he]
      exact hp
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      show (e.symm y).coords.1 = 0
      rw [← he, e.apply_symm_apply]
      exact hy
  have h := ConeModel.charts_of_isometryEquiv e (α := fun _ => α)
    ⟨fun p hp => ConeSpace.exists_smooth_chart p hp, fun p _ => ConeSpace.exists_cone_chart p⟩
  rw [himg] at h
  exact ⟨h.1, fun y hy => ⟨hα, h.2 y hy⟩⟩

/-- The points of the axis of the model cone are singular unless the cone angle is `2π`: the model
cone of cone angle `β` with empty singular locus is a cone manifold only for `β = 2π`. -/
theorem isConeManifold_empty_iff_of_coords {β : ℝ} (hβ : 0 < β) (c : Y → ℂ × ℝ)
    (hc : Function.Surjective c)
    (hd : ∀ y y' : Y, dist y y' = IsConeManifold.coneDist β (c y) (c y')) :
    IsConeManifold Y ∅ α ↔ β = 2 * π := by
  have : Fact (0 < β) := ⟨hβ⟩
  obtain ⟨e, -⟩ := ConeSpace.exists_isometryEquiv c hc hd
  constructor
  · rintro ⟨h, -⟩
    have h0 : ConeModel.HasSmoothChart (ConeSpace β) (ConeSpace.ofCoords β (0, 0)) :=
      ConeModel.HasSmoothChart.of_isometryEquiv e.symm
        (h (e (ConeSpace.ofCoords β (0, 0))) (Set.notMem_empty _))
    obtain ⟨ε, hε, f, h1, h2⟩ := h0
    exact ConeSpace.eq_two_pi_of_smooth_chart rfl hε h1 h2
  · rintro rfl
    exact ⟨fun y _ => ConeModel.HasSmoothChart.of_isometryEquiv e
        (ConeSpace.exists_smooth_chart_two_pi (e.symm y)),
      fun y hy => absurd hy (Set.notMem_empty y)⟩

/-- The cone angle at each point of the singular locus is determined by the distance and the
singular locus: two cone angle functions for the same singular locus agree on it. -/
theorem IsConeManifold.angle_unique {β : Y → ℝ} (h : IsConeManifold Y Sing α)
    (h' : IsConeManifold Y Sing β) {y : Y} (hy : y ∈ Sing) : α y = β y :=
  ConeModel.eq_of_coneCharts (h.2 y hy).1 (h'.2 y hy).1 hy (h.2 y hy).2 (h'.2 y hy).2

/-- The model cone of cone angle `α` with its axis is a cone manifold exactly for the cone angle
functions with the value `α` along the axis. -/
theorem isConeManifold_iff_of_coords {α : ℝ} {β : Y → ℝ} (hα : 0 < α) (c : Y → ℂ × ℝ)
    (hc : Function.Surjective c)
    (hd : ∀ y y' : Y, dist y y' = IsConeManifold.coneDist α (c y) (c y')) :
    IsConeManifold Y {y | (c y).1 = 0} β ↔ ∀ y, (c y).1 = 0 → β y = α :=
  ⟨fun h _ hy => h.angle_unique (isConeManifold_of_coords hα c hc hd) hy,
    fun hβ => (IsConeManifold.congr hβ).2 (isConeManifold_of_coords hα c hc hd)⟩

/-- **The cone angle is locally constant along the singular locus.** About every singular point
there is a ball in which all singular points have the same cone angle. -/
theorem IsConeManifold.exists_ball_angle_eq (h : IsConeManifold Y Sing α) {y : Y}
    (hy : y ∈ Sing) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, a ∈ Sing → a ∈ Metric.ball y ε → α a = α y :=
  ConeModel.exists_ball_forall_eq_of_coneCharts (fun y hy => (h.2 y hy).1)
    (fun y hy => (h.2 y hy).2) hy

/-- **One cone angle for each component.** The cone angle is constant on every connected subset
of the singular locus, in particular on each of its connected components. -/
theorem IsConeManifold.angle_eq_of_isPreconnected (h : IsConeManifold Y Sing α) {C : Set Y}
    (hC : IsPreconnected C) (hCS : C ⊆ Sing) {y y' : Y} (hy : y ∈ C) (hy' : y' ∈ C) :
    α y = α y' := by
  have : PreconnectedSpace ↥C := Subtype.preconnectedSpace hC
  have hloc : IsLocallyConstant fun a : ↥C => α a := by
    rw [IsLocallyConstant.iff_exists_open]
    intro a
    obtain ⟨ε, hε, hconst⟩ := h.exists_ball_angle_eq (hCS a.2)
    exact ⟨Subtype.val ⁻¹' Metric.ball (a : Y) ε,
      Metric.isOpen_ball.preimage continuous_subtype_val, Metric.mem_ball_self hε,
      fun b hb => hconst b (hCS b.2) hb⟩
  exact hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨y', hy'⟩

/-- Where all cone angles are `2π` the points of the singular locus are smooth points, and the
singular locus can be forgotten. -/
theorem IsConeManifold.empty_of_two_pi (h : IsConeManifold Y Sing α)
    (hα : ∀ y, y ∈ Sing → α y = 2 * π) : IsConeManifold Y ∅ α := by
  refine ⟨fun y _ => ?_, fun y hy => absurd hy (Set.notMem_empty y)⟩
  by_cases hy : y ∈ Sing
  · have hc := (h.2 y hy).2
    rw [hα y hy] at hc
    exact ConeModel.HasConeChart.hasSmoothChart hc
  · exact h.1 y hy

/-- A point of the singular locus is the centre of a ball isometric to a ball of hyperbolic space
exactly when its cone angle is `2π`. -/
theorem IsConeManifold.smooth_iff_angle_eq_two_pi (h : IsConeManifold Y Sing α) {y : Y}
    (hy : y ∈ Sing) :
    (∃ ε : ℝ, 0 < ε ∧ ∃ f : Y → UpperHalfSpace,
      (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b) ∧
        f '' Metric.ball y ε = Metric.ball (f y) ε) ↔ α y = 2 * π := by
  constructor
  · intro hs
    exact ConeModel.eq_two_pi_of_charts (h.2 y hy).1 hy (h.2 y hy).2 hs
  · intro hα
    have hc := (h.2 y hy).2
    rw [hα] at hc
    exact ConeModel.HasConeChart.hasSmoothChart hc

/-- When no cone angle is `2π` the singular locus is determined by the distance: it is the set of
the points that are not the centre of a ball isometric to a ball of hyperbolic space. -/
theorem IsConeManifold.mem_iff_not_smooth (h : IsConeManifold Y Sing α)
    (hα : ∀ y, y ∈ Sing → α y ≠ 2 * π) (y : Y) :
    y ∈ Sing ↔ ¬ ∃ ε : ℝ, 0 < ε ∧ ∃ f : Y → UpperHalfSpace,
      (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b) ∧
        f '' Metric.ball y ε = Metric.ball (f y) ε := by
  constructor
  · intro hy hs
    exact hα y hy ((h.smooth_iff_angle_eq_two_pi hy).1 hs)
  · intro hs
    by_contra hy
    exact hs (h.1 y hy)

/-- When no cone angle is `2π` the singular locus is a closed set. -/
theorem IsConeManifold.isClosed_sing (h : IsConeManifold Y Sing α)
    (hα : ∀ y, y ∈ Sing → α y ≠ 2 * π) : IsClosed Sing :=
  ConeModel.isClosed_of_charts (fun y hy => (h.2 y hy).1) hα h.1 fun y hy => (h.2 y hy).2

/-- The singular locus is locally a geodesic: through every singular point `y` there is a curve
that preserves the distances of an open interval about `0`, takes `0` to `y` and maps the
interval onto the part of the singular locus in a ball about `y`. -/
theorem IsConeManifold.exists_geodesic_sing (h : IsConeManifold Y Sing α) {y : Y}
    (hy : y ∈ Sing) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → Y, γ 0 = y ∧
      (∀ s ∈ Set.Ioo (-ε) ε, ∀ s' ∈ Set.Ioo (-ε) ε, dist (γ s) (γ s') = |s - s'|) ∧
      γ '' Set.Ioo (-ε) ε = Sing ∩ Metric.ball y ε :=
  ConeModel.HasConeChart.exists_geodesic hy (h.2 y hy).2

/-- In a cone manifold the small spheres about every point are non-empty. -/
theorem IsConeManifold.exists_dist_eq (h : IsConeManifold Y Sing α) (y : Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → ∃ a, dist a y = δ :=
  ConeModel.exists_dist_eq_of_charts h.1 (fun y hy => (h.2 y hy).2) y

/-- The singular locus of a cone manifold has empty interior: every small sphere about a singular
point contains smooth points. -/
theorem IsConeManifold.exists_notMem_dist_eq (h : IsConeManifold Y Sing α) {y : Y}
    (hy : y ∈ Sing) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → ∃ a, a ∉ Sing ∧ dist a y = δ :=
  ConeModel.HasConeChart.exists_dist_eq hy (h.2 y hy).2

/-- A one-point space is not a cone manifold. -/
theorem not_isConeManifold_of_subsingleton [Subsingleton Y] [Nonempty Y] :
    ¬ IsConeManifold Y Sing α :=
  fun h => ConeModel.not_charts_of_subsingleton ⟨h.1, fun y hy => (h.2 y hy).2⟩

/-- The one-point space `Unit` is not a cone manifold, whatever the singular locus and the cone
angles. -/
theorem not_isConeManifold_unit (S : Set Unit) (α : Unit → ℝ) : ¬ IsConeManifold Unit S α :=
  not_isConeManifold_of_subsingleton

/-- The singular locus of a cone manifold is not the whole space: the points of a chart about a
singular point that go to the axis are the singular ones, and the axis is not the whole cone. -/
theorem not_isConeManifold_univ [Nonempty Y] : ¬ IsConeManifold Y Set.univ α := by
  rintro ⟨-, h⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact ConeModel.not_hasConeChart_univ y (h y (Set.mem_univ y)).2

/-- Hyperbolic space with every point declared singular is not a cone manifold. -/
theorem not_isConeManifold_upperHalfSpace_univ (α : UpperHalfSpace → ℝ) :
    ¬ IsConeManifold UpperHalfSpace Set.univ α := by
  have : Nonempty UpperHalfSpace := ⟨ConeModel.origin⟩
  exact not_isConeManifold_univ

/-- Being a cone manifold is invariant under isometries, which carry the singular locus and the
cone angles along. -/
theorem IsConeManifold.of_isometryEquiv {Z : Type*} [MetricSpace Z] (e : Y ≃ᵢ Z)
    (h : IsConeManifold Y Sing α) : IsConeManifold Z (e '' Sing) (α ∘ e.symm) := by
  have h' := ConeModel.charts_of_isometryEquiv e (α := α) ⟨h.1, fun y hy => (h.2 y hy).2⟩
  refine ⟨h'.1, fun z hz => ⟨?_, h'.2 z hz⟩⟩
  obtain ⟨y, hy, rfl⟩ := hz
  show 0 < α (e.symm (e y))
  rw [e.symm_apply_apply]
  exact (h.2 y hy).1

/-- A metric space onto which hyperbolic space maps by a map that restricts, near every point, to
a distance-preserving map from a ball onto the ball of the same radius about the image of its
centre is a cone manifold without singular locus. -/
theorem isConeManifold_empty_of_locally_isometric (φ : UpperHalfSpace → Y)
    (hφ : Function.Surjective φ)
    (h : ∀ p : UpperHalfSpace, ∃ r > 0,
      (∀ q ∈ Metric.ball p r, ∀ q' ∈ Metric.ball p r, dist (φ q) (φ q') = dist q q') ∧
        φ '' Metric.ball p r = Metric.ball (φ p) r) : IsConeManifold Y ∅ α := by
  refine ⟨fun y _ => ?_, fun y hy => absurd hy (Set.notMem_empty y)⟩
  obtain ⟨p, rfl⟩ := hφ y
  obtain ⟨r, hr, hiso, himg⟩ := h p
  exact ConeModel.HasSmoothChart.of_image_ball φ p hr hiso himg

/-- A space with a complete hyperbolic structure, that is, an orbit space of hyperbolic space by a
group of isometries acting freely and properly discontinuously, carries a complete distance that
induces its topology and makes it a cone manifold without singular locus. -/
theorem exists_isConeManifold_of_completeStructure {X : Type*} [t : TopologicalSpace X]
    (S : CompleteStructure X) (α : X → ℝ) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      @CompleteSpace X m.toUniformSpace ∧ @IsConeManifold X m ∅ α := by
  obtain ⟨m, hm, -, hc, -, hloc⟩ := S.exists_metricSpace_locally_isometric
  exact ⟨m, hm, hc,
    @isConeManifold_empty_of_locally_isometric X m α S.proj S.proj_surjective hloc⟩

/-- An open subset of hyperbolic space, with the induced distance, is a cone manifold without
singular locus. -/
theorem isConeManifold_subtype_of_isOpen {U : Set UpperHalfSpace} (hU : IsOpen U) (α : ↥U → ℝ) :
    IsConeManifold ↥U ∅ α :=
  ⟨fun y _ => ConeModel.hasSmoothChart_subtype_of_isOpen hU y,
    fun y hy => absurd hy (Set.notMem_empty y)⟩

/-- **Killing–Hopf.** A complete connected cone manifold without singular locus is a complete
hyperbolic manifold: it is the orbit space of hyperbolic space by a group of isometries that acts
freely and properly discontinuously, and the projection from hyperbolic space restricts, near
every point, to a distance-preserving map from a ball onto the ball of the same radius about the
image of its centre. -/
theorem IsConeManifold.exists_completeStructure [CompleteSpace Y] [ConnectedSpace Y]
    (h : IsConeManifold Y ∅ α) :
    ∃ S : CompleteStructure Y, ∀ p : UpperHalfSpace, ∃ r > 0,
      (∀ q ∈ Metric.ball p r, ∀ q' ∈ Metric.ball p r, dist (S.proj q) (S.proj q') = dist q q') ∧
        S.proj '' Metric.ball p r = Metric.ball (S.proj p) r :=
  KillingHopf.exists_completeStructure_of_hasSmoothChart Y fun y => h.1 y (Set.notMem_empty y)

/-- The complete connected cone manifolds without singular locus are exactly the orbit spaces of
hyperbolic space by groups of isometries acting freely and properly discontinuously, with a
distance for which the projection is locally isometric. -/
theorem isConeManifold_empty_iff_exists_completeStructure [CompleteSpace Y] [ConnectedSpace Y] :
    IsConeManifold Y ∅ α ↔ ∃ S : CompleteStructure Y, ∀ p : UpperHalfSpace, ∃ r > 0,
      (∀ q ∈ Metric.ball p r, ∀ q' ∈ Metric.ball p r, dist (S.proj q) (S.proj q') = dist q q') ∧
        S.proj '' Metric.ball p r = Metric.ball (S.proj p) r :=
  ⟨fun h => h.exists_completeStructure, fun ⟨S, hS⟩ =>
    isConeManifold_empty_of_locally_isometric S.proj S.proj_surjective hS⟩

/-- A compact simply connected metric space is not a cone manifold without singular locus: it
would be a complete hyperbolic manifold, and hyperbolic space is not compact. -/
theorem not_isConeManifold_empty_of_compactSpace_of_simplyConnectedSpace [CompactSpace Y]
    [SimplyConnectedSpace Y] : ¬ IsConeManifold Y ∅ α := fun h => by
  obtain ⟨S, -⟩ := h.exists_completeStructure
  exact (CompleteStructure.isEmpty_of_compactSpace_of_simplyConnectedSpace Y).false S

/-- A compact simply connected metric space is not a cone manifold with all cone angles `2π`,
whatever the singular locus: for this cone angle all points are smooth. -/
theorem not_isConeManifold_two_pi_of_compactSpace_of_simplyConnectedSpace [CompactSpace Y]
    [SimplyConnectedSpace Y] (hα : ∀ y, y ∈ Sing → α y = 2 * π) : ¬ IsConeManifold Y Sing α :=
  fun h => not_isConeManifold_empty_of_compactSpace_of_simplyConnectedSpace (h.empty_of_two_pi hα)

/-- The round 3-sphere is not a cone manifold of cone angle `2π`, whatever the singular locus. -/
theorem not_isConeManifold_sphere_two_pi
    (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsConeManifold (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) S fun _ => 2 * π :=
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  not_isConeManifold_two_pi_of_compactSpace_of_simplyConnectedSpace fun _ _ => rfl

/-- **A singular locus of cone angle `2π` need not be closed.** In a metric space onto which
hyperbolic space maps by a map that is locally distance-preserving onto balls, the image of a
short open segment of the vertical axis is the singular locus of a cone manifold with cone angle
`2π`, and it is not a closed set; for cone angles other than `2π` the singular locus is closed. -/
theorem exists_isConeManifold_two_pi_not_isClosed (φ : UpperHalfSpace → Y)
    (hφ : Function.Surjective φ)
    (h : ∀ p : UpperHalfSpace, ∃ r > 0,
      (∀ q ∈ Metric.ball p r, ∀ q' ∈ Metric.ball p r, dist (φ q) (φ q') = dist q q') ∧
        φ '' Metric.ball p r = Metric.ball (φ p) r) :
    ∃ Sing : Set Y, Sing.Nonempty ∧ ¬ IsClosed Sing ∧ IsConeManifold Y Sing fun _ => 2 * π := by
  obtain ⟨Sing, hne, hncl, hs, hc⟩ := ConeModel.exists_charts_two_pi_not_isClosed φ hφ h
  exact ⟨Sing, hne, hncl, fun y _ => hs y, fun y hy => ⟨by positivity, hc y hy⟩⟩

end ConeManifold

section DisjointUnion

attribute [local instance] Metric.metricSpaceSum

variable {Y : Type*} [MetricSpace Y] {Sing : Set Y} {α : Y → ℝ} {Z : Type*} [MetricSpace Z]
  {T : Set Z} {β : Z → ℝ}

/-- **Disjoint unions.** The disjoint union of two cone manifolds, with the distance that
restricts to the given ones and keeps the two parts at distance at least `1`, is a cone manifold:
its singular locus is the union of the two singular loci, and every singular point keeps its cone
angle. -/
theorem IsConeManifold.sum (h : IsConeManifold Y Sing α) (h' : IsConeManifold Z T β) :
    IsConeManifold (Y ⊕ Z) (Sum.inl '' Sing ∪ Sum.inr '' T) (Sum.elim α β) := by
  have hl : ∀ y : Y, Metric.ball (Sum.inl y : Y ⊕ Z) 1 ⊆ Set.range Sum.inl := by
    rintro y (a | b) hw
    · exact ⟨a, rfl⟩
    · exact absurd (Metric.mem_ball.1 hw) (not_lt.2 Metric.Sum.one_le_dist_inr_inl)
  have hr : ∀ z : Z, Metric.ball (Sum.inr z : Y ⊕ Z) 1 ⊆ Set.range Sum.inr := by
    rintro z (a | b) hw
    · exact absurd (Metric.mem_ball.1 hw) (not_lt.2 Metric.Sum.one_le_dist_inl_inr)
    · exact ⟨b, rfl⟩
  have hSl : ∀ a : Y, (Sum.inl a : Y ⊕ Z) ∈ Sum.inl '' Sing ∪ Sum.inr '' T ↔ a ∈ Sing := by
    intro a
    simp
  have hSr : ∀ b : Z, (Sum.inr b : Y ⊕ Z) ∈ Sum.inl '' Sing ∪ Sum.inr '' T ↔ b ∈ T := by
    intro b
    simp
  refine ⟨?_, ?_⟩
  · rintro (y | z) hw
    · exact ConeModel.HasSmoothChart.of_isometry Metric.isometry_inl one_pos (hl y)
        (h.1 y fun hy => hw ((hSl y).2 hy))
    · exact ConeModel.HasSmoothChart.of_isometry Metric.isometry_inr one_pos (hr z)
        (h'.1 z fun hz => hw ((hSr z).2 hz))
  · rintro (y | z) hw
    · have hy := (hSl y).1 hw
      exact ⟨(h.2 y hy).1,
        ConeModel.HasConeChart.of_isometry Metric.isometry_inl hSl one_pos (hl y) (h.2 y hy).2⟩
    · have hz := (hSr z).1 hw
      exact ⟨(h'.2 z hz).1,
        ConeModel.HasConeChart.of_isometry Metric.isometry_inr hSr one_pos (hr z) (h'.2 z hz).2⟩

/-- **Two components with different cone angles.** Take two metric spaces with coordinates in
which the distances are those of the model cones of cone angles `α₁` and `α₂`.  Their disjoint
union with the two axes as singular locus is a cone manifold exactly for the cone angle functions
with the value `α₁` along the first axis and `α₂` along the second. -/
theorem isConeManifold_sum_iff_of_coords {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (c : Y → ℂ × ℝ) (hc : Function.Surjective c)
    (hd : ∀ y y' : Y, dist y y' = IsConeManifold.coneDist α₁ (c y) (c y'))
    (c' : Z → ℂ × ℝ) (hc' : Function.Surjective c')
    (hd' : ∀ z z' : Z, dist z z' = IsConeManifold.coneDist α₂ (c' z) (c' z'))
    {γ : Y ⊕ Z → ℝ} :
    IsConeManifold (Y ⊕ Z) (Sum.inl '' {y | (c y).1 = 0} ∪ Sum.inr '' {z | (c' z).1 = 0}) γ ↔
      (∀ y, (c y).1 = 0 → γ (Sum.inl y) = α₁) ∧ ∀ z, (c' z).1 = 0 → γ (Sum.inr z) = α₂ := by
  have h := (isConeManifold_of_coords h₁ c hc hd).sum (isConeManifold_of_coords h₂ c' hc' hd')
  constructor
  · intro hγ
    exact ⟨fun y hy => hγ.angle_unique h (Or.inl ⟨y, hy, rfl⟩),
      fun z hz => hγ.angle_unique h (Or.inr ⟨z, hz, rfl⟩)⟩
  · rintro ⟨hl, hr⟩
    refine (IsConeManifold.congr ?_).2 h
    rintro w (⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact hl y hy
    · exact hr z hz

/-- The disjoint union of two model cones of different cone angles, with the two axes as singular
locus, is not a cone manifold for one cone angle along the whole singular locus. -/
theorem not_isConeManifold_sum_const_of_coords {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hne : α₁ ≠ α₂) (c : Y → ℂ × ℝ) (hc : Function.Surjective c)
    (hd : ∀ y y' : Y, dist y y' = IsConeManifold.coneDist α₁ (c y) (c y'))
    (c' : Z → ℂ × ℝ) (hc' : Function.Surjective c')
    (hd' : ∀ z z' : Z, dist z z' = IsConeManifold.coneDist α₂ (c' z) (c' z')) (γ : ℝ) :
    ¬ IsConeManifold (Y ⊕ Z) (Sum.inl '' {y | (c y).1 = 0} ∪ Sum.inr '' {z | (c' z).1 = 0})
      fun _ => γ := by
  intro h
  obtain ⟨hl, hr⟩ := (isConeManifold_sum_iff_of_coords h₁ h₂ c hc hd c' hc' hd').1 h
  obtain ⟨y, hy⟩ := hc (0, 0)
  obtain ⟨z, hz⟩ := hc' (0, 0)
  exact hne ((hl y (by rw [hy])).symm.trans (hr z (by rw [hz])))

/-- **A cone manifold with two cone angles.** For any two positive numbers `α₁` and `α₂` there is
a cone manifold whose singular locus has a point of cone angle `α₁` and a point of cone angle
`α₂`: the disjoint union of the two model cones. -/
theorem exists_isConeManifold_two_angles {α₁ α₂ : ℝ} (h₁ : 0 < α₁) (h₂ : 0 < α₂) :
    ∃ (W : Type) (_ : MetricSpace W) (Sing : Set W) (α : W → ℝ),
      IsConeManifold W Sing α ∧ (∃ y ∈ Sing, α y = α₁) ∧ ∃ y ∈ Sing, α y = α₂ := by
  obtain ⟨m₁, hm₁⟩ := IsConeManifold.exists_metricSpace_dist_eq_coneDist h₁
  obtain ⟨m₂, hm₂⟩ := IsConeManifold.exists_metricSpace_dist_eq_coneDist h₂
  have hA := @isConeManifold_of_coords (ℂ × ℝ) m₁ α₁ h₁ id Function.surjective_id hm₁
  have hB := @isConeManifold_of_coords (ℂ × ℝ) m₂ α₂ h₂ id Function.surjective_id hm₂
  exact ⟨(ℂ × ℝ) ⊕ (ℂ × ℝ), @Metric.metricSpaceSum _ _ m₁ m₂, _, _,
    @IsConeManifold.sum _ m₁ _ _ _ m₂ _ _ hA hB,
    ⟨Sum.inl (0, 0), Or.inl ⟨(0, 0), rfl, rfl⟩, rfl⟩,
    ⟨Sum.inr (0, 0), Or.inr ⟨(0, 0), rfl, rfl⟩, rfl⟩⟩

end DisjointUnion

section OrbitSpace

/-- **Orbit spaces with cone angle `π`.** Let `Γ` be a group of isometries of hyperbolic space
that are given by matrices of `SL(2, ℂ)`, such that every closed ball meets only finitely many of
its translates and the stabiliser of every point has at most two elements.  An element other than
the identity with a fixed point is then a half turn about a geodesic, and the orbit space, with
the distance of orbits, is a complete cone manifold of cone angle `π` whose singular locus
consists of the orbits of the fixed points. -/
theorem exists_isConeManifold_orbitSpace (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite)
    (hΓ : Γ ≤ moebius.range)
    (hstab : ∀ g ∈ Γ, ∀ h ∈ Γ, ∀ p : UpperHalfSpace, g p = p → h p = p → g = 1 ∨ h = 1 ∨ g = h) :
    ∃ m : MetricSpace (MulAction.orbitRel.Quotient Γ UpperHalfSpace),
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceQuotient ∧
      @CompleteSpace _ m.toUniformSpace ∧
      (∀ p q : UpperHalfSpace,
        @dist _ m.toDist (Quotient.mk _ p) (Quotient.mk _ q) = ⨅ g : Γ, dist (g • p) q) ∧
      @IsConeManifold _ m
        {x | ∃ p : UpperHalfSpace, Quotient.mk _ p = x ∧ ∃ g ∈ Γ, g ≠ 1 ∧ g p = p} fun _ => π := by
  obtain ⟨m, h1, h2, h3, h4, h5, -⟩ := ConeModel.exists_metricSpace_orbit Γ hpd hΓ hstab
  exact ⟨m, h1, h2, h3, h4, fun y hy => ⟨pi_pos, h5 y hy⟩⟩

/-- **A cone manifold of finite volume with a singular locus.** There is a group `Γ` of isometries
of hyperbolic space such that the orbit space, with the distance of orbits, is complete, some
element of `Γ` other than the identity has a fixed point, the orbit space is a cone manifold
along the orbits of the fixed points exactly for the cone angle `π` at all of them, and a set of
finite hyperbolic volume meets every orbit. -/
theorem exists_isConeManifold_orbitSpace_of_finite_volume :
    ∃ (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
      (m : MetricSpace (MulAction.orbitRel.Quotient Γ UpperHalfSpace)),
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceQuotient ∧
      @CompleteSpace _ m.toUniformSpace ∧
      (∀ p q : UpperHalfSpace,
        @dist _ m.toDist (Quotient.mk _ p) (Quotient.mk _ q) = ⨅ g : Γ, dist (g • p) q) ∧
      {x : MulAction.orbitRel.Quotient Γ UpperHalfSpace |
        ∃ p : UpperHalfSpace, Quotient.mk _ p = x ∧ ∃ g ∈ Γ, g ≠ 1 ∧ g p = p}.Nonempty ∧
      (∀ β : MulAction.orbitRel.Quotient Γ UpperHalfSpace → ℝ, @IsConeManifold _ m
        {x | ∃ p : UpperHalfSpace, Quotient.mk _ p = x ∧ ∃ g ∈ Γ, g ≠ 1 ∧ g p = p} β ↔
          ∀ x, (∃ p : UpperHalfSpace, Quotient.mk _ p = x ∧ ∃ g ∈ Γ, g ≠ 1 ∧ g p = p) →
            β x = π) ∧
      ∃ F : Set UpperHalfSpace, MeasureTheory.volume F < ⊤ ∧
        ∀ p : UpperHalfSpace, ∃ g ∈ Γ, g p ∈ F := by
  obtain ⟨m, h1, h2, h3, h4, h5, h6, -⟩ := Picard.exists_metricSpace_orbit_isomGammaRot
  have hcone : @IsConeManifold _ m (ConeModel.fixedOrbits Picard.isomGammaRot) fun _ => π :=
    ⟨h4, fun y hy => ⟨pi_pos, h5 y hy⟩⟩
  refine ⟨Picard.isomGammaRot, m, h1, h2, h3, h6, fun β => ⟨fun h x hx => ?_, fun hβ => ?_⟩,
    Picard.coverSet, Picard.volume_coverSet_lt_top, Picard.exists_mem_isomGammaRot_mem_coverSet⟩
  · exact @IsConeManifold.angle_unique _ m _ _ _ h hcone x hx
  · exact (@IsConeManifold.congr _ m _ _ _ hβ).2 hcone

end OrbitSpace

end Hyperbolic
