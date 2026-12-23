/-
Tests for the cobordism maps of foams.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.Cobordism
import Canon.InstantonFloer.Webs.Foam.Sanity
import Canon.InstantonFloer.Webs.SharpWeb.Sanity
import Canon.Lemmas.InstantonFloer.Webs.CircleWeb
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.InstantonFloer.Webs.EmptyModel
import Canon.Lemmas.InstantonFloer.Webs.FlatCylinder
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.InstantonFloer.Webs.StarFour
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.Homology
import Canon.Lemmas.GaugeAnalysis.WebChainMapValues
import Canon.Lemmas.GaugeAnalysis.WebCobordismIndex.Unique
import Canon.Lemmas.GaugeAnalysis.WebDoors.Example
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.Index
import Canon.Lemmas.GaugeAnalysis.WebIrregular
import Canon.Lemmas.GaugeAnalysis.WebObstructed.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebObstructed.WrongLimit
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Regular
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.SelfDual
import Canon.Lemmas.GaugeAnalysis.WebSphereCircleCylinder
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Identity
import Canon.Lemmas.GaugeAnalysis.WebTorusComplex
import Canon.Lemmas.GaugeAnalysis.WebsExamples.AsymptoticFrames
import Canon.Lemmas.GaugeAnalysis.WebsExamples.EndTermDeriv
import Canon.Lemmas.GaugeAnalysis.WebsExamples.FlatForms
import Canon.Lemmas.GaugeAnalysis.WebsExamples.FoamMapValues
import Canon.Lemmas.GaugeAnalysis.WebsExamples.SecondOrder
import Canon.Lemmas.GaugeAnalysis.WebsExamples.TimeGauge
import Canon.Lemmas.GaugeAnalysis.WebsProbes.FoamModels
import Canon.Lemmas.Supplements.CurvedConnection
import Canon.Lemmas.Supplements.FoamVertices.Inside
import Canon.Lemmas.FurtherTheorems.DottedFoams.FacetPoints
import Canon.Lemmas.FurtherNotions.FoamSeams.Suspension
import Canon.Lemmas.FurtherNotions.FoamSeams.TetrahedralPoints
import Canon.Lemmas.FurtherProofs.ConicalBifolds.TetrahedralFoam
import Canon.Lemmas.FurtherProofs.FoamMaps.TetrahedralFoams
import Canon.Lemmas.FurtherProofs.Webs.IdentityLaw
import Canon.Lemmas.FurtherProofs.Webs.InducedMap
import Canon.Lemmas.StatementNotions.ConicalBifold.CylinderData
import Canon.Lemmas.StatementNotions.ConicalBifold.TetrahedralPoints
import Canon.Lemmas.StatementNotions.ConicalBifold.Time
import Canon.Lemmas.InstantonFloer.Webs.OppositePoints
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinOn
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Webs.GoodCobordism

/-!
# Tests for the cobordism of a foam

The completed singular set has the sharp sets of the two webs as its slices outside the foam and
its balls avoid the foam.  The cylinder over the round sphere is an end over any interval, and a
cylinder whose axes contain time is not.  On an end the self-dual part of the curvature is the
left hand side of the equation, which near the compact part says anti-self-dual and far out is the
downward gradient equation of the data of the end.  A regular instanton has non-negative index.
A ball may grow along the foam but not reach it.
On the flat cylinder a constant flat connection is an instanton, and so is a curved one; one with a
bump in time or with another limit is not.  The linearised equation fixes the gauge on the ends too
and agrees there with that over the compact part, and far out with that of trajectories.  On the
line times the flat three-torus a regular instanton has index zero and an irregular one index `-12`,
so such a cobordism need not be good.  A limit shares all changes of frames and all pieces of the
marking and is approached in temporal gauge.  A cobordism between closed manifolds may be good and
induce zero.  The cylinder over no points induces the identity on homology of rank one, and not
zero.  The product of the line with any closed bifold induces the identity.  The cylinder of the
dumbbell has data, and data have charts with a differentiable time about each singular point.  At a
tetrahedral point they are flat, and all flat bifolds are isometric there.  A foam may have
tetrahedral points, and one with a cone on six arcs of another shape is no tetrahedral foam.
-/

noncomputable section

namespace InstantonWeb

open scoped Manifold ContDiff Matrix Topology
open Set Filter

namespace CobordismSanity

open FlatModel SphereModel CylinderModel
open FoamBifolds (tetrahedralCone)

variable {K₀ K₁ : Web}

/-! ### The singular set, the balls and the band -/

/-- Up to time `0` the slice is the singular set of the source. -/
theorem slice_before (F : Foam K₀ K₁) (ρ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    {p | (t, p) ∈ foamSharpSet F ρ} = sharpSet K₀ (ρ t) := by
  have e : {x | (t, x) ∈ F.carrier ∨ t < 0 ∧ x ∈ K₀.carrier ∨ 1 < t ∧ x ∈ K₁.carrier} =
      K₀.carrier := by
    obtain ⟨ε, hε, h⟩ := F.exists_collar
    ext x
    constructor
    · rintro (hx | hx | hx)
      · exact ((h t x).1 (F.subset_slab hx).1.1 (lt_of_le_of_lt ht hε)).1 hx
      · exact hx.2
      · linarith [hx.1]
    · intro hx
      rcases ht.lt_or_eq with h0 | h0
      · exact Or.inr (Or.inl ⟨h0, hx⟩)
      · exact Or.inl (((h t x).1 h0.ge (h0 ▸ hε)).2 hx)
  exact congrArg (fun s => toSphere '' s ∪ fromInfinity '' hopfLink (ρ t)) e

/-- From time `1` on the slice is the singular set of the target. -/
theorem slice_after (F : Foam K₀ K₁) (ρ : ℝ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    {p | (t, p) ∈ foamSharpSet F ρ} = sharpSet K₁ (ρ t) := by
  have e : {x | (t, x) ∈ F.carrier ∨ t < 0 ∧ x ∈ K₀.carrier ∨ 1 < t ∧ x ∈ K₁.carrier} =
      K₁.carrier := by
    obtain ⟨ε, hε, h⟩ := F.exists_collar
    ext x
    constructor
    · rintro (hx | hx | hx)
      · exact ((h t x).2 (by linarith) (F.subset_slab hx).1.2).1 hx
      · linarith [hx.1]
      · exact hx.2
    · intro hx
      rcases ht.lt_or_eq with h0 | h0
      · exact Or.inr (Or.inr ⟨h0, hx⟩)
      · exact Or.inl (((h t x).2 (by linarith) h0.ge).2 hx)
  exact congrArg (fun s => toSphere '' s ∪ fromInfinity '' hopfLink (ρ t)) e

/-- The cylinder with balls of one size is the line times the singular set of the web. -/
theorem foamSharpSet_cylinder (K : Web) (r : ℝ) :
    foamSharpSet (Foam.cylinder K) (fun _ => r) = univ ×ˢ sharpSet K r :=
  StatementNotions.ConicalBifold.foamSharpSet_cylinder K r

/-- A point of the round circle is singular at all times on its cylinder. -/
theorem circle_mem_foamSharpSet (t : ℝ) :
    (t, toSphere (FoamSphere.vec 1 0 0)) ∈
      foamSharpSet (Foam.cylinder CircleWeb.circle) fun _ => 1 / 2 := by
  rw [foamSharpSet_cylinder]
  exact ⟨trivial, Or.inl ⟨_, CircleWeb.right_mem_circle, rfl⟩⟩

variable {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁}

/-- Before the foam a data has the singular set, the marked ball and the arc of the source. -/
theorem data_before (D : CobordismData F a b) {t : ℝ} (ht : t ≤ 0) :
    {p | (t, p) ∈ foamSharpSet F D.ball.1} = sharpSet K₀ a.radius ∧
      {p | (t, p) ∈ markedTube D.ball.1} = markedBall a.radius ∧
        {p | (t, p) ∈ hopfBand D.ball.1} = hopfArc a.radius := by
  refine ⟨?_, ?_, ?_⟩
  · rw [slice_before F D.ball.1 ht, D.ball.2.2.2.1 t ht]
  · change markedBall (D.ball.1 t) = _
    rw [D.ball.2.2.2.1 t ht]
  · change hopfArc (D.ball.1 t) = _
    rw [D.ball.2.2.2.1 t ht]

/-- After the foam a data has the singular set, the marked ball and the arc of the target. -/
theorem data_after (D : CobordismData F a b) {t : ℝ} (ht : 1 ≤ t) :
    {p | (t, p) ∈ foamSharpSet F D.ball.1} = sharpSet K₁ b.radius ∧
      {p | (t, p) ∈ markedTube D.ball.1} = markedBall b.radius ∧
        {p | (t, p) ∈ hopfBand D.ball.1} = hopfArc b.radius := by
  refine ⟨?_, ?_, ?_⟩
  · rw [slice_after F D.ball.1 ht, D.ball.2.2.2.2.1 t ht]
  · change markedBall (D.ball.1 t) = _
    rw [D.ball.2.2.2.2.1 t ht]
  · change hopfArc (D.ball.1 t) = _
    rw [D.ball.2.2.2.2.1 t ht]

/-- Some size of ball always comes before and another after: the radius takes both values. -/
theorem data_radius (D : CobordismData F a b) :
    D.ball.1 0 = a.radius ∧ D.ball.1 1 = b.radius ∧ ∀ t, 0 < D.ball.1 t :=
  ⟨D.ball.2.2.2.1 0 le_rfl, D.ball.2.2.2.2.1 1 le_rfl, D.ball.2.2.1⟩

/-- No data has a ball that reaches the foam: the radius times the norm of a point is below
one. -/
theorem data_radius_mul_norm_lt (D : CobordismData F a b) {t : ℝ} {x : Space}
    (hx : (t, x) ∈ F.carrier) : D.ball.1 t * ‖x‖ < 1 := by
  by_contra h
  have h0 : x ≠ 0 := fun e => by simp [e] at h
  refine D.ball.2.2.2.2.2 t x hx ⟨SharpWebSanity.invert x, ?_,
    (SharpWebSanity.toSphere_eq_fromInfinity h0).symm⟩
  rw [Metric.mem_closedBall, dist_zero_right, SharpWebSanity.norm_invert h0,
    inv_le_iff_one_le_mul₀ (norm_pos_iff.2 h0)]
  linarith [not_lt.1 h]

/-- In the marked tube the singular set of a data is the Hopf link of each time alone. -/
theorem data_marked_singular (D : CobordismData F a b) :
    foamSharpSet F D.ball.1 ∩ markedTube D.ball.1 =
      {p | p.2 ∈ fromInfinity '' hopfLink (D.ball.1 p.1)} := by
  ext ⟨t, p⟩
  constructor
  · rintro ⟨⟨x, hx, rfl⟩ | h, hm⟩
    · exfalso
      obtain ⟨y, hy, e⟩ := hm
      have hy' := Metric.ball_subset_closedBall hy
      rcases hx with hx | ⟨h0, hx⟩ | ⟨h1, hx⟩
      · exact D.ball.2.2.2.2.2 t x hx ⟨y, hy', e⟩
      · change y ∈ Metric.closedBall 0 (D.ball.1 t) at hy'
        rw [D.ball.2.2.2.1 t h0.le] at hy'
        exact disjoint_left.1 a.ball.2.2 ⟨x, hx, rfl⟩ ⟨y, hy', e⟩
      · change y ∈ Metric.closedBall 0 (D.ball.1 t) at hy'
        rw [D.ball.2.2.2.2.1 t h1.le] at hy'
        exact disjoint_left.1 b.ball.2.2 ⟨x, hx, rfl⟩ ⟨y, hy', e⟩
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    obtain ⟨y, hy, e⟩ := h
    refine ⟨y, ?_, e⟩
    rw [mem_ball_zero_iff]
    linarith [SharpWebSanity.norm_le_of_mem_hopfLink (D.ball.2.2.1 t) hy, D.ball.2.2.1 t]

/-- The band between the circles of the link lies in the marked tube. -/
theorem band_subset_markedTube {ρ : ℝ → ℝ} (hρ : ∀ t, 0 < ρ t) :
    hopfBand ρ ⊆ markedTube ρ := fun p hp => (SharpWebSanity.marked (hρ p.1)).2 hp

/-- The middle of the segment between the two circles, here at the time `0` and size `1`, lies in
the band, as the band is the segment and not the link. -/
theorem mid_mem_hopfBand :
    ((0 : ℝ), fromInfinity (WithLp.toLp 2 ![-(1 / 4), 0, 0])) ∈ hopfBand fun _ => 1 :=
  ⟨_, ⟨rfl, rfl, by simp; norm_num, by simp; norm_num⟩, rfl⟩

/-! ### Paths of radii -/

/-- On the cylinder of the empty web a constant is a path of radii exactly when it is positive. -/
theorem isBallPath_const (r : ℝ) :
    IsBallPath (Foam.cylinder Web.empty) r r (fun _ => r) ↔ 0 < r :=
  ⟨fun h => h.2.1 0, fun h => ⟨contDiff_const, fun _ => h, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ hx => absurd hx.2 (notMem_empty _)⟩⟩

/-- The ball may grow along the foam: from radius `1` to radius `2` there is a path. -/
theorem exists_isBallPath_one_two :
    ∃ ρ, IsBallPath (Foam.cylinder Web.empty) 1 2 ρ :=
  ⟨fun t => 1 + Real.smoothTransition t, contDiff_const.add Real.smoothTransition.contDiff,
    fun t => by
      show 0 < 1 + Real.smoothTransition t
      linarith [Real.smoothTransition.nonneg t],
    fun t ht => by
      show 1 + Real.smoothTransition t = 1
      rw [Real.smoothTransition.zero_of_nonpos ht, add_zero],
    fun t ht => by
      show 1 + Real.smoothTransition t = 2
      rw [Real.smoothTransition.one_of_one_le ht]
      norm_num,
    fun _ _ hx => absurd hx.2 (notMem_empty _)⟩

/-- No smooth function looks like `c + u|u|` at a simple zero of `u`. -/
theorem not_eventually_eq_kink {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ¬ ∀ᶠ s in 𝓝 (1 / 2), f s = c + (s - 1 / 2) * |s - 1 / 2| := fun h => by
  have h2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.2 le_top)
  have hp : Tendsto (fun s : ℝ => s + 1 / 2) (𝓝 0) (𝓝 (1 / 2)) := by
    simpa using (by fun_prop : Continuous fun s : ℝ => s + 1 / 2).tendsto (0 : ℝ)
  have := GaugeAnalysis.WebsExamples.deriv_eq_zero_of_mul_abs (u := fun s => s)
    (w := fun s => f (s + 1 / 2) - c) contDiffAt_id rfl
    ((h2.comp (contDiff_id.add contDiff_const)).sub contDiff_const).contDiffAt
    ((hp.eventually h).mono fun s hs => by rw [hs]; ring_nf)
  simp at this

/-- The radius may not have a kink of second order along the foam. -/
theorem not_isBallPath_kink (ρ : ℝ → ℝ) :
    ¬ (IsBallPath (Foam.cylinder Web.empty) 1 1 ρ ∧
      ∀ᶠ s in 𝓝 (1 / 2), ρ s = 1 + (s - 1 / 2) * |s - 1 / 2|) :=
  fun h => not_eventually_eq_kink h.1.1 1 h.2

/-- On the cylinder of the round circle no path starts with a radius of `1` or more. -/
theorem not_isBallPath_circle {r : ℝ} (hr : 1 ≤ r) (ρ : ℝ → ℝ) :
    ¬ IsBallPath (Foam.cylinder CircleWeb.circle) r r ρ := by
  intro h
  have hx := CircleWeb.right_mem_circle
  have hn : ‖(FoamSphere.vec 1 0 0 : Space)‖ = 1 := by
    simp [FoamSphere.vec, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h0 : (FoamSphere.vec 1 0 0 : Space) ≠ 0 := fun e => by simp [e] at hn
  refine h.2.2.2.2 0 _ ⟨⟨le_rfl, zero_le_one⟩, hx⟩ ⟨SharpWebSanity.invert _, ?_,
    (SharpWebSanity.toSphere_eq_fromInfinity h0).symm⟩
  rw [Metric.mem_closedBall, dist_zero_right, SharpWebSanity.norm_invert h0, hn, inv_one,
    h.2.2.1 0 le_rfl]
  exact hr

/-! ### Perturbations of an end -/

section Ends

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A₃ : BifoldAtlas 3 I M S}

/-- The perturbation of the end switched on between the distances `1 / 2` and `1`, nothing added. -/
def plainEnd (A₃ : BifoldAtlas 3 I M S) (U w : Set M) : EndPerturbation A₃ U w where
  cutoff s := Real.smoothTransition (2 * s - 1)
  bump _ := 0
  auxiliary := []
  contDiff := ⟨Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const), contDiff_const⟩
  cutoff_near := ⟨1 / 2, one_half_pos, fun _ h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  bump_near _ _ := rfl
  far _ h := ⟨Real.smoothTransition.one_of_one_le (by linarith), rfl⟩

/-- The round sphere has a perturbation of its end. -/
theorem exists_endPerturbation : Nonempty (EndPerturbation sphereCharts univ univ) :=
  ⟨plainEnd sphereCharts univ univ⟩

/-- A continuous function with support in the interval from zero to one vanishes at its ends. -/
theorem eq_zero_of_support_subset {f : ℝ → ℝ} (hf : Continuous f)
    (hs : Function.support f ⊆ Icc 0 1) {s : ℝ} (h : s ≤ 0 ∨ 1 ≤ s) : f s = 0 := by
  by_contra hne
  have hm := interior_maximal hs hf.isOpen_support hne
  rw [interior_Icc] at hm
  exact h.elim (not_le.2 hm.1) (not_le.2 hm.2)

/-- The factors are exactly those of the source: on the half-line a cut-off function that is zero
near zero and one from one on, and a bump function with support in `[0, 1]`.  The auxiliary
perturbation is arbitrary. -/
theorem exists_endPerturbation_iff {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hn : ∀ s < 0, φ s = 0) (π' : Perturbation A₃ U w) :
    (∃ π : EndPerturbation A₃ U w, π.cutoff = φ ∧ π.bump = ψ ∧ π.auxiliary = π') ↔
      (∀ᶠ s in 𝓝 0, φ s = 0) ∧ (∀ s, 1 ≤ s → φ s = 1) ∧ Function.support ψ ⊆ Icc 0 1 := by
  constructor
  · rintro ⟨π, rfl, rfl, -⟩
    obtain ⟨δ, hδ, h⟩ := π.cutoff_near
    exact ⟨(eventually_lt_nhds hδ).mono fun s hs => h s hs.le, fun s hs => (π.far s hs).1,
      fun s hs => ⟨not_lt.1 fun h => hs (π.bump_near s h.le),
        not_lt.1 fun h => hs (π.far s h.le).2⟩⟩
  · rintro ⟨h0, h1, hs⟩
    obtain ⟨ε, hε, h0⟩ := Metric.eventually_nhds_iff.1 h0
    refine ⟨⟨φ, ψ, π', ⟨hφ, hψ⟩, ⟨ε / 2, half_pos hε, fun s h => ?_⟩,
      fun s h => eq_zero_of_support_subset hψ.continuous hs (.inl h),
      fun s h => ⟨h1 s h, eq_zero_of_support_subset hψ.continuous hs (.inr h)⟩⟩, rfl, rfl, rfl⟩
    rcases lt_or_ge s 0 with h' | h'
    · exact hn s h'
    · exact h0 (by rw [dist_zero_right, Real.norm_of_nonneg h']; linarith)

/-- Beside the perturbation of the end the auxiliary one may be on near the beginning. -/
theorem exists_bump_ne_zero (A₃ : BifoldAtlas 3 I M S) (U w : Set M) :
    ∃ π : EndPerturbation A₃ U w, ∃ s ∈ Icc (0 : ℝ) 1, π.bump s ≠ 0 := by
  obtain ⟨f, b, hf, hb, ⟨δ, hδ, h0⟩, h1, hs, s, hne⟩ :=
    GaugeAnalysis.WebProductCylinder.exists_cutoff_bump
  obtain ⟨π, -, rfl, -⟩ := (exists_endPerturbation_iff hf hb
    (fun s h => (h0 s (h.le.trans hδ.le)).1) ([] : Perturbation A₃ U w)).2
      ⟨(eventually_lt_nhds hδ).mono fun s h => (h0 s h.le).1, h1, fun s => hs s⟩
  exact ⟨π, s, hs s hne, hne⟩

/-- Both factors vanish at the beginning of the end. -/
theorem factors_zero (π : EndPerturbation A₃ U w) : π.cutoff 0 = 0 ∧ π.bump 0 = 0 :=
  have ⟨_, hδ, h⟩ := π.cutoff_near
  ⟨h 0 hδ.le, π.bump_near 0 le_rfl⟩

/-- The perturbation cannot be on all the way down to the compact part. -/
theorem not_exists_cutoff_one : ¬ ∃ π : EndPerturbation A₃ U w, π.cutoff = fun _ => 1 := by
  rintro ⟨π, h⟩
  have := (factors_zero π).1
  rw [h] at this
  exact one_ne_zero this

/-- The perturbation of the end cannot wait beyond the distance one to be switched on. -/
theorem not_exists_cutoff_late : ¬ ∃ π : EndPerturbation A₃ U w, π.cutoff 1 = 0 := by
  rintro ⟨π, h⟩
  rw [(π.far 1 le_rfl).1] at h
  exact one_ne_zero h

/-- Neither factor may have a kink of second order. -/
theorem not_exists_factor_kink :
    ¬ ∃ π : EndPerturbation A₃ U w,
      (∀ᶠ s in 𝓝 (1 / 2), π.cutoff s = 1 / 2 + (s - 1 / 2) * |s - 1 / 2|) ∨
        ∀ᶠ s in 𝓝 (1 / 2), π.bump s = 1 / 2 + (s - 1 / 2) * |s - 1 / 2| := by
  rintro ⟨π, h | h⟩
  · exact not_eventually_eq_kink π.contDiff.1 _ h
  · exact not_eventually_eq_kink π.contDiff.2 _ h

variable {g₃ : BifoldMetric A₃} (π₃ : Perturbation A₃ U w) {P : BifoldBundle A₃}
  (L : SpinLift P (U \ (S ∪ w)))

/-- Up to the beginning of the end there is no perturbation term. -/
theorem term_near (π : EndPerturbation A₃ U w) :
    ∀ s ≤ 0, ∀ (B b : FrameOneForm A₃) i x μ,
      π.term g₃ π₃ L s B i x μ = 0 ∧ π.termDeriv g₃ π₃ L s B b i x μ = 0 := by
  obtain ⟨δ, hδ, h⟩ := π.cutoff_near
  intro s hs B b i x μ
  simp [EndPerturbation.term, EndPerturbation.termDeriv, h s (hs.trans hδ.le), π.bump_near s hs,
    zero_smul_end]

/-- Far out the term and its derivative are those of the perturbation of the end. -/
theorem term_far (π : EndPerturbation A₃ U w) :
    ∀ s, 1 ≤ s → ∀ (B b : FrameOneForm A₃) i x μ,
      π.term g₃ π₃ L s B i x μ = π₃.gradient g₃ L B i x μ ∧
        π.termDeriv g₃ π₃ L s B b i x μ = π₃.gradientDeriv g₃ L B b i x μ := by
  intro s hs B b i x μ
  obtain ⟨h1, h2⟩ := π.far s hs
  simp [EndPerturbation.term, EndPerturbation.termDeriv, h1, h2, zero_smul_end]

/-! ### Product ends -/

variable {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
  {g : BifoldMetric A} {T : Set ℝ}

/-- The round cylinder is an end over all times, over those before `0` and those after `1`. -/
def sphereEnd (o : Option Bool) :
    ProductEnd (cylinderMetric ∅ signGroup_empty_eq (by simp)) sphereMetric (window o) where
  index c := (c, o)
  axes_index _ := rfl
  domain_index _ := rfl
  chart_index c t _ x _ := by
    change ((timeCons t x) 0, signedPoint (standardSigns c) (spaceProj (timeCons t x))) = _
    rw [show spaceProj (timeCons t x) = x from coord_ext fun _ => rfl]
    rfl
  gram_index c t _ x _ := by
    change blockOne (roundGram (spaceProj (timeCons t x))) = _
    rw [show spaceProj (timeCons t x) = x from coord_ext fun _ => rfl]
    rfl

/-- Product ends exist on both sides. -/
theorem exists_productEnd :
    Nonempty (ProductEnd (cylinderMetric ∅ signGroup_empty_eq (by simp)) sphereMetric (Iio 0)) ∧
      Nonempty (ProductEnd (cylinderMetric ∅ signGroup_empty_eq (by simp)) sphereMetric (Ioi 1)) :=
  ⟨⟨sphereEnd (some false)⟩, ⟨sphereEnd (some true)⟩⟩

/-- No sign change moves time on an end. -/
theorem time_notMem_axes (e : ProductEnd g g₃ T) (i : A₃.Index) : 0 ∉ A.axes (e.index i) := by
  rw [e.axes_index, Finset.mem_map]
  rintro ⟨k, -, hk⟩
  exact Fin.succ_ne_zero k hk

/-- The product charts cover the end. -/
theorem productEnd_covers (e : ProductEnd g g₃ T) {t : ℝ} (ht : t ∈ T) (p : M) :
    ∃ i x, x ∈ A₃.domain i ∧ timeCons t x ∈ A.domain (e.index i) ∧
      A.chart (e.index i) (timeCons t x) = (t, p) := by
  obtain ⟨i, x, hx, rfl⟩ := A₃.exists_chart p
  refine ⟨i, x, hx, ?_, e.chart_index i t ht x hx⟩
  rw [e.domain_index i]
  exact ⟨ht, hx⟩

/-- Over a free point of the slice the end is free, and over a singular one it is singular. -/
theorem isFree_timeCons_iff (S' : Finset (Fin 3)) (t : ℝ) (x : Coord 3) :
    IsFree (S'.map (Fin.succEmb 3)) (timeCons t x) ↔ IsFree S' x := by
  constructor
  · intro h s hs hx
    have hs' : Fin.cons 1 s ∈ signGroup (S'.map (Fin.succEmb 3)) := by
      refine ⟨fun k hk => ?_, ?_⟩
      · cases k using Fin.cases with
        | zero => rfl
        | succ j =>
          rw [Fin.cons_succ]
          exact hs.1 j fun hj => hk (Finset.mem_map_of_mem _ hj)
      · rw [Fin.prod_univ_succ]
        simpa using hs.2
    have := h _ hs' (coord_ext fun k => by
      cases k using Fin.cases with
      | zero => simp [signAct, timeCons]
      | succ j =>
        have := congrArg (fun y : Coord 3 => y j) hx
        simpa [signAct, timeCons] using this)
    funext j
    simpa using congrFun this j.succ
  · intro h s hs hx
    have h0 : s 0 = 1 := hs.1 0 fun h0 => by
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1 h0
      exact Fin.succ_ne_zero j hj
    have hs' : (fun j : Fin 3 => s j.succ) ∈ signGroup S' := by
      refine ⟨fun j hj => hs.1 _ fun hm => hj ?_, ?_⟩
      · obtain ⟨l, hl, e⟩ := Finset.mem_map.1 hm
        exact Fin.succ_injective _ e ▸ hl
      · have := hs.2
        rwa [Fin.prod_univ_succ, h0, one_mul] at this
    have := h _ hs' (coord_ext fun j => by
      have := congrArg (fun y : Coord 4 => y j.succ) hx
      simpa [signAct, timeCons] using this)
    funext k
    cases k using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun this j

/-- On an end the singular set is that of the slice. -/
theorem productEnd_singular (e : ProductEnd g g₃ T) {t : ℝ} (ht : t ∈ T) (p : M) :
    (t, p) ∈ S₄ ↔ p ∈ S := by
  obtain ⟨i, x, hx, hm, hc⟩ := productEnd_covers e ht p
  have hp : A₃.chart i x = p := congrArg Prod.snd ((e.chart_index i t ht x hx).symm.trans hc)
  rw [← hc, A.chart_mem_iff _ _ hm, e.axes_index i, isFree_timeCons_iff, ← hp,
    A₃.chart_mem_iff i x hx]

/-- With time among the axes the cylinder is no end. -/
theorem isEmpty_productEnd_timeAxis (h : ∀ s ∈ signGroup ({0} : Finset (Fin 4)), s = 1) :
    IsEmpty (ProductEnd (cylinderMetric {0} h (by simp)) sphereMetric (Iio 0)) :=
  ⟨fun e => time_notMem_axes e true (Finset.mem_singleton_self 0)⟩

/-- On an end time has unit length and is orthogonal to space. -/
theorem productEnd_gram (e : ProductEnd g g₃ T) (i : A₃.Index) {t : ℝ} (ht : t ∈ T)
    {x : Coord 3} (hx : x ∈ A₃.domain i) :
    g.gram (e.index i) (timeCons t x) 0 0 = 1 ∧
      (∀ k : Fin 3, g.gram (e.index i) (timeCons t x) 0 k.succ = 0) ∧
        (g.gram (e.index i) (timeCons t x)).det = (g₃.gram i x).det := by
  rw [e.gram_index i t ht x hx]
  exact ⟨rfl, fun k => rfl, det_blockOne _⟩

/-! ### The self-dual part -/

/-- Where the metric is a product, the time-space components of the star of an alternating form
are those of the star of the 3-dimensional part. -/
theorem starFour_product (β : FrameTwoForm A) (i : A.Index) (z : Coord 4)
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hg : g.gram i z = productGram G)
    (hβ : ∀ μ ν, β i z ν μ = -β i z μ ν) (μ : Fin 3) :
    starFour g β i z 0 μ.succ =
      (Real.sqrt G.det)⁻¹ • ∑ k, G μ k • β i z (k + 1).succ (k + 2).succ := by
  have hdet : (productGram G).det = G.det := det_blockOne G
  simp only [starFour, hg, hdet]
  simp only [Fin.sum_univ_succ (n := 3), productGram, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
    Pi.zero_apply, Finset.sum_const_zero, det_arrangement, zero_mul, mul_zero, zero_smul_end,
    add_zero, one_mul, zero_add]
  norm_num [arrangementSign, Fin.sum_univ_three, hβ (3 : Fin 4) 2, hβ (1 : Fin 4) 3,
    hβ (2 : Fin 4) 1,
    smul_add, smul_smul, show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
    show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl,
    show Fin.succ (2 : Fin 3) = 3 from rfl]
  module

/-- The self-dual part of a plane form: `(c + e / 2) / 2` on `dx₀ ∧ dx₁`, twice as much on
`dx₂ ∧ dx₃`, as these are `2` and `4` times unit forms. -/
theorem selfDualPart_planeForm (c e : ℝ) :
    selfDualPart roundCylinder (planeForm c e) midIndex midPoint 0 1 =
        ((c + e / 2) / 2) • generator ∧
      selfDualPart roundCylinder (planeForm c e) midIndex midPoint 2 3 =
        (c + e / 2) • generator := by
  have hs : Real.sqrt (64 : ℝ) = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd : (Matrix.diagonal ![1, 4, 4, (4 : ℝ)]).det = 64 := by
    simp [Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num
  simp only [selfDualPart, starFour, gram_mid, hd, hs, det_arrangement]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, ite_smul, zero_smul_end,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  constructor <;>
    norm_num [Fin.sum_univ_four, planeForm, arrangementSign, smul_smul, mid_entries.1,
      mid_entries.2,
      fin_four_ne,
      zero_smul_end, smul_zero_end] <;>
    module

/-- An anti-self-dual form has no self-dual part; a self-dual one is its own. -/
theorem selfDualPart_eigen :
    selfDualPart roundCylinder (planeForm 1 (-2)) midIndex midPoint 0 1 = 0 ∧
      selfDualPart roundCylinder (planeForm 1 (-2)) midIndex midPoint 2 3 = 0 ∧
      selfDualPart roundCylinder (planeForm 1 2) midIndex midPoint 0 1 =
        planeForm 1 2 midIndex midPoint 0 1 ∧
      selfDualPart roundCylinder (planeForm 1 2) midIndex midPoint 2 3 =
        planeForm 1 2 midIndex midPoint 2 3 := by
  obtain ⟨h1, h2⟩ := selfDualPart_planeForm 1 (-2)
  obtain ⟨h3, h4⟩ := selfDualPart_planeForm 1 2
  refine ⟨by rw [h1]; norm_num [zero_smul_end], by rw [h2]; norm_num [zero_smul_end],
    by rw [h3]; simp [planeForm], by rw [h4]; simp [planeForm]; module⟩

/-- The self-dual part is a projection, for every metric. -/
theorem selfDualPart_selfDualPart {β : FrameTwoForm A} {i : A.Index} {x : Coord 4}
    (hx : x ∈ A.domain i) (hβ : ∀ μ ν, β i x ν μ = -β i x μ ν) (μ ν : Fin 4) :
    selfDualPart g (selfDualPart g β) i x μ ν = selfDualPart g β i x μ ν := by
  have h := starFour_selfDualPart g hx hβ μ ν
  rw [selfDualPart, h]
  module

/-- In charts of an oriented Riemannian manifold it is the self-dual part `Manifold.selfDualPart`
of a 2-form, by components in the coordinate vectors `e`. -/
theorem selfDualPart_eq_manifold [FiniteDimensional ℝ E] [IsManifold I ∞ M] (g : BifoldMetric A)
    (G : Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod I) ∞ (ℝ × E)
      (fun p : ℝ × M => TangentSpace (𝓘(ℝ, ℝ).prod I) p))
    (o : Manifold.Orientation (𝓘(ℝ, ℝ).prod I) (ℝ × M)) {i : A.Index} {x : Coord 4}
    (ho : (Manifold.Orientation.euclidean 4).PreservesAt o (A.chart i) x)
    {e : Fin 4 → TangentSpace (𝓘(ℝ, ℝ).prod I) (A.chart i x)}
    (he : ∀ μ, e μ = mfderiv (𝓡 4) (𝓘(ℝ, ℝ).prod I) (A.chart i) x (EuclideanSpace.single μ 1))
    (hg : ∀ μ ν, g.gram i x μ ν = G.inner (A.chart i x) (e μ) (e ν))
    (a : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p [⋀^Fin 2]→L[ℝ] End3)
    {β : FrameTwoForm A} (hβ : ∀ μ ν, β i x μ ν = a (A.chart i x) ![e μ, e ν]) (μ ν : Fin 4) :
    selfDualPart g β i x μ ν = Manifold.selfDualPart G o a (A.chart i x) ![e μ, e ν] :=
  InstantonWeb.selfDualPart_eq_manifold g G o ho he hg a hβ μ ν

/-! ### Limits on an end -/

/-- Agreement within each chart does not make a limit: the changes of frames between two charts
must be those of the limit too. -/
theorem exists_not_isAsymptotic_frames :
    ∃ (c : MarkedConnection (cylinderAtlas ∅ signGroup_empty_eq (by simp))
        (∅ : Set (ℝ × Sphere3)) ∅)
      (α : MarkedConnection sphereCharts (∅ : Set Sphere3) ∅),
      (∀ i x y, sphereCharts.IsRegularPoint i x → sphereCharts.IsRegularPoint i y →
        sphereCharts.chart i x = sphereCharts.chart i y → ∀ t ∈ Iio (0 : ℝ),
          c.bundle.transition ((sphereEnd (some false)).index i) ((sphereEnd (some false)).index i)
              (timeCons t x) (timeCons t y) = α.bundle.transition i i x y) ∧
        α.spin.pieces = ∅ ∧
        IsExpSmall (Iic (-1)) (fun t => (sphereEnd (some false)).oneFormPath c.form t -
          ((0 : FrameZeroForm sphereCharts), α.form)) ∧
        ¬ (sphereEnd (some false)).IsAsymptotic c α (Iic (-1)) :=
  GaugeAnalysis.WebsExamples.exists_not_isAsymptotic_frames

/-- A part of space at the times before `0`. -/
def past (V : Set (Coord 3)) : Set (Coord 4) := {z | z 0 ∈ Iio (0 : ℝ) ∧ spacePart z ∈ V}

/-- The pieces of the marking of a limit must be pieces on the end. -/
theorem exists_not_isAsymptotic_pieces :
    ∃ (c : MarkedConnection (cylinderAtlas ∅ signGroup_empty_eq (by simp))
        (univ : Set (ℝ × Sphere3)) ∅)
      (α : MarkedConnection sphereCharts (univ : Set Sphere3) ∅),
      ¬ (sphereEnd (some false)).IsAsymptotic c α (Iic (-1)) ∧
        (∀ i j x y, ∀ t < (0 : ℝ),
          c.bundle.transition ((sphereEnd (some false)).index i) ((sphereEnd (some false)).index j)
              (timeCons t x) (timeCons t y) = α.bundle.transition i j x y) ∧
        (∀ p q x y, ∀ t < (0 : ℝ),
          c.spin.lift ((sphereEnd (some false)).index p.1, past p.2)
              ((sphereEnd (some false)).index q.1, past q.2) (timeCons t x) (timeCons t y) =
            α.spin.lift p q x y) ∧
        IsExpSmall (Iic (-1)) (fun t => (sphereEnd (some false)).oneFormPath c.form t -
          ((0 : FrameZeroForm sphereCharts), α.form)) :=
  let ⟨c, α, h, hl, he, hn⟩ := GaugeAnalysis.WebsExamples.exists_not_isAsymptotic_pieces
  ⟨c, α, hn, h, hl, he⟩

/-! ### The equations on an end -/

/-- Space put at time `0`, as a linear map. -/
def spaceIncl : Coord 3 →L[ℝ] Coord 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => timeCons 0 x
      map_add' := fun x y => coord_ext fun k => by cases k using Fin.cases <;> simp [timeCons]
      map_smul' := fun c x => coord_ext fun k => by cases k using Fin.cases <;> simp [timeCons] }

theorem pderiv_space {f : Coord 4 → End3} {t : ℝ} {x : Coord 3}
    (hf : DifferentiableAt ℝ f (timeCons t x)) (μ : Fin 3) :
    pderiv μ.succ f (timeCons t x) = pderiv μ (fun y => f (timeCons t y)) x := by
  have e : ∀ y, timeCons t y = timeCons t 0 + spaceIncl y := fun y => coord_ext fun k => by
    cases k using Fin.cases <;> simp [timeCons, spaceIncl]
  have h : HasFDerivAt (fun y => timeCons t y) spaceIncl x := by
    rw [funext e]
    exact spaceIncl.hasFDerivAt.const_add _
  have h' := hf.hasFDerivAt.comp x h
  rw [pderiv, pderiv]
  erw [h'.fderiv]
  refine congrArg (fderiv ℝ f (timeCons t x)) (coord_ext fun k => ?_)
  cases k using Fin.cases <;> simp [timeCons, spaceIncl, Fin.succ_inj]

theorem pderiv_time {f : Coord 4 → End3} {t : ℝ} {x : Coord 3}
    (hf : DifferentiableAt ℝ f (timeCons t x)) :
    pderiv 0 f (timeCons t x) = deriv (fun s => f (timeCons s x)) t := by
  have e : ∀ s, timeCons s x = timeCons 0 x + s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) :=
    fun s => coord_ext fun k => by cases k using Fin.cases <;> simp [timeCons, Fin.succ_ne_zero]
  have h : HasDerivAt (fun s => timeCons s x) (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) t := by
    simpa [funext e] using
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).const_add
        (timeCons 0 x)
  exact (hf.hasFDerivAt.comp_hasDerivAt t h).deriv.symm

variable {U₄ w₄ : Set (ℝ × M)} (e : ProductEnd g g₃ T) (c : MarkedConnection A U₄ w₄)
  {i : A₃.Index} {t : ℝ} (ht : t ∈ T) {x : Coord 3} (hx : x ∈ A₃.domain i)

theorem mem_domain_index {i : A₃.Index} {t : ℝ} (ht : t ∈ T) {x : Coord 3}
    (hx : x ∈ A₃.domain i) : timeCons t x ∈ A.domain (e.index i) := by
  rw [e.domain_index]
  exact ⟨ht, by rwa [show spacePart (timeCons t x) = x from coord_ext fun _ => rfl]⟩

include ht hx in
theorem differentiableAt_form (ν : Fin 4) :
    DifferentiableAt ℝ (fun z => c.form (e.index i) z ν) (timeCons t x) :=
  ((c.isConnection.1 (e.index i) ν).contDiffAt
    ((A.isOpen_domain _).mem_nhds (mem_domain_index e ht hx))).differentiableAt (by simp)

include ht hx in
/-- The spatial components of the curvature are the curvature of the slice. -/
theorem curvature_slice (μ ν : Fin 3) :
    curvature c.form (e.index i) (timeCons t x) μ.succ ν.succ =
      curvature (e.slice c.form t) i x μ ν := by
  simp only [curvature, pderiv_space (differentiableAt_form e c ht hx _)]
  rfl

include ht hx in
/-- Twice the self-dual part of the curvature on an end is `F(∂ₜ, ·) + *F`. -/
theorem two_selfDualPart_curvature (μ : Fin 3) :
    (2 : ℝ) • selfDualPart g (curvature c.form) (e.index i) (timeCons t x) 0 μ.succ =
      curvature c.form (e.index i) (timeCons t x) 0 μ.succ +
        starTwo g₃ (curvature (e.slice c.form t)) i x μ := by
  have hβ : ∀ α β : Fin 4, curvature c.form (e.index i) (timeCons t x) β α =
      -curvature c.form (e.index i) (timeCons t x) α β := fun α β => by
    simp only [curvature]
    abel
  simp only [selfDualPart, starFour_product (g := g) _ _ _ (e.gram_index i t ht x hx) hβ, starTwo,
    curvature_slice e c ht hx, smul_smul]
  norm_num

include ht hx in
/-- In temporal gauge the time-space curvature is the velocity of the slices. -/
theorem curvature_temporal
    (hgauge : ∀ z ∈ A.domain (e.index i), c.form (e.index i) z 0 = 0) (μ : Fin 3) :
    curvature c.form (e.index i) (timeCons t x) 0 μ.succ =
      deriv (fun s => e.slice c.form s i x μ) t := by
  have h0 : pderiv μ.succ (fun z => c.form (e.index i) z 0) (timeCons t x) = 0 := by
    have ev : (fun z => c.form (e.index i) z 0) =ᶠ[𝓝 (timeCons t x)] fun _ => (0 : End3) := by
      filter_upwards [(A.isOpen_domain _).mem_nhds (mem_domain_index e ht hx)] with z hz using
        hgauge z hz
    simp [pderiv, ev.fderiv_eq]
  simp only [curvature, h0, hgauge _ (mem_domain_index e ht hx), sub_zero,
    pderiv_time (differentiableAt_form e c ht hx _), zero_mul, mul_zero, add_zero]
  rfl

include ht hx in
/-- Twice the self-dual part of the derivative of a 1-form on an end is its time component and the
star of that of the slice. -/
theorem two_selfDualPart_covCurl {u : FrameOneForm A} (hu : c.bundle.IsOneForm u) (μ : Fin 3) :
    (2 : ℝ) • selfDualPart g (covCurl c.form u) (e.index i) (timeCons t x) 0 μ.succ =
      covCurl c.form u (e.index i) (timeCons t x) 0 μ.succ +
        starTwo g₃ (covCurl (e.slice c.form t) (e.slice u t)) i x μ := by
  have hβ : ∀ α β : Fin 4, covCurl c.form u (e.index i) (timeCons t x) β α =
      -covCurl c.form u (e.index i) (timeCons t x) α β := fun α β => by
    simp only [covCurl]
    abel
  have hd : ∀ ν, DifferentiableAt ℝ (fun z => u (e.index i) z ν) (timeCons t x) := fun ν =>
    ((hu.1 (e.index i) ν).contDiffAt
      ((A.isOpen_domain _).mem_nhds (mem_domain_index e ht hx))).differentiableAt (by simp)
  have hs : ∀ a b : Fin 3, covCurl c.form u (e.index i) (timeCons t x) a.succ b.succ =
      covCurl (e.slice c.form t) (e.slice u t) i x a b := fun a b => by
    simp only [covCurl, pderiv_space (hd _)]
    rfl
  simp only [selfDualPart, starFour_product (g := g) _ _ _ (e.gram_index i t ht x hx) hβ, starTwo,
    hs, smul_smul]
  norm_num

include ht hx in
/-- From the distance one on, the linearised equation of an end is in temporal gauge that of the
trajectories: the derivative of the perturbation is part of it. -/
theorem solvesLinearized_far {α : MarkedConnection A₃ U w} {η : EndPerturbation A₃ U w}
    {dist : ℝ → ℝ} {u : FrameOneForm A} {v : FrameTwoForm A} (hu : c.bundle.IsOneForm u)
    (h : e.SolvesLinearized π₃ η dist c α u v) (hd : 1 ≤ dist t)
    (h0 : ∀ z ∈ A.domain (e.index i), c.form (e.index i) z 0 = 0 ∧ u (e.index i) z 0 = 0)
    (μ : Fin 3) :
    (linearizedOperator g₃ π₃ α.spin (e.slice c.form) (fun s => (0, e.slice u s)) t).2 i x μ =
      (2 : ℝ) • v (e.index i) (timeCons t x) 0 μ.succ := by
  have hz := mem_domain_index e ht hx
  have hu0 : pderiv μ.succ (fun z => u (e.index i) z 0) (timeCons t x) = 0 := by
    have ev : (fun z => u (e.index i) z 0) =ᶠ[𝓝 (timeCons t x)] fun _ => (0 : End3) := by
      filter_upwards [(A.isOpen_domain _).mem_nhds hz] with z hz using (h0 z hz).2
    simp [pderiv, ev.fderiv_eq]
  have hut : pderiv 0 (fun z => u (e.index i) z μ.succ) (timeCons t x) =
      deriv (fun s => e.slice u s i x μ) t :=
    pderiv_time (((hu.1 (e.index i) μ.succ).contDiffAt
      ((A.isOpen_domain _).mem_nhds hz)).differentiableAt (by simp))
  have hcov : covDeriv (e.slice c.form t) (0 : FrameZeroForm A₃) i x μ = 0 := by
    simp [covDeriv, pderiv]
  have he := h i t ht x hx μ
  rw [(term_far π₃ α.spin η (dist t) hd (e.slice c.form t) (e.slice u t) i x μ).2, covCurl, hu0,
    hut, (h0 _ hz).1, (h0 _ hz).2] at he
  rw [← he]
  change deriv (fun s => e.slice u s i x μ) t + (starTwo g₃ _ i x μ + _ -
    covDeriv (e.slice c.form t) (0 : FrameZeroForm A₃) i x μ) = _
  rw [hcov]
  simp [add_assoc]

end Ends

open FlatModel GaugeAnalysis.CylinderExamples GaugeAnalysis.GradientExamples in
/-- Inside the collar the derivative of the term sees the auxiliary perturbation. -/
theorem exists_termDeriv_ne_zero :
    ∃ (η : EndPerturbation (smoothAtlas 3) univ axis) (s : ℝ),
      η.termDeriv (scaledMetric 1 one_ne_zero) [] twistedLift s (windingConnection 0)
          (windingConnection 1) () (pt 0 2 0) 2 =
        deriv (fun t : ℝ => η.term (scaledMetric 1 one_ne_zero) [] twistedLift s
          (windingConnection 0 + t • windingConnection 1) () (pt 0 2 0) 2) 0 ∧
      η.termDeriv (scaledMetric 1 one_ne_zero) [] twistedLift s (windingConnection 0)
          (windingConnection 1) () (pt 0 2 0) 2 ≠ 0 :=
  GaugeAnalysis.WebsExamples.exists_termDeriv_ne_zero

/-! ### Instantons, regularity and the index -/

section Cobordisms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {A₃ : BifoldAtlas 3 I M S} {A₃' : BifoldAtlas 3 I M S'}
  {g₀ : BifoldMetric A₃} {π₀ : Perturbation A₃ U w} {g₁ : BifoldMetric A₃'}
  {π₁ : Perturbation A₃' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄) {T : X.Triple}

/-- From the distance one behind its collar on an instanton in temporal gauge is a downward gradient
line of the source. -/
theorem isInstanton_flow_left (h : X.IsInstanton T)
    (h0 : ∀ i, ∀ z ∈ X.atlas.domain (X.left.index i), T.1.form (X.left.index i) z 0 = 0) :
    ∀ i, ∀ t, X.leftCollar + 1 ≤ -t → ∀ x ∈ A₃.domain i, ∀ μ,
      deriv (fun s => X.left.slice T.1.form s i x μ) t +
        vectorField g₀ π₀ T.2.1.spin (X.left.slice T.1.form t) i x μ = 0 := by
  intro i t hd x hx μ
  have ht : t ∈ Iio (0 : ℝ) := mem_Iio.2 (by linarith [X.collar_pos.1])
  have he := h.2.2.2.2.2.1 i t ht x hx μ
  rw [curvature_temporal X.left T.1 ht hx (h0 i), (term_far π₀ T.2.1.spin X.leftPerturbation
    (-t - X.leftCollar) (by linarith) (X.left.slice T.1.form t) 0 i x μ).1] at he
  simpa [vectorField, add_assoc] using he

/-- So it is one of the target from the distance one beyond the other collar on. -/
theorem isInstanton_flow_right (h : X.IsInstanton T)
    (h0 : ∀ i, ∀ z ∈ X.atlas.domain (X.right.index i), T.1.form (X.right.index i) z 0 = 0) :
    ∀ i, ∀ t, X.rightCollar + 1 ≤ t - 1 → ∀ x ∈ A₃'.domain i, ∀ μ,
      deriv (fun s => X.right.slice T.1.form s i x μ) t +
        vectorField g₁ π₁ T.2.2.spin (X.right.slice T.1.form t) i x μ = 0 := by
  intro i t hd x hx μ
  have ht : t ∈ Ioi (1 : ℝ) := mem_Ioi.2 (by linarith [X.collar_pos.2])
  have he := h.2.2.2.2.2.2 i t ht x hx μ
  rw [curvature_temporal X.right T.1 ht hx (h0 i), (term_far π₁ T.2.2.spin X.rightPerturbation
    (t - 1 - X.rightCollar) (by linarith) (X.right.slice T.1.form t) 0 i x μ).1] at he
  simpa [vectorField, add_assoc] using he

/-- On both ends the perturbations begin at a distance from the compact part. -/
theorem exists_unperturbed_collar :
    ∃ ε > 0, ∀ s < ε,
      (X.leftPerturbation.cutoff (s - X.leftCollar) = 0 ∧
        X.leftPerturbation.bump (s - X.leftCollar) = 0) ∧
      X.rightPerturbation.cutoff (s - X.rightCollar) = 0 ∧
        X.rightPerturbation.bump (s - X.rightCollar) = 0 := by
  obtain ⟨δ, hδ, hl⟩ := X.leftPerturbation.cutoff_near
  obtain ⟨δ', hδ', hr⟩ := X.rightPerturbation.cutoff_near
  refine ⟨min X.leftCollar X.rightCollar, lt_min X.collar_pos.1 X.collar_pos.2, fun s hs => ?_⟩
  have h := lt_min_iff.1 hs
  exact ⟨⟨hl _ (by linarith), X.leftPerturbation.bump_near _ (by linarith)⟩,
    hr _ (by linarith), X.rightPerturbation.bump_near _ (by linarith)⟩

/-- On the product collar before the foam an instanton is anti-self-dual, as it is over the foam. -/
theorem isInstanton_antiSelfDual_left (h : X.IsInstanton T) (i : A₃.Index) :
    ∀ t ∈ Ico (-X.leftCollar) 0, ∀ x ∈ A₃.domain i, ∀ μ : Fin 3,
      selfDualPart X.metric (curvature T.1.form) (X.left.index i) (timeCons t x) 0 μ.succ = 0 :=
  fun t ht x hx μ => by
    have he := h.2.2.2.2.2.1 i t ht.2 x hx μ
    rw [(term_near π₀ T.2.1.spin X.leftPerturbation _ (by linarith [ht.1]) _ 0 i x μ).1, add_zero,
      ← two_selfDualPart_curvature X.left T.1 ht.2 hx] at he
    exact (smul_eq_zero.1 he).resolve_left two_ne_zero

/-- On the product collar before the foam the linearised equation is the one over the foam: the
right side is the self-dual part of the derivative. -/
theorem solvesLinearized_near_left {u : FrameOneForm X.atlas}
    {v : FrameZeroForm X.atlas × FrameTwoForm X.atlas} (hu : T.1.bundle.IsOneForm u)
    (h : X.SolvesLinearized T u v) :
    ∀ i, ∀ t ∈ Ico (-X.leftCollar) 0, ∀ x ∈ A₃.domain i, ∀ μ : Fin 3,
      selfDualPart X.metric (covCurl T.1.form u) (X.left.index i) (timeCons t x) 0 μ.succ =
        v.2 (X.left.index i) (timeCons t x) 0 μ.succ := by
  intro i t ht x hx μ
  have he := h.2.2.1 i t ht.2 x hx μ
  rw [(term_near π₀ T.2.1.spin X.leftPerturbation _ (by linarith [ht.1]) _ _ i x μ).2, add_zero,
    ← two_selfDualPart_covCurl X.left T.1 ht.2 hx hu] at he
  exact smul_right_injective End3 (two_ne_zero (α := ℝ)) he

/-- So it is on the product collar after the foam. -/
theorem solvesLinearized_after {u : FrameOneForm X.atlas}
    {v : FrameZeroForm X.atlas × FrameTwoForm X.atlas} (hu : T.1.bundle.IsOneForm u)
    (h : X.SolvesLinearized T u v) :
    ∀ i, ∀ t ∈ Ioc 1 (1 + X.rightCollar), ∀ y ∈ A₃'.domain i, ∀ ν : Fin 3,
      selfDualPart X.metric (covCurl T.1.form u) (X.right.index i) (timeCons t y) 0 ν.succ =
        v.2 (X.right.index i) (timeCons t y) 0 ν.succ := by
  intro i t ht y hy ν
  have he := h.2.2.2 i t ht.1 y hy ν
  rw [(term_near π₁ T.2.2.spin X.rightPerturbation _ (by linarith [ht.2]) _ _ i y ν).2, add_zero,
    ← two_selfDualPart_covCurl X.right T.1 ht.1 hy hu] at he
  exact smul_right_injective End3 (two_ne_zero (α := ℝ)) he

/-- On the product collar after the foam an instanton is anti-self-dual too. -/
theorem isInstanton_after (h : X.IsInstanton T) (i : A₃'.Index) :
    ∀ t ∈ Ioc 1 (1 + X.rightCollar), ∀ y ∈ A₃'.domain i, ∀ ν : Fin 3,
      selfDualPart X.metric (curvature T.1.form) (X.right.index i) (timeCons t y) 0 ν.succ = 0 :=
  fun t ht y hy ν => by
    have he := h.2.2.2.2.2.2 i t ht.1 y hy ν
    rw [(term_near π₁ T.2.2.spin X.rightPerturbation _ (by linarith [ht.2]) _ 0 i y ν).1, add_zero,
      ← two_selfDualPart_curvature X.right T.1 ht.1 hy] at he
    exact (smul_eq_zero.1 he).resolve_left two_ne_zero

/-- The covariant curl of zero vanishes. -/
theorem covCurl_zero_form {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} (B : FrameOneForm A) (i : A.Index)
    (x : Coord n) (μ ν : Fin n) : covCurl B 0 i x μ ν = 0 := by
  simp [covCurl, pderiv]

/-- The derivative of a gradient in the direction zero vanishes. -/
theorem gradientDeriv_zero_dir {S'' U'' w'' : Set M} {A' : BifoldAtlas 3 I M S''}
    (π : Perturbation A' U'' w'') (g : BifoldMetric A') {P : BifoldBundle A'}
    (L : SpinLift P (U'' \ (S'' ∪ w''))) (B : FrameOneForm A') (i : A'.Index) (x : Coord 3)
    (μ : Fin 3) : π.gradientDeriv g L B 0 i x μ = 0 := by
  have e : ∀ s : ℝ, B + s • (0 : FrameOneForm A') = B := fun s => by
    funext j y ν
    show B j y ν + s • (0 : End3) = B j y ν
    rw [smul_zero_end, add_zero]
  simp only [Perturbation.gradientDeriv, e]
  exact deriv_const _ _

/-- The zero variation solves the homogeneous linearised equation. -/
theorem solvesLinearized_zero : X.SolvesLinearized T 0 0 := by
  refine ⟨fun i z _ => ?_, fun i z _ _ μ ν => ?_, fun i t _ x _ μ => ?_, fun i t _ x _ μ => ?_⟩
  · have hr : ∀ ν, raised X.metric (0 : FrameOneForm X.atlas) i ν = fun _ => (0 : End3) := fun ν =>
      funext fun y => by simp [raised, smul_zero_end]
    simp [covAdjoint, hr, pderiv]
  · simp [selfDualPart, starFour, covCurl_zero_form, smul_zero_end]
  · have hs : X.left.slice (0 : FrameOneForm X.atlas) t = 0 := rfl
    simp [hs, covCurl_zero_form, starTwo, EndPerturbation.termDeriv, gradientDeriv_zero_dir,
      smul_zero_end]
  · have hs : X.right.slice (0 : FrameOneForm X.atlas) t = 0 := rfl
    simp [hs, covCurl_zero_form, starTwo, EndPerturbation.termDeriv, gradientDeriv_zero_dir,
      smul_zero_end]

/-- The zero variation is admissible. -/
theorem zero_mem_variations : (0 : FrameOneForm X.atlas) ∈ X.variations T := by
  have hz : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
      [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S} (T' : Set ℝ),
      IsExpSmall T' (fun _ => (0 : FramePair A)) := fun T' => by
    refine ⟨1, one_pos, fun i C _ _ k => ⟨0, fun t _ x _ => ?_⟩⟩
    simp
  refine ⟨⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => ?_, ?_⟩, hz _, hz _⟩
  · show star (0 : End3) = -0
    rw [star_zero_end, neg_zero]
  · intro i j V ψ _ r _ _ μ
    simp [smul_zero_end]

/-- A regular instanton has as index the dimension of its kernel, which is not negative. -/
theorem hasIndex_nonneg {d : ℤ} (hr : X.IsRegular T) (hd : X.HasIndex T d) : 0 ≤ d := by
  obtain ⟨-, k, m, u, z, rfl, -, -, -, hz, huniq⟩ := hd
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  exfalso
  obtain ⟨c, -, huc⟩ := huniq (z ⟨0, hm⟩) (hz _)
  obtain ⟨r, hr1, hr2⟩ := hr _ (hz ⟨0, hm⟩)
  have s0 : ∀ j, (0 : Fin m → ℝ) j • z j = 0 := fun j =>
    Prod.ext (funext fun i => funext fun x => zero_smul_end _)
      (funext fun i => funext fun x => funext fun μ => funext fun ν => zero_smul_end _)
  have s1 : ∀ j, j ≠ (⟨0, hm⟩ : Fin m) →
      (Pi.single ⟨0, hm⟩ (1 : ℝ) : Fin m → ℝ) j • z j = 0 := fun j hj => by
    rw [Pi.single_eq_of_ne hj]
    exact s0 j
  have e1' : (Pi.single ⟨0, hm⟩ (1 : ℝ) : Fin m → ℝ) ⟨0, hm⟩ • z ⟨0, hm⟩ = z ⟨0, hm⟩ := by
    rw [Pi.single_eq_same]
    exact Prod.ext (funext fun i => funext fun x => one_smul ℝ _)
      (funext fun i => funext fun x => funext fun μ => funext fun ν => one_smul ℝ _)
  have e0 := huc 0 ⟨r, hr1, by
    rwa [Finset.sum_eq_zero fun j _ => s0 j, sub_zero]⟩
  have e1 := huc (Pi.single ⟨0, hm⟩ (1 : ℝ)) ⟨0, zero_mem_variations X, by
    rw [Finset.sum_eq_single ⟨0, hm⟩ (fun j _ hj => s1 j hj)
        (fun h => absurd (Finset.mem_univ _) h),
      e1', sub_self]
    exact solvesLinearized_zero X⟩
  have := congrFun (e0.trans e1.symm) ⟨0, hm⟩
  simp at this

/-- A cobordism that is good up to an index has no instanton of negative index below it. -/
theorem not_hasIndex_neg {k : ℤ} (hX : X.IsGoodUpTo k) (h : X.IsInstanton T) {d : ℤ} (hd : d < 0)
    (hk : d ≤ k) : ¬ X.HasIndex T d := fun hi =>
  not_lt.2 (hasIndex_nonneg X (hX T h d hk hi) hi) hd

/-- A triple has at most one index: the choices of kernel and cokernel do not matter. -/
theorem hasIndex_unique [IsManifold I ∞ M] [T2Space M] {d d' : ℤ} (h : X.HasIndex T d)
    (h' : X.HasIndex T d') : d = d' :=
  GaugeAnalysis.WebCobordismIndex.hasIndex_unique X h h'

/-- An index is had only where the connection tends to critical points at both ends. -/
theorem hasIndex_limits {d : ℤ} (hd : X.HasIndex T d) :
    T.2.1.form ∈ criticalForms g₀ π₀ T.2.1.spin ∧ T.2.2.form ∈ criticalForms g₁ π₁ T.2.2.spin ∧
      X.left.IsAsymptotic T.1 T.2.1 (Iic (-1)) ∧ X.right.IsAsymptotic T.1 T.2.2 (Ici 2) :=
  hd.1

/-- Good up to an index is good up to each smaller one. -/
theorem isGoodUpTo_mono {k k' : ℤ} (hX : X.IsGoodUpTo k') (hk : k ≤ k') : X.IsGoodUpTo k :=
  fun T hT d hd => hX T hT d (hd.trans hk)

/-- An irregular instanton of index at most `k` spoils the goodness up to `k`. -/
theorem not_isGoodUpTo_of_irregular {k d : ℤ} (h : X.IsInstanton T) (hd : X.HasIndex T d)
    (hk : d ≤ k) (hr : ¬ X.IsRegular T) : ¬ X.IsGoodUpTo k := fun hX => hr (hX T h d hk hd)

end Cobordisms

/-- The data of a foam have no instanton of negative index. -/
theorem data_not_hasIndex_neg (D : CobordismData F a b) {T : D.cobordism.Triple}
    (h : D.cobordism.IsInstanton T) {d : ℤ} (hd : d < 0) : ¬ D.cobordism.HasIndex T d :=
  not_hasIndex_neg D.cobordism D.goodCobordism.2.1 h hd (le_trans hd.le zero_le_one)

/-! ### The map of chains and the map of homology -/

section Maps

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  (D : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)

/-- A class with no instanton of index zero out of it goes to zero. -/
theorem chainMap_single_zero (x : a.CriticalClass)
    (h : ∀ y, IsEmpty (D.ModuliSpace x y)) : D.chainMap (Finsupp.single x 1) = 0 := by
  simp only [CylinderCobordism.chainMap, Finsupp.linearCombination_single, one_smul]
  exact finsum_eq_zero_of_forall_eq_zero fun y => by
    simp

/-- An entry sees only the instantons from its one class to its other: without such an instanton
of index zero it is zero, whatever happens between other classes and even by default. -/
theorem chainMap_entry_zero {x : a.CriticalClass} {y : b.CriticalClass}
    (h : IsEmpty (D.ZeroInstanton x y)) : D.chainMap (Finsupp.single x 1) y = 0 :=
  GaugeAnalysis.WebsExamples.chainMap_apply_eq_zero_of_ends D fun T hT e ex ey =>
    h.elim ⟨T, hT, e, ex, ey⟩

/-- Isomorphic instantons count once: if the instantons of index zero from `x` to `y` are all
isomorphic and none runs from `x` to another class, then `x` goes to `y`. -/
theorem chainMap_one_class {x : a.CriticalClass} {y : b.CriticalClass} (T₀ : D.ZeroInstanton x y)
    (h1 : ∀ T T' : D.ZeroInstanton x y, ∃ τ, T.1.1.IsIso T'.1.1 τ)
    (h0 : ∀ z, z ≠ y → IsEmpty (D.ZeroInstanton x z)) :
    D.chainMap (Finsupp.single x 1) = Finsupp.single y 1 :=
  D.chainMap_single_eq_single T₀ h1 h0

/-- With finitely many classes an entry is the number of instantons modulo two. -/
theorem chainMap_single_apply [Finite b.CriticalClass] (x : a.CriticalClass)
    (y : b.CriticalClass) :
    D.chainMap (Finsupp.single x 1) y = (Nat.card (D.ModuliSpace x y) : ZMod 2) := by
  have := Fintype.ofFinite b.CriticalClass
  classical
  simp [CylinderCobordism.chainMap, Finsupp.linearCombination_single, finsum_eq_sum_of_fintype,
    Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- A cobordism induces at most one map. -/
theorem inducesMap_unique {f f' : a.homology →ₗ[ZMod 2] b.homology} (h : D.InducesMap f)
    (h' : D.InducesMap f') : f = f' := h.2.symm.trans h'.2

/-- A map is induced only by a cobordism whose moduli spaces of dimension at most one are
regular. -/
theorem inducesMap_isGoodUpTo {f : a.homology →ₗ[ZMod 2] b.homology} (h : D.InducesMap f) :
    D.IsGoodUpTo 1 := h.1

/-- Without instantons of index zero a regular cobordism induces zero and nothing else. -/
theorem inducesMap_of_no_instanton (hg : D.IsGoodUpTo 1)
    (h : ∀ T : D.Triple, D.IsInstanton T → ¬ D.HasIndex T 0)
    {f : a.homology →ₗ[ZMod 2] b.homology} : D.InducesMap f ↔ f = 0 :=
  D.inducesMap_iff_eq_zero hg h

/-- If the count is a chain map, a regular cobordism induces the map that takes the class of a cycle
to the class of the instantons counted from it, and no other. -/
theorem inducesMap_iff (hg : D.IsGoodUpTo 1)
    (h : D.chainMap ∘ₗ a.differential = b.differential ∘ₗ D.chainMap)
    {f : a.homology →ₗ[ZMod 2] b.homology} :
    D.InducesMap f ↔ ∀ (z : a.cycles) (y : b.cycles), D.chainMap z.1 = y.1 →
      f (Submodule.Quotient.mk z) = Submodule.Quotient.mk y :=
  CylinderCobordism.inducesMap_iff_of_comm hg h

/-- If the count is a chain map, the map on homology takes the class of a cycle to the class of the
instantons counted from it. -/
theorem inducedMap_value (h : D.chainMap ∘ₗ a.differential = b.differential ∘ₗ D.chainMap)
    (z : a.cycles) (y : b.cycles) (hy : D.chainMap z.1 = y.1) :
    D.inducedMap (Submodule.Quotient.mk z) = Submodule.Quotient.mk y :=
  (D.inducedMap_mk_of_comm h z).trans (congrArg Submodule.Quotient.mk (Subtype.ext hy))

/-- The default: the map on homology is zero if some boundary goes to a chain that is no boundary,
since the count is then no chain map. -/
theorem inducedMap_default {z : a.Chain} (hz : z ∈ LinearMap.range a.differential)
    (h : D.chainMap z ∉ LinearMap.range b.differential) : D.inducedMap = 0 :=
  D.inducedMap_eq_zero_of_boundary hz h

/-- So it is if some cycle goes to a chain that is no cycle. -/
theorem inducedMap_default_of_cycle {z : a.Chain} (hz : a.differential z = 0)
    (h : b.differential (D.chainMap z) ≠ 0) : D.inducedMap = 0 :=
  D.inducedMap_eq_zero_of_cycle hz h

/-- Between complexes without differential the count itself is the map on homology. -/
theorem inducedMap_of_differential_zero (ha : a.differential = 0) (hb : b.differential = 0)
    (z : a.cycles) (y : b.cycles) :
    D.inducedMap (Submodule.Quotient.mk z) = Submodule.Quotient.mk y ↔ D.chainMap z.1 = y.1 := by
  have h : D.chainMap ∘ₗ a.differential = b.differential ∘ₗ D.chainMap := by simp [ha, hb]
  refine ⟨fun e => ?_, fun e => inducedMap_value D h z y e⟩
  have e' : (⟨D.chainMap z.1, D.chainMap_mem_cycles h z.2⟩ : b.cycles) - y ∈ b.boundaries :=
    (Submodule.Quotient.eq _).1 ((D.inducedMap_mk_of_comm h z).symm.trans e)
  obtain ⟨u, hu⟩ : D.chainMap z.1 - y.1 ∈ LinearMap.range b.differential := e'
  rw [hb, LinearMap.zero_apply] at hu
  exact sub_eq_zero.1 hu.symm

end Maps

/-- The count of the cobordism `X` is a chain map. -/
def IsChainMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {S U w S' U' w' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
    {S₄ U₄ w₄ : Set (ℝ × M)}
    (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄) : Prop :=
  X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap

/-- The maps of two cobordisms compose to that of a third whose count is the composite up to
boundaries, as for two cobordisms and the one glued from them, if the counts are chain maps. -/
theorem inducesMap_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData I S U w}
    {b : FloerData I S' U' w'} {c : FloerData I S'' U'' w''}
    {S₄ U₄ w₄ S₅ U₅ w₅ S₆ U₆ w₆ : Set (ℝ × M)}
    {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
    {Y : CylinderCobordism b.metric b.perturbation c.metric c.perturbation S₅ U₅ w₅}
    {Z : CylinderCobordism a.metric a.perturbation c.metric c.perturbation S₆ U₆ w₆}
    {f : a.homology →ₗ[ZMod 2] b.homology} {g : b.homology →ₗ[ZMod 2] c.homology}
    (hf : X.InducesMap f) (hg : Y.InducesMap g) {e : a.homology →ₗ[ZMod 2] c.homology}
    (he : Z.InducesMap e) (hX : IsChainMap X) (hY : IsChainMap Y) (hZ : IsChainMap Z)
    (h : ∀ z ∈ a.cycles, Z.chainMap z - Y.chainMap (X.chainMap z) ∈
      LinearMap.range c.differential) : e = g ∘ₗ f :=
  hf.eq_comp hg he hX hY hZ h

/-- **In general they do not compose.**  The line times the bifold of the empty web may be marked on
a region `V` over which it induces the identity of its homology, while `V` followed by itself has a
new loop, and over that region the line times the bifold induces zero and not the identity. -/
theorem exists_inducesMap_not_comp :
    ∃ (U : Set ThreeSphere) (a : FloerData (𝓡 3) (sharpSet Web.empty 1) U (hopfArc 1))
      (V V' : Set (ℝ × ThreeSphere)) (hV : ∀ t ∉ Icc (0 : ℝ) 1, {p | (t, p) ∈ V} = U)
      (hV' : ∀ t ∉ Icc (0 : ℝ) 1, {p | (t, p) ∈ V'} = U),
      V' = {q | (if q.1 < 1 / 2 then 2 * q.1 else 2 * q.1 - 1, q.2) ∈ V} ∧
        (GaugeAnalysis.WebDoors.regionCylinder a hV).InducesMap LinearMap.id ∧
          (GaugeAnalysis.WebDoors.regionCylinder a hV').InducesMap 0 ∧
            ¬ (GaugeAnalysis.WebDoors.regionCylinder a hV').InducesMap (LinearMap.id ∘ₗ LinearMap.id) :=
  have ⟨U, a, V, V', hV, hV', h, _, h1, h2⟩ := GaugeAnalysis.WebDoors.exists_not_comp one_pos
  ⟨U, a, V, V', hV, hV', h, h1, h2, fun h3 => zero_ne_one (inducesMap_unique _ h2 h3)⟩

/-- On the ends the marking of a data is that of the webs, as the law of cobordisms asks, for every
path of balls. -/
theorem ballPath_marking (a : SharpData K₀) (b : SharpData K₁) {ρ : ℝ → ℝ}
    (hρ : IsBallPath F a.radius b.radius ρ) :
    (∀ t : ℝ, t < 0 → {p | (t, p) ∈ markedTube ρ} = markedBall a.radius ∧
      {p | (t, p) ∈ hopfBand ρ} = hopfArc a.radius) ∧
    ∀ t : ℝ, 1 < t → {p | (t, p) ∈ markedTube ρ} = markedBall b.radius ∧
      {p | (t, p) ∈ hopfBand ρ} = hopfArc b.radius := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · exact ⟨congrArg markedBall (hρ.2.2.1 t ht.le), congrArg hopfArc (hρ.2.2.1 t ht.le)⟩
  · exact ⟨congrArg markedBall (hρ.2.2.2.1 t ht.le), congrArg hopfArc (hρ.2.2.2.1 t ht.le)⟩

/-- The data of a foam induce exactly one map. -/
theorem data_existsUnique_inducesMap (D : CobordismData F a b) : ∃! f, D.InducesMap f :=
  D.existsUnique_inducesMap

/-- The data of a foam without instantons of index zero induce zero and nothing else. -/
theorem data_inducesMap_of_no_instanton (D : CobordismData F a b)
    (h : ∀ T, D.cobordism.IsInstanton T → ¬ D.cobordism.HasIndex T 0)
    {f : a.homology →ₗ[ZMod 2] b.homology} : D.InducesMap f ↔ f = 0 :=
  GaugeAnalysis.WebsExamples.foamMap_iff_eq_zero D h

/-- If the count is a chain map, the map of a foam takes the class of a cycle to that of its image,
so it is not zero if some cycle goes to one that is no boundary. -/
theorem data_inducesMap_value (D : CobordismData F a b) {f : a.homology →ₗ[ZMod 2] b.homology}
    (hf : D.InducesMap f) (h : D.cobordism.chainMap ∘ₗ a.data.differential =
      b.data.differential ∘ₗ D.cobordism.chainMap) {z : a.data.cycles} {y : b.data.cycles}
    (hy : D.cobordism.chainMap z.1 = y.1) :
    f (Submodule.Quotient.mk z) = Submodule.Quotient.mk y ∧ (y ∉ b.data.boundaries → f ≠ 0) :=
  ⟨GaugeAnalysis.WebsExamples.foamMap_apply D hf h z y hy,
    GaugeAnalysis.WebsExamples.foamMap_ne_zero D hf h hy⟩

/-- The band of a data, between the circles of the link, lies in its marked tube. -/
theorem data_band (D : CobordismData F a b) : hopfBand D.ball.1 ⊆ markedTube D.ball.1 :=
  band_subset_markedTube D.ball.2.2.1

/-- The balls of a data change smoothly: no radius of one has a kink of second order. -/
theorem data_ball_not_kink (D : CobordismData F a b) (c : ℝ) :
    ¬ ∀ᶠ s in 𝓝 (1 / 2), D.ball.1 s = c + (s - 1 / 2) * |s - 1 / 2| :=
  not_eventually_eq_kink D.ball.2.1 c

/-- On the cylinder of the round circle a data needs balls of radius below one. -/
theorem data_circle_radius {a b : SharpData CircleWeb.circle}
    (D : CobordismData (Foam.cylinder CircleWeb.circle) a b) : a.radius < 1 := by
  have hx : ((0 : ℝ), FoamSphere.vec 1 0 0) ∈ (Foam.cylinder CircleWeb.circle).carrier :=
    ⟨⟨le_rfl, zero_le_one⟩, CircleWeb.right_mem_circle⟩
  have h := data_radius_mul_norm_lt D hx
  rwa [show ‖(FoamSphere.vec 1 0 0 : Space)‖ = 1 by
    simp [FoamSphere.vec, EuclideanSpace.norm_eq, Fin.sum_univ_three], mul_one,
    (data_radius D).1] at h

/-- The cylinder of the dumbbell has data, and they induce the identity and nothing else. -/
theorem exists_data_dumbbell :
    ∃ (a : SharpData WebSanity.dumbbell) (D : CobordismData (Foam.cylinder WebSanity.dumbbell) a a),
      ∀ f, D.InducesMap f ↔ f = LinearMap.id := by
  have hK : GaugeAnalysis.SharpBridge.IsDumbbell WebSanity.dumbbell := rfl
  obtain ⟨d, h1, -, h3, -, h4, h5⟩ := GaugeAnalysis.SharpBridge.exists_floerData hK (r := 1 / 10)
    (by norm_num) le_rfl (markedBall (1 / 10)) (hopfArc (1 / 10))
  let a : SharpData WebSanity.dumbbell := ⟨⟨1 / 10,
    GaugeAnalysis.SharpBridge.isBallRadius_dumbbell hK (by norm_num) le_rfl⟩, d, h1, h3⟩
  obtain ⟨D⟩ := StatementNotions.ConicalBifold.nonempty_cobordismData a fun T hT =>
    (h4.false (Quot.mk _ ⟨T.2.1, hT.1⟩)).elim
  have : Subsingleton a.homology := h5
  exact ⟨a, D, fun f => (data_inducesMap_of_no_instanton D fun T hT _ =>
    h4.false (Quot.mk _ ⟨T.2.1, hT.1⟩)).trans (by
      rw [Subsingleton.elim (LinearMap.id : a.homology →ₗ[ZMod 2] a.homology) 0])⟩

/-- **The cylinder of a web induces the identity** of its homology, if the data of the web are good
without perturbation. -/
theorem exists_data_cylinder {K : Web} {a : SharpData K} (h : a.data.perturbation = []) :
    ∃ D : CobordismData (Foam.cylinder K) a a, ∀ f : a.homology →ₗ[ZMod 2] a.homology,
      D.InducesMap f ↔ f = LinearMap.id :=
  (StatementNotions.ConicalBifold.exists_cobordismData
    (GaugeAnalysis.WebTemporalGauge.isGoodUpTo_productCylinder h)).imp fun _ hD f => (hD f).trans
      (GaugeAnalysis.WebTemporalGauge.inducesMap_productCylinder_iff h a.data.convex_domain f)

/-- The empty web has such data and homology of dimension one, so its cylinder induces the identity
and not zero. -/
theorem exists_data_empty :
    ∃ (a : SharpData Web.empty) (D : CobordismData (Foam.cylinder Web.empty) a a),
      Module.finrank (ZMod 2) a.homology = 1 ∧
        ∀ f : a.homology →ₗ[ZMod 2] a.homology, D.InducesMap f ↔ f = LinearMap.id :=
  have ⟨e⟩ := GaugeAnalysis.EmptyWebValue.nonempty_homology_equiv one_pos
  have ⟨D, hD⟩ := exists_data_cylinder (a := GaugeAnalysis.EmptyWebValue.roundSharpData one_pos) rfl
  ⟨_, D, e.finrank_eq.trans (Module.finrank_self _), hD⟩

/-- About each singular point a data has a chart in which time is differentiable. -/
theorem data_time_differentiable (D : CobordismData F a b) {p : CylinderSpace}
    (hp : p ∈ foamSharpSet F D.ball.1) :
    ∃ i, ∃ z ∈ D.cobordism.atlas.domain i, D.cobordism.atlas.chart i z = p ∧
      DifferentiableAt ℝ (fun y => (D.cobordism.atlas.chart i y).1) z :=
  StatementNotions.ConicalBifold.exists_differentiableAt_time (D.goodCobordism.2.2.2.1 p hp)

/-! ### Tetrahedral points -/

section Tetrahedral

open Tetrahedron FurtherNotions.FoamSeams
open FoamSphere (vec vec_zero vec_one vec_two)

variable {F : Foam K₀ K₁} {q : SpaceTime}

/-- **The third kind of points:** a point between the ends of a foam is a tetrahedral point if and
only if it lies on no facet and on no seam. -/
theorem mem_tetrahedralPoints_iff (hq : q ∈ F.carrier) (hq1 : q.1 ∈ Ioo 0 1) :
    q ∈ F.tetrahedralPoints ↔ ¬ (HasLocalModel F.carrier q facetModel ∨
      ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
        HasLocalModel F.carrier q (seamModel d)) := by
  refine ⟨fun ⟨_, _, v, mid, h, hm⟩ => not_hasSeamModel_of_data h hm, fun h => ?_⟩
  obtain h1 | h1 | h1 := F.model q hq hq1.1 hq1.2
  exacts [(h (.inl h1)).elim, (h (.inr h1)).elim, ⟨hq, hq1, h1⟩]

/-- **Four seams end at a tetrahedral point.** -/
theorem exists_four_seams (hq : q ∈ F.tetrahedralPoints) : ∃ v : Fin 4 → Space,
    (∀ i, ‖v i‖ = 1) ∧ Function.Injective v ∧ HasLocalModel (FoamSanity.seamGraph F) q
      {z | z.1 = 0 ∧ ∃ i, ∃ r : ℝ, 0 ≤ r ∧ z.2 = r • v i} := by
  obtain ⟨-, hq1, v, mid, h, hm⟩ := hq
  exact ⟨v, h.1, h.2.1, (hasLocalModel_offFacets_of_data h hm).congr (isOpen_Ioo.prod isOpen_univ)
    (V := Ioo (0 : ℝ) 1 ×ˢ univ) ⟨hq1, trivial⟩ fun x hx =>
      ⟨fun h => ⟨h.1, hx.1.1, hx.1.2, h.2⟩, fun h => ⟨h.1, h.2.2.2⟩⟩⟩

/-- Where a foam is a product it has no tetrahedral points. -/
theorem notMem_tetrahedralPoints {K : Web} {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ t ∈ U, ∀ x, (t, x) ∈ F.carrier ↔ x ∈ K.carrier) (hq : q.1 ∈ U) :
    q ∉ F.tetrahedralPoints := fun hqT => by
  refine (mem_tetrahedralPoints_iff hqT.1 hqT.2.1).1 hqT ?_
  have h1 (z : SpaceTime) (hz : z ∈ U ×ˢ univ) : z ∈ {z : SpaceTime | z.2 ∈ K.carrier} ↔
      z ∈ F.carrier := (h _ hz.1 _).symm
  by_cases hv : q.2 ∈ K.vertices
  · obtain ⟨d, h2, h3, -, h4⟩ := K.planar_vertex _ hv
    exact .inr ⟨d, h2, h3, (h4.line_prod q.1).congr (hU.prod isOpen_univ) ⟨hq, trivial⟩ h1⟩
  · exact .inl (((K.smooth_edge _ ⟨(h _ hq _).1 hqT.1, hv⟩).line_prod q.1).congr
      (hU.prod isOpen_univ) ⟨hq, trivial⟩ h1)

/-- A cylinder has no tetrahedral points. -/
theorem tetrahedralPoints_cylinder (K : Web) : (Foam.cylinder K).tetrahedralPoints = ∅ :=
  eq_empty_of_forall_notMem fun _ hq => notMem_tetrahedralPoints (F := Foam.cylinder K) isOpen_Ioo
    (fun _ ht _ => ⟨And.right, fun h => ⟨Ioo_subset_Icc_self ht, h⟩⟩) hq.2.1 hq

/-- **A foam has finitely many tetrahedral points.** -/
theorem finite_tetrahedralPoints : F.tetrahedralPoints.Finite := by
  by_contra hinf
  obtain ⟨q, hq, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf F.isCompact_carrier
    fun q hq => hq.1
  obtain ⟨ε, hε, hF⟩ := F.exists_collar
  suffices h : ∀ᶠ z in 𝓝[≠] q, z ∉ F.tetrahedralPoints from accPt_iff_frequently_nhdsNE.1 hacc h
  rcases lt_or_ge q.1 ε with h0 | h0
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_fst).mem_nhds h0)]
      with z hz hzT
    exact notMem_tetrahedralPoints (K := K₀) (isOpen_Ioo (a := 0) (b := ε))
      (fun t ht x => (hF t x).1 ht.1.le ht.2) ⟨hzT.2.1.1, hz⟩ hzT
  rcases lt_or_ge (1 - ε) q.1 with h1 | h1
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds h1)]
      with z hz hzT
    exact notMem_tetrahedralPoints (K := K₁) (isOpen_Ioo (a := 1 - ε) (b := 1))
      (fun t ht x => (hF t x).2 ht.1 ht.2.le) ⟨hz, hzT.2.1.2⟩ hzT
  have h2 : ∀ᶠ z in 𝓝[≠] q, z ∈ F.carrier → HasSeamModel F.carrier z := by
    obtain h3 | h3 | ⟨v, mid, h3, h4⟩ := F.model q hq (hε.trans_le h0) (by linarith)
    exacts [(HasSeamModel.eventually (.inl h3)).filter_mono nhdsWithin_le_nhds,
      (HasSeamModel.eventually (.inr h3)).filter_mono nhdsWithin_le_nhds, eventually_of_data h3 h4]
  filter_upwards [h2] with z hz hzT
  exact (mem_tetrahedralPoints_iff hzT.1 hzT.2.1).1 hzT (hz hzT.1)

/-- The cone on the edges of a regular tetrahedron is the third model of foams at its corners. -/
theorem tetrahedralModel_corner : tetrahedralModel corner middleArc = tetrahedralCone :=
  StatementNotions.ConicalBifold.tetrahedralModel_corner

/-- So singular vertices are tetrahedral points. -/
theorem regularTetrahedralPoints_subset : F.regularTetrahedralPoints ⊆ F.tetrahedralPoints :=
  fun _ ⟨h, h1, h2⟩ => ⟨h, h1, _, _, FoamSanity.isTetrahedralData_corner,
    tetrahedralModel_corner ▸ h2⟩

/-- **Any tetrahedron:** at a singular vertex the foam is the cone from an inner point on the edges
of any tetrahedron, and no other point has such coordinates. -/
theorem mem_regularTetrahedralPoints_iff {w : Fin 4 → Space} (hw : AffineIndependent ℝ w)
    (h0 : (0 : Space) ∈ interior (convexHull ℝ (range w))) :
    q ∈ F.regularTetrahedralPoints ↔ q ∈ F.carrier ∧ q.1 ∈ Ioo 0 1 ∧ HasLocalModel F.carrier q
      {z | z.1 = 0 ∧ ∃ (j k : Fin 4) (s t : ℝ), 0 ≤ s ∧ 0 ≤ t ∧ z.2 = s • w j + t • w k} :=
  and_congr_right fun _ => and_congr_right fun _ => hasLocalModel_tetrahedralCone_iff hw h0

/-- **Which tetrahedral points are singular vertices:** those about which the four seams leave in
directions that do not lie on one side of a plane. -/
theorem mem_regularTetrahedralPoints_iff_surrounded {v : Fin 4 → Space}
    {mid : Fin 4 → Fin 4 → Space} (h : IsTetrahedralData v mid) (hq : q ∈ F.carrier)
    (hq1 : q.1 ∈ Ioo 0 1) (hm : HasLocalModel F.carrier q (tetrahedralModel v mid)) :
    q ∈ F.regularTetrahedralPoints ↔ 0 ∈ interior (convexHull ℝ (range v)) :=
  (and_iff_right hq).trans ((and_iff_right hq1).trans
    (Supplements.FoamVertices.hasLocalModel_tetrahedralCone_iff_zero_mem h hm))

/-- The foam made of six arcs between four points of a sphere, shrunk to a point in both directions
of time, has two tetrahedral points. -/
theorem tetrahedralPoints_suspension {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space}
    (h : IsTetrahedralData v mid) (hF : F.carrier = suspension v mid) :
    F.tetrahedralPoints = {(1 / 4, 0), (3 / 4, 0)} := by
  ext q
  constructor
  · rintro hq
    have hn := (mem_tetrahedralPoints_iff hq.1 hq.2.1).1 hq
    have hqF := hq.1
    rw [hF] at hn hqF
    have h1 : ∃ i, ∃ r : ℝ, 0 ≤ r ∧ q.2 = r • v i := by
      by_contra! h1
      exact hn (.inl (hasLocalModel_suspension hqF (hasLocalModel_facet_tetrahedral h hqF.1 h1)))
    obtain ⟨i, r, hr, e⟩ := h1
    rcases hr.eq_or_lt with rfl | hr
    · rw [zero_smul] at e
      have h2 := hqF.2
      rw [e, norm_zero] at h2
      have h3 : (q.1 - 1 / 4) * (q.1 - 3 / 4) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h3 with h4 | h4
      exacts [.inl (Prod.ext (sub_eq_zero.1 h4) e), .inr (Prod.ext (sub_eq_zero.1 h4) e)]
    · obtain ⟨d, hd, hne, h1⟩ := hasLocalModel_seam_tetrahedral h i hr
      exact (hn (.inr ⟨d, hd, hne, hasLocalModel_suspension hqF (e ▸ h1)⟩)).elim
  · rintro (rfl | rfl)
    · obtain ⟨h1, h2⟩ := hasLocalModel_suspension_apex (v := v) (mid := mid) (.inl rfl)
      exact ⟨hF ▸ h1, by norm_num, v, mid, h, hF ▸ h2⟩
    · obtain ⟨h1, h2⟩ := hasLocalModel_suspension_apex (v := v) (mid := mid) (.inr rfl)
      exact ⟨hF ▸ h1, by norm_num, v, mid, h, hF ▸ h2⟩

/-- **A foam with regular tetrahedral points:** that on the corners of a regular tetrahedron. -/
theorem regularTetrahedralPoints_tetrahedronFoam :
    FoamSanity.tetrahedronFoam.regularTetrahedralPoints = {(1 / 4, 0), (3 / 4, 0)} ∧
      FoamSanity.tetrahedronFoam.tetrahedralPoints = {(1 / 4, 0), (3 / 4, 0)} := by
  have h : FoamSanity.tetrahedronFoam.tetrahedralPoints = {(1 / 4, 0), (3 / 4, 0)} :=
    tetrahedralPoints_suspension FoamSanity.isTetrahedralData_corner rfl
  refine ⟨(h ▸ regularTetrahedralPoints_subset).antisymm ?_, h⟩
  rintro _ (rfl | rfl)
  · obtain ⟨h1, h2⟩ := hasLocalModel_suspension_apex (v := corner) (mid := middleArc) (.inl rfl)
    exact ⟨h1, by norm_num, tetrahedralModel_corner ▸ h2⟩
  · obtain ⟨h1, h2⟩ := hasLocalModel_suspension_apex (v := corner) (mid := middleArc) (.inr rfl)
    exact ⟨h1, by norm_num, tetrahedralModel_corner ▸ h2⟩

open FoamSanity in
/-- Four points of the sphere, two of them opposite, give a closed foam with two points at which two
seams form one smooth curve. -/
def bentFoam : Foam Web.empty Web.empty where
  carrier := suspension bentVertex bentMiddle
  isCompact_carrier := isCompact_suspension isTetrahedralData_bent
  subset_slab q hq := by
    obtain ⟨a, b⟩ := time_mem_Icc_suspension hq
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  exists_collar := ⟨1 / 4, by norm_num, fun t x =>
    ⟨fun _ h1 => iff_of_false (fun h => by linarith [(time_mem_Icc_suspension h).1]) id,
      fun h0 _ => iff_of_false (fun h => by linarith [(time_mem_Icc_suspension h).2]) id⟩⟩
  model _ hq _ _ := hasFoamModel_suspension isTetrahedralData_bent hq

/-- **Irregular tetrahedral points:** where two seams form one smooth curve, the point is a
tetrahedral one and not regular. -/
theorem regularTetrahedralPoints_bentFoam : bentFoam.regularTetrahedralPoints = ∅ ∧
    bentFoam.tetrahedralPoints = {(1 / 4, 0), (3 / 4, 0)} := by
  have hd := isTetrahedralData_bent
  have hT : bentFoam.tetrahedralPoints = {(1 / 4, 0), (3 / 4, 0)} :=
    tetrahedralPoints_suspension hd rfl
  refine ⟨eq_empty_of_forall_notMem fun q hq => ?_, hT⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, (t = 1 / 4 ∨ t = 3 / 4) ∧ q = (t, 0) := by
    obtain rfl | rfl := hT.subset (regularTetrahedralPoints_subset hq)
    exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩]
  have h : convexHull ℝ (range bentVertex) ⊆ {x | 0 ≤ x 0} :=
    convexHull_min (range_subset_iff.2 fun i => by fin_cases i <;> simp [bentVertex])
      (convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin 3)).isLinear 0)
  have h0 := interior_mono h ((mem_regularTetrahedralPoints_iff_surrounded hd hq.1 hq.2.1
    (hasLocalModel_suspension_apex ht).2).1 hq)
  simp [interior_halfSpace] at h0

/-- So a foam may have regular tetrahedral points, and others. -/
theorem exists_tetrahedralPoints :
    (∃ F : Foam Web.empty Web.empty, F.regularTetrahedralPoints.Nonempty) ∧
      ∃ F : Foam Web.empty Web.empty, F.tetrahedralPoints.Nonempty ∧
        F.regularTetrahedralPoints = ∅ :=
  ⟨⟨_, regularTetrahedralPoints_tetrahedronFoam.1 ▸ insert_nonempty _ _⟩,
    _, regularTetrahedralPoints_bentFoam.2 ▸ insert_nonempty _ _,
      regularTetrahedralPoints_bentFoam.1⟩

end Tetrahedral

/-- All tetrahedral points are regular if and only if every point between the ends has one of the
models used by the bifolds of foams. -/
theorem subset_regular_iff {F : Foam K₀ K₁} :
    F.tetrahedralPoints ⊆ F.regularTetrahedralPoints ↔ F.IsTetrahedral := by
  refine ⟨Foam.isTetrahedral_of_subset, fun h q hq => ?_⟩
  have hn := (mem_tetrahedralPoints_iff hq.1 hq.2.1).1 hq
  obtain h1 | h1 | h1 := h q hq.1 hq.2.1
  exacts [(hn (.inl h1)).elim, (hn (.inr h1)).elim, ⟨hq.1, hq.2.1, h1⟩]

/-- Isotopies keep the foams whose tetrahedral points are regular, and a composite is one of them if
and only if both its parts are. -/
theorem subset_regular_stack_iff {K₂ : Web} {F : Foam K₀ K₁} {G : Foam K₁ K₂} :
    ((G.stack F).tetrahedralPoints ⊆ (G.stack F).regularTetrahedralPoints ↔
      F.tetrahedralPoints ⊆ F.regularTetrahedralPoints ∧
        G.tetrahedralPoints ⊆ G.regularTetrahedralPoints) ∧
      ∀ F' : Foam K₀ K₁, F.IsIsotopic F' → (F.tetrahedralPoints ⊆ F.regularTetrahedralPoints ↔
        F'.tetrahedralPoints ⊆ F'.regularTetrahedralPoints) := by
  simp_rw [subset_regular_iff]
  exact ⟨Foam.isTetrahedral_stack_iff, fun _ h => h.isTetrahedral_iff⟩

/-- Near a tetrahedral point the metric of a data is flat, in some coordinates. -/
theorem data_flat (D : CobordismData F a b) {q : SpaceTime} (hq : q ∈ F.tetrahedralPoints) :
    ∃ i, ∃ φ : Coord 4 → Coord 4, φ 0 ∈ D.cobordism.atlas.domain i ∧
      D.cobordism.atlas.chart i (φ 0) = (q.1, toSphere q.2) ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 4) ∞ φ 0 ∧ ∀ᶠ y in 𝓝 0,
        (jacobian φ y)ᵀ * D.cobordism.metric.gram i (φ y) * jacobian φ y = 1 :=
  StatementNotions.ConicalBifold.exists_flat (D.goodCobordism.2.2.2.2 q hq)

/-- The standard bifold of a tetrahedral point is no choice: over space-time every bifold that is
singular along the cone and flat near its apex is isometric to it there. -/
theorem flat_isIsometryAt {B : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime tetrahedralCone}
    {g : BifoldMetric B} {i : B.Index} {x : Coord 4} (hx : x ∈ B.domain i) (h0 : B.chart i x = 0)
    (hg : ∀ᶠ y in 𝓝 x, g.gram i y = 1) : ∃ h : SpaceTime → SpaceTime, h 0 = 0 ∧
      (∀ᶠ q in 𝓝 0, h q ∈ tetrahedralCone ↔ q ∈ tetrahedralCone) ∧
        GaugeAnalysis.TetrahedralCone.metric.IsIsometryAt g h 0 :=
  StatementNotions.ConicalBifold.exists_isIsometryAt_metric hx h0 hg

/-! ### Product cobordisms, singular or not, and an irregular instanton -/

/-- The line times any oriented marked bifold with convex charts is a cobordism from the bifold to
itself with convex charts, on which a flat connection, constant in time, is an instanton when
nothing perturbs. -/
theorem exists_product_cobordism {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S} (hA : A.IsOriented)
    (g : BifoldMetric A) (hc : ∀ i, Convex ℝ (A.domain i)) (c : MarkedConnection A U w)
    (hF : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature c.form i x μ ν = 0) :
    ∃ X : CylinderCobordism g ([] : Perturbation A U w) g ([] : Perturbation A U w)
        (univ ×ˢ S) (univ ×ˢ U : Set (ℝ × M)) (univ ×ˢ w),
      (∀ i, Convex ℝ (X.atlas.domain i)) ∧
        ∃ T : X.Triple, X.IsInstanton T ∧ T.2.1 = c ∧ T.2.2 = c :=
  ⟨GaugeAnalysis.WebProductCylinder.cobordism hA hc g [], CylinderCobordism.convex_domain _,
    _, GaugeAnalysis.WebProductCylinder.isInstanton_marked_nil hA hF, rfl, rfl⟩

/-- The product connection on the line times the round sphere is an instanton and is not regular:
regularity does not hold of every instanton. -/
theorem exists_irregular_instanton : ∃ T : GaugeAnalysis.WebIrregular.roundCobordism.Triple,
    GaugeAnalysis.WebIrregular.roundCobordism.IsInstanton T ∧
      ¬ GaugeAnalysis.WebIrregular.roundCobordism.IsRegular T :=
  GaugeAnalysis.WebIrregular.exists_isInstanton_not_isRegular

/-- A cobordism that is good up to an index gives the irregular instanton no index up to it. -/
theorem round_not_hasIndex {k : ℤ} (h : GaugeAnalysis.WebIrregular.roundCobordism.IsGoodUpTo k) :
    ∃ T : GaugeAnalysis.WebIrregular.roundCobordism.Triple,
      GaugeAnalysis.WebIrregular.roundCobordism.IsInstanton T ∧
        ∀ d ≤ k, ¬ GaugeAnalysis.WebIrregular.roundCobordism.HasIndex T d := by
  obtain ⟨T, hi, hr⟩ := exists_irregular_instanton
  exact ⟨T, hi, fun d hd hx => hr (h T hi d hd hx)⟩

open InstantonFloer.Admissible.TorusModel (atlas metric) in
open GaugeAnalysis.TwistedTorus (circleConnection dualCircle) in
open GaugeAnalysis.WebObstructed (isOriented_atlas) in
open GaugeAnalysis.WebProductCylinder (cobordism marked noPerturbation) in
/-- On the line times the flat three-torus, marked along the circle dual to its bundle, the
connection with zero components is a regular instanton of index zero, and of no other index. -/
theorem torus_regular_instanton :
    let X := cobordism isOriented_atlas GaugeAnalysis.WebObstructed.convex_domain_atlas metric
      (noPerturbation atlas univ dualCircle)
    let T : X.Triple := (marked circleConnection, circleConnection, circleConnection)
    X.IsInstanton T ∧ X.IsRegular T ∧ ∀ d, X.HasIndex T d ↔ d = 0 := by
  obtain ⟨hc, -, -, hr, hd⟩ := GaugeAnalysis.WebIndexValue.circleConnection_hasIndex
  exact ⟨GaugeAnalysis.WebProductCylinder.isInstanton_marked_nil isOriented_atlas
      (fun i x hx => GaugeAnalysis.WebProductCylinder.curvature_eq_zero_of_critical hc hx
        (fun μ => by simp [FlatModel.gradient_nil_eq])),
    (GaugeAnalysis.WebProductCylinder.isRegular_marked_iff isOriented_atlas).2 hr,
    fun d => (GaugeAnalysis.WebProductCylinder.hasIndex_marked_iff isOriented_atlas hc d).trans (hd d)⟩

open InstantonFloer.Admissible.TorusModel (atlas metric) in
open GaugeAnalysis.WebProductCylinder GaugeAnalysis.WebObstructed GaugeAnalysis.WebIndexValue in
/-- Without twist and marking the product connection on the same space is an instanton at which the
operator is injective and not onto.  Its index is `-12` and no other, so this cobordism is good up
to no index from `-12` on. -/
theorem exists_obstructed_instanton :
    ∃ (X : CylinderCobordism metric ([] : Perturbation atlas ∅ ∅) metric
        ([] : Perturbation atlas ∅ ∅) (univ ×ˢ ∅) (univ ×ˢ ∅) (univ ×ˢ ∅)) (T : X.Triple),
      X.IsInstanton T ∧ (∀ u ∈ X.variations T, X.SolvesLinearized T u 0 → u = 0) ∧
        ¬ X.IsRegular T ∧ (∀ d, X.HasIndex T d ↔ d = -12) ∧ ∀ k, -12 ≤ k → ¬ X.IsGoodUpTo k := by
  refine ⟨torusCylinder, _, isInstanton_product,
    fun u hu h => ?_, not_isRegular_cobordism, fun _ => hasIndex_cobordism,
    fun _ hk => not_isGoodUpTo hk⟩
  have h1 := ((pathIso isOriented_atlas (form_window productConnection.form)
    productConnection.spin).rel u hu 0 (Submodule.zero_mem _)).1
      ((solvesLinearized_nil_iff isOriented_atlas hu.1 0).1 h)
  change AgreeOnCharts (linearizedOperator metric _ _
    (fun t => (timePath (form productConnection.form) t).2) (timePath u)) (targetPath 0) at h1
  have hz : (0 : ℝ → FramePair atlas) = pairOf (0 : Quadruples) := by
    funext t
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
      · simp [pairOf, fieldOf, valueAt]
        exact fun _ => (map_zero ofEntries).symm
  rw [timePath_form, map_zero] at h1
  obtain ⟨δ, hδ, F, hF, hF', hop⟩ :=
    exists_components_image productConnection.spin (timePath_mem hu) 0 hz h1
  have h0 : F = 0 := funext fun k => funext fun l => congrFun (eq_zero_of_cylinderOp_periodic hδ
    (fun j => hF' j l) fun j p => congrFun (congrFun (congrFun hop j) l) p) k
  rw [← ofPath_timePath hu.1, ← hF, h0, ← hz, map_zero]
  rfl

open InstantonFloer.Admissible.TorusModel (atlas metric) in
open GaugeAnalysis.WebObstructed in
/-- The limits are part of the datum: with another flat connection named at the far end the
linearised equation is the same, and there is no index. -/
theorem exists_limit_no_index :
    ∃ (X : CylinderCobordism metric ([] : Perturbation atlas ∅ ∅) metric
        ([] : Perturbation atlas ∅ ∅) (univ ×ˢ ∅) (univ ×ˢ ∅) (univ ×ˢ ∅)) (T : X.Triple)
      (β : MarkedConnection atlas ∅ ∅), X.HasIndex T (-12) ∧
        (∀ u v, X.SolvesLinearized (T.1, T.2.1, β) u v ↔ X.SolvesLinearized T u v) ∧
          ∀ d, ¬ X.HasIndex (T.1, T.2.1, β) d :=
  ⟨_, _, turnedConnection, hasIndex_cobordism.2 rfl, fun _ _ => solvesLinearized_turned_iff,
    not_hasIndex_turned⟩

open FarTopology.Excision.SphereCircle (Y curve) in
open GaugeAnalysis.WebSphereCircle in
/-- On the line times the marked circle times sphere, which has no critical points, nothing is
counted: there is no instanton, so it is good up to every index, and it induces zero. -/
theorem exists_cobordism_without_instanton :
    ∃ (a : FloerData 𝓘(ℝ, Coord 3) (∅ : Set Y) univ curve)
      (X : CylinderCobordism a.metric a.perturbation a.metric a.perturbation (univ ×ˢ ∅)
        (univ ×ˢ univ : Set (ℝ × Y)) (univ ×ˢ curve)),
      (∀ T, ¬ X.IsInstanton T) ∧ (∀ k, X.IsGoodUpTo k) ∧
        ∀ f : a.homology →ₗ[ZMod 2] a.homology, X.InducesMap f ↔ f = 0 :=
  have h T := (not_isInstanton_not_hasIndex T).1
  ⟨floerData, cylinder, h, isGoodUpTo_cylinder, fun _ => cylinder.inducesMap_iff_eq_zero
    (isGoodUpTo_cylinder 1) fun T hT => (h T hT).elim⟩

open GaugeAnalysis.WebTemporalGauge (productCylinder) in
/-- **The product cylinder induces the identity.**  Over a closed bifold whose data are good without
perturbation each generator goes to itself: the instantons of index zero that start at it are
isomorphic and count once. -/
theorem product_inducesMap_iff {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] {S U w : Set M}
    {a : FloerData I S U w} (h : a.perturbation = []) (hc : ∀ i, Convex ℝ (a.atlas.domain i)) :
    (productCylinder a).chainMap = LinearMap.id ∧
      ∀ f : a.homology →ₗ[ZMod 2] a.homology,
        (productCylinder a).InducesMap f ↔ f = LinearMap.id :=
  ⟨GaugeAnalysis.WebTemporalGauge.chainMap_productCylinder h hc,
    GaugeAnalysis.WebTemporalGauge.inducesMap_productCylinder_iff h hc⟩

open GaugeAnalysis.WebTemporalGauge (productCylinder) in
open GaugeAnalysis.WebTorusComplex (torusData) in
/-- The flat three-torus marked along a circle has two generators and homology of dimension two, on
which its product cylinder induces the identity and no other map. -/
theorem torusCylinder_inducesMap_iff :
    Nat.card torusData.CriticalClass = 2 ∧ Module.finrank (ZMod 2) torusData.homology = 2 ∧
      ∀ f : torusData.homology →ₗ[ZMod 2] torusData.homology,
        (productCylinder torusData).InducesMap f ↔ f = LinearMap.id :=
  ⟨GaugeAnalysis.WebTorusComplex.card_criticalClass, GaugeAnalysis.WebTorusComplex.finrank_homology,
    (product_inducesMap_iff rfl fun _ => convex_ball _ _).2⟩

/-! ### The flat cylinder -/

section Flat

open FlatCylinder

/-- The line times space as a cobordism from space to itself. -/
def flatCobordism :
    CylinderCobordism flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) (∅ : Set (ℝ × Coord 3)) univ ∅ where
  atlas := lineCharts
  isOriented := isOriented_lineCharts
  convex_domain i := convex_window i
  metric := lineFlat
  left :=
    { index := fun _ => some false
      axes_index := fun _ => rfl
      domain_index := fun _ => rfl
      chart_index := fun _ t _ x _ => by
        change flatChart 1 (timeCons t x) = (t, x)
        rw [flatChart, signAct_one]
        exact Prod.ext rfl (coord_ext fun _ => rfl)
      gram_index := fun _ t _ x _ => by
        ext a b
        cases a using Fin.cases <;> cases b using Fin.cases <;>
          simp [flatLineMetric, flatMetric, productGram, Matrix.one_apply, Fin.succ_inj,
            (Fin.succ_ne_zero _).symm] }
  right :=
    { index := fun _ => some true
      axes_index := fun _ => rfl
      domain_index := fun _ => rfl
      chart_index := fun _ t _ x _ => by
        change flatChart 1 (timeCons t x) = (t, x)
        rw [flatChart, signAct_one]
        exact Prod.ext rfl (coord_ext fun _ => rfl)
      gram_index := fun _ t _ x _ => by
        ext a b
        cases a using Fin.cases <;> cases b using Fin.cases <;>
          simp [flatLineMetric, flatMetric, productGram, Matrix.one_apply, Fin.succ_inj,
            (Fin.succ_ne_zero _).symm] }
  marking_left _ _ := ⟨rfl, rfl⟩
  marking_right _ _ := ⟨rfl, rfl⟩
  leftCollar := 1
  rightCollar := 1
  collar_pos := ⟨one_pos, one_pos⟩
  leftPerturbation := plainEnd (smoothAtlas 3) univ ∅
  rightPerturbation := plainEnd (smoothAtlas 3) univ ∅

/-- Without terms no perturbation acts on an end. -/
theorem term_nil (η : EndPerturbation (smoothAtlas 3) univ ∅) (h : η.auxiliary = [])
    {P : BifoldBundle (smoothAtlas 3)} (L : SpinLift P ((univ : Set (Coord 3)) \ (∅ ∪ ∅))) (s : ℝ)
    (B : FrameOneForm (smoothAtlas 3)) (i : (smoothAtlas 3).Index) (x : Coord 3) (μ : Fin 3) :
    η.term flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) L s B i x μ = 0 := by
  simp only [EndPerturbation.term, h, gradient_nil_eq]
  show η.cutoff s • (0 : End3) + η.bump s • (0 : End3) = 0
  rw [smul_zero_end, smul_zero_end, add_zero]

/-- The triple of a path form with the limit `a J dx` at both ends. -/
def flatTriple {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c a : ℝ) : flatCobordism.Triple :=
  (pathMarked hf c, spaceMarked a, spaceMarked a)

/-- A connection `(c + f(t)) J dx` with `f` zero on an end tends to the flat one there. -/
theorem isAsymptotic_pathMarked {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) {T T' : Set ℝ}
    (e : ProductEnd lineFlat flatMetric T) (hw : window (e.index ()) = T) (hT : IsOpen T)
    (hT' : T' ⊆ T) (h0 : ∀ t ∈ T, f t = 0) :
    e.IsAsymptotic (pathMarked hf c) (spaceMarked c) T' := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, ?_⟩
  · rintro p ⟨-, rfl⟩
    refine ⟨e.index (), Prod.ext rfl (Set.ext fun z => ?_)⟩
    change z 0 ∈ window (e.index ()) ∧ spaceProj z ∈ univ ↔
      z 0 ∈ T ∧ spacePart z ∈ (univ : Set (Coord 3)) \ (∅ ∪ ∅)
    rw [hw]
    simp
  · refine isExpSmall_of_eventually hT hT' fun t ht i x =>
      ⟨(sub_zero _).trans (if_neg fun h => by simp at h), fun μ => ?_⟩
    change pathForm f c (e.index i) (timeCons t x) μ.succ -
      (if μ = 0 then c • generator else 0) = 0
    have ht' : (timeCons t x) 0 ∈ window (e.index i) := hw.symm ▸ ht
    have hft : f ((timeCons t x) 0) = 0 := h0 t ht
    fin_cases μ <;> simp [pathForm, ht', hft, Fin.ext_iff]

/-- A connection `(c + f(t)) J dx` with `f` zero on an end solves the equation of instantons
there. -/
theorem solvesEquation_pathMarked {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) {T : Set ℝ}
    (e : ProductEnd lineFlat flatMetric T) (hw : window (e.index ()) = T) (hT : IsOpen T)
    (h0 : ∀ t ∈ T, f t = 0) {η : EndPerturbation (smoothAtlas 3) univ ∅} (hη : η.auxiliary = [])
    (dist : ℝ → ℝ) : e.SolvesEquation [] η dist (pathMarked hf c) (spaceMarked c) := by
  intro i t ht x _ μ
  have hF : ∀ μ ν, curvature (pathForm f c) (e.index i) (timeCons t x) μ ν = 0 := fun μ ν => by
    have hd : deriv f ((timeCons t x) 0) = 0 := by
      have ev : f =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hT.mem_nhds ht] with s hs using h0 s hs
      exact ev.deriv_eq.trans (deriv_const t 0)
    simp [curvature_pathForm hf c (e.index i) (z := timeCons t x) (hw.symm ▸ ht), hd,
      zero_smul_end]
  have hx : x ∈ (smoothAtlas 3).domain i := trivial
  rw [term_nil _ hη, add_zero]
  simp only [starTwo, ← curvature_slice e _ ht hx]
  simp [pathMarked, hF, smul_zero_end]

/-- A constant flat connection is an instanton. -/
theorem flat_isInstanton (c : ℝ) :
    flatCobordism.IsInstanton (flatTriple (f := fun _ => 0) contDiff_const c c) := by
  refine ⟨spaceMarked_critical c, spaceMarked_critical c,
    isAsymptotic_pathMarked contDiff_const c flatCobordism.left rfl isOpen_Iio
      (fun t (ht : t ≤ -1) => show t < 0 by linarith) fun _ _ => rfl,
    isAsymptotic_pathMarked contDiff_const c flatCobordism.right rfl isOpen_Ioi
      (fun t (ht : 2 ≤ t) => show 1 < t by linarith) fun _ _ => rfl, fun j z hz _ μ ν => ?_,
    solvesEquation_pathMarked contDiff_const c _ rfl isOpen_Iio (fun _ _ => rfl) rfl _,
    solvesEquation_pathMarked contDiff_const c _ rfl isOpen_Ioi (fun _ _ => rfl) rfl _⟩
  have hF : ∀ μ ν, curvature (pathForm (fun _ => 0) c) j z μ ν = 0 := fun μ ν => by
    simp [curvature_pathForm contDiff_const c j hz.1, zero_smul_end]
  change selfDualPart lineFlat (curvature (pathForm (fun _ => 0) c)) j z μ ν = 0
  simp [selfDualPart, starFour, hF, smul_zero_end]

/-- A bump in time is not anti-self-dual over the compact part, so no instanton. -/
theorem not_isInstanton_bump :
    ¬ flatCobordism.IsInstanton (flatTriple contDiff_timeBump 0 0) := fun h => by
  obtain ⟨t, ht, hne⟩ := exists_deriv_timeBump
  have hz : (timeCons t (0 : Coord 3)) ∈ lineCharts.domain none := ⟨trivial, trivial⟩
  have hI : (flatChart 1 (timeCons t (0 : Coord 3))).1 ∈ Icc (0 : ℝ) 1 := by
    rw [flatChart, signAct_one]
    exact ht
  have e := h.2.2.2.2.1 none _ hz hI 0 (Fin.succ 0)
  change selfDualPart lineFlat (curvature (pathForm timeBump 0)) none _ 0 (Fin.succ 0) = 0 at e
  have hc := fun μ ν => curvature_pathForm contDiff_timeBump 0 none
    (z := timeCons t (0 : Coord 3)) (mem_univ _) μ ν
  have hg : lineFlat.gram none (timeCons t (0 : Coord 3)) = productGram 1 := by
    ext a b
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [flatLineMetric, productGram, Matrix.one_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]
  have hanti : ∀ μ ν, curvature (pathForm timeBump 0) none (timeCons t (0 : Coord 3)) ν μ =
      -curvature (pathForm timeBump 0) none (timeCons t (0 : Coord 3)) μ ν := fun μ ν => by
    rw [hc, hc]
    module
  simp only [selfDualPart, starFour_product _ _ _ hg hanti, hc] at e
  simp [zero_smul_end, smul_zero_end] at e
  have e' : ((2 : ℝ)⁻¹ * deriv timeBump ((timeCons t (0 : Coord 3)) 0)) • generator = 0 := by
    rw [mul_smul]
    exact e
  have e'' := congrArg (fun u : End3 => u (EuclideanSpace.single 1 1) 2) e'
  simp [generator, ofMatrix_apply, timeCons] at e''
  exact hne e''

/-- The bump has limits and solves the equations on both ends: it lacks only the equation over the
compact part. -/
theorem exists_limits_not_isInstanton : ∃ (X : CylinderCobordism flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) (∅ : Set (ℝ × Coord 3)) univ ∅) (T : X.Triple),
    X.HasLimits T ∧
      X.left.SolvesEquation [] X.leftPerturbation (fun t => -t - X.leftCollar) T.1 T.2.1 ∧
        X.right.SolvesEquation [] X.rightPerturbation (fun t => t - 1 - X.rightCollar) T.1 T.2.2 ∧
          ¬ X.IsInstanton T := by
  have hl : ∀ t ∈ Iio (0 : ℝ), timeBump t = 0 := fun t (ht : t < 0) =>
    timeBump_eq_zero (.inl (by linarith))
  have hr : ∀ t ∈ Ioi (1 : ℝ), timeBump t = 0 := fun t (ht : 1 < t) =>
    timeBump_eq_zero (.inr (by linarith))
  exact ⟨flatCobordism, flatTriple contDiff_timeBump 0 0,
    ⟨spaceMarked_critical 0, spaceMarked_critical 0,
    isAsymptotic_pathMarked contDiff_timeBump 0 flatCobordism.left rfl isOpen_Iio
      (fun t (ht : t ≤ -1) => show t < 0 by linarith) hl,
    isAsymptotic_pathMarked contDiff_timeBump 0 flatCobordism.right rfl isOpen_Ioi
      (fun t (ht : 2 ≤ t) => show 1 < t by linarith) hr⟩,
    solvesEquation_pathMarked contDiff_timeBump 0 _ rfl isOpen_Iio hl rfl _,
    solvesEquation_pathMarked contDiff_timeBump 0 _ rfl isOpen_Ioi hr rfl _, not_isInstanton_bump⟩

/-- With another limit the connection does not decay, so is no instanton. -/
theorem not_isInstanton_wrong_limit :
    ¬ flatCobordism.IsInstanton (flatTriple (f := fun _ => 0) contDiff_const 1 0) := fun h => by
  obtain ⟨δ, hδ, hb⟩ := h.2.2.1.2.2.2
  obtain ⟨K, hK⟩ := hb () {0} isCompact_singleton (subset_univ _) 0
  have hg : 0 < ‖generator‖ := norm_pos_iff.2 fun e => by
    have := congrArg (fun u : End3 => u (EuclideanSpace.single 1 1) 2) e
    simp [generator, ofMatrix_apply] at this
  set n : ℝ := max 1 ((|K| / ‖generator‖) / δ)
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn : |K| / ‖generator‖ ≤ δ * n := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).1 (le_max_right _ _)
  have hw : (timeCons (-n) (0 : Coord 3)) 0 ∈ window (some false) := by
    change -n < 0
    linarith
  have h1 := (hK (-n) (by change -n ≤ -1; linarith) 0 rfl).2 0
  rw [norm_iteratedFDeriv_zero] at h1
  change ‖pathForm (fun _ => 0) 1 (some false) (timeCons (-n) 0) 1 -
    (if (0 : Fin 3) = 0 then (0 : ℝ) • generator else 0)‖ ≤ _ at h1
  simp [pathForm, hw, zero_smul_end, abs_of_nonneg (zero_le_one.trans hn1)] at h1
  have h2 : ‖generator‖ * (1 + δ * n) ≤ |K| := by
    have h3 : ‖generator‖ * Real.exp (δ * n) ≤ |K| :=
      calc ‖generator‖ * Real.exp (δ * n)
          ≤ K * Real.exp (-(δ * n)) * Real.exp (δ * n) := by gcongr
        _ = K := by rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ |K| := le_abs_self K
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hg.le) h3
    linarith [Real.add_one_le_exp (δ * n)]
  rw [div_le_iff₀ hg] at hn
  nlinarith

/-- The limit is a connection and not only a marked bundle: what tends to `J dx` does not tend to
the trivial connection on the same marked bundle. -/
theorem exists_not_isAsymptotic_form : ∃ (e : ProductEnd lineFlat flatMetric (Ioi 1))
      (c : MarkedConnection lineCharts univ ∅) (α : MarkedConnection (smoothAtlas 3) univ ∅)
      (β : FrameOneForm (smoothAtlas 3)) (hβ : α.bundle.IsConnection β),
    e.IsAsymptotic c α (Ici 2) ∧
      ¬ e.IsAsymptotic c { α with form := β, isConnection := hβ } (Ici 2) := by
  refine ⟨flatCobordism.right, pathMarked (f := fun _ => 0) contDiff_const 1, spaceMarked 1,
    (spaceMarked 0).form, (spaceMarked 0).isConnection,
    isAsymptotic_pathMarked contDiff_const 1 flatCobordism.right rfl isOpen_Ioi
      (fun t (ht : 2 ≤ t) => show 1 < t by linarith) fun _ _ => rfl,
    fun h => GaugeAnalysis.WebsExamples.not_isExpSmall_of_eq (fun t ht => ?_) h.2.2.2⟩
  change pathForm (fun _ => 0) 1 (some true) (timeCons t 0) 1 -
    (if (0 : Fin 3) = 0 then (0 : ℝ) • generator else 0) = generator
  simp [pathForm, window, timeCons, ht, zero_smul_end]

section Curved

open Supplements.CurvedConnection

/-- On an end over space the curved connection tends to the product connection and solves the
equation of instantons, if nothing perturbs. -/
theorem curved_end {T T' : Set ℝ} (e : ProductEnd lineFlat flatMetric T) {j : Option Bool}
    (hj : e.index () = j) (hw : window j = T) (hT : IsOpen T) (hT' : T' ⊆ T)
    (η : EndPerturbation (smoothAtlas 3) univ ∅) (hη : η.auxiliary = []) (dist : ℝ → ℝ) :
    e.IsAsymptotic connection (spaceMarked 0) T' ∧
      e.SolvesEquation ([] : Perturbation (smoothAtlas 3) univ ∅) η dist connection
        (spaceMarked 0) := by
  have hw' {t : ℝ} (ht : t ∈ T) (i : (smoothAtlas 3).Index) (x : Coord 3) :
      (timeCons t x) 0 ∈ window (e.index i) := by
    rw [show e.index i = j from hj, hw]
    exact ht
  have hs {t : ℝ} (ht : t ∈ T) : e.slice connection.form t = sliceForm t :=
    funext fun i => funext fun x => funext fun μ => form_eq (hw' ht i x) μ.succ
  refine ⟨⟨fun _ _ _ _ _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, ?_⟩,
    fun i t ht x _ μ => ?_⟩
  · rintro p ⟨-, rfl⟩
    refine ⟨e.index (), Prod.ext rfl (Set.ext fun z => ?_)⟩
    change z 0 ∈ window (e.index ()) ∧ spaceProj z ∈ univ ↔
      z 0 ∈ T ∧ spacePart z ∈ (univ : Set (Coord 3)) \ (∅ ∪ ∅)
    rw [show window (e.index ()) = T from hj ▸ hw]
    simp
  · refine isExpSmall_of_eq hT hT' fun t ht i x => ⟨?_, fun μ => ?_⟩
    · change form (e.index i) (timeCons t x) 0 - 0 = 0
      rw [form_eq (hw' ht i x), sub_zero]
      simp [component, coefficient, zero_smul_end]
    · change e.slice connection.form t i x μ - (if μ = 0 then (0 : ℝ) • generator else 0) = _
      rw [hs ht]
      simp [zero_smul_end]
  · rw [term_nil _ hη, add_zero, hs ht]
    change curvature form _ _ _ _ + _ = 0
    rw [curvature_form (hw' ht i x)]
    simp only [starTwo, curvature_sliceForm]
    fin_cases μ <;> simp [flatMetric, Matrix.one_apply, zero_smul_end, entry, coefficient,
      direction, complexPart, timeCons, joinTime, Fin.sum_univ_succ]
    all_goals module

/-- **A curved instanton:** on the line times flat space. -/
theorem curved_isInstanton :
    flatCobordism.IsInstanton (connection, spaceMarked 0, spaceMarked 0) := by
  have hl := curved_end flatCobordism.left (j := some false) (T' := Iic (-1)) rfl rfl isOpen_Iio
    (fun t (ht : t ≤ -1) => show t < 0 by linarith) (plainEnd (smoothAtlas 3) univ ∅) rfl
    fun t => -t - 1
  have hr := curved_end flatCobordism.right (j := some true) (T' := Ici 2) rfl rfl isOpen_Ioi
    (fun t (ht : 2 ≤ t) => show 1 < t by linarith) (plainEnd (smoothAtlas 3) univ ∅) rfl
    fun t => t - 1 - 1
  refine ⟨spaceMarked_critical 0, spaceMarked_critical 0, hl.1, hr.1, fun i z hz _ => ?_, hl.2,
    hr.2⟩
  have hg : lineFlat.gram i z = blockOne 1 := by
    ext a b
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [flatLineMetric, blockOne, Matrix.one_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]
  have hF : ∀ μ ν, curvature form i z μ ν = entry z μ ν • generator := curvature_form hz.1
  have hs : ∀ μ ν, curvature form i z ν μ = -curvature form i z μ ν := fun μ ν => by
    rw [hF, hF, entry, entry]
    module
  have h := GaugeAnalysis.WebProductCylinder.selfDualPart_spec (g := lineFlat) hg Matrix.isHermitian_one
    (by simp) hs
  refine GaugeAnalysis.WebProductCylinder.selfDual_ext (g := lineFlat) (β' := 0) hg
    Matrix.isHermitian_one h.1 (fun _ _ => neg_zero.symm) h.2 (fun μ ν => ?_) fun μ => ?_
  · have h0 : ∀ a b, (0 : FrameTwoForm lineCharts) i z a b = 0 := fun _ _ => rfl
    simp [selfDualPart, starFour, h0, smul_zero_end]
  · change selfDualPart lineFlat (curvature form) i z 0 μ.succ = 0
    simp only [selfDualPart, starFour_product (g := lineFlat) _ _ _ hg hs, hF]
    fin_cases μ <;> simp [Matrix.one_apply, smul_zero_end, zero_smul_end, entry, coefficient,
      direction, complexPart, Fin.sum_univ_succ]
    all_goals module

/-- So an instanton need not be flat; between the ends its curvature is not self-dual. -/
theorem exists_curved_instanton :
    ∃ (X : CylinderCobordism flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric
        ([] : Perturbation (smoothAtlas 3) univ ∅) (∅ : Set (ℝ × Coord 3)) univ ∅) (T : X.Triple),
      X.IsInstanton T ∧ ∃ i, ∃ z ∈ X.atlas.domain i, (X.atlas.chart i z).1 ∈ Icc 0 1 ∧ ∃ μ ν,
        selfDualPart X.metric (curvature T.1.form) i z μ ν ≠ curvature T.1.form i z μ ν := by
  have h1 : (timeCons (1 / 2) (0 : Coord 3)) ∈ lineCharts.domain none := ⟨trivial, trivial⟩
  have h2 : (flatChart 1 (timeCons (1 / 2) (0 : Coord 3))).1 ∈ Icc (0 : ℝ) 1 := by
    rw [flatChart, signAct_one]
    exact show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num
  refine ⟨flatCobordism, _, curved_isInstanton, none, _, h1, h2, 0, 2, fun h => ?_⟩
  have h3 := ((curved_isInstanton.2.2.2.2.1 none _ h1 h2 0 2).symm.trans h).trans
    (curvature_form (j := none) h1.1 0 2)
  have h4 := congrArg (fun u : End3 => u (EuclideanSpace.single 1 1) 2) h3
  have h5 : (gaussDeriv (1 / 2 : ℝ)).re = -Real.exp (-(1 / 2) ^ 2) := by
    rw [re_gaussDeriv]
    ring
  simp [generator, ofMatrix_apply, entry, coefficient, direction, complexPart, timeCons,
    Fin.sum_univ_succ] at h4 h5
  exact neg_ne_zero.2 (Real.exp_ne_zero _) (h4.trans h5).symm

/-- On an end too it may be curved: the sign before the star is that of the anti-self-dual
equation. -/
theorem exists_curved_end :
    ∃ (e : ProductEnd lineFlat flatMetric (Iio 0)) (η : EndPerturbation (smoothAtlas 3) univ ∅),
      η.auxiliary = [] ∧ ∀ dist, e.SolvesEquation ([] : Perturbation (smoothAtlas 3) univ ∅) η dist
        connection (spaceMarked 0) :=
  ⟨flatCobordism.left, plainEnd (smoothAtlas 3) univ ∅, rfl, fun dist =>
    (curved_end flatCobordism.left (j := some false) rfl rfl isOpen_Iio subset_rfl _ rfl dist).2⟩

/-- The limit at the far end is part of an instanton: another critical point may not be named. -/
theorem exists_not_isInstanton_limit :
    ∃ (X : CylinderCobordism flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric
        ([] : Perturbation (smoothAtlas 3) univ ∅) (∅ : Set (ℝ × Coord 3)) univ ∅) (T : X.Triple)
      (β : MarkedConnection (smoothAtlas 3) univ ∅),
      X.rightPerturbation.auxiliary = [] ∧ X.IsInstanton T ∧
        β.form ∈ criticalForms flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) β.spin ∧
          ¬ X.IsInstanton (T.1, T.2.1, β) := by
  refine ⟨flatCobordism, _, spaceMarked 0, rfl, flat_isInstanton 1, spaceMarked_critical 0,
    fun h => GaugeAnalysis.WebsExamples.not_isExpSmall_of_eq (fun t ht => ?_) h.2.2.2.1.2.2.2⟩
  change pathForm (fun _ => 0) 1 (some true) (timeCons t 0) 1 -
    (if (0 : Fin 3) = 0 then (0 : ℝ) • generator else 0) = generator
  simp [pathForm, window, timeCons, ht, zero_smul_end]

end Curved

/-- A form that grows to `J dx` far right is no variation: the decay is asked at both ends. -/
theorem not_mem_variations_step :
    pathForm Real.smoothTransition 0 ∉
      flatCobordism.variations (flatTriple (f := fun _ => 0) contDiff_const 0 0) := fun h => by
  refine GaugeAnalysis.WebsExamples.not_isExpSmall_of_eq (fun t ht => ?_) h.2.2
  change pathForm Real.smoothTransition 0 (some true) (timeCons t 0) 1 = generator
  simp [pathForm, window, timeCons, ht, Real.smoothTransition.one_of_one_le ht.le]

open GaugeAnalysis.WebsExamples in
/-- On an end too the gauge is fixed: a bump in time of `J dt` there does not solve the homogeneous
equation. -/
theorem not_solvesLinearized_timeBump :
    ¬ flatCobordism.SolvesLinearized (flatTriple (f := fun _ => 0) contDiff_const 0 0)
      (timeForm fun t => timeBump (t + 1)) 0 := fun h => by
  obtain ⟨t, -, hne⟩ := exists_deriv_timeBump
  have hf : ContDiff ℝ ∞ fun t => timeBump (t + 1) :=
    contDiff_timeBump.comp (contDiff_id.add contDiff_const)
  have e := h.1 none (timeCons (t - 1) (0 : Coord 3)) ⟨trivial, trivial⟩
  change covAdjoint lineFlat (pathForm (fun _ => 0) 0) (timeForm fun t => timeBump (t + 1)) none
    (timeCons (t - 1) (0 : Coord 3)) = 0 at e
  rw [covAdjoint_timeForm hf (mem_univ _)] at e
  have e' := congrArg (fun u : End3 => u (EuclideanSpace.single 1 1) 2) e
  simp [generator, ofMatrix_apply, deriv_comp_add_const, timeCons] at e'
  exact hne e'

open GaugeAnalysis.WebsExamples in
/-- An anti-self-dual bump is no obstruction. -/
theorem not_mem_obstructions_antiSelfDual :
    ((0 : FrameZeroForm lineCharts), antiSelfDualForm timeBump) ∉
      flatCobordism.obstructions (flatTriple (f := fun _ => 0) contDiff_const 0 0) := fun h => by
  have hz : timeCons (1 / 2) (0 : Coord 3) ∈ lineCharts.domain none := ⟨trivial, trivial⟩
  have e := h.2.2.1 none _ hz 0 (Fin.succ 0)
  have hg : lineFlat.gram none (timeCons (1 / 2) (0 : Coord 3)) = productGram 1 := by
    ext a b
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [flatLineMetric, productGram, Matrix.one_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]
  have hanti : ∀ μ ν, antiSelfDualForm timeBump none (timeCons (1 / 2) (0 : Coord 3)) ν μ =
      -antiSelfDualForm timeBump none (timeCons (1 / 2) (0 : Coord 3)) μ ν := fun μ ν =>
    (isTwoForm_antiSelfDualForm contDiff_timeBump).2.2.2.1 none _ μ ν
  change selfDualPart lineFlat (antiSelfDualForm timeBump) none _ 0 (Fin.succ 0) =
    antiSelfDualForm timeBump none _ 0 (Fin.succ 0) at e
  simp only [selfDualPart, starFour_product _ _ _ hg hanti] at e
  have e' := congrArg (fun u : End3 => u (EuclideanSpace.single 1 1) 2) e
  simp [antiSelfDualForm, antiSelfDualSigns, Fin.sum_univ_three, Matrix.one_apply, timeCons,
    generator, ofMatrix_apply, window] at e'
  norm_num [timeBump, Real.smoothTransition.one_of_one_le] at e'

open Classical in
/-- The function `J` switched on between the times zero and one. -/
def stepZeroForm : FrameZeroForm lineCharts :=
  fun j z => if z 0 ∈ window j then Real.smoothTransition (z 0) • generator else 0

open GaugeAnalysis.WebsExamples in
/-- A function that stays `J` far right is no obstruction: the target decays at both ends. -/
theorem not_mem_obstructions_step :
    (stepZeroForm, (0 : FrameTwoForm lineCharts)) ∉
      flatCobordism.obstructions (flatTriple (f := fun _ => 0) contDiff_const 0 0) := fun h => by
  obtain ⟨δ, hδ, hb⟩ := h.2.2.2.2
  refine not_isExpSmall_of_eq (u := fun t => ((0 : FrameZeroForm (smoothAtlas 3)), fun i x _ =>
    (flatCobordism.right.formPath (stepZeroForm, 0) t).1 i x)) (fun t ht => ?_)
    ⟨δ, hδ, fun i C hC hs k => (hb i C hC hs k).imp fun c hc t ht x hx =>
      ⟨?_, fun _ => (hc t ht x hx).1⟩⟩
  · change stepZeroForm (some true) (timeCons t 0) = generator
    simp [stepZeroForm, window, timeCons, ht, Real.smoothTransition.one_of_one_le ht.le]
  · simpa using (norm_nonneg _).trans (hc t ht x hx).1

open GaugeAnalysis.WebsExamples in
/-- The time component decays too: a connection with the time component `J` is, with any two limits,
neither an instanton nor a connection with an index. -/
theorem timeComponent_no_instanton (α β : MarkedConnection (smoothAtlas 3) univ ∅) :
    ¬ flatCobordism.IsInstanton (timeMarked (f := fun _ => 1) contDiff_const, α, β) ∧
      ∀ d, ¬ flatCobordism.HasIndex (timeMarked (f := fun _ => 1) contDiff_const, α, β) d := by
  have key : ¬ flatCobordism.right.IsAsymptotic (timeMarked (f := fun _ => 1) contDiff_const) β
      (Ici 2) :=
    not_isAsymptotic_timeMarked flatCobordism.right contDiff_const (fun _ _ => rfl) β
  exact ⟨fun h => key h.2.2.2.1, fun d h => key h.1.2.2.2⟩

open GaugeAnalysis.WebsExamples in
/-- An instanton need not be in temporal gauge on an end: the flat connection with a bump in time
of `J dt` on the right end is one. -/
theorem timeBump_isInstanton :
    flatCobordism.IsInstanton (timeMarked (f := fun t => timeBump (t - 1))
      (contDiff_timeBump.comp (contDiff_id.sub contDiff_const)), spaceMarked 0, spaceMarked 0) ∧
      ∃ z ∈ lineCharts.domain (some true), timeForm (fun t => timeBump (t - 1)) (some true) z 0 ≠
        0 := by
  have hf : ContDiff ℝ ∞ fun t => timeBump (t - 1) :=
    contDiff_timeBump.comp (contDiff_id.sub contDiff_const)
  refine ⟨⟨spaceMarked_critical 0, spaceMarked_critical 0,
    isAsymptotic_timeMarked flatCobordism.left hf rfl isOpen_Iio subset_rfl
      (fun t (ht : t ≤ -1) => show t < 0 by linarith)
      fun t (ht : t < 0) => timeBump_eq_zero (.inl (by linarith)),
    isAsymptotic_timeMarked flatCobordism.right hf rfl (O := Ioi (7 / 4)) isOpen_Ioi
      (fun t (ht : 7 / 4 < t) => show 1 < t by linarith)
      (fun t (ht : 2 ≤ t) => show 7 / 4 < t by linarith)
      fun t (ht : 7 / 4 < t) => timeBump_eq_zero (.inr (by linarith)),
    fun j z hz _ μ ν => ?_, fun i t ht x _ μ => ?_, fun i t ht x _ μ => ?_⟩,
    timeCons (3 / 2) 0, ⟨show (1 : ℝ) < 3 / 2 by norm_num, trivial⟩, fun h => ?_⟩
  · change selfDualPart lineFlat (curvature (timeForm fun t => timeBump (t - 1))) j z μ ν = 0
    have hF := fun a b => curvature_timeForm hf (j := j) (z := z) hz.1 a b
    simp [selfDualPart, starFour, hF, smul_zero_end]
  · change curvature (timeForm fun t => timeBump (t - 1)) (some false) (timeCons t x) 0 μ.succ +
      starTwo flatMetric (curvature (flatCobordism.left.slice
        (timeForm fun t => timeBump (t - 1)) t)) i x μ + _ = 0
    have hS : ∀ a b, curvature (flatCobordism.left.slice
        (timeForm fun t => timeBump (t - 1)) t) i x a b = 0 :=
      curvature_slice_timeForm flatCobordism.left _ t i x
    rw [term_nil _ rfl, curvature_timeForm hf (j := some false) (z := timeCons t x) ht]
    simp [starTwo, hS, smul_zero_end]
  · change curvature (timeForm fun t => timeBump (t - 1)) (some true) (timeCons t x) 0 μ.succ +
      starTwo flatMetric (curvature (flatCobordism.right.slice
        (timeForm fun t => timeBump (t - 1)) t)) i x μ + _ = 0
    have hS : ∀ a b, curvature (flatCobordism.right.slice
        (timeForm fun t => timeBump (t - 1)) t) i x a b = 0 :=
      curvature_slice_timeForm flatCobordism.right _ t i x
    rw [term_nil _ rfl, curvature_timeForm hf (j := some true) (z := timeCons t x) ht]
    simp [starTwo, hS, smul_zero_end]
  · have e := (timeForm_timeCons flatCobordism.right (f := fun t => timeBump (t - 1))
      (show (3 / 2 : ℝ) ∈ Ioi 1 by norm_num) () 0).symm.trans h
    have e' := congrArg (fun u : End3 => u (EuclideanSpace.single 1 1) 2) e
    norm_num [timeBump, Real.smoothTransition.one_of_one_le] at e'
    simp [generator, ofMatrix_apply] at e'

/-- Inside the foam's times the marking is free: it may leave out the slice at the time `1 / 2`. -/
theorem exists_pausedMarking_cobordism :
    Nonempty (CylinderCobordism flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) (∅ : Set (ℝ × Coord 3))
      ({2⁻¹}ᶜ ×ˢ univ) ∅) :=
  ⟨{ atlas := lineCharts
     isOriented := isOriented_lineCharts
     convex_domain := flatCobordism.convex_domain
     metric := lineFlat
     left := flatCobordism.left
     right := flatCobordism.right
     marking_left := fun t ht => ⟨Set.ext fun p => ⟨fun _ => trivial,
       fun _ => ⟨fun h => by rw [mem_singleton_iff] at h; linarith, trivial⟩⟩, rfl⟩
     marking_right := fun t ht => ⟨Set.ext fun p => ⟨fun _ => trivial,
       fun _ => ⟨fun h => by rw [mem_singleton_iff] at h; linarith, trivial⟩⟩, rfl⟩
     leftCollar := 1
     rightCollar := 1
     collar_pos := ⟨one_pos, one_pos⟩
     leftPerturbation := plainEnd (smoothAtlas 3) univ ∅
     rightPerturbation := plainEnd (smoothAtlas 3) univ ∅ }⟩

/-- Marking data that do not restrict to those of the ends carry no cobordism: nothing is marked
on the line times space between two marked spaces. -/
theorem not_exists_unmarked_cobordism :
    IsEmpty (CylinderCobordism flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) (∅ : Set (ℝ × Coord 3)) ∅ ∅) :=
  ⟨fun X => (Set.ext_iff.1 (X.marking_left (-1) (by norm_num)).1 0).2 (mem_univ _)⟩

/-- At the far end they must restrict too: the marking may not stop at the time one. -/
theorem not_exists_halfMarked_cobordism :
    IsEmpty (CylinderCobordism flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) (∅ : Set (ℝ × Coord 3)) (Iio 1 ×ˢ univ) ∅) :=
  ⟨fun X => absurd ((Set.ext_iff.1 (X.marking_right 2 (by norm_num)).1 (0 : Coord 3)).2
    (mem_univ _)).1 (by norm_num)⟩

/-- The reflected atlas belongs to no cobordism: it is not oriented. -/
theorem not_exists_mirrored_cobordism :
    ¬ ∃ X : CylinderCobordism flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) (∅ : Set (ℝ × Coord 3)) univ ∅,
      X.atlas = mirroredCharts := by
  rintro ⟨X, hX⟩
  have hX' : mirroredCharts.IsOriented := hX ▸ X.isOriented
  have hl : mirroredCharts.IsLift (some none) none univ (signAct ![1, -1, 1, 1]) :=
    ⟨isOpen_univ, fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩,
      (contDiff_signAct _).contDiffOn, fun r _ => by
        change flatChart _ _ = flatChart _ r
        simp only [flatChart, mirroredSigns, signAct_self, signAct_one]⟩
  have := hX' (some none) none univ _ hl 0 (mem_univ _)
  rw [jacobian_signAct, Matrix.det_diagonal] at this
  simp [Fin.prod_univ_four] at this
  linarith

/-- Over the complement of a point bundles need not have a frame, so an atlas with such a chart
belongs to no cobordism: over it bundles would be left out of the count. -/
theorem not_exists_holed_cobordism :
    ¬ ∃ X : CylinderCobordism flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) (∅ : Set (ℝ × Coord 3)) univ ∅,
      ∃ i, X.atlas.domain i = ({0}ᶜ : Set (Coord 4)) := by
  rintro ⟨X, i, hi⟩
  have h : Convex ℝ ({0}ᶜ : Set (Coord 4)) := by
    rw [← hi]
    exact X.convex_domain i
  have hx : (EuclideanSpace.single 0 1 : Coord 4) ≠ 0 := by simp
  have hm : (1 / 2 : ℝ) • (EuclideanSpace.single 0 1 : Coord 4) +
      (1 / 2 : ℝ) • (-(EuclideanSpace.single 0 1 : Coord 4)) ∈ ({0}ᶜ : Set (Coord 4)) :=
    h (Set.mem_compl_singleton_iff.2 hx) (Set.mem_compl_singleton_iff.2 (neg_ne_zero.2 hx))
      (by norm_num) (by norm_num) (by norm_num)
  exact Set.mem_compl_singleton_iff.1 hm (by rw [smul_neg, add_neg_cancel])

end Flat

/-! ### The cylinder over no points -/

section Empty

open EmptyModel

/-- The line times the space with no points. -/
def emptyCobordism :
    CylinderCobordism baseData.metric baseData.perturbation baseData.metric baseData.perturbation
      (∅ : Set (ℝ × NoPoints)) univ ∅ where
  atlas := EmptyModel.lineAtlas
  isOriented := nofun
  convex_domain := nofun
  metric := lineMetric
  left := ⟨nofun, nofun, nofun, nofun, nofun⟩
  right := ⟨nofun, nofun, nofun, nofun, nofun⟩
  marking_left _ _ := ⟨rfl, rfl⟩
  marking_right _ _ := ⟨rfl, rfl⟩
  leftCollar := 1
  rightCollar := 1
  collar_pos := ⟨one_pos, one_pos⟩
  leftPerturbation := plainEnd baseAtlas univ ∅
  rightPerturbation := plainEnd baseAtlas univ ∅

/-- All its triples are instantons. -/
theorem empty_isInstanton (T : emptyCobordism.Triple) : emptyCobordism.IsInstanton T := by
  have hA : ∀ {T₀ : Set ℝ} (e : ProductEnd lineMetric baseMetric T₀) (c : MarkedConnection
      EmptyModel.lineAtlas univ ∅) (α : MarkedConnection baseAtlas univ ∅) (T' : Set ℝ),
      e.IsAsymptotic c α T' := fun e c α T' =>
    ⟨fun i => i.elim, fun p => p.1.elim, fun p => p.1.elim, 1, one_pos, fun i => i.elim⟩
  exact ⟨⟨T.2.1.isConnection, fun i => i.elim⟩, ⟨T.2.2.isConnection, fun i => i.elim⟩,
    hA _ _ _ _, hA _ _ _ _, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩

/-- They are regular, and their index is zero and nothing else. -/
theorem empty_isRegular_hasIndex_iff (T : emptyCobordism.Triple) (d : ℤ) :
    emptyCobordism.IsRegular T ∧ (emptyCobordism.HasIndex T d ↔ d = 0) := by
  have hu : ∀ u : FrameOneForm EmptyModel.lineAtlas, u = 0 := fun u => funext nofun
  have hv : ∀ v : FrameZeroForm EmptyModel.lineAtlas × FrameTwoForm EmptyModel.lineAtlas, v = 0 :=
    fun v => Prod.ext (funext nofun) (funext nofun)
  have h0 := solvesLinearized_zero emptyCobordism (T := T)
  have hr : emptyCobordism.IsRegular T := fun v _ => ⟨0, zero_mem_variations _, hv v ▸ h0⟩
  refine ⟨hr, ?_, ?_⟩
  · intro h
    obtain ⟨-, k, m, u, z, rfl, hl, -, -, hz, huniq⟩ := h
    have hk : k = 0 := by
      by_contra h
      exact hl.ne_zero (⟨0, Nat.pos_of_ne_zero h⟩ : Fin k) (hu _)
    have hm : m = 0 := by
      by_contra h
      obtain ⟨c, -, hc⟩ := huniq _ (hz ⟨0, Nat.pos_of_ne_zero h⟩)
      have any : ∀ c₁ : Fin m → ℝ, c₁ = c := fun c₁ =>
        hc c₁ ⟨0, zero_mem_variations _, by convert h0 using 1; exact hv _⟩
      have := congrFun ((any 1).trans (any 0).symm) ⟨0, Nat.pos_of_ne_zero h⟩
      simp at this
    omega
  · rintro rfl
    have hi := empty_isInstanton T
    refine ⟨⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1⟩, 0, 0, Fin.elim0, Fin.elim0, by simp,
      linearIndependent_empty_type, fun j => j.elim0,
      fun r _ _ => by rw [hu r]; exact zero_mem _, fun j => j.elim0, fun y _ => ?_⟩
    exact ⟨Fin.elim0, ⟨0, zero_mem_variations _, by convert h0 using 1; exact hv _⟩,
      fun c _ => funext fun j => j.elim0⟩

/-- It is good up to every index. -/
theorem empty_isGoodUpTo (k : ℤ) : emptyCobordism.IsGoodUpTo k :=
  fun T _ d _ _ => (empty_isRegular_hasIndex_iff T d).1

/-- Its map of chains is the identity: one instanton from the generator to itself. -/
theorem empty_chainMap : emptyCobordism.chainMap = LinearMap.id := by
  have hs : ∀ x y : baseData.CriticalClass, x = y := fun x y =>
    (class_eq x).trans (class_eq y).symm
  have hM : ∀ x y, Nat.card (emptyCobordism.ModuliSpace x y) = 1 := fun x y => by
    let T : emptyCobordism.Triple :=
      (marked 4 _ (ℝ × NoPoints) fun p => no_point p.2, critical.1, critical.1)
    have : Nonempty (emptyCobordism.ZeroInstanton x y) :=
      ⟨⟨T, empty_isInstanton T, ((empty_isRegular_hasIndex_iff T 0).2).2 rfl, hs _ _, hs _ _⟩⟩
    have : Nonempty (emptyCobordism.ModuliSpace x y) := this.map (Quot.mk _)
    have : Subsingleton (emptyCobordism.ModuliSpace x y) :=
      ⟨fun p q => Quot.induction_on₂ p q fun T T' =>
        Quot.sound (exists_isIso (h := fun p => no_point p.2) _ _)⟩
    exact Nat.card_unique
  have : Finite baseData.CriticalClass := by
    have : Subsingleton baseData.CriticalClass := ⟨hs⟩
    infer_instance
  refine Finsupp.lhom_ext fun x v => ?_
  ext y
  rw [← mul_one v, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, Finsupp.smul_apply,
    Finsupp.smul_apply, chainMap_single_apply, hM, hs x y]
  simp

/-- So it induces the identity on homology, and not zero. -/
theorem empty_inducesMap :
    emptyCobordism.InducesMap LinearMap.id ∧ ¬ emptyCobordism.InducesMap 0 := by
  have he : ∀ z : baseData.Chain, emptyCobordism.chainMap z = z := fun z => by
    rw [empty_chainMap]
    rfl
  have hc : emptyCobordism.chainMap ∘ₗ baseData.differential =
      baseData.differential ∘ₗ emptyCobordism.chainMap := by
    rw [empty_chainMap, LinearMap.id_comp, LinearMap.comp_id]
  have hi : emptyCobordism.InducesMap LinearMap.id :=
    (CylinderCobordism.inducesMap_iff_of_comm (empty_isGoodUpTo 1) hc).2 fun z y hy =>
      congrArg Submodule.Quotient.mk (Subtype.ext ((he z.1).symm.trans hy))
  refine ⟨hi, fun h => ?_⟩
  obtain ⟨z, hz⟩ := exists_cycle
  exact hz ((Submodule.Quotient.mk_eq_zero _).1
    (LinearMap.congr_fun (inducesMap_unique _ hi h) (Submodule.Quotient.mk z)))

end Empty

/-! ### The product cobordism -/

section Product

open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open GaugeAnalysis.WebProductCylinder (convex_domain)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w : Set M}

/-- The number of even sign changes of axes of space divides four. -/
private theorem ncard_signGroup_dvd (T : Finset (Fin 4)) (hT : 0 ∉ T) :
    (signGroup T).ncard ∣ 4 := by
  have h1 : signGroup T = (Finset.univ.filter fun s : Fin 4 → ℤˣ =>
      (∀ k ∉ T, s k = 1) ∧ ∏ k, s k = 1 : Finset _) := by
    ext s
    simp [signGroup]
  rw [h1, Set.ncard_coe_finset]
  clear h1
  revert T
  decide

/-- **The product cobordism induces the identity** on the homology of a closed bifold with convex
charts, whatever the perturbations on its ends, if the critical connections have no symmetries. -/
theorem product_inducesMap (a : FloerData (𝓡 3) S U w) [Finite a.CriticalClass]
    (ha : ∀ i, Convex ℝ (a.atlas.domain i))
    (hf : ∀ (c : a.CriticalPoint) (τ : FrameZeroForm a.atlas), c.1.IsIso c.1 τ →
      ∀ i, ∀ x ∈ a.atlas.domain i, τ i x = 1) (l r : CollarPerturbation a.atlas U w)
    (hg : (a.product l r).IsGoodUpTo 1) : (a.product l r).InducesMap LinearMap.id := by
  have hC : (a.product l r).IsMarkedRegion univ := FloerData.isMarkedRegion_product
  have hM : HasIndexStep 2 𝓘(ℝ, Coord 4) (Bifold (a.product l r).atlas) :=
    ⟨by norm_num, fun y => (hasOrderAt y).of_dvd (ncard_signGroup_dvd _ fun h =>
      let ⟨k, _, hk⟩ := Finset.mem_map.1 (Finset.mem_filter.1 h).1
      Fin.succ_ne_zero k hk)⟩
  exact ⟨hg, CylinderCobordism.inducedMap_eq_id (CylinderCobordism.chainMap_comp_differential ha ha
    hf hf (convex_domain a.atlas ha) hC hM (fun x hx => by
      obtain ⟨y, rfl, h⟩ := hC.exists_lt _ (mem_univ x) hx rfl
      exact h.false) hg).2 (FloerData.exists_homotopy_chainMap_product ha hf hg hM)⟩

end Product

end CobordismSanity

end InstantonWeb

/-! ### Further instantons, indices and tetrahedral points -/

namespace AdditionalLemmas

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.CobordismSanity

/-- A tetrahedral point is regular exactly if it lies inside the tetrahedron on the directions of
its four seams: what is left out are the cones whose seams leave in one closed half-space. -/
theorem mem_regularTetrahedralPoints_iff_surrounded {K₀ K₁ : Web} {F : Foam K₀ K₁} {q : SpaceTime}
    {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space} (hv : IsTetrahedralData v mid)
    (hq : q ∈ F.carrier) (hq1 : q.1 ∈ Ioo 0 1)
    (h : HasLocalModel F.carrier q (tetrahedralModel v mid)) :
    q ∈ F.regularTetrahedralPoints ↔ 0 ∈ interior (convexHull ℝ (range v)) :=
  (and_iff_right hq).trans ((and_iff_right hq1).trans
    (Supplements.FoamVertices.hasLocalModel_tetrahedralCone_iff_zero_mem hv h))

section Flat

open FlatModel CylinderModel FlatCylinder

/-- The same instanton with another critical point named as its target is none. -/
theorem exists_not_isInstanton_limit : ∃ (X : CylinderCobordism flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) (∅ : Set (ℝ × Coord 3)) univ ∅) (T : X.Triple)
      (β : MarkedConnection (smoothAtlas 3) univ ∅),
    X.rightPerturbation.auxiliary = [] ∧ X.IsInstanton T ∧
      β.form ∈ criticalForms flatMetric ([] : Perturbation (smoothAtlas 3) univ ∅) β.spin ∧
        ¬ X.IsInstanton (T.1, T.2.1, β) := by
  refine ⟨flatCobordism, _, spaceMarked 0, rfl, flat_isInstanton 1, spaceMarked_critical 0,
    fun h => GaugeAnalysis.WebsExamples.not_isExpSmall_of_eq (fun t ht => ?_) h.2.2.2.1.2.2.2⟩
  change pathForm (fun _ => 0) 1 (some true) (timeCons t 0) 1 -
    (if (0 : Fin 3) = 0 then (0 : ℝ) • generator else 0) = generator
  simp [pathForm, window, timeCons, ht, zero_smul_end]

open Supplements.CurvedConnection

/-- On an end the curved connection tends to the trivial one. -/
theorem isAsymptotic_curved {T T' : Set ℝ} (e : ProductEnd lineFlat flatMetric T)
    (hT : IsOpen T) (hT' : T' ⊆ T) (he : window (e.index ()) = T) :
    e.IsAsymptotic connection (spaceMarked 0) T' := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, ?_⟩
  · rintro p ⟨-, rfl⟩
    refine ⟨e.index (), Prod.ext rfl (Set.ext fun z => ?_)⟩
    change z 0 ∈ window (e.index ()) ∧ spaceProj z ∈ univ ↔
      z 0 ∈ T ∧ spacePart z ∈ (univ : Set (Coord 3)) \ (∅ ∪ ∅)
    rw [he]
    simp
  · refine isExpSmall_of_eq hT hT' fun t ht i x => ?_
    have hw : (timeCons t x) 0 ∈ window (e.index i) := he.symm ▸ ht
    refine ⟨?_, fun μ => ?_⟩
    · refine (sub_zero _).trans ((form_eq hw 0).trans ?_)
      simp [component, coefficient, zero_smul_end]
    · change form (e.index i) (timeCons t x) μ.succ - (if μ = 0 then (0 : ℝ) • generator else 0) = _
      rw [form_eq hw]
      simp [zero_smul_end, sliceForm]
      rfl

/-- The curvature of the connection is anti-self-dual. -/
theorem selfDualPart_curved {j : Option Bool} {z : Coord 4} (hz : z 0 ∈ window j) (μ ν : Fin 4) :
    selfDualPart lineFlat (curvature form) j z μ ν = 0 := by
  have hg : lineFlat.gram j z = productGram 1 := by
    ext a b
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [flatLineMetric, productGram, Matrix.one_apply, Fin.succ_inj, (Fin.succ_ne_zero _).symm]
  have hβ (μ ν : Fin 4) : curvature form j z ν μ = -curvature form j z μ ν := by
    rw [curvature_form hz, curvature_form hz, entry, entry]
    module
  have h0 (μ ν : Fin 4) : selfDualPart lineFlat (fun _ _ _ _ => 0) j z μ ν = 0 := by
    simp [selfDualPart, starFour, smul_zero_end]
  obtain ⟨ha, hs⟩ := GaugeAnalysis.WebProductCylinder.selfDualPart_spec (g := lineFlat) hg
    Matrix.isHermitian_one (by simp) hβ
  refine GaugeAnalysis.WebProductCylinder.selfDual_ext (β' := fun _ _ _ _ => 0) hg Matrix.isHermitian_one ha
    (fun _ _ => neg_zero.symm) hs h0 (fun c => ?_) μ ν
  simp only [selfDualPart, starFour_product _ _ _ hg hβ, curvature_form hz, entry]
  fin_cases c <;>
    simp [Matrix.one_apply, coefficient, direction, zero_smul_end, smul_zero_end] <;> module

/-- On an end in charts over it the connection solves the equation of instantons. -/
theorem solvesEquation_curved {T : Set ℝ} (e : ProductEnd lineFlat flatMetric T)
    {η : EndPerturbation (smoothAtlas 3) univ ∅} (hη : η.auxiliary = [])
    (he : window (e.index ()) = T) (dist : ℝ → ℝ) :
    e.SolvesEquation ([] : Perturbation (smoothAtlas 3) univ ∅) η dist connection
      (spaceMarked 0) := by
  intro i t ht x _ μ
  have hw (y : Coord 3) : (timeCons t y) 0 ∈ window (e.index i) := he.symm ▸ ht
  rw [term_nil _ hη, add_zero]
  have hs : e.slice connection.form t = sliceForm t :=
    funext fun _ => funext fun y => funext fun ν => form_eq (hw y) ν.succ
  rw [hs, starTwo]
  change curvature form (e.index i) (timeCons t x) 0 μ.succ + _ = 0
  rw [curvature_form (hw x)]
  simp only [curvature_sliceForm, entry]
  have hz : joinTime t x = timeCons t x := rfl
  fin_cases μ <;>
    simp [hz, flatMetric, Matrix.one_apply, coefficient, direction, zero_smul_end] <;> module

/-- An instanton may be curved between the ends: anti-self-dual there, not self-dual. -/
theorem exists_curved_instanton : ∃ (X : CylinderCobordism flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) flatMetric
      ([] : Perturbation (smoothAtlas 3) univ ∅) (∅ : Set (ℝ × Coord 3)) univ ∅) (T : X.Triple),
    X.IsInstanton T ∧ ∃ i, ∃ z ∈ X.atlas.domain i, (X.atlas.chart i z).1 ∈ Icc (0 : ℝ) 1 ∧ ∃ μ ν,
      selfDualPart X.metric (curvature T.1.form) i z μ ν ≠ curvature T.1.form i z μ ν := by
  refine ⟨flatCobordism, (connection, spaceMarked 0, spaceMarked 0),
    ⟨spaceMarked_critical 0, spaceMarked_critical 0,
      isAsymptotic_curved _ isOpen_Iio (fun t (ht : t ≤ -1) => by
        change t < 0
        linarith) rfl,
      isAsymptotic_curved _ isOpen_Ioi (fun t (ht : 2 ≤ t) => by
        change 1 < t
        linarith) rfl,
      fun j z hz _ μ ν => selfDualPart_curved hz.1 μ ν, solvesEquation_curved _ rfl rfl _,
      solvesEquation_curved _ rfl rfl _⟩,
    none, timeCons (1 / 2) 0, ⟨trivial, trivial⟩, ?_, 0, 2, fun h => ?_⟩
  · change (flatChart 1 (timeCons (1 / 2) 0)).1 ∈ _
    rw [flatChart, signAct_one]
    change (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1
    norm_num
  · have hz : (timeCons (1 / 2) (0 : Coord 3)) 0 ∈ window none := mem_univ _
    have h1 := ((selfDualPart_curved hz 0 2).symm.trans h).trans (curvature_form hz 0 2)
    have h2 := congrArg (fun u : End3 => u (EuclideanSpace.single 1 1) 2) h1
    have h3 := re_gaussDeriv (1 / 2)
    simp [generator, ofMatrix_apply, entry, coefficient, direction, complexPart, timeCons,
      Fin.sum_univ_succ] at h2 h3
    simp [h3] at h2

/-- So the sign before the star in the equation on an end matters. -/
theorem exists_curved_end : ∃ (e : ProductEnd lineFlat flatMetric (Iio 0))
      (η : EndPerturbation (smoothAtlas 3) univ ∅), η.auxiliary = [] ∧ ∀ dist,
    e.SolvesEquation ([] : Perturbation (smoothAtlas 3) univ ∅) η dist connection
      (spaceMarked 0) :=
  ⟨flatCobordism.left, plainEnd _ _ _, rfl, solvesEquation_curved _ rfl rfl⟩

end Flat

section Torus

open GaugeAnalysis.WebIndexValue GaugeAnalysis.WebObstructed GaugeAnalysis.WebProductCylinder
open InstantonFloer.Admissible.TorusModel (atlas metric)

/-- On the line times the flat three-torus, without marking, no variation of the product connection
solves the linearised equation but zero. -/
theorem eq_zero_of_solvesLinearized
    {u : FrameOneForm torusCylinder.atlas}
    (hu : u ∈ torusCylinder.variations
      (marked productConnection, productConnection, productConnection))
    (h : torusCylinder.SolvesLinearized
      (marked productConnection, productConnection, productConnection) u 0) : u = 0 := by
  have P := pathIso isOriented_atlas (g := metric) (form_window productConnection.form)
    productConnection.spin
  rw [timePath_form] at P
  have h1 := (P.rel u hu 0 (zero_mem _)).1 ((solvesLinearized_nil_iff isOriented_atlas hu.1 0).1 h)
  rw [map_zero] at h1
  have hz : pairOf (0 : Quadruples) = 0 := by
    funext t
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
      · simp [pairOf, fieldOf, valueAt]
        exact fun _ => map_zero ofEntries
  obtain ⟨δ, hδ, F, hF0, hF, hop⟩ :=
    exists_components_image productConnection.spin (P.source_mem.1 u hu) 0 hz.symm h1
  have : F = 0 := funext fun k => funext fun l => congrFun (eq_zero_of_cylinderOp_periodic hδ
    (fun j => hF j l) fun j p => congrFun (congrFun (congrFun hop j) l) p) k
  rw [← P.source_inv.1 u hu, ← hF0, this, hz, map_zero]
  rfl

/-- The index is the dimension of the kernel less that of the cokernel: it may be negative. -/
theorem exists_injective_hasIndex :
    ∃ (X : CylinderCobordism metric ([] : Perturbation atlas ∅ ∅) metric
        ([] : Perturbation atlas ∅ ∅) (univ ×ˢ ∅) (univ ×ˢ ∅) (univ ×ˢ ∅)) (T : X.Triple),
      (∀ u ∈ X.variations T, X.SolvesLinearized T u 0 → u = 0) ∧ X.HasIndex T (-12) :=
  have ⟨X, T, _, h, _, hd, _⟩ := CobordismSanity.exists_obstructed_instanton
  ⟨X, T, h, (hd _).2 rfl⟩

/-- Regular means onto, not injective. -/
theorem exists_irregular_injective :
    ∃ (X : CylinderCobordism metric ([] : Perturbation atlas ∅ ∅) metric
        ([] : Perturbation atlas ∅ ∅) (univ ×ˢ ∅) (univ ×ˢ ∅) (univ ×ˢ ∅)) (T : X.Triple),
      X.IsInstanton T ∧ (∀ u ∈ X.variations T, X.SolvesLinearized T u 0 → u = 0) ∧
        ¬ X.IsRegular T :=
  have ⟨X, T, hi, h, hr, _⟩ := CobordismSanity.exists_obstructed_instanton
  ⟨X, T, hi, h, hr⟩

/-- The index is one number, which may be negative. -/
theorem exists_unique_index :
    ∃ (X : CylinderCobordism metric ([] : Perturbation atlas ∅ ∅) metric
        ([] : Perturbation atlas ∅ ∅) (univ ×ˢ ∅) (univ ×ˢ ∅) (univ ×ˢ ∅)) (T : X.Triple),
      X.HasIndex T (-12) ∧ ∀ d, X.HasIndex T d → d = -12 :=
  have ⟨X, T, _, _, _, h, _⟩ := CobordismSanity.exists_obstructed_instanton
  ⟨X, T, (h _).2 rfl, fun d => (h d).1⟩

end Torus

open FarTopology.Excision.SphereCircle (Y curve) in
/-- A cobordism without instantons is good. -/
theorem exists_isGoodUpTo_without_instanton :
    ∃ (a : FloerData (𝓡 3) (∅ : Set Y) univ
        curve)
      (X : CylinderCobordism a.metric a.perturbation a.metric a.perturbation (univ ×ˢ ∅)
        (univ ×ˢ univ) (univ ×ˢ curve)),
      (∀ T, ¬ X.IsInstanton T) ∧ ∀ k, X.IsGoodUpTo k :=
  have ⟨a, X, h, hg, _⟩ := CobordismSanity.exists_cobordism_without_instanton
  ⟨a, X, h, hg⟩

end AdditionalLemmas

end
