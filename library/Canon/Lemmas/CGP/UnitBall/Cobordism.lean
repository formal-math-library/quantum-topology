/-
The unit ball as a decorated cobordism from the empty surface to the sphere.
-/
import Canon.Lemmas.AlgebraicTopology.WindingClassMap
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.FundamentalGroup.CircleIndex

/-!
# The unit ball as a decorated cobordism

In a model of the unit ball, the ribbon on the diameter of the first axis, coloured by `V_0`,
with the class of the longitude around this axis and a weight, is a decorated cobordism from
the empty surface to the decorated sphere `Ŝ_0`.

## Main definitions and results

* `CGP.UnitBall.Model.longitude`, `CGP.UnitBall.Model.cohomologyClass`: the longitude around
  the first axis on the complement of the graph, and its class.
* `CGP.UnitBall.Model.cobordism`: the decorated cobordism with the weight `n`.
* `CGP.UnitBall.Model.image_figure_graph`: the figure of its graph in space is the straight
  ribbon on the diameter.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP.UnitBall

variable {r : ℕ} [NeZero r]

namespace Model

variable (B : Model)

/-! ### The class -/

/-- The part of a point of the ball across the first axis depends continuously on the point. -/
theorem continuous_transverse :
    Continuous (fun w : B.W.carrier => (⟨(B.ι w).2.1, (B.ι w).2.2⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp B.isSpaceModel.1.continuous.snd

/-- Off the graph, the part of a point of the ball across the first axis does not vanish. -/
theorem transverse_ne_zero (y : ↥((B.graph r).support)ᶜ) :
    (⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ) ≠ 0 := fun h =>
  y.2 ((B.mem_support_graph_iff y.1).2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩)

variable (r) in
/-- The longitude around the first axis, on the complement of the graph: the direction of the
part `(x₁, x₂)` of a point `(x₀, x₁, x₂)` of the ball. -/
def longitude : C(↥((B.graph r).support)ᶜ, Circle) :=
  Circle.unitVectorMap (fun y => (⟨(B.ι y.1).2.1, (B.ι y.1).2.2⟩ : ℂ))
    (B.continuous_transverse.comp continuous_subtype_val) B.transverse_ne_zero

variable (r) in
/-- The class of the unit ball: the pull-back along the longitude of the class of the circle
with the value of the degree of `V_0`. -/
def cohomologyClass : relativeCohomology ℤ ↥((B.graph r).support)ᶜ
    (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (B.graph r).basePoints 1 :=
  windingClass ℤ (B.longitude r) _ B.subsingleton_basePoints (sphereRightMark r).degree

/-- A point of the sphere other than the marked points has a nonzero part across the first
axis. -/
theorem transverse_ne_zero_of_notMem {x : (ClosedOrientedManifold.sphere 2).carrier}
    (hx : x ∉ MarkedPoint.pt '' sphereMarks r 0) : transverse x.1 ≠ 0 := fun h0 => by
  rcases (transverse_eq_zero_iff x).1 h0 with h1 | h1
  · exact hx (h1 ▸ rightPole_mem_sphereMarks r 0)
  · exact hx (h1 ▸ leftPole_mem_sphereMarks r 0)

/-- The outgoing end sends a point of the sphere other than the marked points to a point of
the ball away from the graph. -/
theorem outEnd_notMem_support {x : (ClosedOrientedManifold.sphere 2).carrier}
    (hx : x ∉ MarkedPoint.pt '' sphereMarks r 0) : B.W.outEnd x ∉ (B.graph r).support := by
  intro h
  rw [B.mem_support_graph_iff, B.ι_outEnd] at h
  refine transverse_ne_zero_of_notMem hx ?_
  rw [transverse_apply]
  exact Complex.ext h.1 h.2

variable (r) in
/-- The outgoing end, as a map from the complement of the marked points of the sphere to the
complement of the graph in the ball. -/
def outEndCompl : C(↥(MarkedPoint.pt '' sphereMarks r 0)ᶜ, ↥((B.graph r).support)ᶜ) :=
  ⟨fun x => ⟨B.W.outEnd x.1, B.outEnd_notMem_support x.2⟩,
    (B.W.outEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The restricted outgoing end sends the base point of the sphere to a base point of the
graph. -/
theorem mapsTo_outEndCompl :
    MapsTo (B.outEndCompl r) (Subtype.val ⁻¹' range (fun _ : Fin 1 => bottomPole))
      (B.graph r).basePoints :=
  fun x hx => Or.inr ⟨x.1, hx, rfl⟩

/-- The longitude of the ball restricts, on the outgoing end, to the longitude of the sphere. -/
theorem longitude_comp_outEndCompl :
    (B.longitude r).comp (B.outEndCompl r) =
      CGP.longitude (MarkedPoint.pt '' sphereMarks r 0) (rightPole_mem_sphereMarks r 0)
        (leftPole_mem_sphereMarks r 0) := by
  ext1 x
  have h : (⟨(B.ι (B.W.outEnd x.1)).2.1, (B.ι (B.W.outEnd x.1)).2.2⟩ : ℂ) =
      transverse x.1.1 := by
    rw [B.ι_outEnd, transverse_apply]
  exact Circle.unitVector_congr h (h ▸ transverse_ne_zero_of_notMem x.2)
    (transverse_ne_zero_of_notMem x.2)

/-- The restriction of the class of the unit ball to the sphere is the class of `Ŝ_0`. -/
theorem restrict_out :
    relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 B.W.outEnd
      (sphere r 0).cohomologyClass (B.cohomologyClass r) := by
  refine ⟨B.outEndCompl r, B.mapsTo_outEndCompl, fun x => rfl, ?_⟩
  have h := relativeCohomology.map_windingClass ℤ (B.outEndCompl r) B.mapsTo_outEndCompl
    (B.longitude r) B.subsingleton_basePoints (subsingleton_preimage_range_const bottomPole)
    (sphereRightMark r).degree
  rw [B.longitude_comp_outEndCompl] at h
  exact h

/-! ### The meridian -/

/-- The part across the first axis of the image in the ball of a point of the disc. -/
theorem ι_chart_meridianDisc {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    (B.ι (B.chart (((1 / 4, 1 / 2, 25 / 32) : ℝ × ℝ × ℝ) + a • ((1 / 16, 0, 0) : ℝ × ℝ × ℝ) +
        b • ((0, -1 / 16, 0) : ℝ × ℝ × ℝ)))).2 = (-(3 / 64) * b, -(3 / 64) * a) := by
  rw [B.ι_chart (meridianDisc_mem_tubeNhd h), tubeChart_meridianDisc h]
  ext <;> simp <;> ring

/-- The boundary of the flat disc across the arc, carried into the ball, misses the graph. -/
theorem chart_meridianCircle_notMem (t : ℝ) :
    B.chart (((1 / 4, 1 / 2, 25 / 32) : ℝ × ℝ × ℝ) +
        Real.cos (2 * Real.pi * t) • ((1 / 16, 0, 0) : ℝ × ℝ × ℝ) +
        Real.sin (2 * Real.pi * t) • ((0, -1 / 16, 0) : ℝ × ℝ × ℝ)) ∈
      ((B.graph r).support)ᶜ := by
  intro hmem
  have h1 : Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2 ≤ 1 :=
    (Real.cos_sq_add_sin_sq _).le
  obtain ⟨h2, h3⟩ := (B.mem_support_graph_iff _).1 hmem
  have h4 := B.ι_chart_meridianDisc h1
  rw [Prod.ext_iff] at h4
  have h5 : -(3 / 64) * Real.sin (2 * Real.pi * t) = 0 := h4.1.symm.trans h2
  have h6 : -(3 / 64) * Real.cos (2 * Real.pi * t) = 0 := h4.2.symm.trans h3
  have h7 := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  nlinarith

/-- The boundary of the flat disc across the arc gives a loop of the complement of the graph. -/
theorem exists_meridianLoop :
    ∃ (y : ↥((B.graph r).support)ᶜ) (γ : Path y y), ∀ t : unitInterval,
      (γ t : B.W.carrier) = B.chart (((1 / 4, 1 / 2, 25 / 32) : ℝ × ℝ × ℝ) +
        Real.cos (2 * Real.pi * t) • ((1 / 16, 0, 0) : ℝ × ℝ × ℝ) +
        Real.sin (2 * Real.pi * t) • ((0, -1 / 16, 0) : ℝ × ℝ × ℝ)) := by
  refine ⟨⟨_, B.chart_meridianCircle_notMem 0⟩,
    ⟨⟨fun t => ⟨_, B.chart_meridianCircle_notMem (t : ℝ)⟩, ?_⟩, rfl, ?_⟩, fun t => rfl⟩
  · refine Continuous.subtype_mk ?_ _
    refine B.contMDiffOn_chart.continuousOn.comp_continuous (by fun_prop) fun t => ?_
    exact meridianDisc_mem_tubeNhd (Real.cos_sq_add_sin_sq _).le
  · refine Subtype.ext ?_
    show B.chart _ = B.chart _
    simp

/-- A loop along the boundary of the flat disc across the arc winds once clockwise in longitude. -/
theorem winding_longitude_of_meridian {y : ↥((B.graph r).support)ᶜ} (γ : Path y y)
    (hγ : ∀ t : unitInterval,
      (γ t : B.W.carrier) = B.chart (((1 / 4, 1 / 2, 25 / 32) : ℝ × ℝ × ℝ) +
        Real.cos (2 * Real.pi * t) • ((1 / 16, 0, 0) : ℝ × ℝ × ℝ) +
        Real.sin (2 * Real.pi * t) • ((0, -1 / 16, 0) : ℝ × ℝ × ℝ))) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map (B.longitude r).continuous))) =
        Multiplicative.ofAdd (-1) := by
  have hc : (⟨0, -(3 / 64)⟩ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    norm_num at this
  have hA : HasFDerivAt (fun w : ℂ => (⟨0, -(3 / 64)⟩ : ℂ) * (starRingEnd ℂ) w)
      ((⟨0, -(3 / 64)⟩ : ℂ) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) 0 :=
    (Complex.conjCLE.hasFDerivAt (x := (0 : ℂ))).const_mul _
  refine Circle.winding_of_hasFDerivAt_neg (h := fun w : ℂ =>
    (⟨0, -(3 / 64)⟩ : ℂ) * (starRingEnd ℂ) w) (by fun_prop) (by simp) ?_ hA ?_ _ ?_
  · intro w hw _
    exact mul_ne_zero hc ((map_ne_zero _).2 hw)
  · simp
  · intro s
    have h1 : Real.cos (2 * Real.pi * s) ^ 2 + Real.sin (2 * Real.pi * s) ^ 2 ≤ 1 :=
      (Real.cos_sq_add_sin_sq _).le
    have h2 := B.ι_chart_meridianDisc h1
    rw [← hγ s, Prod.ext_iff] at h2
    have hk : (⟨0, -(3 / 64)⟩ : ℂ) *
        (starRingEnd ℂ) (Complex.exp (2 * Real.pi * s * Complex.I)) =
        (⟨(B.ι (γ s).1).2.1, (B.ι (γ s).1).2.2⟩ : ℂ) := by
      have h3 : (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h3]
      refine Complex.ext ?_ ?_
      · refine Eq.trans ?_ h2.1.symm
        rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_im]
        ring
      · refine Eq.trans ?_ h2.2.symm
        rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re]
        ring
    have hne : (⟨(B.ι (γ s).1).2.1, (B.ι (γ s).1).2.2⟩ : ℂ) ≠ 0 := by
      rw [← hk]
      exact mul_ne_zero hc ((map_ne_zero _).2 (Complex.exp_ne_zero _))
    refine ⟨‖(⟨(B.ι (γ s).1).2.1, (B.ι (γ s).1).2.2⟩ : ℂ)‖, norm_pos_iff.2 hne, ?_⟩
    exact hk.trans (Circle.norm_mul_unitVector _ hne)

/-- The colour `V_0` of the ribbon is compatible with the class: minus the value of the class
on a right-hand meridian is the degree of `V_0`. -/
theorem compatible :
    ∃ (p u v : ℝ × ℝ × ℝ) (y : ↥((B.graph r).support)ᶜ) (γ : Path y y),
      (diagram r).IsMeridianDisc (0 : Fin 1) p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ tubeNhd) ∧
      (∀ t : unitInterval, (γ t : B.W.carrier) =
        B.chart (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ
          (B.cohomologyClass r))
        (typicalModule r 0) := by
  obtain ⟨y, γ, hγ⟩ := B.exists_meridianLoop (r := r)
  refine ⟨(1 / 4, 1 / 2, 25 / 32), (1 / 16, 0, 0), (0, -1 / 16, 0), y, γ,
    isMeridianDisc_diagram, fun a b h => meridianDisc_mem_tubeNhd h, hγ, ?_⟩
  rw [cohomologyClass, evalLoop_windingClass, B.winding_longitude_of_meridian γ hγ, toAdd_ofAdd,
    neg_smul, one_smul, neg_neg]
  exact (sphereRightMark r).hasDegree

/-! ### The decorated cobordism -/

variable (r) in
/-- The **unit ball with weight `n`**: the ball with the arc coloured by `V_0` on its
diameter, the class of the longitude and the weight `n`. -/
def cobordism (n : ℤ) : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0) where
  toBordismB := B.W
  graph := B.graph r
  cohomologyClass := B.cohomologyClass r
  restrict_in :=
    ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩, fun x _ => isEmptyElim x.1,
      fun x => isEmptyElim x.1, (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  restrict_out := B.restrict_out
  compatible ρ := by
    obtain ⟨p, u, v, y, γ, h1, h2, h3, h4⟩ := B.compatible (r := r)
    have hp : p ∈ tubeNhd := by simpa using h2 0 0 (by norm_num)
    have hρ : ρ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ρ 0
    subst hρ
    exact ⟨⟨p, hp⟩, p, u, v, y, γ, h1, h2, h3, h4⟩
  weight := n
  admissible x _ := by
    have := B.connectedSpace
    refine Or.inr ⟨⟨_, arc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩, (0 : Fin 1), 1 / 2,
      by norm_num, ?_,
      WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩)⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

/-! ### The figure -/

/-- The differential of `ι` after that of the embedding of the tube is that of `tubeChart`. -/
theorem mfderiv_ι_chart {x : ℝ × ℝ × ℝ} (hx : x ∈ tubeNhd) (w : ℝ × ℝ × ℝ) :
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart x)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart x w) = fderiv ℝ tubeChart x w := by
  have h1 : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart x) :=
    (B.isSpaceModel.1 (B.chart x)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart x :=
    ((B.contMDiffOn_chart x hx).contMDiffAt
      (isOpen_tubeNhd.mem_nhds hx)).mdifferentiableAt (by simp)
  have h3 : (B.ι ∘ B.chart) =ᶠ[𝓝 x] tubeChart := by
    filter_upwards [isOpen_tubeNhd.mem_nhds hx] with y hy
    exact B.ι_chart hy
  have h4 := mfderiv_comp x h1 h2
  rw [h3.mfderiv_eq, mfderiv_eq_fderiv] at h4
  rw [h4]
  rfl

omit [NeZero r] in
/-- The image in space of a decorated point of the arc is a point of the straight ribbon. -/
theorem image_arc_point {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) (V : WeightModuleB r) :
    (B.ι (B.chart (arc s)),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (arc s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart (arc s) (a • deriv arc s)),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (arc s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart (arc s)
          (b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv arc s)), V) =
      (((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ), a • (((-2 : ℝ), 0, 0) : ℝ × ℝ × ℝ),
        (b * ballScale (1 - 2 * s)) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          c • (((-2 : ℝ), 0, 0) : ℝ × ℝ × ℝ), V) := by
  have hx := arc_mem_tubeNhd hs
  rw [B.mfderiv_ι_chart hx, B.mfderiv_ι_chart hx, B.ι_chart hx, tubeChart_arc hs, map_smul,
    map_add, map_smul, map_smul, fderiv_tubeChart_deriv_arc hs, fderiv_tubeChart_framing hs,
    smul_smul]
  rfl

/-- The image in space of the figure of the graph, under the map `ι` and its differential, is
the straight ribbon on the diameter of the first axis, run from `(1, 0, 0)` to `(-1, 0, 0)`,
coloured by `V_0` and framed by the vector `(0, -1, 0)`; there is no coupon. -/
theorem image_figure_graph :
    ((fun z => (B.ι z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.2.1, z.2.2.2)) '' (B.graph r).figure.1,
      (fun w => (B.ι ∘ w.1, w.2)) '' (B.graph r).figure.2) =
      ({z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ),
          a • deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) s,
          b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
            c • deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) s,
          typicalModule r 0)}, ∅) := by
  have hne : tubeNhd.Nonempty := ⟨_, arc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩
  have hfig : (B.graph r).figure = ManifoldFigure.ofChart B.chart
      ({z ∈ (diagram r).figure.1 | z.1 ∈ openCube}, (diagram r).figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart ((B.graph r).chart h')
      ({z ∈ (diagram r).figure.1 | z.1 ∈ openCube}, (diagram r).figure.2)) hne
  have hpos : ∀ s : ℝ, 0 < ballScale (1 - 2 * s) := fun s =>
    lt_of_lt_of_le (by norm_num) (one_eighth_le_ballScale _)
  rw [hfig, strandFigure_diagram_inter_openCube, couponFigure_diagram]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨_, ⟨_, ⟨s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩, rfl⟩
    refine ⟨s, hs, a, ha, b * ballScale (1 - 2 * s), mul_pos hb (hpos s), c, ?_⟩
    rw [deriv_diameter]
    exact B.image_arc_point hs a b c _
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    have h := B.image_arc_point hs a (b / ballScale (1 - 2 * s)) c (typicalModule r 0)
    rw [div_mul_cancel₀ b (hpos s).ne'] at h
    refine ⟨_, ⟨(arc s, a • deriv arc s,
      (b / ballScale (1 - 2 * s)) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv arc s,
      typicalModule r 0), ⟨s, hs, a, ha, _, div_pos hb (hpos s), c, rfl⟩, rfl⟩, ?_⟩
    rw [deriv_diameter]
    exact h
  · simp only [ManifoldFigure.ofChart, image_empty]

end Model

end CGP.UnitBall
