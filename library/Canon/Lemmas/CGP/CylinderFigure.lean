/-
The figure of the graph of vertical ribbons of a mapping cylinder.
-/
import Canon.Lemmas.CGP.CylinderGraph

/-!
# The figure of the vertical ribbons of a mapping cylinder

The graph `CGP.MarkDiscs.cylinderGraph` of the vertical ribbons in the cylinder over a decorated
surface is the figure of the vertical ribbons over the marked points, for the parametrisation
`CGP.cylinderPoint` of the cylinder: the figure `CGP.verticalFigure` of `Canon.CGP.Cylinder`,
written out here so that this file does not depend on the definition of mapping cylinders.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace CGP.MarkDiscs

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S' n)
  (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier)
  (hf : S.surface.orientation.Preserves S'.surface.orientation f)
  (hmarks : MarkedPoint.map f '' S.marks = S'.marks)

omit [NeZero r] in
/-- The points under the vertical strands do not move: their world lines have the vertical
velocity. -/
theorem points_velocity (i : Fin n) (s : ℝ) : D.points.velocity i s = (0, 0, 1) := by
  have h : deriv (D.points.pos i) s = 0 := by
    show deriv (fun _ : ℝ => tubeCentre n i) s = 0
    exact deriv_const s _
  simp [MovingPoints.velocity, h]

omit [NeZero r] in
/-- The framing of the world line of the `i`-th point. -/
theorem points_normal (i : Fin n) (s : ℝ) :
    D.points.normal i s = ((D.frame i).1, (D.frame i).2, 0) :=
  rfl

omit [NeZero r] in
/-- Two points of a figure in a 3-manifold are equal when their points, vectors and colours
are. -/
theorem figurePoint_ext {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {x x' : X} (h : x = x')
    {v v' w w' : EuclideanSpace ℝ (Fin (2 + 1))} (hv : v = v') (hw : w = w')
    (c : WeightModuleB r) :
    (⟨x, (v, w, c)⟩ : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r) = ⟨x', (v', w', c)⟩ := by
  subst h hv hw
  rfl

variable [Nonempty S'.surface.carrier]

omit [NeZero r] in
/-- The image under the chart of the tubes of a point of the `i`-th vertical strand, with the
tangent and framing vectors of the drawing, is a point of the vertical ribbon over the `i`-th
marked point, with its tangent and framing vectors. -/
theorem ofChart_point (i : Fin n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    (⟨D.chart (D.points.curve i t),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart (D.points.curve i t)
        ((a * outward (D.points.dir i)) • D.points.velocity i t),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart (D.points.curve i t)
        (b • D.points.normal i t + c • D.points.velocity i t),
      D.points.colour i⟩ :
      Σ x : (BordismB.cylinder S'.surface).carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
    ⟨cylinderPoint S'.surface t (D.mark i).pt,
      (a * if (D.mark i).positive then 1 else -1) •
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S'.surface s (D.mark i).pt) t 1,
      b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint S'.surface t) (D.mark i).pt
          (-(D.mark i).vec) +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S'.surface s (D.mark i).pt) t 1,
      (D.mark i).colour⟩ := by
  have hx : D.chart (D.points.curve i t) = cylinderPoint S'.surface t (D.mark i).pt :=
    D.chart_tubeCentre i t
  have hv := D.mfderiv_chart_vertical i ht
  have hh := D.mfderiv_chart_horizontal i ht (D.frame i)
  rw [D.planeEuclid_scale_smul_frame] at hh
  have hneg : mfderiv (𝓡 2) (𝓡 2) (D.disc i) 0 (-D.frameVec i) = -(D.mark i).vec :=
    (ContinuousLinearMap.map_neg (mfderiv (𝓡 2) (𝓡 2) (D.disc i) 0) (D.frameVec i)).trans
      (congrArg Neg.neg (D.mfderiv_frameVec i))
  rw [hneg] at hh
  set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart ((tubeCentre n i).1, (tubeCentre n i).2, t)
    with hL
  have hv' : L (0, 0, 1) = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun s => cylinderPoint S'.surface s (D.mark i).pt) t 1 := hv
  have hh' : L ((D.frame i).1, (D.frame i).2, 0) = mfderiv (𝓡 2) (𝓡∂ (2 + 1))
      (cylinderPoint S'.surface t) (D.mark i).pt (-(D.mark i).vec) := hh
  refine figurePoint_ext hx ?_ ?_ _
  · show L ((a * outward (D.points.dir i)) • D.points.velocity i t) = _
    rw [D.points_velocity, map_smul, hv']
    rfl
  · show L (b • D.points.normal i t + c • D.points.velocity i t) = _
    rw [D.points_velocity, D.points_normal, map_add, map_smul, map_smul, hv', hh']
    rfl

omit [Nonempty S'.surface.carrier] in
/-- The figure of the graph of vertical ribbons is the figure of the vertical ribbons over the
marked points: over each marked point `p` the segment `t ↦ cylinderPoint t p`, at the heights
strictly between `0` and `1`, with the colour of `p`, directed upwards exactly when `p` is
positive, and framed by minus the tangent vector of `p` carried along the segment; there are no
coupons.  This is the figure `CGP.verticalFigure` of the parametrisation `CGP.cylinderPoint`,
written out. -/
theorem figure_cylinderGraph :
    (D.cylinderGraph f hf hmarks).figure =
      (({z | ∃ p ∈ S'.marks, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ⟨cylinderPoint S'.surface t p.pt,
          (a * if p.positive then 1 else -1) •
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S'.surface s p.pt) t 1,
          b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint S'.surface t) p.pt (-p.vec) +
            c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S'.surface s p.pt) t 1,
          p.colour⟩}, ∅) :
        ManifoldFigure r ((BordismB.cylinder S'.surface).relabelIn f hf).carrier) := by
  refine Prod.ext ?_ ?_
  · show (⨆ h, ManifoldFigure.ofChart ((D.cylinderGraph f hf hmarks).chart h)
      ({z ∈ D.points.diagram.figure.1 | z.1 ∈ openCube}, D.points.diagram.figure.2)).1 = _
    rw [Prod.fst_iSup, Set.iSup_eq_iUnion, MovingPoints.figure_diagram]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨h, z₀, ⟨⟨i, s, -, a, ha, b, hb, c, rfl⟩, hcube⟩, rfl⟩
      have := D.nonempty_of_nhd h
      have hs : s ∈ Ioo (0 : ℝ) 1 := hcube.2
      exact ⟨D.mark i, D.mark_mem i, s, hs, a, ha, b, hb, c, D.ofChart_point i hs a b c⟩
    · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
      obtain ⟨i, rfl⟩ := D.exists_mark p hp
      have := D.nonempty_of_nhd (D.nhd_nonempty i)
      refine ⟨D.nhd_nonempty i, (D.points.curve i t,
        (a * outward (D.points.dir i)) • D.points.velocity i t,
        b • D.points.normal i t + c • D.points.velocity i t, D.points.colour i),
        ⟨⟨i, t, Ioo_subset_Icc_self ht, a, ha, b, hb, c, rfl⟩,
          tubeCentre_mem_openSquare n i, ht⟩, ?_⟩
      exact D.ofChart_point i ht a b c
  · show (⨆ h, ManifoldFigure.ofChart ((D.cylinderGraph f hf hmarks).chart h)
      ({z ∈ D.points.diagram.figure.1 | z.1 ∈ openCube}, D.points.diagram.figure.2)).2 = _
    rw [Prod.snd_iSup, Set.iSup_eq_iUnion, MovingPoints.figure_diagram]
    ext z
    simp only [ManifoldFigure.ofChart, MovingPoints.figure, image_empty, iUnion_empty]

end CGP.MarkDiscs
