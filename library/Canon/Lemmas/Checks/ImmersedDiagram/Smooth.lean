/-
Smooth closed curves and arcs in general position on a surface, and their images.
-/
import Canon.Lemmas.Checks.ImmersedDiagram.Image
import Canon.Lemmas.SurfaceDiagram.SmoothArc

/-!
# The image of smooth curves in general position is a link diagram

Finitely many smooth closed curves and arcs on a surface are properly immersed in general position
when their velocities vanish nowhere, the ends of the arcs, and nothing else, lie on the boundary,
where the arcs are transverse to it, and the curves cross each other and themselves only in
transverse double points in the interior: `Checks.ImmersedDiagram.IsSmoothImmersed`.

Near each of its points the image of such curves is a smooth arc, a transverse crossing, or the end
of a smooth arc on the boundary; so it is the image of a link diagram.

## Main definitions and results

* `Checks.ImmersedDiagram.velocity`: the velocity of the curves.
* `Checks.ImmersedDiagram.IsSmoothImmersed`: smooth curves in general position.
* `Checks.ImmersedDiagram.IsSmoothImmersed.exists_carrier_eq`: their image is that of a diagram.
-/

open Set Filter Topology Skein
open Skein.SurfaceDiagram hiding image_inter_source_eq_iff
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ImmersedDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

/-- The closed curve on the circle `i`, as a function of the angle. -/
def closedCurve (φ : Curves n m → F) (i : Fin n) (t : ℝ) : F := φ (.inl (i, Circle.exp t))

/-- The arc on the interval `i`, as a function of the parameter. -/
def arc (φ : Curves n m → F) (i : Fin m) (t : ℝ) : F := φ (.inr (i, projIcc 0 1 zero_le_one t))

/-- The velocity of the curves at a point, in the chart of the surface around its image. -/
def velocity (φ : Curves n m → F) : Curves n m → EuclideanSpace ℝ (Fin 2)
  | .inl (i, z) => mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (closedCurve φ i) (Complex.arg z) (1 : ℝ)
  | .inr (i, t) => mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (arc φ i) (Icc 0 1) t (1 : ℝ)

/-- The map `φ` of circles and closed intervals to the surface is a smooth immersion, proper and in
general position. -/
structure IsSmoothImmersed (φ : Curves n m → F) : Prop where
  /-- The closed curves are smooth. -/
  contMDiff_closedCurve : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (closedCurve φ i)
  /-- The arcs are smooth. -/
  contMDiffOn_arc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (arc φ i) (Icc 0 1)
  /-- The velocity vanishes nowhere. -/
  velocity_ne_zero : ∀ x, velocity φ x ≠ 0
  /-- The ends of the arcs, and nothing else, lie on the boundary of the surface. -/
  mem_boundary_iff : ∀ x, φ x ∈ (𝓡∂ 2).boundary F ↔ x ∈ ends n m
  /-- The arcs are transverse to the boundary at their ends. -/
  velocity_notMem : ∀ x ∈ ends n m, velocity φ x ∉ Manifold.boundaryTangentSpace (𝓡∂ 2) (φ x)
  /-- Two points with the same image lie inside the curves, the curves cross there transversally,
  and no third point has the same image. -/
  crossing : ∀ x y, x ≠ y → φ x = φ y → x ∉ ends n m ∧
    LinearIndependent ℝ ![velocity φ x, velocity φ y] ∧ ∀ z, φ z = φ x → z = x ∨ z = y

namespace IsSmoothImmersed

variable {φ : Curves n m → F} (h : IsSmoothImmersed φ)
include h

/-- Smooth curves are continuous. -/
theorem continuous : Continuous φ := by
  refine Continuous.sumElim (f := fun x => φ (.inl x)) (g := fun x => φ (.inr x))
    (continuous_prod_of_discrete_left.2 fun i => ?_)
    (continuous_prod_of_discrete_left.2 fun i => ?_) |>.congr (by rintro (x | x) <;> rfl)
  · exact (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap
      isLocalHomeomorph_circleExp.continuous Circle.exp_surjective).continuous_iff.2
        (h.contMDiff_closedCurve i).continuous
  · refine ((h.contMDiffOn_arc i).continuousOn.comp_continuous continuous_subtype_val
      fun t => t.2).congr fun t => ?_
    simp [arc]

variable [IsManifold (𝓡∂ 2) ∞ F]

omit h in
/-- A smooth curve, read in the chart around one of its points. -/
private theorem exists_chart_curve {c : ℝ → F} {s : ℝ} {O : Set ℝ} (hO : O ∈ 𝓝 s)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c O) :
    ∃ ε > 0, (∀ τ ∈ Ioo (-ε) ε, c (s + τ) ∈ (chartAt (EuclideanHalfSpace 2) (c s)).source) ∧
      ContDiffOn ℝ ∞ (fun τ => extChartAt (𝓡∂ 2) (c s) (c (s + τ))) (Ioo (-ε) ε) ∧
      deriv (fun τ => extChartAt (𝓡∂ 2) (c s) (c (s + τ))) 0 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c s (1 : ℝ) := by
  have hcs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c s := hc.contMDiffAt hO
  have hadd : Tendsto (fun τ => s + τ) (𝓝 0) (𝓝 s) :=
    (continuous_const_add s).tendsto' 0 s (add_zero s)
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.1 (hadd.eventually
    ((eventually_eventually_nhds.2 hO).and (hcs.continuousAt.eventually
      ((chartAt (EuclideanHalfSpace 2) (c s)).open_source.mem_nhds (mem_chart_source _ _)))))
  have hsub' : ∀ τ ∈ Ioo (-ε) ε, O ∈ 𝓝 (s + τ) ∧
      c (s + τ) ∈ (chartAt (EuclideanHalfSpace 2) (c s)).source := fun τ hτ =>
    hsub (by rwa [Real.dist_eq, sub_zero, abs_lt])
  refine ⟨ε, hε, fun τ hτ => (hsub' τ hτ).2, fun τ hτ => ?_, ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun u => extChartAt (𝓡∂ 2) (c s) (c u)) (s + τ) :=
      (contMDiffAt_extChartAt' (hsub' τ hτ).2).comp _ (hc.contMDiffAt (hsub' τ hτ).1)
    exact (h1.contDiffAt.comp τ (by fun_prop)).contDiffWithinAt
  · have h1 := (hasDerivWithinAt_extChartAt_comp (s := univ)
      (hcs.mdifferentiableAt (by simp)).mdifferentiableWithinAt).hasDerivAt univ_mem
    rw [mfderivWithin_univ] at h1
    exact (HasDerivAt.comp_const_add s 0 (by rwa [add_zero])).deriv

/-- Through every point inside the curves runs a smooth strand, which covers a neighbourhood of the
point. -/
private theorem exists_strand {x : Curves n m} (hx : x ∉ ends n m) :
    ∃ (p : ℝ → Curves n m) (ε : ℝ), 0 < ε ∧ p 0 = x ∧ (∀ δ > 0, p '' Ioo (-δ) δ ∈ 𝓝 x) ∧
      (∀ τ ∈ Ioo (-ε) ε, φ (p τ) ∈ (chartAt (EuclideanHalfSpace 2) (φ x)).source) ∧
      ContDiffOn ℝ ∞ (fun τ => extChartAt (𝓡∂ 2) (φ x) (φ (p τ))) (Ioo (-ε) ε) ∧
      deriv (fun τ => extChartAt (𝓡∂ 2) (φ x) (φ (p τ))) 0 = velocity φ x := by
  rcases x with ⟨i, z⟩ | ⟨i, t⟩
  · obtain ⟨ε, hε, h1, h2, h3⟩ := exists_chart_curve (s := Complex.arg z) univ_mem
      (h.contMDiff_closedCurve i).contMDiffOn
    have hz : closedCurve φ i (Complex.arg z) = φ (.inl (i, z)) := by
      rw [closedCurve, Circle.exp_arg]
    rw [hz] at h1 h2 h3
    refine ⟨fun τ => .inl (i, Circle.exp (Complex.arg z + τ)), ε, hε, ?_, fun δ hδ => ?_, h1, h2,
      h3⟩
    · simp only [add_zero, Circle.exp_arg]
    · have h4 : IsOpenMap fun τ : ℝ => (.inl (i, Circle.exp (Complex.arg z + τ)) : Curves n m) :=
        (IsOpenEmbedding.inl.comp (isOpenEmbedding_mk i)).isOpenMap.comp
          (isLocalHomeomorph_circleExp.isOpenMap.comp (Homeomorph.addLeft _).isOpenMap)
      have h5 := h4.image_mem_nhds (x := 0) (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
      rwa [add_zero, Circle.exp_arg] at h5
  · rw [inr_mem_ends, not_or] at hx
    have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.2 hx.1, unitInterval.lt_one_iff_ne_one.2 hx.2⟩
    obtain ⟨ε, hε, h1, h2, h3⟩ := exists_chart_curve (s := t) (Icc_mem_nhds ht.1 ht.2)
      (h.contMDiffOn_arc i)
    have hz : arc φ i t = φ (.inr (i, t)) := by rw [arc, projIcc_val]
    rw [hz] at h1 h2 h3
    refine ⟨fun τ => .inr (i, projIcc 0 1 zero_le_one (t + τ)), ε, hε, ?_, fun δ hδ => ?_, h1, h2,
      h3.trans ?_⟩
    · simp only [add_zero, projIcc_val]
    · have h4 : {u : unitInterval | (u : ℝ) - t ∈ Ioo (-δ) δ} ∈ 𝓝 t :=
        (isOpen_Ioo.preimage (continuous_subtype_val.sub continuous_const)).mem_nhds (by
          simpa using hδ)
      refine mem_of_superset ((IsOpenEmbedding.inr.comp (isOpenEmbedding_mk i)).isOpenMap
        |>.image_mem_nhds h4) ?_
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u - t, hu, by simp only [add_sub_cancel, projIcc_val, Function.comp_apply]⟩
    · rw [velocity, mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      rfl

variable [T2Space F]

/-- Near a point with one preimage, inside the curves, the image is a smooth arc. -/
theorem isArcAt {x : Curves n m} (hx : x ∉ ends n m) (hs : ∀ y, φ y = φ x → y = x) :
    IsArcAt (range φ) (φ x) := by
  obtain ⟨p, ε, hε, hp0, hp, hps, hα, hα'⟩ := h.exists_strand hx
  have hint : (𝓡∂ 2).IsInteriorPoint (φ x) := by
    rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hb => hx ((h.mem_boundary_iff x).1 hb)
  have hβ : HasDerivAt (fun τ : ℝ => τ • (!₂[-velocity φ x 1, velocity φ x 0] :
      EuclideanSpace ℝ (Fin 2))) !₂[-velocity φ x 1, velocity φ x 0] 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const
      (!₂[-velocity φ x 1, velocity φ x 0] : EuclideanSpace ℝ (Fin 2))
  obtain ⟨e, δ, hδ, hδε, he, hch⟩ := exists_isSmoothChart_of_transversal hint hε hα
    (β := fun τ => τ • !₂[-velocity φ x 1, velocity φ x 0])
    (contDiff_id.smul contDiff_const).contDiffOn (by rw [hp0]) (zero_smul ℝ _) (by
      rw [hα', hβ.deriv]
      exact Diagram.MarkedDiagram.linearIndependent_rotate (h.velocity_ne_zero x))
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1
    (h.continuous.isClosedMap.eventually_nhds_fiber (p := fun z => z ∈ p '' Ioo (-δ) δ) (φ x)
      fun z hz => hs z hz ▸ hp δ hδ)
  refine isArcAt_of_chart he hδ (a := fun τ => φ (p τ)) (by rw [hp0]) (fun τ hτ =>
    ⟨mem_range_self _, hch _ (hps τ ?_) τ 0 hτ (by simpa using hδ) ?_⟩) hNo hxN ?_
  · have := abs_lt.1 hτ
    exact ⟨by linarith, by linarith⟩
  · rw [zero_smul, add_zero]
  · rintro _ ⟨⟨z, rfl⟩, hz⟩
    obtain ⟨τ, hτ, rfl⟩ := hN _ hz z rfl
    exact ⟨τ, abs_lt.2 hτ, rfl⟩

/-- Near a point with two preimages the image is a transverse crossing. -/
theorem isCrossingAt {x y : Curves n m} (hxy : x ≠ y) (h1 : φ x = φ y) :
    ∃ μ, IsCrossingAt (range φ) (φ x) μ := by
  obtain ⟨hx, hli, hz⟩ := h.crossing x y hxy h1
  obtain ⟨hy, -⟩ := h.crossing y x hxy.symm h1.symm
  obtain ⟨p, ε, hε, hp0, hp, hps, hα, hα'⟩ := h.exists_strand hx
  obtain ⟨q, ε', hε', hq0, hq, hqs, hβ, hβ'⟩ := h.exists_strand hy
  rw [← h1] at hqs hβ hβ'
  have hint : (𝓡∂ 2).IsInteriorPoint (φ x) := by
    rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun hb => hx ((h.mem_boundary_iff x).1 hb)
  obtain ⟨e, δ, hδ, hδε, he, hch⟩ := exists_isSmoothChart_of_transversal hint
    (lt_min hε hε') (hα.mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)))
    (β := fun τ => extChartAt (𝓡∂ 2) (φ x) (φ (q τ)) - extChartAt (𝓡∂ 2) (φ x) (φ x))
    ((hβ.mono (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))).sub
      contDiffOn_const) (by rw [hp0]) (by rw [hq0, ← h1, sub_self]) (by
      rw [hα', deriv_sub_const, hβ']
      exact hli)
  have hδ1 : ∀ τ, |τ| < δ → τ ∈ Ioo (-ε) ε ∧ τ ∈ Ioo (-ε') ε' := fun τ hτ =>
    ⟨abs_lt.1 (hτ.trans_le (hδε.trans (min_le_left _ _))),
      abs_lt.1 (hτ.trans_le (hδε.trans (min_le_right _ _)))⟩
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1
    (h.continuous.isClosedMap.eventually_nhds_fiber
      (p := fun z => z ∈ p '' Ioo (-δ) δ ∨ z ∈ q '' Ioo (-δ) δ) (φ x) fun z hz' =>
        (hz z hz').elim (fun h2 => h2 ▸ mem_of_superset (hp δ hδ) fun _ => Or.inl)
          fun h2 => h2 ▸ mem_of_superset (hq δ hδ) fun _ => Or.inr)
  refine ⟨_, isCrossingAt_of_chart he hδ (a := fun τ => φ (p τ)) (b := fun τ => φ (q τ))
    (by rw [hp0]) (fun τ hτ => ⟨mem_range_self _,
      hch _ (hps τ (hδ1 τ hτ).1) τ 0 hτ (by simpa using hδ) ?_⟩) (fun τ hτ => ⟨mem_range_self _,
      hch _ (hqs τ (hδ1 τ hτ).2) 0 τ (by simpa using hδ) hτ ?_⟩) hNo hxN ?_⟩
  · rw [hq0, ← h1, sub_self, add_zero]
  · rw [hp0, add_sub_cancel]
  · rintro _ ⟨⟨z, rfl⟩, hz'⟩
    rcases hN _ hz' z rfl with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
    exacts [Or.inl ⟨τ, abs_lt.2 hτ, rfl⟩, Or.inr ⟨τ, abs_lt.2 hτ, rfl⟩]

/-- Near the image of an end the image is the end of a smooth arc on the boundary. -/
theorem isEndAt {x : Curves n m} (hx : x ∈ ends n m) : IsEndAt (range φ) (φ x) := by
  have hs : ∀ y, φ y = φ x → y = x := fun y hy => by
    by_contra hyx
    exact (h.crossing x y (Ne.symm hyx) hy.symm).1 hx
  -- the direction in which the arc leaves the boundary
  obtain ⟨i, t, s, rfl, hss, hmaps, hnn⟩ : ∃ (i : Fin m) (t : unitInterval) (s : ℝ),
      x = .inr (i, t) ∧ |s| = 1 ∧ (∀ τ ∈ Icc (0 : ℝ) 1, t + s * τ ∈ Icc (0 : ℝ) 1) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ s * (u - t) := by
    obtain ⟨i, rfl | rfl⟩ := hx
    · exact ⟨i, 0, 1, rfl, abs_one, fun τ hτ => by simpa using hτ, fun u hu => by simpa using hu.1⟩
    · refine ⟨i, 1, -1, rfl, by simp, fun τ hτ => ⟨?_, ?_⟩, fun u hu => ?_⟩ <;>
        simp only [Set.Icc.coe_one]
      exacts [by linarith [hτ.2], by linarith [hτ.1], by linarith [hu.2]]
  have hss' : s * s = 1 := by rw [← abs_mul_abs_self, hss, one_mul]
  have hb := (h.mem_boundary_iff _).2 hx
  have hφ : arc φ i t = φ (.inr (i, t)) := by rw [arc, projIcc_val]
  have hd := hasDerivWithinAt_extChartAt_comp
    ((h.contMDiffOn_arc i t t.2).mdifferentiableWithinAt (by simp))
  rw [hφ] at hd
  refine isEndAt_of_hasDerivWithinAt (a := fun τ => arc φ i (t + s * τ))
    (v := s • velocity φ (.inr (i, t))) zero_lt_one ?_ ?_ hb ?_ ?_ ?_ fun η hη => ?_
  · exact (h.contMDiffOn_arc i).comp
      (contMDiff_const.add (contMDiff_const.mul contMDiff_id)).contMDiffOn hmaps
  · simp only [mul_zero, add_zero, hφ]
  · refine hd.scomp_of_eq 0 ?_ hmaps (by rw [mul_zero, add_zero])
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul s).const_add (t : ℝ)).hasDerivWithinAt
  · exact mul_ne_zero (fun h0 => by simp [h0] at hss) fun h0 =>
      h.velocity_notMem _ hx ((Manifold.mem_boundaryTangentSpace_iff hb _).2 h0)
  · rintro _ ⟨τ, -, rfl⟩
    exact mem_range_self _
  · have h4 : {u : unitInterval | |(u : ℝ) - t| < η} ∈ 𝓝 t :=
      (isOpen_lt (continuous_subtype_val.sub continuous_const).abs continuous_const).mem_nhds (by
        simpa using hη)
    obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1
      (h.continuous.isClosedMap.eventually_nhds_fiber
        (p := fun z => ∃ u : unitInterval, |(u : ℝ) - t| < η ∧ .inr (i, u) = z) (φ (.inr (i, t)))
        fun z hz => by
          rw [hs z hz]
          exact (IsOpenEmbedding.inr.comp (isOpenEmbedding_mk i)).isOpenMap.image_mem_nhds h4)
    refine ⟨N, hNo, hxN, ?_⟩
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    obtain ⟨u, hu, rfl⟩ := hN _ hz z rfl
    refine ⟨s * (u - t), ⟨hnn u u.2, (le_abs_self _).trans_lt ?_⟩, ?_⟩
    · rw [abs_mul, hss, one_mul]
      exact hu
    · show arc φ i (t + s * (s * (u - t))) = φ (.inr (i, u))
      rw [← mul_assoc, hss', one_mul, add_sub_cancel, arc, projIcc_val]

/-- **Smooth curves in general position form a link diagram.**  The ends of the arcs have to avoid
the marked points `B` and to lie on marked boundary components; then the image of the curves is the
image of a link diagram on the marked surface. -/
theorem exists_carrier_eq {B : Set F} (hB : ∀ x ∈ ends n m, φ x ∉ B ∧
      ∃ b ∈ B, b ∈ connectedComponentIn ((𝓡∂ 2).boundary F) (φ x)) :
    ∃ D : SurfaceDiagram B, D.carrier = range φ := by
  classical
  have hloc : ∀ p ∈ range φ, IsArcAt (range φ) p ∨ (∃ μ, IsCrossingAt (range φ) p μ) ∨
      IsEndAt (range φ) p := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ ends n m
    · exact Or.inr (Or.inr (h.isEndAt hx))
    · by_cases hs : ∀ y, φ y = φ x → y = x
      · exact Or.inl (h.isArcAt hx hs)
      · push Not at hs
        obtain ⟨y, hy, hyx⟩ := hs
        exact Or.inr (Or.inl (h.isCrossingAt hyx.symm hy.symm))
  refine ⟨⟨range φ, fun p => if hp : ∃ μ, IsCrossingAt (range φ) p μ then hp.choose else
    ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop), isCompact_range h.continuous,
    fun p hp => (hloc p hp).imp_right (Or.imp_left fun hc => ?_), fun p hp => ?_, ?_⟩, rfl⟩
  · rw [dif_pos hc]
    exact hc.choose_spec
  · by_cases hc : ∃ μ, IsCrossingAt (range φ) p μ
    · rw [dif_pos hc] at hp
      exact absurd hc.choose_spec hp
    · rw [dif_neg hc]
  · rintro _ ⟨x, rfl⟩ hb
    exact hB x ((h.mem_boundary_iff x).1 hb)

end IsSmoothImmersed

end Checks.ImmersedDiagram
