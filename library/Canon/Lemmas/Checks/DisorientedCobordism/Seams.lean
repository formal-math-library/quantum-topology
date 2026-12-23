/-
The seams of a smooth disoriented surface near the boundary, and their sides.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Basic
import Canon.Lemmas.Manifold.BoundaryLevelSet

/-!
# The seams of a smooth disoriented surface

The seams of a smooth disoriented surface meet the boundary in the marks, and cross it there.  So a
seam has two sides also at its end points, and functions that define the seam are positive on one
and the same side.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.eventually_pos_iff`: the side of the fringe.
-/

open Set Filter Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

section Lines

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] {φ : M → ℝ} {x : M} {v : EuclideanSpace ℝ (Fin 2)}

/-- The point reached from `y` after time `t` on a straight line in the chart at `x`. -/
def lineFrom (x : M) (v : EuclideanSpace ℝ (Fin 2)) (q : ℝ × M) : M :=
  (extChartAt (𝓡∂ 2) x).symm (extChartAt (𝓡∂ 2) x q.2 + q.1 • v)

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem lineFrom_zero {x y : M} (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (v : EuclideanSpace ℝ (Fin 2)) : lineFrom x v (0, y) = y := by
  rw [lineFrom, zero_smul, add_zero]
  exact (extChartAt (𝓡∂ 2) x).left_inv (by rwa [extChartAt_source])

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem continuousAt_chart_add {q : ℝ × M} (hq : q.2 ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    ContinuousAt (fun q : ℝ × M => extChartAt (𝓡∂ 2) x q.2 + q.1 • v) q :=
  (ContinuousAt.comp (g := extChartAt (𝓡∂ 2) x) (continuousAt_extChartAt' (by
    rwa [extChartAt_source])) continuousAt_snd).add (continuousAt_fst.smul continuousAt_const)

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem continuousAt_lineFrom : ContinuousAt (lineFrom x v) (0, x) := by
  refine ContinuousAt.comp (g := (extChartAt (𝓡∂ 2) x).symm) ?_
    (continuousAt_chart_add (mem_chart_source _ x))
  rw [zero_smul, add_zero]
  exact continuousAt_extChartAt_symm (I := 𝓡∂ 2) x

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- A function grows along the lines of a direction in which its differential is positive, if the
lines run along the boundary. -/
theorem eventually_hasDerivAt_lineFrom (hφ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ x)
    (hv : @LT.lt ℝ _ 0 (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ x v))
    (hb : (𝓡∂ 2).IsBoundaryPoint x → v 0 = 0) :
    ∀ᶠ q : ℝ × M in 𝓝 (0, x), ContinuousAt (fun q => φ (lineFrom x v q)) q ∧
      ∃ f', 0 < f' ∧ HasDerivAt (fun t => φ (lineFrom x v (t, q.2))) f' q.1 := by
  set e := extChartAt (𝓡∂ 2) x with he
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := φ ∘ e.symm with hf
  have hfc : ContDiffWithinAt ℝ ∞ f (range (𝓡∂ 2)) (e x) := (contMDiffAt_iff.1 hφ).2
  have huniq : UniqueDiffOn ℝ (range (𝓡∂ 2)) := (𝓡∂ 2).uniqueDiffOn
  have hmem : e x ∈ range (𝓡∂ 2) := mem_range_self _
  -- the differential within the half plane
  have h1 : ∀ᶠ z in 𝓝[range (𝓡∂ 2)] e x, DifferentiableWithinAt ℝ f (range (𝓡∂ 2)) z ∧
      0 < fderivWithin ℝ f (range (𝓡∂ 2)) z v := by
    have h2 : ContinuousWithinAt (fun z => fderivWithin ℝ f (range (𝓡∂ 2)) z v)
        (range (𝓡∂ 2)) (e x) :=
      (hfc.fderivWithin_right (m := 0) huniq (by simp) hmem).continuousWithinAt.clm_apply
        continuousWithinAt_const
    have h3 : 0 < fderivWithin ℝ f (range (𝓡∂ 2)) (e x) v := by
      have h4 := (hφ.mdifferentiableAt (by simp)).mfderiv
      rw [h4] at hv
      exact hv
    refine Eventually.and ?_ (h2.eventually (lt_mem_nhds h3))
    have h5 := (hfc.of_le (m := 1) (by simp)).eventually (by simp)
    rw [insert_eq_of_mem hmem] at h5
    filter_upwards [h5] with z hz using hz.differentiableWithinAt (by simp)
  have hc : ContinuousAt (fun q : ℝ × M => e q.2 + q.1 • v) (0, x) :=
    continuousAt_chart_add (mem_chart_source _ x)
  have hc0 : e x + (0 : ℝ) • v = e x := by simp
  -- the lines stay in the half plane
  have hrange : ∀ᶠ q : ℝ × M in 𝓝 (0, x), ∀ᶠ q' in 𝓝 q, e q'.2 + q'.1 • v ∈ range (𝓡∂ 2) := by
    by_cases hx : (𝓡∂ 2).IsBoundaryPoint x
    · refine .of_forall fun q => .of_forall fun q' => ?_
      have h6 : e q'.2 ∈ range (𝓡∂ 2) := mem_range_self _
      rw [range_modelWithCornersEuclideanHalfSpace] at h6 ⊢
      simpa [hb hx] using h6
    · refine eventually_eventually_nhds.2 (hc.eventually ?_)
      show range (𝓡∂ 2) ∈ 𝓝 (e x + (0 : ℝ) • v)
      rw [hc0]
      exact mem_interior_iff_mem_nhds.1 (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).2 hx)
  have h8 : ∀ᶠ q : ℝ × M in 𝓝 (0, x), e q.2 + q.1 • v ∈ range (𝓡∂ 2) →
      DifferentiableWithinAt ℝ f (range (𝓡∂ 2)) (e q.2 + q.1 • v) ∧
        0 < fderivWithin ℝ f (range (𝓡∂ 2)) (e q.2 + q.1 • v) v := by
    have h9 := eventually_nhdsWithin_iff.1 h1
    rw [← hc0] at h9
    exact hc.eventually h9
  have h10 : ∀ᶠ q : ℝ × M in 𝓝 (0, x), q.2 ∈ (chartAt (EuclideanHalfSpace 2) x).source :=
    continuousAt_snd.eventually ((chartAt (EuclideanHalfSpace 2) x).open_source.mem_nhds
      (mem_chart_source _ x))
  filter_upwards [hrange, h8, h10] with q hq hq' hqs
  obtain ⟨hd, hpos⟩ := hq' hq.self_of_nhds
  refine ⟨hd.continuousWithinAt.tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨continuousAt_chart_add hqs, hq⟩), _, hpos, ?_⟩
  have h11 : HasDerivAt (fun t : ℝ => e q.2 + t • v) v q.1 := by
    simpa using ((hasDerivAt_id q.1).smul_const v).const_add (e q.2)
  have h12 : ∀ᶠ t in 𝓝 q.1, e q.2 + t • v ∈ range (𝓡∂ 2) :=
    (continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun t : ℝ => (t, q.2))
      q.1).eventually hq
  exact (hd.hasFDerivWithinAt.comp_hasDerivWithinAt q.1 (h11.hasDerivWithinAt
    (s := {t | e q.2 + t • v ∈ range (𝓡∂ 2)})) fun t ht => ht).hasDerivAt h12

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- Two functions that vanish at the same points near `x`, and grow along one direction, have the
same sign near `x`. -/
theorem eventually_pos_iff_of_eq_zero_iff {ψ : M → ℝ} (hφ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ φ x)
    (hψ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ x) (h0 : φ x = 0)
    (hφψ : ∀ᶠ y in 𝓝 x, φ y = 0 ↔ ψ y = 0)
    (hv : @LT.lt ℝ _ 0 (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ x v))
    (hv' : @LT.lt ℝ _ 0 (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) ψ x v))
    (hb : (𝓡∂ 2).IsBoundaryPoint x → v 0 = 0) : ∀ᶠ y in 𝓝 x, 0 < φ y ↔ 0 < ψ y := by
  have hline : ∀ᶠ q : ℝ × M in 𝓝 (0, x),
      φ (lineFrom x v q) = 0 ↔ ψ (lineFrom x v q) = 0 := by
    refine continuousAt_lineFrom.eventually (p := fun y => φ y = 0 ↔ ψ y = 0) ?_
    rwa [lineFrom_zero (mem_chart_source _ x)]
  obtain ⟨ε, hε, V, hV, hεV⟩ : ∃ ε > 0, ∃ V ∈ 𝓝 x, ∀ t ∈ Icc (-ε) ε, ∀ y ∈ V,
      (φ (lineFrom x v (t, y)) = 0 ↔ ψ (lineFrom x v (t, y)) = 0) ∧
      (ContinuousAt (fun q => φ (lineFrom x v q)) (t, y) ∧
        ∃ f', 0 < f' ∧ HasDerivAt (fun t => φ (lineFrom x v (t, y))) f' t) ∧
      (ContinuousAt (fun q => ψ (lineFrom x v q)) (t, y) ∧
        ∃ f', 0 < f' ∧ HasDerivAt (fun t => ψ (lineFrom x v (t, y))) f' t) := by
    have h := hline.and ((eventually_hasDerivAt_lineFrom hφ hv hb).and
      (eventually_hasDerivAt_lineFrom hψ hv' hb))
    rw [nhds_prod_eq, eventually_prod_iff] at h
    obtain ⟨p, hp, q, hq, hpq⟩ := h
    obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 hp
    refine ⟨δ / 2, half_pos hδ, {y | q y}, hq, fun t ht y hy => hpq (hδp ?_) hy⟩
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 ht).trans_lt (half_lt_self hδ)
  have hmono : ∀ y ∈ V, StrictMonoOn (fun t => φ (lineFrom x v (t, y))) (Icc (-ε) ε) ∧
      StrictMonoOn (fun t => ψ (lineFrom x v (t, y))) (Icc (-ε) ε) ∧
      ContinuousOn (fun t => φ (lineFrom x v (t, y))) (Icc (-ε) ε) := fun y hy => by
    have h1 : ContinuousOn (fun t => φ (lineFrom x v (t, y))) (Icc (-ε) ε) := fun t ht => by
      obtain ⟨-, ⟨-, f', -, h⟩, -⟩ := hεV t ht y hy
      exact h.continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun t => ψ (lineFrom x v (t, y))) (Icc (-ε) ε) := fun t ht => by
      obtain ⟨-, -, -, f', -, h⟩ := hεV t ht y hy
      exact h.continuousAt.continuousWithinAt
    refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) h1 fun t ht => ?_,
      strictMonoOn_of_deriv_pos (convex_Icc _ _) h2 fun t ht => ?_, h1⟩
    · obtain ⟨-, ⟨-, f', hf', h⟩, -⟩ := hεV t (interior_subset ht) y hy
      rwa [h.deriv]
    · obtain ⟨-, -, -, f', hf', h⟩ := hεV t (interior_subset ht) y hy
      rwa [h.deriv]
  have hε' : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith⟩
  have hε'' : ε ∈ Icc (-ε) ε := ⟨by linarith, le_rfl⟩
  have hε0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hxV := mem_of_mem_nhds hV
  have hx0 : φ (lineFrom x v (0, x)) = 0 := by rw [lineFrom_zero (mem_chart_source _ x), h0]
  have hneg : φ (lineFrom x v (-ε, x)) < 0 := hx0 ▸ (hmono x hxV).1 hε' hε0 (by linarith)
  have hpos : 0 < φ (lineFrom x v (ε, x)) := hx0 ▸ (hmono x hxV).1 hε0 hε'' hε
  have hcont : ∀ t ∈ Icc (-ε) ε, ContinuousAt (fun y => φ (lineFrom x v (t, y))) x := fun t ht =>
    (hεV t ht x hxV).2.1.1.comp (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [hV, (hcont _ hε').eventually (gt_mem_nhds hneg),
    (hcont _ hε'').eventually (lt_mem_nhds hpos),
    (chartAt (EuclideanHalfSpace 2) x).open_source.mem_nhds (mem_chart_source _ x)]
    with y hy hyneg hypos hys
  obtain ⟨h1, h2, h3⟩ := hmono y hy
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (by linarith) h3 ⟨hyneg.le, hypos.le⟩
  have ht0' : ψ (lineFrom x v (t, y)) = 0 := (hεV t ht y hy).1.1 ht0
  have h4 := h1.lt_iff_lt ht hε0
  have h5 := h2.lt_iff_lt ht hε0
  simp only [lineFrom_zero hys] at h4 h5
  rw [show φ (lineFrom x v (t, y)) = 0 from ht0] at h4
  rw [ht0'] at h5
  exact h4.trans h5.symm

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- The velocity of a curve is the derivative of the curve in the chart. -/
theorem hasDerivWithinAt_chart {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t) :
    HasDerivWithinAt (fun s => extChartAt (𝓡∂ 2) (γ t) (γ s))
      (curveVelocity γ t : EuclideanSpace ℝ (Fin 2)) (Icc 0 1) t := by
  have h := hγ.hasMFDerivWithinAt.2
  simp only [mfld_simps] at h
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t
  have h' : HasFDerivWithinAt (fun s => extChartAt (𝓡∂ 2) (γ t) (γ s)) D (Icc 0 1) t := h
  exact h'.hasDerivWithinAt

/-- A curve in the boundary has its velocity tangent to the boundary. -/
theorem apply_zero_of_eq_curveVelocity {γ : ℝ → M} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (γ s)) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v = curveVelocity γ t) : v 0 = 0 := by
  have h1 : HasDerivWithinAt (fun s => extChartAt (𝓡∂ 2) (γ t) (γ s) 0) (v 0) (Icc 0 1) t := by
    have h2 := hasDerivWithinAt_chart hγ
    rw [← hv] at h2
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t h2
  have h3 : (fun s => extChartAt (𝓡∂ 2) (γ t) (γ s) 0) =ᶠ[𝓝[Icc 0 1] t] fun _ => 0 := by
    filter_upwards [hγ.continuousWithinAt.eventually
      ((chartAt (EuclideanHalfSpace 2) (γ t)).open_source.mem_nhds (mem_chart_source _ _)),
      self_mem_nhdsWithin] with s hs hs'
    exact (HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hs).1 (hb s hs')
  exact ((uniqueDiffOn_Icc_zero_one t ht).eq_deriv _ h1
    ((hasDerivWithinAt_const t _ (0 : ℝ)).congr_of_eventuallyEq h3 (h3.self_of_nhdsWithin ht)))

end Lines

/-- Near every seam point the seam has a defining function. -/
theorem exists_isDefiningFunction {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {d : Khovanov.DisorientedManifold (𝓡∂ 2) M} {x : M} (hx : x ∈ d.seam) :
    ∃ φ, IsDefiningFunction d φ x := by
  obtain ⟨U, hU, φ, hφ, h0, -, hfr, -⟩ := d.exists_defining_function x hx
  exact ⟨φ, hx, hφ.contMDiffAt hU, eventually_of_mem hU h0, hfr x (mem_of_mem_nhds hU) hx⟩

/-- At each side of each mark an interval of an end starts or finishes. -/
theorem exists_start_or_finish {S T : DisorientedSmoothing} (m : EndMark S T) (b : Bool) :
    ∃ i : EndInterval S T, i.start = (m, b) ∨ i.finish = (m, b) := by
  rcases m with (s | s) | (s | s)
  · exact ⟨inl (s, b), .inl rfl⟩
  · exact ⟨inl (S.interval.symm (s, b)), .inr (by simp [EndInterval.finish])⟩
  · exact ⟨inr (s, b), .inl rfl⟩
  · exact ⟨inr (T.interval.symm (s, b)), .inr (by simp [EndInterval.finish])⟩

namespace SmoothCobordism

variable {S T : DisorientedSmoothing} (M : SmoothCobordism S T)

/-- The seams are a closed set. -/
theorem isClosed_seam : IsClosed M.seam := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨U, hU, hU', -⟩ := M.disorientation.exists_frame x hx
  exact mem_of_superset hU hU'

/-- The marks are on the seams. -/
theorem mark_mem_seam (m : EndMark S T) : M.mark m ∈ M.seam := by
  obtain ⟨i, h | h⟩ := exists_start_or_finish m true
  · have := (M.pointsToSide_start i).choose
    rwa [M.interval_zero, h] at this
  · have := (M.pointsToSide_finish i).choose
    rwa [M.interval_one, h] at this

/-- The circles of the ends are off the seams. -/
theorem circle_notMem_seam (c : S.Circle ⊕ T.Circle) (z : Circle) : M.circle c z ∉ M.seam := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact (M.directedAlong_circle c t).choose

/-- The inner points of the intervals of the ends are off the seams. -/
theorem interval_notMem_seam (i : EndInterval S T) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    M.interval i t ∉ M.seam :=
  (M.directedAlong_interval i t ht).choose

theorem isBoundaryPoint_mark (m : EndMark S T) : (𝓡∂ 2).IsBoundaryPoint (M.mark m) :=
  M.bijOn_boundary.mapsTo (mem_univ (inl m))

theorem isBoundaryPoint_circle (c : S.Circle ⊕ T.Circle) (z : Circle) :
    (𝓡∂ 2).IsBoundaryPoint (M.circle c z) :=
  M.bijOn_boundary.mapsTo (mem_univ (inr (inl (c, z))))

theorem isBoundaryPoint_interval (i : EndInterval S T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (𝓡∂ 2).IsBoundaryPoint (M.interval i t) := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h | h | h
  · rw [h, M.interval_zero]
    exact M.isBoundaryPoint_mark _
  · rw [h, M.interval_one]
    exact M.isBoundaryPoint_mark _
  · have h1 := M.bijOn_boundary.mapsTo (mem_univ (inr (inr (i, (⟨t, h⟩ : Ioo (0 : ℝ) 1)))))
    exact h1

/-- The seams meet the boundary in the marks. -/
theorem exists_mark_eq {x : M.carrier} (hx : (𝓡∂ 2).IsBoundaryPoint x) (h : x ∈ M.seam) :
    ∃ m, M.mark m = x := by
  obtain ⟨m | ⟨c, z⟩ | ⟨i, t⟩, -, rfl⟩ := M.bijOn_boundary.surjOn hx
  · exact ⟨m, rfl⟩
  · exact (M.circle_notMem_seam c z h).elim
  · exact (M.interval_notMem_seam i t.2 h).elim

variable {M} {x : M.carrier} {φ ψ : M.carrier → ℝ}

/-- **The boundary crosses the seams**: at a seam point there is a vector which points to the side
of the fringe and, at a boundary point, along the boundary. -/
theorem exists_direction (h : x ∈ M.seam) :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ∈ M.disorientation.fringe x h ∧
      ((𝓡∂ 2).IsBoundaryPoint x → v 0 = 0) := by
  by_cases hx : (𝓡∂ 2).IsBoundaryPoint x
  · obtain ⟨m, hm⟩ := M.exists_mark_eq hx h
    obtain ⟨i, hi | hi⟩ := exists_start_or_finish m true
    · have h1 : M.interval i 0 = x := by rw [M.interval_zero, hi, hm]
      subst h1
      obtain ⟨h2, h3⟩ := M.pointsToSide_start i
      rw [hi, if_pos rfl] at h3
      exact ⟨curveVelocity (M.interval i) 0, h3, fun _ =>
        apply_zero_of_eq_curveVelocity (left_mem_Icc.2 zero_le_one)
          ((M.contMDiffOn_interval i).mdifferentiableOn (by simp) 0 (left_mem_Icc.2 zero_le_one))
          (fun s hs => M.isBoundaryPoint_interval i hs) rfl⟩
    · have h1 : M.interval i 1 = x := by rw [M.interval_one, hi, hm]
      subst h1
      obtain ⟨h2, h3⟩ := M.pointsToSide_finish i
      rw [hi, if_pos rfl] at h3
      refine ⟨-curveVelocity (M.interval i) 1, h3, fun _ => ?_⟩
      have h4 := apply_zero_of_eq_curveVelocity (right_mem_Icc.2 zero_le_one)
        ((M.contMDiffOn_interval i).mdifferentiableOn (by simp) 1 (right_mem_Icc.2 zero_le_one))
        (fun s hs => M.isBoundaryPoint_interval i hs)
        (v := curveVelocity (M.interval i) 1) rfl
      exact neg_eq_zero.2 h4
  · obtain ⟨U, hU, φ, hφ, -, hd, hfr, -⟩ := M.disorientation.exists_defining_function x h
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hd x (mem_of_mem_nhds hU) h)
    rw [hfr x (mem_of_mem_nhds hU) h]
    rcases lt_or_gt_of_ne (α := ℝ) hv with hv | hv
    · refine ⟨-v, ?_, fun h => (hx h).elim⟩
      have h1 := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ x).map_neg v
      exact (neg_pos.2 hv).trans_eq h1.symm
    · exact ⟨v, hv, fun h => (hx h).elim⟩

/-- Functions that define the seam near a point are positive on the same side. -/
theorem eventually_pos_iff (hφ : IsDefiningFunction M.disorientation φ x)
    (hψ : IsDefiningFunction M.disorientation ψ x) : ∀ᶠ y in 𝓝 x, 0 < φ y ↔ 0 < ψ y := by
  obtain ⟨v, hv, hb⟩ := exists_direction hφ.mem_seam
  have h1 := hv
  rw [hφ.fringe_eq] at h1
  rw [hψ.fringe_eq] at hv
  refine eventually_pos_iff_of_eq_zero_iff hφ.contMDiffAt hψ.contMDiffAt
    (hφ.eq_zero_iff.self_of_nhds.2 hφ.mem_seam) ?_ h1 hv hb
  filter_upwards [hφ.eq_zero_iff, hψ.eq_zero_iff] with y h2 h3 using h2.trans h3.symm

end SmoothCobordism

end ClarkMorrisonWalker
