/-
Straight charts for two crossing families of closed curves on a Riemann surface.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.IND.Chart
import Canon.Lemmas.FloerAnalysis.OrientedArea
import Canon.Lemmas.Manifold3.CrossingChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Straight charts of two crossing curve families

Near a point of one closed curve, and near a crossing of two, a Riemann surface has a chart that
keeps the orientation and in which the curves are the real axis, or the two axes, each run at
constant speed.  In such a chart the points just to the left of a curve are recognised by the
sign of one coordinate.

## Main results

* `FloerAnalysis.Cells.IsPositive.eventually_side`: the side of a nearby point of a curve.
* `FloerAnalysis.Cells.CurvePair.exists_crossing_chart`: the chart at a crossing.
* `FloerAnalysis.Cells.CurvePair.exists_edge_chart`: the chart at a point of one curve.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate

namespace FloerAnalysis.Cells

/-! ### Positive charts -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A chart is *positive* when at each of its points it is differentiable in the holomorphic
chart there, with positive area. -/
def IsPositive (χ : OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ q ∈ χ.source, ∃ L : ℂ →L[ℝ] ℂ,
    HasFDerivAt (χ ∘ (chartAt ℂ q).symm) L (chartAt ℂ q q) ∧ 0 < area L

/-- The side of a curve at one of its points, as a real number. -/
def sgn (v : Bool) : ℝ := if v then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := rfl

@[simp] theorem sgn_false : sgn false = -1 := rfl

/-- Opposite sides have opposite signs. -/
theorem sgn_not (v : Bool) : sgn (!v) = -sgn v := by cases v <;> simp

/-- A sign squares to one. -/
theorem sgn_mul_self (v : Bool) : sgn v * sgn v = 1 := by cases v <;> simp

/-- A sign is not zero. -/
theorem sgn_ne_zero (v : Bool) : sgn v ≠ 0 := by cases v <;> simp

/-- Every nonzero real number is positive after one of the signs. -/
theorem exists_sgn_mul_pos {x : ℝ} (hx : x ≠ 0) : ∃ v, 0 < sgn v * x := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact ⟨false, by simpa using h⟩
  · exact ⟨true, by simpa using h⟩

variable [RiemannSurface S]

/-- In a positive chart a point just to one side of a curve is on that side of the velocity of
the curve in the chart. -/
theorem IsPositive.eventually_side {χ : OpenPartialHomeomorph S ℂ} (hχ : IsPositive χ)
    {c : Circle → S} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => c (Circle.exp φ)) {θ : ℝ}
    (hv : velocity c (Circle.exp θ) ≠ 0) (hq : c (Circle.exp θ) ∈ χ.source) {τ : ℂ}
    (hτ : HasDerivAt (fun φ => χ (c (Circle.exp φ))) τ θ) (v : Bool) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint c θ (sgn v * ε) ∈ χ.source ∧
      0 < sgn v * (conj τ * (χ (sidePoint c θ (sgn v * ε)) - χ (c (Circle.exp θ)))).im := by
  set q := c (Circle.exp θ) with hqdef
  set V := velocity c (Circle.exp θ)
  obtain ⟨L, hL, hLpos⟩ := hχ q hq
  set e := chartAt ℂ q
  have hcurve : HasDerivAt (fun φ : ℝ => e (c (Circle.exp φ))) V θ := hasDerivAt_velocity hc θ
  have hτL : τ = L V := by
    refine hτ.unique ((hL.comp_hasDerivAt θ hcurve).congr_of_eventuallyEq ?_)
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (mem_chart_source ℂ q))] with φ hφ
    simp only [Function.comp_apply]
    rw [e.left_inv hφ]
  have hline : HasDerivAt (fun x : ℝ => e q + (x : ℂ) * (Complex.I * V)) (Complex.I * V) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (Complex.I * V)).const_add (e q)
  have hh : HasDerivAt (fun x : ℝ => χ (sidePoint c θ x)) (L (Complex.I * V)) 0 :=
    hL.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp [e, hqdef])
  set g : ℝ → ℝ := fun x => (conj τ * (χ (sidePoint c θ x) - χ q)).im
  have hg : HasDerivAt g (conj τ * L (Complex.I * V)).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hh.sub_const _).const_mul _)
  have hpos : 0 < (conj τ * L (Complex.I * V)).im := by
    rw [hτL, im_conj_mul_map]
    refine mul_pos hLpos ?_
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self]
    simpa using hv
  have hside0 : sidePoint c θ 0 = q := by simp [sidePoint, ← hqdef]
  have hg0 : g 0 = 0 := by simp [g, hside0]
  have hslope := hasDerivAt_iff_tendsto_slope.1 hg
  have hev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < slope g 0 x :=
    hslope.eventually (eventually_gt_nhds hpos)
  have hcont : ContinuousAt (sidePoint c θ) 0 :=
    ContinuousAt.comp' (g := e.symm)
      (e.continuousAt_symm (by simpa using e.map_source (mem_chart_source ℂ q)))
      hline.continuousAt
  have hsrc : ∀ᶠ x in 𝓝 (0 : ℝ), sidePoint c θ x ∈ χ.source :=
    hcont.preimage_mem_nhds (χ.open_source.mem_nhds (by rwa [hside0]))
  have hlim : Tendsto (fun ε : ℝ => sgn v * ε) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)), ?_⟩
    exact eventually_nhdsWithin_of_forall fun ε hε => mul_ne_zero (sgn_ne_zero v) (ne_of_gt hε)
  filter_upwards [hlim.eventually hev, (hlim.mono_right nhdsWithin_le_nhds).eventually hsrc,
    self_mem_nhdsWithin] with ε hε hεs hεpos
  refine ⟨hεs, ?_⟩
  rw [slope_def_field, hg0, sub_zero, sub_zero] at hε
  have hne : sgn v * ε ≠ 0 := mul_ne_zero (sgn_ne_zero v) (ne_of_gt hεpos)
  have h2 := mul_pos hε (pow_two_pos_of_ne_zero hne)
  have h3 : g (sgn v * ε) / (sgn v * ε) * (sgn v * ε) ^ 2 =
      (sgn v * g (sgn v * ε)) * ε := by
    field_simp
  rw [h3] at h2
  exact pos_of_mul_pos_left h2 (le_of_lt hεpos)

/-- A map of positive area into the coordinates of a holomorphic chart gives a positive chart. -/
theorem exists_positive_chart {p : S} {Φ : ℂ → ℂ} (hΦ : ContDiffAt ℝ 1 Φ 0)
    (h0 : Φ 0 = chartAt ℂ p p) {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt Φ L 0) (hpos : 0 < area L) :
    ∃ Θ : OpenPartialHomeomorph S ℂ, IsPositive Θ ∧ (0 : ℂ) ∈ Θ.target ∧ Θ.symm 0 = p ∧
      ∀ w ∈ Θ.target,
        Θ.symm w ∈ (chartAt ℂ p).source ∧ chartAt ℂ p (Θ.symm w) = Φ w := by
  obtain ⟨L', hL'⟩ := exists_equiv_of_area_ne_zero hpos.ne'
  set e := hΦ.toOpenPartialHomeomorph Φ (f' := L') (hL'.symm ▸ hL) one_ne_zero
  have he : (e : ℂ → ℂ) = Φ := rfl
  -- where the map is differentiable with positive area
  set W : Set ℂ := interior {z | ContDiffAt ℝ 1 Φ z ∧ 0 < area (fderiv ℝ Φ z)}
  have hW : (0 : ℂ) ∈ W := by
    refine mem_interior_iff_mem_nhds.2 ((hΦ.eventually (by simp)).and ?_)
    have hcont : ContinuousAt (fun z => area (fderiv ℝ Φ z)) 0 := by
      have := hΦ.continuousAt_fderiv one_ne_zero
      simp only [area]
      fun_prop
    exact hcont.eventually (eventually_gt_nhds (show 0 < area (fderiv ℝ Φ 0) by rwa [hL.fderiv]))
  have h0e : (0 : ℂ) ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source hΦ _ _
  set e' := e.restrOpen W isOpen_interior
  set κ := chartAt ℂ p with hκ
  refine ⟨κ.trans e'.symm, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqκ, hqe⟩ : q ∈ κ.source ∧ κ q ∈ e'.target := by simpa using hq
    set z := e'.symm (κ q)
    have hz : z ∈ e'.source := e'.map_target hqe
    have hzW : z ∈ W := hz.2
    have hdΦ := (interior_subset hzW).1
    have harea := (interior_subset hzW).2
    obtain ⟨E, hE⟩ := exists_equiv_of_area_ne_zero harea.ne'
    have hsymm : HasFDerivAt e'.symm (E.symm : ℂ →L[ℝ] ℂ) (κ q) :=
      e'.hasFDerivAt_symm hqe (by
        show HasFDerivAt Φ (E : ℂ →L[ℝ] ℂ) z
        rw [hE]
        exact (hdΦ.differentiableAt one_ne_zero).hasFDerivAt)
    have hk := ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas q)
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ q) hqκ
    set k := deriv (κ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) with hkdef
    have hk0 : k ≠ 0 := ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas q)
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ q) hqκ
    have hT : HasFDerivAt (κ ∘ (chartAt ℂ q).symm)
        ((ContinuousLinearMap.toSpanSingleton ℂ k).restrictScalars ℝ) (chartAt ℂ q q) :=
      hk.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    refine ⟨(E.symm : ℂ →L[ℝ] ℂ).comp
      ((ContinuousLinearMap.toSpanSingleton ℂ k).restrictScalars ℝ), ?_, ?_⟩
    · have hpt : (κ ∘ (chartAt ℂ q).symm) (chartAt ℂ q q) = κ q := by
        simp [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
      exact HasFDerivAt.comp (chartAt ℂ q q) (hpt.symm ▸ hsymm) hT
    · rw [area_comp]
      refine mul_pos ?_ (area_mul_pos hk0)
      have h1 : area ((E : ℂ →L[ℝ] ℂ).comp (E.symm : ℂ →L[ℝ] ℂ)) = 1 := by
        rw [ContinuousLinearEquiv.coe_comp_coe_symm, area_id]
      rw [area_comp, hE] at h1
      exact pos_of_mul_pos_right (h1.symm ▸ one_pos) harea.le
  · refine ⟨⟨h0e, hW⟩, ?_⟩
    show Φ 0 ∈ κ.target
    rw [h0]
    exact κ.map_source (mem_chart_source ℂ p)
  · show κ.symm (Φ 0) = p
    rw [h0]
    exact κ.left_inv (mem_chart_source ℂ p)
  · rintro w ⟨-, hw⟩
    exact ⟨κ.map_target hw, κ.right_inv hw⟩

omit [RiemannSurface S] in
/-- A positive chart can be shrunk about the origin and stretched to have the unit disc as
target. -/
theorem IsPositive.exists_unit {Θ : OpenPartialHomeomorph S ℂ} (hΘ : IsPositive Θ)
    (h0 : (0 : ℂ) ∈ Θ.target) {N : Set S} (hN : N ∈ 𝓝 (Θ.symm 0)) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∃ χ : OpenPartialHomeomorph S ℂ, IsPositive χ ∧
      χ.target = ball 0 1 ∧ χ.source ⊆ N ∧
      ∀ w ∈ ball (0 : ℂ) 1, (ρ : ℂ) * w ∈ Θ.target ∧ χ.symm w = Θ.symm ((ρ : ℂ) * w) := by
  obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (Θ.open_target.mem_nhds h0) ((Θ.continuousAt_symm h0).preimage_mem_nhds hN))
  set ρ := min ρ₀ r
  have hρ : 0 < ρ := lt_min hρ₀ hr
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hball : ball (0 : ℂ) ρ ⊆ Θ.target ∩ Θ.symm ⁻¹' N :=
    (ball_subset_ball (min_le_left _ _)).trans hsub
  have hscale : ∀ w ∈ ball (0 : ℂ) 1, (ρ : ℂ) * w ∈ ball (0 : ℂ) ρ := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ hw
  refine ⟨ρ, hρ, min_le_right _ _,
    (Θ.symm.restrOpen (ball 0 ρ) isOpen_ball).symm.transHomeomorph
      (Homeomorph.mulLeft₀ (ρ : ℂ)⁻¹ (inv_ne_zero hρc)), ?_, ?_, ?_,
    fun w hw => ⟨(hball (hscale w hw)).1, by simp⟩⟩
  · intro q hq
    have hqs : q ∈ Θ.source := by
      simp only [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hq
      exact hq.1
    obtain ⟨L, hL, hpos⟩ := hΘ q hqs
    refine ⟨((ContinuousLinearMap.toSpanSingleton ℂ (ρ : ℂ)⁻¹).restrictScalars ℝ).comp L,
      ?_, by rw [area_comp]; exact mul_pos (area_mul_pos (inv_ne_zero hρc)) hpos⟩
    have := ((ContinuousLinearMap.toSpanSingleton ℂ (ρ : ℂ)⁻¹).restrictScalars ℝ).hasFDerivAt.comp
      (chartAt ℂ q q) hL
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp [mul_comm]
  · ext w
    simp only [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage,
      OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.restrOpen_source, mem_inter_iff,
      Homeomorph.mulLeft₀_symm_apply, inv_inv]
    refine ⟨fun h => ?_, fun h => ⟨(hball (hscale w h)).1, hscale w h⟩⟩
    have h2 := h.2
    rw [mem_ball_zero_iff] at h2 ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le] at h2
    exact (mul_lt_iff_lt_one_right hρ).1 h2
  · intro q hq
    simp only [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hq
    have := (hball hq.2).2
    simpa [Θ.left_inv hq.1] using this

/-! ### Two crossing families -/

/-- Two families of closed curves on a surface that cross transversally: the curves `curve
false i` of the first family and `curve true j` of the second. -/
structure CurvePair (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] (d : ℕ) where
  /-- The curves of the two families. -/
  curve : Bool → Fin d → Circle → S
  /-- Each family consists of disjoint embedded curves. -/
  isCurveFamily : ∀ c, IsCurveFamily (curve c)
  /-- Curves of the two families have independent velocities at common points. -/
  crosses : Crosses (curve false) (curve true)

namespace CurvePair

variable {d : ℕ} (P : CurvePair S d)

/-- The curve `i` of the family `c`, as a periodic function of the angle. -/
def path (c : Bool) (i : Fin d) (θ : ℝ) : S := P.curve c i (Circle.exp θ)

/-- The points of one family. -/
def union (c : Bool) : Set S := curveUnion fun i => range (P.curve c i)

/-- The points off both families. -/
def off : Set S :=
  offCurves (fun i => range (P.curve false i)) fun i => range (P.curve true i)

omit [RiemannSurface S] in
/-- A point is off the curves when it is on neither family. -/
theorem mem_off_iff {q : S} : q ∈ P.off ↔ ∀ c, q ∉ P.union c := by
  simp [off, union, offCurves, Bool.forall_bool]

omit [RiemannSurface S] in
/-- Paths run on their family. -/
theorem path_mem_union (c : Bool) (i : Fin d) (θ : ℝ) : P.path c i θ ∈ P.union c :=
  mem_iUnion.2 ⟨i, mem_range_self _⟩

omit [RiemannSurface S] in
/-- Paths are continuous. -/
theorem continuous_path (c : Bool) (i : Fin d) : Continuous (P.path c i) :=
  ((P.isCurveFamily c).continuous i).comp Circle.exp.continuous

omit [RiemannSurface S] in
/-- Every point of a family is on a path. -/
theorem exists_path_eq {c : Bool} {q : S} (hq : q ∈ P.union c) : ∃ i θ, P.path c i θ = q := by
  obtain ⟨i, z, rfl⟩ : ∃ i z, P.curve c i z = q := by simpa [union, curveUnion] using hq
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  exact ⟨i, θ, rfl⟩

omit [RiemannSurface S] in
/-- Two paths of a family meet only at equal angles of one curve. -/
theorem eq_of_path_eq {c : Bool} {i j : Fin d} {θ φ : ℝ} (h : P.path c i θ = P.path c j φ) :
    i = j ∧ Circle.exp θ = Circle.exp φ := by
  obtain rfl : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 ((P.isCurveFamily c).disjoint hne) (mem_range_self _)
      ⟨_, h.symm⟩
  exact ⟨rfl, (P.isCurveFamily c).injective i h⟩

/-- Each family is closed. -/
theorem isClosed_union (c : Bool) : IsClosed (P.union c) :=
  isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((P.isCurveFamily c).continuous i)).isClosed

/-- The set off the curves is open. -/
theorem isOpen_off : IsOpen P.off :=
  ((P.isClosed_union false).union (P.isClosed_union true)).isOpen_compl

/-- Near one of its points a family is a short arc of one curve. -/
theorem exists_nhd_arc (c : Bool) (i : Fin d) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N ∈ 𝓝 (P.path c i θ), ∀ q ∈ N ∩ P.union c, ∃ u, |u| < δ ∧ q = P.path c i (θ + u) := by
  set A : Set Circle := Circle.exp '' Ioo (θ - δ) (θ + δ)
  have hA : IsOpen A := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo
  set C : Set S := (⋃ j ∈ {j | j ≠ i}, range (P.curve c j)) ∪ P.curve c i '' Aᶜ
  have hC : IsClosed C :=
    ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_range ((P.isCurveFamily c).continuous j)).isClosed).union
      (hA.isClosed_compl.isCompact.image ((P.isCurveFamily c).continuous i)).isClosed
  refine ⟨Cᶜ, hC.isOpen_compl.mem_nhds ?_, fun q hq => ?_⟩
  · rintro (h | ⟨z, hz, hzq⟩)
    · obtain ⟨j, hj, z, hz⟩ := mem_iUnion₂.1 h
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective z
      exact hj (P.eq_of_path_eq hz).1
    · rw [(P.isCurveFamily c).injective i hzq] at hz
      exact hz ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨j, φ, rfl⟩ := P.exists_path_eq hq.2
  obtain rfl : j = i := by
    by_contra hne
    exact hq.1 (Or.inl (mem_iUnion₂.2 ⟨j, hne, mem_range_self _⟩))
  by_cases hφ : Circle.exp φ ∈ A
  · obtain ⟨ψ, hψ, he⟩ := hφ
    exact ⟨ψ - θ, abs_lt.2 ⟨by linarith [hψ.1], by linarith [hψ.2]⟩, by
      simp [path, he]⟩
  · exact absurd (Or.inr ⟨_, hφ, rfl⟩) hq.1

omit [RiemannSurface S] in
/-- Velocities of the two families are independent in either order. -/
theorem crosses_not {c : Bool} {i j : Fin d} {θ φ : ℝ} (h : P.path c i θ = P.path (!c) j φ) :
    (conj (velocity (P.curve c i) (Circle.exp θ)) *
      velocity (P.curve (!c) j) (Circle.exp φ)).im ≠ 0 := by
  cases c
  · exact P.crosses i j _ _ h
  · intro h0
    refine P.crosses j i _ _ h.symm ?_
    simp only [Bool.not_true, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
    linarith

/-- At a crossing there is a positive chart onto the unit disc in which the two families are the
two axes, the first run forwards along the real axis and the second along the imaginary axis,
forwards or backwards. -/
theorem exists_crossing_chart {i j : Fin d} {θ φ : ℝ}
    (h : P.path false i θ = P.path true j φ) :
    ∃ (χ : OpenPartialHomeomorph S ℂ) (ρ : ℝ) (σ : Bool), 0 < ρ ∧ ρ < 1 ∧ IsPositive χ ∧
      χ.target = ball 0 1 ∧ χ.symm 0 = P.path false i θ ∧
      (∀ s : ℝ, |s| < 1 → χ.symm s = P.path false i (θ + ρ * s)) ∧
      (∀ t : ℝ, |t| < 1 → χ.symm (t * Complex.I) = P.path true j (φ + ρ * (sgn σ * t))) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        (χ.symm z ∈ P.union false ↔ z.im = 0) ∧ (χ.symm z ∈ P.union true ↔ z.re = 0) := by
  set p := P.path false i θ with hp
  set κ := chartAt ℂ p with hκ
  have ha := (P.isCurveFamily false).contMDiff i
  have hb := (P.isCurveFamily true).contMDiff j
  have hpa : P.path false i θ ∈ κ.source := mem_chart_source ℂ p
  have hpb : P.path true j φ ∈ κ.source := h ▸ hpa
  set va := velocity (P.curve false i) (Circle.exp θ)
  set vb := velocity (P.curve true j) (Circle.exp φ)
  have hA : HasDerivAt (fun u => κ (P.path false i u)) va θ := hasDerivAt_velocity ha θ
  have hB : HasDerivAt (fun u => κ (P.path true j u)) vb φ := by
    rw [hκ, h]
    exact hasDerivAt_velocity hb φ
  obtain ⟨σ, hσ⟩ := exists_sgn_mul_pos (P.crosses_not (c := false) h)
  set Φ : ℂ → ℂ := fun w =>
    κ (P.path false i (θ + w.re)) + κ (P.path true j (φ + sgn σ * w.im)) - κ p
  have h0 : Φ 0 = κ p := by simp [Φ, ← h, hp]
  have hΦ : ContDiffAt ℝ 1 Φ 0 := by
    have hA' : ContDiffAt ℝ 1 (fun u => κ (P.path false i u)) θ := contDiffAt_chart ha hpa
    have hB' : ContDiffAt ℝ 1 (fun u => κ (P.path true j u)) φ := contDiffAt_chart hb hpb
    refine (ContDiffAt.add ?_ ?_).sub contDiffAt_const
    · exact ContDiffAt.comp (g := fun u => κ (P.path false i u))
        (f := fun w : ℂ => θ + w.re) (0 : ℂ) (by simpa using hA')
        ((contDiff_const.add Complex.reCLM.contDiff).contDiffAt)
    · exact ContDiffAt.comp (g := fun u => κ (P.path true j u))
        (f := fun w : ℂ => φ + sgn σ * w.im) (0 : ℂ) (by simpa using hB')
        ((contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)).contDiffAt)
  set L : ℂ →L[ℝ] ℂ :=
    Complex.reCLM.smulRight va + Complex.imCLM.smulRight ((sgn σ : ℂ) * vb)
  have hL : HasFDerivAt Φ L 0 := by
    have h1 : HasFDerivAt (fun w : ℂ => κ (P.path false i (θ + w.re)))
        (Complex.reCLM.smulRight va) 0 := by
      have hA0 : HasDerivAt (fun u => κ (P.path false i u)) va (θ + (0 : ℂ).re) := by simpa using hA
      have := hA0.hasFDerivAt.comp (0 : ℂ) ((Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).const_add θ)
      exact this.congr_fderiv (by ext; simp)
    have h2 : HasFDerivAt (fun w : ℂ => κ (P.path true j (φ + sgn σ * w.im)))
        (Complex.imCLM.smulRight ((sgn σ : ℂ) * vb)) 0 := by
      have hB0 : HasDerivAt (fun u => κ (P.path true j u)) vb (φ + sgn σ * (0 : ℂ).im) := by
        simpa using hB
      have := hB0.hasFDerivAt.comp (0 : ℂ)
        (((Complex.imCLM.hasFDerivAt (x := (0 : ℂ))).const_mul (sgn σ)).const_add φ)
      exact this.congr_fderiv (ContinuousLinearMap.ext fun w => by
        simp [Complex.real_smul]
        ring)
    exact (h1.add h2).sub_const _
  have hpos : 0 < area L := by
    have : area L = sgn σ * (conj va * vb).im := by
      simp [area, L, Complex.mul_im]
      ring
    rw [this]
    exact hσ
  obtain ⟨Θ, hΘ, hΘ0, hΘp, hΘmap⟩ := exists_positive_chart (p := p) hΦ h0 hL hpos
  -- short arcs stay in the charts
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1
    (((P.continuous_path false i).comp (continuous_const_add θ)).continuousAt.eventually
        (f := fun u : ℝ => P.path false i (θ + u))
        (κ.open_source.mem_nhds (show P.path false i (θ + 0) ∈ κ.source by simpa using hpa)) |>.and
      (((P.continuous_path true j).comp (continuous_const_add φ)).continuousAt.eventually
        (f := fun u : ℝ => P.path true j (φ + u))
        (κ.open_source.mem_nhds (show P.path true j (φ + 0) ∈ κ.source by simpa using hpb))))
  obtain ⟨r', hr'0, hball⟩ := Metric.mem_nhds_iff.1 (Θ.open_target.mem_nhds hΘ0)
  set δ := min (min r r') 1
  have hδ : 0 < δ := lt_min (lt_min hr hr'0) one_pos
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hδr' : δ ≤ r' := (min_le_left _ _).trans (min_le_right _ _)
  -- the images of the two axes
  have haxA : ∀ u : ℝ, |u| < δ → (u : ℂ) ∈ Θ.target ∧ Θ.symm u = P.path false i (θ + u) := by
    intro u hu
    have hT : (u : ℂ) ∈ Θ.target := hball (by simpa using hu.trans_le hδr')
    refine ⟨hT, κ.injOn (hΘmap _ hT).1 (hr' (by simpa using hu.trans_le hδr)).1 ?_⟩
    rw [(hΘmap _ hT).2]
    simp [Φ, ← h, hp]
  have haxB : ∀ t : ℝ, |t| < δ → (t : ℂ) * Complex.I ∈ Θ.target ∧
      Θ.symm (t * Complex.I) = P.path true j (φ + sgn σ * t) := by
    intro t ht
    have hT : (t : ℂ) * Complex.I ∈ Θ.target := hball (by simpa using ht.trans_le hδr')
    refine ⟨hT, κ.injOn (hΘmap _ hT).1 (hr' ?_).2 ?_⟩
    · have : |sgn σ * t| = |t| := by cases σ <;> simp
      rw [Real.dist_eq, sub_zero, this]
      exact ht.trans_le hδr
    rw [(hΘmap _ hT).2]
    simp [Φ, hp]
  obtain ⟨Na, hNa, hNa'⟩ := P.exists_nhd_arc false i θ hδ
  obtain ⟨Nb, hNb, hNb'⟩ := P.exists_nhd_arc true j φ hδ
  obtain ⟨ρ, hρ, hρδ, χ, hχ, htgt, hsrc, hχΘ⟩ := hΘ.exists_unit hΘ0 (N := Na ∩ Nb)
    (by rw [hΘp]; exact inter_mem hNa (h ▸ hNb)) (half_pos hδ)
  have hlt : ∀ x : ℝ, |x| < 1 → |ρ * x| < δ := fun x hx => by
    rw [abs_mul, abs_of_pos hρ]
    nlinarith [abs_nonneg x]
  have hρ1 : ρ < 1 := by linarith [show δ ≤ 1 from min_le_right _ _]
  refine ⟨χ, ρ, σ, hρ, hρ1, hχ, htgt, ?_, fun s hs => ?_, fun t ht => ?_, fun z hz => ?_⟩
  · rw [(hχΘ 0 (mem_ball_self one_pos)).2, mul_zero, hΘp]
  · rw [(hχΘ _ (by simpa using hs)).2, ← Complex.ofReal_mul, (haxA _ (hlt s hs)).2]
  · rw [(hχΘ _ (by simpa using ht)).2, ← mul_assoc, ← Complex.ofReal_mul,
      (haxB _ (hlt t ht)).2, mul_left_comm]
  · obtain ⟨hzT, hzeq⟩ := hχΘ z hz
    have hzN := hsrc (χ.map_target (htgt.symm ▸ hz))
    constructor
    · constructor
      · intro hm
        obtain ⟨u, hu, he⟩ := hNa' _ ⟨hzN.1, hm⟩
        rw [hzeq, ← (haxA u hu).2] at he
        have := Θ.symm.injOn hzT (haxA u hu).1 he
        have := congrArg Complex.im this
        simpa [hρ.ne'] using this
      · intro him
        have hz' : (ρ : ℂ) * z = ((ρ * z.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [him]
        have hre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (by simpa using hz)
        rw [hzeq, hz', (haxA _ (hlt _ hre)).2]
        exact P.path_mem_union _ _ _
    · constructor
      · intro hm
        obtain ⟨u, hu, he⟩ := hNb' _ ⟨hzN.2, hm⟩
        have hσu : |sgn σ * u| < δ := by
          have : |sgn σ * u| = |u| := by cases σ <;> simp
          rwa [this]
        have h2 := (haxB _ hσu).2
        rw [← mul_assoc, sgn_mul_self, one_mul] at h2
        rw [hzeq, ← h2] at he
        have := Θ.symm.injOn hzT (haxB _ hσu).1 he
        have := congrArg Complex.re this
        simpa [hρ.ne'] using this
      · intro hre0
        have hz' : (ρ : ℂ) * z = ((ρ * z.im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hre0]
        have him : |z.im| < 1 := (Complex.abs_im_le_norm z).trans_lt (by simpa using hz)
        rw [hzeq, hz', (haxB _ (hlt _ him)).2]
        exact P.path_mem_union _ _ _

/-- At a point of one curve off the other family there is a positive chart onto the unit disc in
which the curve is the real axis, run forwards, and no other curve appears. -/
theorem exists_edge_chart {c : Bool} {i : Fin d} {θ : ℝ} (h : P.path c i θ ∉ P.union (!c)) :
    ∃ (χ : OpenPartialHomeomorph S ℂ) (ρ : ℝ), 0 < ρ ∧ IsPositive χ ∧ χ.target = ball 0 1 ∧
      χ.symm 0 = P.path c i θ ∧
      (∀ s : ℝ, |s| < 1 → χ.symm s = P.path c i (θ + ρ * s)) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        (χ.symm z ∈ P.union c ↔ z.im = 0) ∧ χ.symm z ∉ P.union (!c) := by
  set p := P.path c i θ with hp
  set κ := chartAt ℂ p with hκ
  have ha := (P.isCurveFamily c).contMDiff i
  have hpa : P.path c i θ ∈ κ.source := mem_chart_source ℂ p
  set va := velocity (P.curve c i) (Circle.exp θ)
  have hA : HasDerivAt (fun u => κ (P.path c i u)) va θ := hasDerivAt_velocity ha θ
  set Φ : ℂ → ℂ := fun w => κ (P.path c i (θ + w.re)) + (w.im : ℂ) * (Complex.I * va)
  have h0 : Φ 0 = κ p := by simp [Φ, hp]
  have hΦ : ContDiffAt ℝ 1 Φ 0 := by
    have hA' : ContDiffAt ℝ 1 (fun u => κ (P.path c i u)) θ := contDiffAt_chart ha hpa
    refine ContDiffAt.add ?_ ?_
    · exact ContDiffAt.comp (g := fun u => κ (P.path c i u))
        (f := fun w : ℂ => θ + w.re) (0 : ℂ) (by simpa using hA')
        ((contDiff_const.add Complex.reCLM.contDiff).contDiffAt)
    · exact ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul
        contDiff_const).contDiffAt
  set L : ℂ →L[ℝ] ℂ :=
    Complex.reCLM.smulRight va + Complex.imCLM.smulRight (Complex.I * va)
  have hL : HasFDerivAt Φ L 0 := by
    have h1 : HasFDerivAt (fun w : ℂ => κ (P.path c i (θ + w.re)))
        (Complex.reCLM.smulRight va) 0 := by
      have hA0 : HasDerivAt (fun u => κ (P.path c i u)) va (θ + (0 : ℂ).re) := by simpa using hA
      have := hA0.hasFDerivAt.comp (0 : ℂ) ((Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).const_add θ)
      exact this.congr_fderiv (by ext; simp)
    refine h1.add ?_
    exact ((Complex.imCLM.smulRight (Complex.I * va)).hasFDerivAt (x := (0 : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [Complex.real_smul])
  have hpos : 0 < area L := by
    have : area L = Complex.normSq va := by
      simp [area, L, Complex.mul_im, Complex.normSq_apply]
    rw [this]
    exact Complex.normSq_pos.2 ((P.isCurveFamily c).velocity_ne_zero i _)
  obtain ⟨Θ, hΘ, hΘ0, hΘp, hΘmap⟩ := exists_positive_chart (p := p) hΦ h0 hL hpos
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1
    (((P.continuous_path c i).comp (continuous_const_add θ)).continuousAt.eventually
        (f := fun u : ℝ => P.path c i (θ + u))
        (κ.open_source.mem_nhds (show P.path c i (θ + 0) ∈ κ.source by simpa using hpa)))
  obtain ⟨r', hr'0, hball⟩ := Metric.mem_nhds_iff.1 (Θ.open_target.mem_nhds hΘ0)
  set δ := min r r'
  have hδ : 0 < δ := lt_min hr hr'0
  have haxA : ∀ u : ℝ, |u| < δ → (u : ℂ) ∈ Θ.target ∧ Θ.symm u = P.path c i (θ + u) := by
    intro u hu
    have hT : (u : ℂ) ∈ Θ.target := hball (by simpa using hu.trans_le (min_le_right _ _))
    refine ⟨hT, κ.injOn (hΘmap _ hT).1 (hr' (by simpa using hu.trans_le (min_le_left _ _))) ?_⟩
    rw [(hΘmap _ hT).2]
    simp [Φ]
  obtain ⟨Na, hNa, hNa'⟩ := P.exists_nhd_arc c i θ hδ
  obtain ⟨ρ, hρ, hρδ, χ, hχ, htgt, hsrc, hχΘ⟩ := hΘ.exists_unit hΘ0 (N := Na ∩ (P.union (!c))ᶜ)
    (by rw [hΘp]; exact inter_mem hNa ((P.isClosed_union _).isOpen_compl.mem_nhds h)) hδ
  have hlt : ∀ x : ℝ, |x| < 1 → |ρ * x| < δ := fun x hx => by
    rw [abs_mul, abs_of_pos hρ]
    nlinarith [abs_nonneg x]
  refine ⟨χ, ρ, hρ, hχ, htgt, ?_, fun s hs => ?_, fun z hz => ?_⟩
  · rw [(hχΘ 0 (mem_ball_self one_pos)).2, mul_zero, hΘp]
  · rw [(hχΘ _ (by simpa using hs)).2, ← Complex.ofReal_mul, (haxA _ (hlt s hs)).2]
  · obtain ⟨hzT, hzeq⟩ := hχΘ z hz
    have hzN := hsrc (χ.map_target (htgt.symm ▸ hz))
    refine ⟨⟨fun hm => ?_, fun him => ?_⟩, hzN.2⟩
    · obtain ⟨u, hu, he⟩ := hNa' _ ⟨hzN.1, hm⟩
      rw [hzeq, ← (haxA u hu).2] at he
      have := Θ.symm.injOn hzT (haxA u hu).1 he
      have := congrArg Complex.im this
      simpa [hρ.ne'] using this
    · have hz' : (ρ : ℂ) * z = ((ρ * z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      have hre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (by simpa using hz)
      rw [hzeq, hz', (haxA _ (hlt _ hre)).2]
      exact P.path_mem_union _ _ _

end CurvePair

end FloerAnalysis.Cells
