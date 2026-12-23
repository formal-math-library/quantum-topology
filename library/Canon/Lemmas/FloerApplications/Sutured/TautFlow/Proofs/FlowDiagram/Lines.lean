/-
The lines of a reading of a side flow over the crossings of its diagram.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Orbits
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FlowChart
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Reading
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Basic
import Mathlib.Topology.Separation.Connected

/-!
# Lines over crossings

In a reading of a side flow the components of the connecting orbits are the lines over single
crossings of the diagram; each of them is one orbit of the flow.

## Main results

* `FarFloer.Sutured.TautFlow.flow_mem_connection`
* `FarFloer.Sutured.TautFlow.FlowReading.connectedComponentIn_connection`
* `FarFloer.Sutured.TautFlow.exists_flow_eq`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open Manifold3 (circleSet)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}
  {F : SideFlow oN h s} {φ : ℝ → N → N}

/-- The orbit of a connecting point connects. -/
theorem flow_mem_connection (hφ : IsFlowOf φ F.field) {q : N} {i j : Fin F.size}
    (hq : q ∈ F.connection i j) (u : ℝ) : φ u q ∈ F.connection i j := by
  have hseg : ∀ w ∈ uIcc 0 u, 0 < h (φ w q) := fun w _ => (le_total w 0).elim
    (((mem_unstableIn_iff F.contMDiff_field hφ).1 hq.1).1 w)
    (((mem_stableIn_iff F.contMDiff_field hφ).1 hq.2).1 w)
  exact ⟨(Canon.Sutured.flow_mem_unstableIn_iff F.contMDiff_field hφ hseg).2 hq.1,
    (Canon.Sutured.flow_mem_stableIn_iff F.contMDiff_field hφ hseg).2 hq.2⟩

namespace FlowReading

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {e : M → N} (R : FlowReading γ F e)

omit [T2Space N] in
/-- A point over a crossing connects the zeros of its two circles. -/
theorem mem_connection {q : N} (hq : q ∈ R.domain) {a b : Fin R.diagram.size}
    (ha : R.back q ∈ range (R.diagram.lower a)) (hb : R.back q ∈ range (R.diagram.upper b)) :
    q ∈ F.connection (R.lowIndex a) (R.highIndex b) :=
  ⟨(R.mem_lower_iff a q hq).1 ha, (R.mem_upper_iff b q hq).1 hb⟩

omit [T2Space N] in
/-- The point under a connecting point is on the circles of its zeros. -/
theorem back_mem_of_connection {q : N} {i j : Fin F.size} (hq : q ∈ F.connection i j) :
    R.back q ∈ range (R.diagram.lower (R.lowIndex.symm i)) ∧
      R.back q ∈ range (R.diagram.upper (R.highIndex.symm j)) := by
  have hd := (R.connection_subset i j hq).1
  rw [R.mem_lower_iff _ q hd, R.mem_upper_iff _ q hd, R.lowIndex.apply_symm_apply,
    R.highIndex.apply_symm_apply]
  exact hq

omit [T2Space N] in
/-- The point under a connecting point is a crossing. -/
theorem back_mem_crossings {q : N} {i j : Fin F.size} (hq : q ∈ F.connection i j) :
    R.back q ∈ circleSet R.diagram.lower ∩ circleSet R.diagram.upper :=
  ⟨mem_iUnion.2 ⟨_, (R.back_mem_of_connection hq).1⟩,
    mem_iUnion.2 ⟨_, (R.back_mem_of_connection hq).2⟩⟩

omit [T2Space N] in
/-- **The components of the connecting orbits are the lines over single crossings.** -/
theorem connectedComponentIn_connection {i j : Fin F.size} {p : N}
    (hp : p ∈ F.connection i j) :
    connectedComponentIn (F.connection i j) p = {q ∈ R.domain | R.back q = R.back p} := by
  have hsub := connectedComponentIn_subset (F.connection i j) p
  refine Subset.antisymm (fun q hq => ⟨(R.connection_subset i j (hsub hq)).1, ?_⟩) ?_
  · have hconn : IsPreconnected (R.back '' connectedComponentIn (F.connection i j) p) :=
      isPreconnected_connectedComponentIn.image _ (R.continuousOn_back.mono fun u hu =>
        (R.connection_subset i j (hsub hu)).1)
    have hfin : (R.back '' connectedComponentIn (F.connection i j) p).Finite := by
      refine (FloerAnalysis.finite_curves_inter R.diagram.isCurveFamily_lower
        R.diagram.isCurveFamily_upper R.diagram.transverse).subset ?_
      rintro _ ⟨u, hu, rfl⟩
      exact R.back_mem_crossings (hsub hu)
    by_contra hne
    exact hfin.not_infinite (hconn.infinite_of_nontrivial
      ⟨_, mem_image_of_mem _ hq, _, mem_image_of_mem _ (mem_connectedComponentIn hp), hne⟩)
  · refine (R.isPreconnected_fibre _ (R.back_mem_crossings hp)).subset_connectedComponentIn
      ⟨(R.connection_subset i j hp).1, rfl⟩ ?_
    rintro q ⟨hq, he⟩
    obtain ⟨ha, hb⟩ := R.back_mem_of_connection hp
    have := R.mem_connection hq (a := R.lowIndex.symm i) (b := R.highIndex.symm j)
      (he ▸ ha) (he ▸ hb)
    simpa using this

end FlowReading

omit [T2Space N] in
/-- **A component of the connecting orbits is one orbit.** -/
theorem exists_flow_eq (hφ : IsFlowOf φ F.field) {i j : Fin F.size} {p x : N}
    (hp : p ∈ F.connection i j) (hx : x ∈ connectedComponentIn (F.connection i j) p) :
    ∃ τ, φ τ x = p := by
  set C := connectedComponentIn (F.connection i j) p
  have hsub : C ⊆ F.connection i j := connectedComponentIn_subset _ _
  -- near a connecting point the connecting points are on its orbit
  have hloc : ∀ y ∈ F.connection i j,
      ∀ᶠ z in 𝓝 y, z ∈ F.connection i j → ∃ u, φ u y = z := by
    intro y hy
    obtain ⟨χ, hχ, hyχ, hχ0, -, hfield, hplanes⟩ := F.transverse i j y hy
    have hline : ∀ᶠ u in 𝓝 (0 : ℝ),
        φ u y ∈ χ.source ∧ χ (φ u y) = u • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      have hs : ∀ᶠ u in 𝓝 (0 : ℝ), φ u y ∈ χ.source :=
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
          (χ.open_source.mem_nhds (by simpa [hφ.map_zero] using hyχ))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hs
      refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun u hu => ⟨hball hu, ?_⟩⟩
      have hsrc : ∀ w ∈ Metric.ball (0 : ℝ) δ, φ w y ∈ χ.source := fun w hw => hball hw
      have hder : ∀ w ∈ Metric.ball (0 : ℝ) δ,
          HasDerivAt (fun r => χ (φ r y) - r • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 w :=
        fun w hw => by
          have h1 := hasDerivAt_chart_orbit hφ hχ (hsrc w hw)
          rw [(hfield _ (hsrc w hw)).2] at h1
          have h2 := (hasDerivAt_id w).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
          have h3 := h1.sub h2
          rw [one_smul, sub_self] at h3
          exact h3
      have := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
        (convex_ball (0 : ℝ) δ).isPreconnected
        (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => (hder w hw).deriv) hu (Metric.mem_ball_self hδ)
      simpa [sub_eq_zero, hφ.map_zero, hχ0] using this
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hline
    have hlast : ∀ᶠ z in 𝓝 y, z ∈ χ.source ∧ |χ z 2| < δ := by
      refine (χ.open_source.eventually_mem hyχ).and ?_
      have hc : ContinuousAt (fun z => |χ z 2|) y :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp
          (χ.continuousAt hyχ)).abs)
      exact hc.eventually (eventually_lt_nhds (by simpa [hχ0] using hδ))
    filter_upwards [hlast] with z ⟨hz, hz2⟩ hzc
    obtain ⟨hu, hs', -, -⟩ := hplanes z hz
    obtain ⟨hus, hue⟩ := hball (show dist (χ z 2) 0 < δ by simpa [Real.dist_eq] using hz2)
    refine ⟨χ z 2, χ.injOn hus hz (hue.trans ?_)⟩
    ext l
    fin_cases l <;> simp [hu.1 hzc.1, hs'.1 hzc.2]
  -- so the orbit is relatively clopen in the line
  have hpC : p ∈ C := mem_connectedComponentIn hp
  by_contra hno
  push Not at hno
  set O : Set N := interior {z | z ∈ F.connection i j → ∃ u, φ u x = z}
  set O' : Set N := interior {z | z ∈ F.connection i j → ∀ u, φ u x ≠ z}
  have hcov : C ⊆ O ∪ O' := fun y hy => by
    by_cases he : ∃ u, φ u x = y
    · obtain ⟨u, rfl⟩ := he
      exact .inl (mem_interior_iff_mem_nhds.2 ((hloc _ (hsub hy)).mono fun z hz hzc => by
        obtain ⟨w, rfl⟩ := hz hzc
        exact ⟨w + u, hφ.map_add w u x⟩))
    · refine .inr (mem_interior_iff_mem_nhds.2 ((hloc _ (hsub hy)).mono fun z hz hzc v hv => ?_))
      obtain ⟨w, rfl⟩ := hz hzc
      exact he ⟨-w + v, by rw [hφ.map_add, hv, ← hφ.map_add, neg_add_cancel, hφ.map_zero]⟩
  have hxO : x ∈ O := (hcov hx).resolve_right fun h' =>
    interior_subset h' (hsub hx) 0 (hφ.map_zero x)
  have hpO : p ∈ O' := (hcov hpC).resolve_left fun h' => by
    obtain ⟨u, hu⟩ := interior_subset h' hp
    exact hno u hu
  obtain ⟨z, hzC, hz, hz'⟩ := isPreconnected_connectedComponentIn O O' isOpen_interior
    isOpen_interior hcov ⟨x, hx, hxO⟩ ⟨p, hpC, hpO⟩
  obtain ⟨u, hu⟩ := interior_subset hz (hsub hzC)
  exact interior_subset hz' (hsub hzC) u hu

end FarFloer.Sutured.TautFlow

end
