/-
Charts at the crossings of a curve diagram.
-/
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Lemmas.MarkedSurface.Moves.VertexChart

/-!
# Charts at the crossings of a curve diagram

* `Checks.ImmersedDiagram.exists_crossChart`: at a crossing a curve diagram has an arbitrarily
  small chart onto the whole plane in which it is the cross.
* `Checks.ImmersedDiagram.continuousAt_extendZero`: a function on the plane that tends to zero at
  infinity, read in such a chart and extended by zero, is continuous.
-/

open Set Topology Filter MarkedSurface

noncomputable section

namespace Checks.ImmersedDiagram

variable {S : Type*} [TopologicalSpace S] {M K : Set S}

/-- Multiples of a point of the cross lie on the cross. -/
theorem smul_mem_cross {c : ℝ} (hc : 0 < c) (z : ℂ) : c • z ∈ cross ↔ z ∈ cross := by
  simp [cross, hc.ne']

/-- At a crossing there is a chart onto the whole plane, over a given open set, in which the diagram
is the cross. -/
theorem exists_crossChart {p : S} (h : PlanarAt K p cross) {O : Set S} (hO : IsOpen O)
    (hp : p ∈ O) : ∃ e : OpenPartialHomeomorph S ℂ, e.source ⊆ O ∧ p ∈ e.source ∧ e p = 0 ∧
      (∀ x ∈ e.source, (x ∈ K ↔ e x ∈ cross)) ∧ e.target = univ := by
  obtain ⟨e₀, hp₀, h₀, hK₀⟩ := h
  obtain ⟨e, hes, hpe, hep, heK, het⟩ := exists_planar_chart_closedBall_three
    (fun c hc z => smul_mem_cross hc z) e₀ hp₀ h₀ ((image_inter_source_eq_iff e₀).1 hK₀) hO hp
  let u : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have hut : u.target = Metric.ball 0 1 := OpenPartialHomeomorph.univUnitBall_target
  have hpu : e p ∈ u.target := by rw [hep, hut]; exact Metric.mem_ball_self one_pos
  refine ⟨e.trans u.symm, fun x hx => hes hx.1, ⟨hpe, hpu⟩, ?_, fun x hx => ?_, ?_⟩
  · show u.symm (e p) = 0
    rw [hep]
    exact OpenPartialHomeomorph.univUnitBall_symm_apply_zero
  · have h1 : x ∈ K ↔ e x ∈ cross :=
      ⟨fun h => (heK ▸ ⟨h, hx.1⟩ : x ∈ e.source ∩ e ⁻¹' cross).2,
        fun h => (heK ▸ ⟨hx.1, h⟩ : x ∈ K ∩ e.source).1⟩
    have h2 : u (u.symm (e x)) = e x := u.right_inv hx.2
    rw [h1, ← h2, show u (u.symm (e x)) = (√(1 + ‖u.symm (e x)‖ ^ 2))⁻¹ • u.symm (e x) from
      OpenPartialHomeomorph.univUnitBall_apply _]
    exact smul_mem_cross (by positivity) _
  · refine eq_univ_of_forall fun z => ⟨mem_univ z, het ?_⟩
    have h1 : u z ∈ u.target := u.map_source (mem_univ z)
    rw [hut] at h1
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) h1)

open Classical in
/-- The function `g` of the plane read in the chart `e` and extended by zero. -/
def extendZero (e : OpenPartialHomeomorph S ℂ) (g : ℂ → ℝ) (x : S) : ℝ :=
  if x ∈ e.source then g (e x) else 0

/-- In the domain of the chart the extended function is the function read in the chart. -/
theorem extendZero_of_mem {e : OpenPartialHomeomorph S ℂ} {g : ℂ → ℝ} {x : S} (hx : x ∈ e.source) :
    extendZero e g x = g (e x) := if_pos hx

/-- Outside the domain of the chart the extended function is zero. -/
theorem extendZero_of_notMem {e : OpenPartialHomeomorph S ℂ} {g : ℂ → ℝ} {x : S}
    (hx : x ∉ e.source) : extendZero e g x = 0 := if_neg hx

/-- A function that tends to zero at infinity, read in a chart onto the whole plane and extended by
zero, is continuous where it is continuous in the plane, and outside the chart. -/
theorem continuousAt_extendZero [T2Space S] {e : OpenPartialHomeomorph S ℂ} (he : e.target = univ)
    {g : ℂ → ℝ} (hg : Tendsto g (cocompact ℂ) (𝓝 0)) {x : S}
    (hx : x ∈ e.source → ContinuousAt g (e x)) : ContinuousAt (extendZero e g) x := by
  by_cases hxe : x ∈ e.source
  · refine ((hx hxe).comp (e.continuousAt hxe)).congr ?_
    filter_upwards [e.open_source.mem_nhds hxe] with y hy
    exact (extendZero_of_mem hy).symm
  · rw [ContinuousAt, extendZero_of_notMem hxe, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨C, hC, hCε⟩ := (hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).1 hg ε hε
    have h1 : IsClosed (e.symm '' C) :=
      (hC.image_of_continuousOn (e.continuousOn_symm.mono (he ▸ subset_univ C))).isClosed
    have h2 : x ∉ e.symm '' C := by
      rintro ⟨z, -, rfl⟩
      exact hxe (e.map_target (he ▸ mem_univ z))
    filter_upwards [h1.isOpen_compl.mem_nhds h2] with y hy
    by_cases hye : y ∈ e.source
    · rw [extendZero_of_mem hye]
      exact hCε (e y) fun h => hy ⟨e y, h, e.left_inv hye⟩
    · rw [extendZero_of_notMem hye, dist_self]
      exact hε

end Checks.ImmersedDiagram
