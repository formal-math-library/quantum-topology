import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Charts of a set to the half plane, from a parametrisation

A compact space `K` is mapped to a space by `π` and to another one by `γ`. If the two maps identify
the same points, then each of the two images is the quotient of `K`, so they are homeomorphic. So
a chart of a set near one of its points is given by a compact space of parameters with coordinates
in the half plane: the parameters may be taken from several pieces, of which the set is glued.

## Main results

* `ComplementaryLemmas.StateSurface.exists_chart_of_parameters`: the chart.
* `ComplementaryLemmas.StateSurface.exists_halfPlane_chart`: the chart with values in the half plane, the
  edge of the half plane being a given part of the set.
-/

open Set Filter Topology

namespace ComplementaryLemmas.StateSurface

variable {X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
  [CompactSpace K]

/-- The function that a second map of a compact space induces on the image of the first one is
continuous there. -/
theorem continuousOn_of_forall_eq [T2Space X] {π : K → X} {γ : K → Y} (hπ : Continuous π)
    (hγ : Continuous γ) {f : X → Y} (hf : ∀ x, f (π x) = γ x) : ContinuousOn f (range π) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨π '' (γ ⁻¹' t), ((ht.preimage hγ).isCompact.image hπ).isClosed, ?_⟩
  ext p
  constructor
  · rintro ⟨hp, x, rfl⟩
    exact ⟨⟨x, by rwa [mem_preimage, ← hf], rfl⟩, x, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩
    exact ⟨by rwa [mem_preimage, hf], hp⟩

/-- **A chart from parameters.** Two maps of a compact space that identify the same points, each
onto a neighbourhood of the image of the point `x₀`, give a chart. -/
theorem exists_chart_of_parameters [T2Space X] [T2Space Y] {π : K → X} {γ : K → Y}
    (hπ : Continuous π) (hγ : Continuous γ) (h : ∀ x y, π x = π y ↔ γ x = γ y) {x₀ : K}
    {O : Set X} (hO : O ∈ 𝓝 (π x₀)) (hX : range π ∈ 𝓝 (π x₀)) (hY : range γ ∈ 𝓝 (γ x₀)) :
    ∃ e : OpenPartialHomeomorph X Y, π x₀ ∈ e.source ∧ ∀ q ∈ e.source, q ∈ O ∧
      ∃ x, π x = q ∧ e q = γ x := by
  classical
  let f : X → Y := fun p => if hp : p ∈ range π then γ hp.choose else γ x₀
  let g : Y → X := fun v => if hv : v ∈ range γ then π hv.choose else π x₀
  have hf : ∀ x, f (π x) = γ x := fun x => by
    have hx : π x ∈ range π := mem_range_self x
    simp only [f, dif_pos hx]
    exact (h _ _).1 hx.choose_spec
  have hg : ∀ x, g (γ x) = π x := fun x => by
    have hx : γ x ∈ range γ := mem_range_self x
    simp only [g, dif_pos hx]
    exact (h _ _).2 hx.choose_spec
  have hfc : ContinuousOn f (range π) := continuousOn_of_forall_eq hπ hγ hf
  have hgc : ContinuousOn g (range γ) := continuousOn_of_forall_eq hγ hπ hg
  let S : Set X := interior (range π ∩ O)
  let T : Set Y := interior (range γ)
  have hS : S ⊆ range π := interior_subset.trans inter_subset_left
  have hT : T ⊆ range γ := interior_subset
  refine ⟨{ toFun := f
            invFun := g
            source := S ∩ f ⁻¹' T
            target := T ∩ g ⁻¹' S
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := (hfc.mono hS).isOpen_inter_preimage isOpen_interior isOpen_interior
            open_target := (hgc.mono hT).isOpen_inter_preimage isOpen_interior isOpen_interior
            continuousOn_toFun := hfc.mono (inter_subset_left.trans hS)
            continuousOn_invFun := hgc.mono (inter_subset_left.trans hT) }, ?_, ?_⟩
  · rintro p ⟨hp, hpT⟩
    obtain ⟨x, rfl⟩ := hS hp
    exact ⟨hpT, by rwa [mem_preimage, hf, hg]⟩
  · rintro v ⟨hv, hvS⟩
    obtain ⟨x, rfl⟩ := hT hv
    exact ⟨hvS, by rwa [mem_preimage, hg, hf]⟩
  · rintro p ⟨hp, -⟩
    obtain ⟨x, rfl⟩ := hS hp
    rw [hf, hg]
  · rintro v ⟨hv, -⟩
    obtain ⟨x, rfl⟩ := hT hv
    rw [hg, hf]
  · exact ⟨mem_interior_iff_mem_nhds.2 (inter_mem hX hO), by
      rw [mem_preimage, hf]; exact mem_interior_iff_mem_nhds.2 hY⟩
  · rintro q ⟨hq, -⟩
    obtain ⟨⟨x, rfl⟩, hqO⟩ := interior_subset hq
    exact ⟨hqO, x, rfl, hf x⟩

/-- The point of the half plane with given coordinates, the first one cut off at zero. -/
def halfPoint (v : ℝ × ℝ) : EuclideanHalfSpace 2 := ⟨!₂[max v.1 0, v.2], le_max_right _ _⟩

/-- The coordinates determine the point continuously. -/
theorem continuous_halfPoint : Continuous halfPoint :=
  Continuous.subtype_mk (by fun_prop) _

/-- The first coordinate of a point of the half plane. -/
theorem halfPoint_zero {v : ℝ × ℝ} (h : 0 ≤ v.1) : (halfPoint v).1 0 = v.1 := max_eq_left h

/-- Points with equal coordinates are equal. -/
theorem halfPoint_injOn : InjOn halfPoint {v | 0 ≤ v.1} := fun v hv w hw h => by
  have h0 : (halfPoint v).1 0 = (halfPoint w).1 0 := by rw [h]
  have h1 : (halfPoint v).1 1 = (halfPoint w).1 1 := by rw [h]
  rw [halfPoint_zero hv, halfPoint_zero hw] at h0
  exact Prod.ext h0 h1

/-- Every point of the half plane has coordinates. -/
theorem halfPoint_coordinates (p : EuclideanHalfSpace 2) : halfPoint (p.1 0, p.1 1) = p :=
  Subtype.ext (by ext i; fin_cases i <;> simp [halfPoint, p.2])

/-- **A chart to the half plane.** Near the point `π x₀` the set `F` is parametrised by a compact
space with coordinates in the half plane, `L` being the points of the edge. -/
theorem exists_halfPlane_chart [T2Space X] {F L : Set X} {π : K → X} {γ : K → ℝ × ℝ}
    (hπ : Continuous π) (hγ : Continuous γ) (hF : ∀ x, π x ∈ F) (hγ0 : ∀ x, 0 ≤ (γ x).1)
    (h : ∀ x y, π x = π y ↔ γ x = γ y) {x₀ : K}
    (hX : ∀ᶠ p in 𝓝 (π x₀), p ∈ F → p ∈ range π)
    (hY : ∀ᶠ v in 𝓝 (γ x₀), 0 ≤ v.1 → v ∈ range γ)
    (hL : ∀ᶠ p in 𝓝 (π x₀), ∀ x, π x = p → (p ∈ L ↔ (γ x).1 = 0)) :
    ∃ e : OpenPartialHomeomorph F (EuclideanHalfSpace 2), ⟨π x₀, hF x₀⟩ ∈ e.source ∧
      ∀ q ∈ e.source, (q : X) ∈ L ↔ (e q).1 0 = 0 := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  let c : EuclideanHalfSpace 2 → ℝ × ℝ := fun p => (p.1 0, p.1 1)
  have hc : Continuous c := by
    have : Continuous fun p : EuclideanHalfSpace 2 => p.1 := continuous_subtype_val
    fun_prop
  have hc0 : c (halfPoint (γ x₀)) = γ x₀ := Prod.ext (halfPoint_zero (hγ0 x₀)) rfl
  obtain ⟨e, he, heq⟩ := exists_chart_of_parameters (π := fun x => (⟨π x, hF x⟩ : F))
    (γ := fun x => halfPoint (γ x)) (hπ.subtype_mk _) (continuous_halfPoint.comp hγ)
    (fun x y => by
      rw [Subtype.mk.injEq, h, (halfPoint_injOn.eq_iff (hγ0 x) (hγ0 y))]) (x₀ := x₀)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hL)
    (by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hX] with q hq
      obtain ⟨x, hx⟩ := hq q.2
      exact ⟨x, Subtype.ext hx⟩)
    (by
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hc0.symm ▸ hY)] with p hp
      obtain ⟨x, hx⟩ := hp p.2
      exact ⟨x, (congrArg halfPoint hx).trans (halfPoint_coordinates p)⟩)
  refine ⟨e, he, fun q hq => ?_⟩
  obtain ⟨hqL, x, rfl, hx⟩ := heq q hq
  rw [hx, halfPoint_zero (hγ0 x)]
  exact hqL x rfl

end ComplementaryLemmas.StateSurface
