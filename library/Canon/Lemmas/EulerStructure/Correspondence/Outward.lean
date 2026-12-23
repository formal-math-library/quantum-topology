/-
Outward vectors in the charts of a manifold with boundary, and a smooth outward field.
-/
import Canon.Lemmas.Checks.EulerStructure.Outward
import Canon.Lemmas.EulerStructure.Correspondence.Generic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Outward vector fields

Whether a vector at a boundary point is directed strictly out of the manifold can be read in any
chart, and this condition is convex and open.  So there is a smooth vector field which points
outwards along the boundary.

## Main results

* `SmoothEulerStructure.isOutward_iff_extChartAt`: outward vectors in a chart.
* `SmoothEulerStructure.exists_contMDiff_isOutward`: a smooth outward field.
-/

open Set Filter Bundle
open scoped Manifold Topology ContDiff

noncomputable section

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An outward vector is not zero. -/
theorem IsOutward.ne_zero {x : M} (hx : x ∈ I.boundary M) {v : E} (h : IsOutward I x v) :
    v ≠ 0 := by
  rintro rfl
  obtain ⟨t, ht⟩ := h.exists
  rw [smul_zero, sub_zero] at ht
  exact hx.2 ht

/-- The outward vectors at a point form a convex set. -/
theorem convex_setOf_isOutward (x : M) : Convex ℝ {v : E | IsOutward I x v} := by
  intro v hv w hw a b ha hb hab
  simp only [mem_ofPred_eq, IsOutward] at hv hw ⊢
  filter_upwards [hv, hw] with t h1 h2
  have h3 := I.convex_range.interior h1 h2 ha hb hab
  convert h3 using 1
  have : extChartAt I x x = (a + b) • extChartAt I x x := by rw [hab, one_smul]
  nth_rw 1 [this]
  module

/-- A positive multiple of an outward vector is outward. -/
theorem IsOutward.smul {x : M} {v : E} (h : IsOutward I x v) {a : ℝ} (ha : 0 < a) :
    IsOutward I x (a • v) := by
  have h1 : Tendsto (fun t : ℝ => t * a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuous_mul_const a).tendsto 0)
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht ha
  filter_upwards [h1.eventually h] with t ht
  rwa [smul_smul]

variable [IsManifold I 1 M] [FiniteDimensional ℝ E]

/-- **Outward vectors in a chart.** -/
theorem isOutward_iff_extChartAt {c y : M} (hy : y ∈ (extChartAt I c).source)
    (hb : y ∈ I.boundary M) {v : TangentSpace I y} :
    IsOutward I y v ↔ ∀ᶠ t : ℝ in 𝓝[>] 0,
      extChartAt I c y - t • tangentCoordChange I y c y v ∈ interior (range I) := by
  have hy' : y ∈ (chartAt H c).source := by rwa [← extChartAt_source I]
  have he : (chartAt H c).MDifferentiable I I := mdifferentiable_chart c
  have hp : I.IsBoundaryPoint (chartAt H c y) := by
    rw [I.isBoundaryPoint_iff_not_isInteriorPoint]
    intro h
    refine (I.isBoundaryPoint_iff_not_isInteriorPoint y).1 hb
      ((I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H c) hy').2 ?_)
    refine (chartAt H c).mem_interior_extend_target ((chartAt H c).map_source hy') ?_
    simpa [ModelWithCorners.IsInteriorPoint, chartAt_self_eq] using h
  have hder : (mfderiv I I (chartAt H c) y : E →L[ℝ] E) = tangentCoordChange I y c y :=
    mfderiv_chartAt_eq_tangentCoordChange hy'
  have h1 : ∀ v' : E, IsOutward I (chartAt H c y) v' ↔ ∀ᶠ t : ℝ in 𝓝[>] 0,
      extChartAt I c y - t • v' ∈ interior (range I) := fun v' => by
    simp [IsOutward, chartAt_self_eq]
  rw [← h1, ← hder]
  constructor
  · intro h
    exact (Checks.EulerStructure.isOutward_iff hp _).2
      (((Checks.EulerStructure.isOutward_iff hb v).1 h).map_mfderiv (he.mdifferentiableAt hy')
        (he.mfderiv_bijective hy') hp)
  · intro h
    obtain ⟨p, hpt, rfl⟩ : ∃ p ∈ (chartAt H c).target, (chartAt H c).symm p = y :=
      ⟨_, (chartAt H c).map_source hy', (chartAt H c).left_inv hy'⟩
    have hinv := (chartAt H c).right_inv hpt
    obtain ⟨v', hv'⟩ : ∃ v' : E, v' = mfderiv I I (chartAt H c) ((chartAt H c).symm p) v := ⟨_, rfl⟩
    have hvv : mfderiv I I (chartAt H c).symm p v' = v := by
      have h2 := he.symm_comp_deriv hy'
      rw [hinv] at h2
      rw [hv']
      exact congrArg (fun L => L v) h2
    have hcongr : ∀ q : H, q = p → IsOutward I q v' → IsOutward I p v' := by
      rintro q rfl hq
      exact hq
    have h3 : IsOutward I p v' := hcongr _ hinv (by
      rw [hv']
      exact h)
    rw [hinv] at hp
    have h4 := ((Checks.EulerStructure.isOutward_iff hp v').1 h3).map_mfderiv
      (he.mdifferentiableAt_symm hpt) (he.symm.mfderiv_bijective hpt) hb
    rw [hvv] at h4
    exact (Checks.EulerStructure.isOutward_iff hb v).2 h4

/-- The constant field of a chart with an outward value points outwards nearby. -/
theorem eventually_isOutward_constField {x : M} {v : E} (hv : x ∈ I.boundary M → IsOutward I x v) :
    ∀ᶠ y in 𝓝 x, y ∈ I.boundary M → IsOutward I y (VectorFieldTrace.constField I x v y) := by
  by_cases hx : x ∈ I.boundary M
  · obtain ⟨t, ht, ht0⟩ := ((hv hx).and self_mem_nhdsWithin).exists
    have h1 : ∀ᶠ y in 𝓝 x, extChartAt I x y - t • v ∈ interior (range I) :=
      ((continuousAt_extChartAt x).sub_const _).eventually (isOpen_interior.mem_nhds ht)
    filter_upwards [extChartAt_source_mem_nhds (I := I) x, h1] with y hy hty hb
    rw [isOutward_iff_extChartAt hy hb, ← VectorFieldTrace.fieldIn_extChartAt hy,
      VectorFieldTrace.fieldIn_constField hy]
    filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
    have h2 := I.convex_range.add_smul_sub_mem_interior
      (extChartAt_target_subset_range x ((extChartAt I x).map_source hy)) hty (t := s / t)
      ⟨div_pos hs.1 ht0, (div_le_one ht0).2 hs.2.le⟩
    convert h2 using 1
    rw [sub_sub_cancel_left, smul_neg, smul_smul, div_mul_cancel₀ _ ht0.ne', sub_eq_add_neg]
  · filter_upwards [(I.isClosed_boundary (n := 1) one_ne_zero).isOpen_compl.mem_nhds hx] with y hy h
    exact (hy h).elim

variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

variable (I M) in
/-- **A smooth outward field.** -/
theorem exists_contMDiff_isOutward : ∃ w : ∀ x : M, TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) ∧
      ∀ x ∈ I.boundary M, IsOutward I x (w x) := by
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ w : ∀ x : M, TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) U ∧
        ∀ y ∈ U, y ∈ I.boundary M → IsOutward I y (w y) := by
    intro x₀
    by_cases hx₀ : x₀ ∈ I.boundary M
    · obtain ⟨a, ha⟩ := I.nonempty_interior
      -- the constant field which points away from an interior point of the model
      have h1 : IsOutward I x₀ (extChartAt I x₀ x₀ - a) := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        have h2 := I.convex_range.add_smul_sub_mem_interior
          (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)) ha (t := t)
          ⟨ht.1, ht.2.le⟩
        convert h2 using 1
        module
      exact ⟨_, inter_mem (extChartAt_source_mem_nhds (I := I) x₀)
        (eventually_isOutward_constField fun _ => h1), _,
        VectorFieldTrace.contMDiffOn_constField.mono inter_subset_left, fun y hy => hy.2⟩
    · exact ⟨(I.boundary M)ᶜ, (I.isClosed_boundary (n := 1) one_ne_zero).isOpen_compl.mem_nhds hx₀,
        fun _ => (0 : E), (contMDiff_zeroSection ℝ _).contMDiffOn, fun y hy h => (hy h).elim⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (F_fiber := E) (n := ⊤)
    (TangentSpace I : M → Type _) (fun x => {v | x ∈ I.boundary M → IsOutward I x v})
    (fun x v hv w hw a b ha hb hab hx =>
      convex_setOf_isOutward x (hv hx) (hw hx) ha hb hab) hloc
  exact ⟨s, s.contMDiff, hs⟩

end SmoothEulerStructure
