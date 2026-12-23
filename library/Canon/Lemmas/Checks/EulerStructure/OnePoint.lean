/-
Homologous vector fields: one point in each component is enough.
-/
import Canon.EulerStructure.Smooth
import Canon.Lemmas.EulerStructure.PunctureMove

/-!
# Homologous vector fields and one puncture in each component

Turaev calls two relative vector fields homologous when in every component `M₀` of the manifold
there is a point off which they are homotopic.  `SmoothEulerStructure.Homologous` asks for a
homotopy off every point.  On a three-manifold without boundary the two relations agree.

## Main results

* `Checks.EulerStructure.homologous_iff`: two fields are homologous exactly when every component
  has a point off which they are homotopic.
* `Checks.EulerStructure.mk_eq_mk_iff`: the same for the classes of the two fields.
-/

open scoped Manifold Topology ContDiff
open Set

noncomputable section

namespace Checks.EulerStructure

open SmoothEulerStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The restrictions of the two fields to the set `s` are homotopic through fields on `s` without
zeros. -/
def HomotopicOn (u v : ∀ x : M, TangentSpace (𝓡 3) x) (s : Set M) : Prop :=
  ∃ F : ℝ → ∀ y : M, TangentSpace (𝓡 3) y,
    ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) M)) (Icc 0 1 ×ˢ s) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ s, F t y ≠ 0) ∧ ∀ y ∈ s, F 0 y = u y ∧ F 1 y = v y

/-- A homotopy between the restrictions to an open and closed set without one point makes `u`
homologous to the field that is `v` on the set and `u` outside. -/
theorem homologous_of_homotopicOn [T2Space M] (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) {C : Set M} (hC : IsClopen C) {a : M}
    (h : HomotopicOn u v (C \ {a})) {w : ∀ x : M, TangentSpace (𝓡 3) x}
    (hw : ∀ y ∈ C, w y = v y) (hw' : ∀ y ∉ C, w y = u y) : Homologous (𝓡 3) u w := by
  classical
  obtain ⟨F, hF, hF0, hF01⟩ := h
  have hwr : IsRelativeVectorField (𝓡 3) w := by
    refine ⟨continuous_iff_continuousAt.2 fun y => ?_, fun y => ?_, fun y hy => ?_⟩
    · by_cases hy : y ∈ C
      · refine hv.1.continuousAt.congr ?_
        filter_upwards [hC.isOpen.mem_nhds hy] with z hz
        rw [hw z hz]
      · refine hu.1.continuousAt.congr ?_
        filter_upwards [hC.compl.isOpen.mem_nhds hy] with z hz
        rw [hw' z hz]
    · by_cases hy : y ∈ C
      · exact hw y hy ▸ hv.2.1 y
      · exact hw' y hy ▸ hu.2.1 y
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
      exact absurd hy (notMem_empty y)
  refine homologous_of_homotopy_off_point hu hwr a
    (F := fun t y => if y ∈ C then F t y else u y) (fun p hp => ?_) (fun t ht y hy => ?_)
    fun y hy => ?_
  · by_cases hpC : p.2 ∈ C
    · have hC' : {q : ℝ × M | q.2 ∈ C} ∈ 𝓝 p :=
        (hC.isOpen.preimage continuous_snd).mem_nhds hpC
      refine ((hF p ⟨hp.1, hpC, hp.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq
        (mem_nhdsWithin_of_mem_nhds ?_) ?_
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hC'] with q hq hq'
          using ⟨hq.1, hq', hq.2⟩
      · filter_upwards [hC'] with q hq
        simp only [if_pos (show q.2 ∈ C from hq)]
      · simp only [if_pos hpC]
    · refine (hu.1.comp continuous_snd).continuousWithinAt.congr_of_eventuallyEq
        (mem_nhdsWithin_of_mem_nhds ?_) ?_
      · filter_upwards [(hC.compl.isOpen.preimage continuous_snd).mem_nhds hpC] with q hq
        simp only [if_neg (show q.2 ∉ C from hq), Function.comp_apply]
      · simp only [if_neg hpC, Function.comp_apply]
  · by_cases hyC : y ∈ C
    · simpa only [if_pos hyC] using hF0 t ht y ⟨hyC, hy⟩
    · simpa only [if_neg hyC] using hu.2.1 y
  · by_cases hyC : y ∈ C
    · simpa only [if_pos hyC, hw y hyC] using hF01 y ⟨hyC, hy⟩
    · simp only [if_neg hyC, hw' y hyC, and_self]

/-- **One point in each component is enough.**  Two vector fields without zeros on a
three-manifold without boundary are homologous exactly when every component has a point off which
they are homotopic. -/
theorem homologous_iff [T2Space M] (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) :
    Homologous (𝓡 3) u v ↔
      ∀ x : M, ∃ a ∈ connectedComponent x, HomotopicOn u v (connectedComponent x \ {a}) := by
  classical
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · obtain ⟨F, hF, hF0, hF01⟩ := h x
    exact ⟨x, mem_connectedComponent, F, hF, fun t ht y hy => (hF0 t ht y hy).1, hF01⟩
  · obtain ⟨a, -, ha⟩ := h x
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    obtain ⟨F, hF, hF0, hF01⟩ := homologous_of_homotopicOn hu hv
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ ha
      (w := fun y => if y ∈ connectedComponent x then v y else u y) (fun y hy => if_pos hy)
      (fun y hy => if_neg hy) x
    refine ⟨F, hF, hF0, fun y hy => ?_⟩
    simpa only [if_pos hy.1] using hF01 y hy

/-- Two vector fields without zeros on a three-manifold without boundary define the same smooth
Euler structure exactly when every component has a point off which they are homotopic. -/
theorem mk_eq_mk_iff [T2Space M] (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) :
    SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk v hv ↔
      ∀ x : M, ∃ a ∈ connectedComponent x, HomotopicOn u v (connectedComponent x \ {a}) :=
  Quotient.eq.trans (homologous_iff hu hv)

end Checks.EulerStructure
