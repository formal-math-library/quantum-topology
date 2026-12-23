/-
Homotopies of relative vector fields off one point and off every point.
-/
import Canon.Lemmas.EulerStructure.AvoidedPoint
import Canon.FurtherNotions.HomologousFields

/-!
# Homotopies of relative vector fields off one point and off every point

A homotopy of vector fields on a part `A` of a manifold `M`, in the class of fields without zeros
that are directed outside `M` on the boundary, can be written as a family of fields on all of `M`,
of which only the values on `A` matter; this is how `SmoothEulerStructure.Homologous` is worded.

## Main results

* `ComparisonTheorems.HomologousFields.areHomotopicOn_iff`: the two ways to write a homotopy.
* `ComparisonTheorems.HomologousFields.homologous_iff_areHomotopicOn`: the relation
  `SmoothEulerStructure.Homologous` asks for a homotopy off every point.
* `ComparisonTheorems.HomologousFields.AreHomotopicOn.of_mem_connectedComponent`: fields that are
  homotopic off one point of a component are homotopic off every other point of it.
* `ComparisonTheorems.HomologousFields.AreHomologous.homologous`: relative vector fields that are
  homotopic off one point of each component are homotopic off every point.
-/

open scoped Manifold Topology
open Set SmoothEulerStructure

namespace ComparisonTheorems.HomologousFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {u v : ∀ x : M, TangentSpace I x}

/-- A homotopy of vector fields on the part `A` of `M` is the same as a family of vector fields on
all of `M`, indexed by all real numbers, of which only the values on `A` and for parameters in
`[0, 1]` matter. -/
theorem areHomotopicOn_iff {A : Set M} :
    AreHomotopicOn I A u v ↔ ∃ F : ℝ → ∀ y : M, TangentSpace I y,
      ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle I M)) (Icc 0 1 ×ˢ A) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ A, F t y ≠ 0 ∧ (y ∈ I.boundary M → IsOutward I y (F t y))) ∧
      ∀ y ∈ A, F 0 y = u y ∧ F 1 y = v y := by
  classical
  constructor
  · rintro ⟨F, hF, hF0, hF1⟩
    refine ⟨fun t y => if h : t ∈ Icc (0 : ℝ) 1 ∧ y ∈ A then F ⟨t, h.1⟩ ⟨y, h.2⟩ else 0, ?_,
      fun t ht y hy => ?_, fun y hy => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun p : ↥(Icc (0 : ℝ) 1 ×ˢ A) =>
          ((⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩) : unitInterval × A) := by fun_prop
      refine (hF.comp hc).congr fun p => ?_
      simp only [Function.comp_apply, Set.domRestrict_apply]
      rw [dif_pos ⟨p.2.1, p.2.2⟩]
    · simp only [dif_pos (And.intro ht hy)]
      exact (hF0 ⟨t, ht⟩ ⟨y, hy⟩).imp_right fun h hb => (h hb).2
    · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      simp only [dif_pos (And.intro h0 hy), dif_pos (And.intro h1 hy)]
      exact hF1 ⟨y, hy⟩
  · rintro ⟨F, hF, hF0, hF1⟩
    refine ⟨fun t y => F t y, ?_,
      fun t y => (hF0 t t.2 y y.2).imp_right fun h hb => ⟨hb, h hb⟩, fun y => hF1 y y.2⟩
    have hc : Continuous fun p : unitInterval × A => ((p.1 : ℝ), (p.2 : M)) := by fun_prop
    exact hF.comp_continuous hc fun p => ⟨p.1.2, p.2.2⟩

/-- Two vector fields are homologous in the sense of `SmoothEulerStructure.Homologous` when, for
every point `x` of `M`, they are homotopic on the component of `x` without `x`. -/
theorem homologous_iff_areHomotopicOn :
    Homologous I u v ↔ ∀ x : M, AreHomotopicOn I (connectedComponent x \ {x}) u v :=
  forall_congr' fun _ => areHomotopicOn_iff.symm

/-- **The avoided point can be moved.**  Two relative vector fields that are homotopic on a
component of `M` without one of its points `a` are homotopic on this component without any other
of its points `b`. -/
theorem AreHomotopicOn.of_mem_connectedComponent [FiniteDimensional ℝ E] [T2Space M] {a b : M}
    (h : AreHomotopicOn I (connectedComponent a \ {a}) u v) (hu : IsRelativeVectorField I u)
    (hv : IsRelativeVectorField I v) (hb : b ∈ connectedComponent a) :
    AreHomotopicOn I (connectedComponent a \ {b}) u v := by
  rw [connectedComponent_eq hb]
  exact areHomotopicOn_iff.2 (ComparisonTheorems.EulerStructure.exists_homotopy_of_mem_connectedComponent
    hu hv hb (areHomotopicOn_iff.1 h))

/-- Two relative vector fields that are homotopic off one point of each component of `M` are
homotopic off every point. -/
theorem AreHomologous.homologous [FiniteDimensional ℝ E] [T2Space M] (h : AreHomologous I u v)
    (hu : IsRelativeVectorField I u) (hv : IsRelativeVectorField I v) : Homologous I u v := by
  refine homologous_iff_areHomotopicOn.2 fun x => ?_
  obtain ⟨a, ha, h⟩ := h x
  rw [connectedComponent_eq ha] at h ⊢
  exact h.of_mem_connectedComponent hu hv (connectedComponent_eq ha ▸ mem_connectedComponent)

end ComparisonTheorems.HomologousFields
