import Canon.Analysis.Complex.TopologicalRecursion.Represents

open Filter Topology Manifold

noncomputable section

namespace TopologicalRecursion.RepresentsSanity

section General

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- If `η` represents `α`, then `η` is of the first kind (on functions) iff `α` is (on forms). -/
theorem isFirstKind_iff_of_represents {η : X → ℂ} {α : RiemannSurface.MeromorphicOneForm X}
    (h : Represents η α) : IsFirstKind η ↔ α.IsFirstKind := by
  have hm : IsMeromorphicForm η := fun P =>
    (((α.localForm ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩).meromorphicOn _
      (mem_chart_target ℂ P)).congr (h P).symm)
  refine ⟨fun h' P => ?_, fun h' => ⟨hm, fun P => ?_⟩⟩
  · have := h'.2 P
    rw [meromorphicOrderAt_congr (h P)] at this
    exact this
  · rw [meromorphicOrderAt_congr (h P)]
    exact h' P

/-- If `η` represents `α`, the order of the chart coefficient of `η` at the centre of the chart at
`P` is the order of `α` at `P`. -/
theorem order_eq_of_represents {η : X → ℂ} {α : RiemannSurface.MeromorphicOneForm X}
    (h : Represents η α) (P : X) :
    meromorphicOrderAt (chartCoeff η P) (extChartAt 𝓘(ℂ) P P) = α.order P := by
  exact meromorphicOrderAt_congr (h P)

/-- If `η` represents `α`, then `η` is a meromorphic pointwise form. -/
theorem isMeromorphicForm_of_represents {η : X → ℂ} {α : RiemannSurface.MeromorphicOneForm X}
    (h : Represents η α) : IsMeromorphicForm η := fun P =>
  (((α.localForm ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩).meromorphicOn _
    (mem_chart_target ℂ P)).congr (h P).symm)

end General

/-- On `ℂ` the identity chart is used. -/
theorem extChartAt_complex (p : ℂ) : extChartAt 𝓘(ℂ) p = PartialEquiv.refl ℂ :=
  extChartAt_model_space_eq_id (𝕜 := ℂ) (E := ℂ) p

/-- On `ℂ` the chart coefficient of `η` is `η`. -/
theorem chartCoeff_complex (η : ℂ → ℂ) (p : ℂ) : chartCoeff η p = η := by
  funext z
  simp only [chartCoeff, extChartAt_complex, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    id_eq, Function.comp_id, deriv_id, mul_one]

/-- The form `dz` on `ℂ`: coefficient `1` in the one chart. -/
def dzC : RiemannSurface.MeromorphicOneForm ℂ where
  localForm _ := ⟨fun _ => 1, MeromorphicOn.const 1⟩
  pullback_eq := by
    rintro ⟨e, he⟩ ⟨e', he'⟩
    rw [chartedSpaceSelf_atlas] at he he'
    subst he he'
    exact Eventually.of_forall fun z => by simp

/-- The constant function `1` represents `dz`. -/
theorem represents_one_dzC : Represents (fun _ : ℂ => (1 : ℂ)) dzC := fun P => by
  rw [chartCoeff_complex]
  exact Eventually.of_forall fun _ => rfl

/-- The value of `η` at a point is not read: the function that is `1` off `0` and `7` at `0`
still represents `dz`. -/
theorem represents_update_dzC :
    Represents (Function.update (fun _ : ℂ => (1 : ℂ)) 0 7) dzC := fun P => by
  rw [chartCoeff_complex, extChartAt_complex]
  have hmem : {z : ℂ | z ≠ 0} ∈ 𝓝[≠] P := by
    by_cases hP : P = 0
    · subst hP
      exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hP)
  filter_upwards [hmem] with z hz
  show Function.update (fun _ : ℂ => (1 : ℂ)) 0 7 z = 1
  rw [Function.update_apply, if_neg hz]

/-- The zero function does not represent `dz`. -/
theorem not_represents_zero_dzC : ¬ Represents (fun _ : ℂ => (0 : ℂ)) dzC := fun h => by
  have h0 := h 0
  rw [chartCoeff_complex] at h0
  obtain ⟨z, hz⟩ := h0.exists
  exact (zero_ne_one (α := ℂ)) hz

/-- The two first kinds agree on the example: through the relation, `1` is of the first kind on
functions iff `dz` is of the first kind on forms. -/
theorem isFirstKind_one_iff_dzC : IsFirstKind (fun _ : ℂ => (1 : ℂ)) ↔ dzC.IsFirstKind :=
  isFirstKind_iff_of_represents represents_one_dzC

end TopologicalRecursion.RepresentsSanity
