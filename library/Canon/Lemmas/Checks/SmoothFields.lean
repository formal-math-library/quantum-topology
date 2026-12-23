/-
Smooth vector fields on complex manifolds, in the charts of the manifold.
-/
import Canon.Lemmas.RozanskyWitten.Charts
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Smooth vector fields on a complex manifold

The tangent spaces of a complex manifold are the model space `E`, read in the chart at the point.
A vector field is smooth when it is smooth in the coordinates of every chart, and every smooth field
in the coordinates of a chart is, near a point, the restriction of a smooth field on the manifold.

## Main results

* `Checks.SmoothFields.isSmoothField_iff`: smoothness in the charts.
* `Checks.SmoothFields.exists_function`, `Checks.SmoothFields.exists_field`: extension from a chart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.SmoothFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- A function on the domain of a chart is smooth when it is smooth in the coordinates. -/
theorem contMDiffOn_iff_comp_symm [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : X → V} {a : X} :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f (extChartAt 𝓘(ℂ, E) a).source ↔
      ContDiffOn ℝ ∞ (fun z => f ((extChartAt 𝓘(ℂ, E) a).symm z))
        (extChartAt 𝓘(ℂ, E) a).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  refine ⟨fun h => h.comp (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) a) fun z hz =>
    (extChartAt 𝓘(ℂ, E) a).map_target hz, fun h => ?_⟩
  have h1 := contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := a)
  rw [← extChartAt_source 𝓘(ℂ, E)] at h1
  refine (h.comp h1 fun x hx => (extChartAt 𝓘(ℂ, E) a).map_source hx).congr fun x hx => ?_
  exact congrArg f ((extChartAt 𝓘(ℂ, E) a).left_inv hx).symm

variable [IsManifold 𝓘(ℂ, E) ω X]

/-- A vector field read in the chart at `a`. -/
def fieldInChart (a : X) (Y : X → E) (z : E) : E :=
  tangentCoordChange 𝓘(ℂ, E) ((extChartAt 𝓘(ℂ, E) a).symm z) a
    ((extChartAt 𝓘(ℂ, E) a).symm z) (Y ((extChartAt 𝓘(ℂ, E) a).symm z))

/-- The smooth vector fields on a complex manifold, the smooth sections of its tangent bundle. -/
def IsSmoothField [IsManifold 𝓘(ℝ, E) ∞ X] (Y : X → E) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, E) X)

/-- In the chart at a point, a vector field has its own value at the point. -/
theorem fieldInChart_self (Y : X → E) (x : X) :
    fieldInChart x Y (extChartAt 𝓘(ℂ, E) x x) = Y x := by
  rw [fieldInChart, extChartAt_to_inv, tangentCoordChange_self (mem_extChartAt_source x)]

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A vector field is smooth on the domain of a chart when it is smooth in the coordinates. -/
theorem contMDiffOn_section_iff {Y : X → E} {a : X} :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, E) X))
        (extChartAt 𝓘(ℂ, E) a).source ↔
      ContDiffOn ℝ ∞ (fieldInChart a Y) (extChartAt 𝓘(ℂ, E) a).target := by
  have h := Bundle.Trivialization.contMDiffOn_section_baseSet_iff (E := TangentSpace 𝓘(ℝ, E))
    (F := E) (IB := 𝓘(ℝ, E)) (n := ∞) (s := Y) (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a)
  rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source 𝓘(ℂ, E)] at h
  refine h.trans ((contMDiffOn_congr fun x hx => ?_).trans (contMDiffOn_iff_comp_symm
    (f := fun x => tangentCoordChange 𝓘(ℂ, E) x a x (Y x))))
  exact DFunLike.congr_fun (tangentCoordChange_real (X := X) (mem_extChartAt_source x) hx) (Y x)

/-- A vector field is smooth when it is smooth in the coordinates of every chart. -/
theorem isSmoothField_iff {Y : X → E} : IsSmoothField Y ↔
    ∀ a : X, ContDiffOn ℝ ∞ (fieldInChart a Y) (extChartAt 𝓘(ℂ, E) a).target :=
  ⟨fun hY _ => contMDiffOn_section_iff.1 (ContMDiff.contMDiffOn hY), fun hY x =>
    (contMDiffOn_section_iff.2 (hY x)).contMDiffAt
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))⟩

/-- A smooth vector field is real differentiable in the coordinates of a chart. -/
theorem IsSmoothField.differentiableAt {Y : X → E} (hY : IsSmoothField Y) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) : DifferentiableAt ℝ (fieldInChart a Y) z :=
  ((isSmoothField_iff.1 hY a).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)).differentiableAt (by simp)

/-- A smooth function times a smooth vector field. -/
theorem IsSmoothField.smul {f : X → ℂ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) {Y : X → E}
    (hY : IsSmoothField Y) : IsSmoothField fun x => f x • Y x :=
  isSmoothField_iff.2 fun a => ((contMDiffOn_iff_comp_symm.1 (hf.contMDiffOn)).smul
    (isSmoothField_iff.1 hY a)).congr fun _ _ => map_smul _ _ _

/-- The sum of two smooth vector fields. -/
theorem IsSmoothField.add {Y Z : X → E} (hY : IsSmoothField Y) (hZ : IsSmoothField Z) :
    IsSmoothField fun x => Y x + Z x :=
  isSmoothField_iff.2 fun a => ((isSmoothField_iff.1 hY a).add
    (isSmoothField_iff.1 hZ a)).congr fun _ _ => map_add _ _ _

variable [FiniteDimensional ℂ E] [T2Space X]

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- There is a smooth function with support in a given neighbourhood of a point that is `1` near the
point. -/
theorem exists_cutOff {x₀ : X} {s : Set X} (hs : s ∈ 𝓝 x₀) : ∃ χ : X → ℝ,
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ᶠ x in 𝓝 x₀, χ x = 1) ∧ tsupport χ ⊆ s := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x₀).mem_iff.1 hs
  exact ⟨χ, χ.contMDiff, χ.eventuallyEq_one, hχ⟩

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- A smooth function in the coordinates of a chart is, near a point, the restriction of a smooth
function on the manifold. -/
theorem exists_function {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a x₀ : X}
    (hx₀ : x₀ ∈ (extChartAt 𝓘(ℂ, E) a).source) {F : E → V}
    (hF : ContDiffOn ℝ ∞ F (extChartAt 𝓘(ℂ, E) a).target) :
    ∃ f : X → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f ∧
      ∀ᶠ x in 𝓝 x₀, f x = F (extChartAt 𝓘(ℂ, E) a x) := by
  have ho := isOpen_extChartAt_source (I := 𝓘(ℂ, E)) a
  obtain ⟨χ, hχ, h1, hs⟩ := exists_cutOff (E := E) (ho.mem_nhds hx₀)
  refine ⟨fun x => χ x • F (extChartAt 𝓘(ℂ, E) a x), contMDiff_of_tsupport fun x hx => ?_,
    h1.mono fun x hx => by simp only [hx, one_smul]⟩
  refine hχ.contMDiffAt.smul (ContMDiffOn.contMDiffAt (contMDiffOn_iff_comp_symm.2
    (hF.congr fun z hz => ?_)) (ho.mem_nhds (hs (tsupport_smul_subset_left χ _ hx))))
  exact congrArg F ((extChartAt 𝓘(ℂ, E) a).right_inv hz)

/-- A smooth vector field in the coordinates of a chart is, near a point, the restriction of a
smooth vector field on the manifold. -/
theorem exists_field {a x₀ : X} (hx₀ : x₀ ∈ (extChartAt 𝓘(ℂ, E) a).source) {F : E → E}
    (hF : ContDiffOn ℝ ∞ F (extChartAt 𝓘(ℂ, E) a).target) :
    ∃ Y : X → E, IsSmoothField Y ∧
      ∀ᶠ x in 𝓝 x₀, Y x = tangentCoordChange 𝓘(ℂ, E) a x x (F (extChartAt 𝓘(ℂ, E) a x)) := by
  have ho := isOpen_extChartAt_source (I := 𝓘(ℂ, E)) a
  obtain ⟨χ, hχ, h1, hs⟩ := exists_cutOff (E := E) (ho.mem_nhds hx₀)
  refine ⟨fun x => χ x • tangentCoordChange 𝓘(ℂ, E) a x x (F (extChartAt 𝓘(ℂ, E) a x)),
    fun x => ?_, h1.mono fun x hx => by simp only [hx, one_smul]⟩
  by_cases hx : x ∈ tsupport χ
  · refine (contMDiffOn_section_iff.2 ?_).contMDiffAt (ho.mem_nhds (hs hx))
    refine ((contMDiffOn_iff_comp_symm.1 hχ.contMDiffOn).smul hF).congr fun z hz => ?_
    have hz' := (extChartAt 𝓘(ℂ, E) a).map_target hz
    have h2 := (tangentCoordChange 𝓘(ℂ, E) ((extChartAt 𝓘(ℂ, E) a).symm z) a
      ((extChartAt 𝓘(ℂ, E) a).symm z)).map_smul_of_tower (χ ((extChartAt 𝓘(ℂ, E) a).symm z))
    rw [fieldInChart, h2, tangentCoordChange_comp ⟨⟨hz', mem_extChartAt_source _⟩, hz'⟩,
      tangentCoordChange_self hz', (extChartAt 𝓘(ℂ, E) a).right_inv hz]
    rfl
  · refine (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E))).contMDiffAt.congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => ?_)
    simp only [hy, Pi.zero_apply, zero_smul]
    rfl

end Checks.SmoothFields
