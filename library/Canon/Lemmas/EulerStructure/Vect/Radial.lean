/-
Radial zeros of vector fields.
-/
import Canon.Lemmas.EulerStructure.Vect.Sections
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Radial zeros

A vector field `u` has a radial zero at `z` when it differs from the field `y ↦ y - z`, read in a
chart, by less than `‖y - z‖`: for every `C¹` function `f` near `z` the derivative of `f` along
`u` is `f - f z` up to a small error.  Diffeomorphisms carry radial zeros to radial zeros.

## Main definitions and results

* `EulerVect.IsRadialZero`: the notion.
* `EulerVect.IsRadialZero.push`: invariance under diffeomorphisms.
* `EulerVect.IsRadialZero.chart`: the field read in a chart.
-/

open Set Function Filter Asymptotics
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The derivative of `f` along a tangent vector at `x`, as a vector of the model space. -/
def along (f : M → E) (x : M) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x

/-- The field `u` has a radial zero at `z`: up to a small error the derivative of a `C¹`
function `f` along `u` is `f - f z` near `z`. -/
def IsRadialZero (u : M → E) (z : M) : Prop :=
  ∀ f : M → E, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f z →
    (fun x => along f x (u x) - (f x - f z)) =o[𝓝 z]
      fun x => extChartAt 𝓘(ℝ, E) z x - extChartAt 𝓘(ℝ, E) z z

variable [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
/-- A differentiable function changes at most proportionally to the coordinates of a chart. -/
theorem isBigO_sub_extChartAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    {a z : M} (hz : z ∈ (extChartAt 𝓘(ℝ, E) a).source)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f z) :
    (fun x => f x - f z) =O[𝓝 z]
      fun x => extChartAt 𝓘(ℝ, E) a x - extChartAt 𝓘(ℝ, E) a z := by
  set c := extChartAt 𝓘(ℝ, E) a
  have ht : c z ∈ c.target := c.map_source hz
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c z) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds ht)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (c.symm (c z)) := by rwa [c.left_inv hz]
  have hd : DifferentiableAt ℝ (f ∘ c.symm) (c z) := (hf'.comp _ hsymm).differentiableAt
  refine (hd.hasFDerivAt.isBigO_sub.comp_tendsto (continuousAt_extChartAt' hz)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) a).mem_nhds hz] with x hx
  show f (c.symm (c x)) - f (c.symm (c z)) = _
  rw [c.left_inv hx, c.left_inv hz]

omit [FiniteDimensional ℝ E] in
/-- Diffeomorphisms carry radial zeros to radial zeros. -/
theorem IsRadialZero.push {u : M → E} {z : M} (h : IsRadialZero u z)
    (k : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : IsRadialZero (EulerVect.push k u) (k z) := by
  intro f hf
  have hk : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 k z := (k.contMDiff.of_le (by simp)).contMDiffAt
  have ht : Tendsto k.symm (𝓝 (k z)) (𝓝 z) := by
    simpa using (k.symm.continuous.tendsto (k z))
  have hO : ((fun x => extChartAt 𝓘(ℝ, E) z x - extChartAt 𝓘(ℝ, E) z z) ∘ k.symm) =O[𝓝 (k z)]
      fun y => extChartAt 𝓘(ℝ, E) (k z) y - extChartAt 𝓘(ℝ, E) (k z) (k z) := by
    have h1 := isBigO_sub_extChartAt (f := extChartAt 𝓘(ℝ, E) z ∘ k.symm)
      (mem_extChartAt_source (I := 𝓘(ℝ, E)) (k z))
      (MDifferentiableAt.comp (k z)
        (show MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) z) (k.symm (k z)) by
          rw [k.symm_apply_apply]
          exact mdifferentiableAt_extChartAt (by simp))
        (k.symm.contMDiff.mdifferentiableAt (by simp)))
    simpa [comp_def] using h1
  refine (((h (f ∘ k) (hf.comp z hk)).comp_tendsto ht).trans_isBigO hO).congr' ?_ EventuallyEq.rfl
  have hev : ∀ᶠ y in 𝓝 (k z), MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf).mono fun y hy =>
      hy.mdifferentiableAt one_ne_zero
  filter_upwards [hev] with y hy
  obtain ⟨x, rfl⟩ := k.surjective y
  show along (f ∘ k) (k.symm (k x)) (u (k.symm (k x))) - (f (k (k.symm (k x))) - f (k z)) =
    along f (k x) (EulerVect.push k u (k x)) - (f (k x) - f (k z))
  have hcomp : along (E := E) (f ∘ k) x = along f (k x) ∘L selfDeriv k x :=
    mfderiv_comp x hy (k.contMDiff.mdifferentiableAt (by simp))
  rw [k.symm_apply_apply, push_apply, hcomp]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Near a radial zero the field read in a chart is the difference to the zero. -/
theorem IsRadialZero.chart {u : M → E} {a z : M} (h : IsRadialZero u z)
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) a).source) :
    (fun x => chartDeriv a x (u x) -
        (extChartAt 𝓘(ℝ, E) a x - extChartAt 𝓘(ℝ, E) a z)) =o[𝓝 z]
      fun x => extChartAt 𝓘(ℝ, E) a x - extChartAt 𝓘(ℝ, E) a z := by
  have hsrc : z ∈ (chartAt E a).source := by simpa using hz
  exact (h _ (contMDiffAt_extChartAt' (n := 1) hsrc)).trans_isBigO
    (isBigO_sub_extChartAt hz (mdifferentiableAt_extChartAt (mem_chart_source E z)))

end EulerVect
