/-
Invariance of domain for charted spaces.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Invariance of domain for charted spaces

## Main results

* `Brouwer.isOpenMap_of_charted`: a continuous injective map between manifolds without boundary of
  the same dimension is open.
* `Brouwer.isOpen_image_of_charted`: so is the image of an open set on which the map is continuous
  and injective.
-/

open Set Module

namespace Brouwer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

/-- A continuous injective map between spaces with charts in `E` and `F` is open. -/
theorem isOpenMap_of_charted (hdim : finrank ℝ E = finrank ℝ F) {f : M → N} (hf : Continuous f)
    (hinj : Function.Injective f) : IsOpenMap f :=
  isOpenMap_of_continuous_of_injective hdim continuous_id Function.injective_id
    (fun p => ⟨chartAt E p, mem_chart_source E p⟩) (fun q => ⟨chartAt F q, mem_chart_source F q⟩)
    hf hinj

/-- The image of an open set under a map which is continuous and injective there is open. -/
theorem isOpen_image_of_charted (hdim : finrank ℝ E = finrank ℝ F) {U : Set M} (hU : IsOpen U)
    {f : M → N} (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  have h := (isOpenMap_of_charted (M := (⟨U, hU⟩ : TopologicalSpace.Opens M)) hdim
    (continuousOn_iff_continuous_domRestrict.1 hf) (injOn_iff_injective.1 hinj)).isOpen_range
  rwa [range_domRestrict] at h

end Brouwer
