/-
The space of flattenings and the extended Rogers dilogarithm on it.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.ExtendedRogers
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Cover
import Canon.RingTheory.KTheory.FlattenedBloch.Topology

/-!
# The space of flattenings

The flattenings are topologised by their log-parameters. The shape depends continuously on the
flattening, the flattenings of non-real shape are dense, and the extended Rogers dilogarithm is
continuous.

## Main results

* `FlattenedBloch.continuous_shape`: the shape is continuous.
* `FlattenedBloch.dense_im_ne_zero`: non-real shapes are dense.
* `FlattenedBloch.continuous_extendedRogers`: the extended Rogers dilogarithm is continuous.
-/

open Complex FiniteTypeFoundations
open scoped Topology

namespace FlattenedBloch

/-- The shape depends continuously on the flattening. -/
theorem continuous_shape : Continuous fun F : Flattening => F.z.1 :=
  ((by fun_prop : Continuous fun w : ℂ × ℂ => (1 + exp (2 * w.1) - exp (-(2 * w.2))) / 2).comp
    continuous_induced_dom).congr fun F => (FurtherTheory.FlattenedBlochGroup.shape_eq F).symm

/-- The flattenings of non-real shape are dense. -/
theorem dense_im_ne_zero : Dense {F : Flattening | F.z.1.im ≠ 0} := fun F => by
  by_cases hF : F.z.1.im = 0
  · refine mem_closure_iff_nhdsWithin_neBot.2 ⟨?_⟩
    rw [nhdsWithin, nhds_induced]
    exact nonReal_neBot F hF
  · exact subset_closure hF

/-- The extended Rogers dilogarithm is continuous. -/
theorem continuous_extendedRogers : Continuous extendedRogers :=
  continuous_iff_continuousAt.2 fun F => by
    rw [ContinuousAt, nhds_induced]
    exact continuousAt_extendedRogers F

end FlattenedBloch
