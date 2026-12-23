/-
The empty object and the empty bordism in dimension one.
-/
import Canon.Lemmas.Bordism.FlatDevelopmentMaps

/-!
# The empty object

The empty manifold of dimension zero is an object.

## Main definitions

* `FlatFrame.emptyObject ρ`: the empty object.
-/

open Set Manifold Bordism
open scoped ContDiff HnManifold

noncomputable section

namespace FlatFrame

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  (ρ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ)

/-- The empty manifold is an object: the zero set of a constant on the line. -/
def emptyObject : HnObject.{0} ρ where
  germ := (Development.refl 1).hnManifold ρ
  t2Space := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 1)))
  nonempty := inferInstanceAs (Nonempty (EuclideanSpace ℝ (Fin 1)))
  time _ := 1
  contMDiff_time := contMDiff_const
  isCompact_time := by simp
  mfderiv_time_ne_zero _ h := (one_ne_zero h).elim
  arrow := ⟨fun _ ↦ ArrowsOfTime.standard, IsLocallyConstant.const _⟩

/-- The manifold without points. -/
def emptyManifold : HnManifold.{0} (𝓡∂ 1) ρ :=
  letI := ChartedSpace.empty (EuclideanHalfSpace 1) Empty
  (⟨Empty.elim, fun x ↦ x.elim, fun x ↦ x.elim⟩ : Development (𝓡∂ 1) Empty).hnManifold ρ

instance : IsEmpty (emptyManifold ρ).carrier :=
  inferInstanceAs (IsEmpty Empty)

instance : IsEmpty (emptyManifold ρ).hnStructure.bundle.E :=
  ⟨fun p ↦ isEmptyElim ((emptyManifold ρ).hnStructure.bundle.proj p)⟩

end FlatFrame
