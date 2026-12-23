import Canon.CobordismProgram.MadsenTillmann
import Canon.CobordismProgram.ThomZoom.Proofs.ThetaPlanes
import Canon.CobordismProgram.ThomZoom.Proofs.ThomPlanes

/-!
# The stage of the Madsen–Tillmann spectrum inside the Thom space of the planes

A point `x` over `ℝ^N` and a vector orthogonal to its plane give the value of `x` and that vector.
This is a map from the `N`-th space of the Madsen–Tillmann spectrum to the Thom space of the
normal planes of the values.

## Main definitions

* `CobordismProgram.Submanifolds.stageNormalDisc θ N`: the map of disc bundles.
* `CobordismProgram.Submanifolds.stageThom θ N`: the map of Thom spaces.
-/

open Set
open scoped Topology

noncomputable section

namespace CobordismProgram.Submanifolds

open Theta MadsenTillmann

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))
  (N : ℕ)

/-- A vector of the stage is orthogonal to the plane of the value of its point. -/
theorem planeMap_stageValue_apply (p : Disc θ N) :
    (planeMap θ (EuclideanSpace ℝ (Fin N)) (stageValue θ N ⟨p.1.1, p.2.1⟩)).1 p.1.2 = 0 := by
  show (Submodule.span ℝ (range (stageColumns θ N p.1.1))).starProjection p.1.2 = 0
  rw [Submodule.starProjection_apply_eq_zero_iff,
    (isThetaValue_stageColumns (x := p.1.1) p.2.1).span_eq]
  intro u hu
  rw [PiLp.inner_apply]
  refine Eq.trans ?_ (p.2.2.1 _ hu)
  exact Finset.sum_congr rfl fun i _ ↦ by simp [TopCat.finiteCoordinates_apply, mul_comm]

/-- The disc bundle of the stage in the disc bundle of the normal planes. -/
def stageNormalDisc : C(Disc θ N, NormalDisc (planeMap θ (EuclideanSpace ℝ (Fin N)))) :=
  ⟨fun p ↦ ⟨(stageValue θ N ⟨p.1.1, p.2.1⟩, p.1.2), planeMap_stageValue_apply θ N p, p.2.2.2⟩,
    (((stageValue θ N).continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

/-- The Thom space of the stage in the Thom space of the normal planes. -/
def stageThom : C(ThomSpace θ N, ThomPlanes (planeMap θ (EuclideanSpace ℝ (Fin N)))) :=
  ⟨Quot.lift (Sum.elim (fun p ↦ thomMk _ (stageNormalDisc θ N p)) fun _ ↦ thomBase _) (by
      rintro _ _ ⟨p, rfl, rfl, hp⟩
      exact thomMk_eq_base _ hp),
    continuous_quot_lift _ (continuous_sum_dom.2
      ⟨(continuous_thomMk _).comp (stageNormalDisc θ N).continuous, continuous_const⟩)⟩

/-- The base point of the stage goes to the base point. -/
theorem stageThom_base : stageThom θ N (ThomSpace.base θ N) = thomBase _ := rfl

end CobordismProgram.Submanifolds
