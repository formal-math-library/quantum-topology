import Canon.Lemmas.CobordismLow.Padding
import Canon.CobordismLow.Framed.Relabelling

/-!
# Transfers of cylinders and of shape cylinders

Cylinders, also those between bordisms of one surface and several
lengths, are transferred to such cylinders.

## Main results

* `CobordismLow.FramedTwoBordism.isTransfer_shape`: transfers of shape cylinders.
-/

open Set Filter Topology

noncomputable section

namespace CobordismLow.FramedTwoBordism

open FramedSurface
open FramedBordism (Relabelling)

variable {X X' Y Y' : FramedPoints} {e : X.Bijection X'} {e' : Y.Bijection Y'}
  {M N A B : FramedBordism X Y} {M' N' A' B' : FramedBordism X' Y'}

/-- The shape cylinder between two bordisms of one surface is transferred to such a cylinder along
relabellings with one map on that surface. -/
theorem isTransfer_shape (r : Relabelling e e' M M') (r' : Relabelling e e' N N')
    (h : M.toSurface = N.toSurface) (h' : M'.toSurface = N'.toSurface)
    (he : EqOn r.toFun r'.toFun M.toSurface.carrier) :
    IsTransfer r r' (shape M N h) (shape M' N' h') := by
  obtain ⟨δ, hδ, hc⟩ := r.exists_collar
  refine ⟨r.toPlaneMap, M.length, δ, hδ, fun q hq ↦ ⟨fun ht ↦ (hc q hq).1 ht,
    fun ht ↦ (hc q hq).2 (by linarith), fun _ ↦ rfl, fun _ ↦ ?_⟩⟩
  exact congrArg (fun x : SurfaceSpace ↦ x.2.2) (he hq)

/-- The cylinder of a bordism is transferred to the cylinder of its relabelled bordism. -/
theorem isTransfer_id (r : Relabelling e e' M M') :
    IsTransfer r r (FramedTwoBordism.id M) (FramedTwoBordism.id M') :=
  isTransfer_shape r r rfl rfl fun _ _ ↦ rfl

end CobordismLow.FramedTwoBordism
