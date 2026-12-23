/-
CoCartesian lifts at the families of disks.
-/
import Canon.Bridge.Proofs.InfinityCat.SliceCoCartesian
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.FactorizationHomology.Models.DiskEdges
import Canon.HomologyTheories.Proofs.Model.Category

/-!
# CoCartesian lifts at the families of disks

Every map of pointed finite sets lifts at a family of disks to a coCartesian edge that ends at a
family of disks, so in the disks over a family of manifolds those over the
identity of its index set are right anodyne.

## Main results

* `HomologyTheories.mem_diskOp_iff_isDiskVertex`
* `HomologyTheories.exists_disk_lift`
* `HomologyTheories.rightAnodyne_fibre_diskSlice`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology

noncomputable section

namespace HomologyTheories

variable (n : ℕ)

/-- A vertex lies in the disks exactly when its family consists of disks. -/
theorem mem_diskOp_iff_isDiskVertex (v : (MfldOp.{u} n) _⦋0⦌) :
    v ∈ (DiskOp.{u} n).obj (op ⦋0⦌) ↔ IsDiskVertex n v :=
  mem_diskOp_vertex_iff v

/-- A map of pointed finite sets has, at a family of disks, a coCartesian lift that ends at a
family of disks. -/
theorem exists_disk_lift (v : (MfldOp.{u} n) _⦋0⦌) (f : NFin.{u + 1} _⦋1⦌)
    (hf : NFin.δ 1 f = (MfldOp.proj n).app _ v) (hv : IsDiskVertex n v) :
    ∃ e : (MfldOp.{u} n) _⦋1⦌, (MfldOp.{u} n).δ 1 e = v ∧ (MfldOp.proj n).app _ e = f ∧
      IsCoCartesianEdge (MfldOp.proj n) e ∧ IsDiskVertex n ((MfldOp.{u} n).δ 0 e) := by
  obtain ⟨e, h₁, h₂, h₃⟩ := exists_isCoCartesianEdge_diskOp_of_δ_eq
    ⟨v, (mem_diskOp_iff_isDiskVertex n v).2 hv⟩ f hf
  exact ⟨e.1, congrArg Subtype.val h₁, h₂, isCoCartesianEdge_proj_of_isCoCartesianEdge_diskOp e h₃,
    (mem_diskOp_iff_isDiskVertex n _).1 ((DiskOp n).map (SimplexCategory.δ 0).op e.2)⟩

/-- In the disks over a family of manifolds those over the identity of its index set are right
anodyne. -/
theorem rightAnodyne_fibre_diskSlice (x : (MfldOp.{u} n) _⦋0⦌) :
    SSet.rightAnodyne (fibre (slicePart (MfldOp.proj n) x (IsDiskVertex n))
      (SSet.overVertex.idVertex ((MfldOp.proj n).app _ x))).ι :=
  rightAnodyne_fibre_slicePart (MfldOp.isCoCartesianFibration_proj n)
    (fun v => isCoCartesianEdge_σ_zero (MfldOp.isCoCartesianFibration_proj n).1 v)
    (exists_disk_lift n)

end HomologyTheories
