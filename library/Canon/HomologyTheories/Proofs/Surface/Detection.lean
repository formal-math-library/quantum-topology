/-
Transformations between excisive functors on surfaces built from disks.
-/
import Canon.HomologyTheories.Proofs.Determination.Basic
import Canon.HomologyTheories.Proofs.General.GluingClosure
import Canon.HomologyTheories.Proofs.Surface.Basic

/-!
# The disks detect invertibility on surfaces built from disks

The finitary surfaces at which a transformation between excisive functors is invertible form a
class that is closed under gluings, as soon as it is invertible at the disks.  So the disks detect
invertibility when every finitary surface is built from disks.

## Main results

* `HomologyTheories.isGluingClosed_isEquivalenceEdge_track`
* `HomologyTheories.disksDetectInvertible_two`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FactorizationHomology

noncomputable section

namespace HomologyTheories

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]

/-- The finitary surfaces at which a transformation between excisive functors is invertible are
closed under gluings, when it is invertible at the disks. -/
theorem isGluingClosed_isEquivalenceEdge_track {F G : MfldOp.{u} 2 ⟶ V}
    {h : MfldOp.{u} 2 ⊗ Δ[1] ⟶ V} (hF : IsExcisive 2 q F) (hG : IsExcisive 2 q G)
    (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hb : h ≫ q = fst _ _ ≫ MfldOp.proj 2)
    (hdisk : ∀ x ∈ (DiskOp.{u} 2).obj (op ⦋0⦌),
      IsEquivalenceEdge_o (Edge.mk' (track h x))) :
    IsGluingClosed fun N : Mfld.{u} 2 =>
      IsEquivalenceEdge_o (Edge.mk' (track h (MfldOp.pt N))) where
  disk _ m e := hdisk _ ((InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun _ => ⟨m, ⟨e⟩⟩)
  sigma X _ e := isEquivalenceEdge_track_pt_of_sigma hF.1 hG.1 h₀ h₁ hb X e
  gluing _ f := isEquivalenceEdge_track_pt_of_collarGluing hF hG h₀ h₁ hb f

/-- The disks detect invertibility on surfaces, when every finitary surface is built from
disks. -/
theorem disksDetectInvertible_two (hbuilt : ∀ M : Mfld.{u} 2, IsBuiltFromDisks.{u} (M : Type u)) :
    DisksDetectInvertible 2 q := fun _ _ _ hF hG h₀ h₁ hb hdisk M =>
  hbuilt M _ (isGluingClosed_isEquivalenceEdge_track hF hG h₀ h₁ hb hdisk) M
    ⟨Homeomorph.refl _⟩

end HomologyTheories

end
