/-
The simplices of pinned members.
-/
import Canon.FusionFieldTheory.Proofs.Extension.TransportLabel

/-!
# Simplices of pinned members

A simplex of pinned members is a pinned simplex of values with a simplex of members over the same
value. Its faces are those of the pins with those of the members, and so are its curves and its
images under maps of labels.

## Main results

* `FusionFieldTheory.Extension.RowMembers.exists_pinsAt`, `pins_ext`: pairs of pins and members.
* `FusionFieldTheory.Extension.RowMembers.fst_pinMap_app`, `snd_pinMap_app`: their faces.
* `FusionFieldTheory.Extension.RowMembers.curve_pinMap`: curves of faces are faces of curves.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (lineIndex)
open FusionFieldTheory.CircleValue (cellMap)

noncomputable section

namespace FusionFieldTheory.Extension.RowMembers

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M} {m : ℕ}
  (D : RowMembers φ m) {a b a' b' n : ℕ}

/-- Pins and members over one value are a pinned member. -/
theorem exists_pinsAt {k : ((pinned (labelCells M m) _⦋a⦌) _⦋b⦌) _⦋n⦌}
    {g : (D.members.obj (Local.Index.mk m (cellIndex a b))) _⦋n⦌}
    (h : imageAt (pinnedι _) k = (D.value.app _).app (op ⦋n⦌) g) :
    ∃ z : (D.Pins a b) _⦋n⦌, (pullback.fst _ _ : D.Pins a b ⟶ _).app (op ⦋n⦌) z = k ∧
      (pullback.snd _ _ : D.Pins a b ⟶ _).app (op ⦋n⦌) z = g := by
  let l : Δ[n] ⟶ D.Pins a b := pullback.lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm g)
    ((SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm h).trans
      (SSet.yonedaEquiv_symm_comp _ _).symm))
  refine ⟨SSet.yonedaEquiv l, ?_, ?_⟩
  · refine SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans ?_)
    rw [Equiv.symm_apply_apply]
    exact pullback.lift_fst _ _ _
  · refine SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans ?_)
    rw [Equiv.symm_apply_apply]
    exact pullback.lift_snd _ _ _

/-- A pinned member is determined by its pins and its member. -/
theorem pins_ext {z z' : (D.Pins a b) _⦋n⦌}
    (h : (pullback.fst _ _ : D.Pins a b ⟶ _).app (op ⦋n⦌) z =
      (pullback.fst _ _ : D.Pins a b ⟶ _).app (op ⦋n⦌) z')
    (h' : (pullback.snd _ _ : D.Pins a b ⟶ _).app (op ⦋n⦌) z =
      (pullback.snd _ _ : D.Pins a b ⟶ _).app (op ⦋n⦌) z') : z = z' := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h]
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h']

/-- The pins of a face are the face of the pins. -/
theorem fst_pinMap_app (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) (z : (D.Pins a b) _⦋n⦌) :
    (pullback.fst _ _ : D.Pins a' b' ⟶ _).app (op ⦋n⦌) ((D.pinMap θ θ').app (op ⦋n⦌) z) =
      rowAt θ' (faceAt θ ((pullback.fst _ _ : D.Pins a b ⟶ _).app (op ⦋n⦌) z)) :=
  congrArg (fun k ↦ k.app (op ⦋n⦌) z) (D.pinMap_fst θ θ')

/-- The member of a face is the face of the member. -/
theorem snd_pinMap_app (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) (z : (D.Pins a b) _⦋n⦌) :
    (pullback.snd _ _ : D.Pins a' b' ⟶ _).app (op ⦋n⦌) ((D.pinMap θ θ').app (op ⦋n⦌) z) =
      (D.members.map (cellMap m θ θ')).app (op ⦋n⦌)
        ((pullback.snd _ _ : D.Pins a b ⟶ _).app (op ⦋n⦌) z) :=
  congrArg (fun k ↦ k.app (op ⦋n⦌) z) (D.pinMap_snd θ θ')

/-- The curves of a face are the cuts of the curves. -/
theorem curve_pinMap (θ : ⦋a'⦌ ⟶ ⦋a⦌) (z : (D.Pins a 0) _⦋n⦌) :
    (D.curve a').app (op ⦋n⦌) ((D.pinMap θ (𝟙 ⦋0⦌)).app (op ⦋n⦌) z) =
      cutsAt θ ((D.curve a).app (op ⦋n⦌) z) :=
  congrArg (fun k ↦ k.app (op ⦋n⦌) z)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D.slice a') (D.pinMap_snd θ (𝟙 ⦋0⦌))).trans
      ((Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·) (D.slice_map θ)).trans
        (Category.assoc _ _ _).symm))))

/-- The rows of pinned members lie over the values of their curves. -/
theorem imageAt_fst (z : (D.Pins a 0) _⦋n⦌) :
    imageAt (pinnedι _) ((pullback.fst _ _ : D.Pins a 0 ⟶ _).app (op ⦋n⦌) z) =
      (curveCells φ m a 0).app (op ⦋n⦌) ((D.curve a).app (op ⦋n⦌) z) :=
  congrArg (fun k ↦ k.app (op ⦋n⦌) z) (D.fst_pinnedι a)

namespace LabelMap

variable {m' : ℕ} {g : @Quiver.Hom SegalGamma _ m m'} {D} {D' : RowMembers φ m'}
  (L : LabelMap g D D')

/-- The pins of an image are the image of the pins. -/
theorem fst_pins_app (z : (D.Pins a b) _⦋n⦌) :
    (pullback.fst _ _ : D'.Pins a b ⟶ _).app (op ⦋n⦌) ((L.pins a b).app (op ⦋n⦌) z) =
      labelPin g ((pullback.fst _ _ : D.Pins a b ⟶ _).app (op ⦋n⦌) z) :=
  congrArg (fun k ↦ k.app (op ⦋n⦌) z) (L.pins_fst a b)

/-- The member of an image is the image of the member. -/
theorem snd_pins_app (z : (D.Pins a b) _⦋n⦌) :
    (pullback.snd _ _ : D'.Pins a b ⟶ _).app (op ⦋n⦌) ((L.pins a b).app (op ⦋n⦌) z) =
      (L.app a b).app (op ⦋n⦌) ((pullback.snd _ _ : D.Pins a b ⟶ _).app (op ⦋n⦌) z) :=
  congrArg (fun k ↦ k.app (op ⦋n⦌) z) (L.pins_snd a b)

/-- The curves of an image are the image of the curves. -/
theorem curve_pins_app (z : (D.Pins a 0) _⦋n⦌) :
    (D'.curve a).app (op ⦋n⦌) ((L.pins a 0).app (op ⦋n⦌) z) =
      labelCut g ((D.curve a).app (op ⦋n⦌) z) :=
  congrArg (fun k ↦ k.app (op ⦋n⦌) z) (L.pins_curve a)

end LabelMap

end FusionFieldTheory.Extension.RowMembers
