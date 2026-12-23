/-
The twist by all pieces and homogeneous maps.
-/
import Canon.Bridge.Proofs.BarNatan.Twist
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Basic

/-!
# The twist by all pieces commutes with homogeneous maps

If every point is labelled, the twist at a state is its sign times the flip of all circles, so it
commutes with a cobordism up to a sign given by the degree alone.  A homogeneous chain map thus
commutes with it up to one sign.

## Main results

* `Canon.LinkHomology.comp_twistHom_true`: homogeneous maps commute with the twist by all pieces.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open _root_.Canon.BarNatan UnorientedVirtualTangleDiagram
open _root_.BarNatan (flipCircles ofCobordism_comp_flipCircles_univ)

variable {D D' : LinkDiagram} (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

/-- Every point may be labelled. -/
theorem isPieceLabelling_true (D : LinkDiagram) : D.IsPieceLabelling fun _ => true :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- With every point labelled every circle is. -/
theorem twistCircles_true (B : Finset (Fin D.numCrossings)) :
    twistCircles hD (fun _ => true) B = Finset.univ := by
  refine Finset.eq_univ_of_forall fun C => ?_
  obtain ⟨p, rfl⟩ := closedCircleOf_surjective hD C
  exact (mem_twistCircles hD (isPieceLabelling_true D) p).2 rfl

/-- With every point labelled the excess is the number of crossings and circles. -/
theorem excess_true (B : Finset (Fin D.numCrossings)) :
    excess hD (fun _ => true) B =
      (B.card : ℤ) + Fintype.card (stateSmoothing hD B).Circle := by
  simp [excess, twistCircles_true]

/-- Homogeneous entries commute with the twists by all pieces. -/
theorem commutesWithTwist_true {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)} {d : ℤ} {x : StateHom ℤ hD hD' B B'}
    (hx : x ∈ UndottedCob.homDegree ℤ d _ _) :
    CommutesWithTwist hD hD' ((((d + B'.card - B.card) + excess hD (fun _ => true) ∅ -
      excess hD' (fun _ => true) ∅) / 2).negOnePow : ℤ) (fun _ => true) (fun _ => true) x := by
  refine Submodule.span_induction ?_ commutesWithTwist_zero
    (fun a b _ _ ha hb => CommutesWithTwist.add ha hb)
    (fun c a _ ha => (int_smul_eq_zsmul _ c a).symm ▸ CommutesWithTwist.zsmul ha c) hx
  rintro _ ⟨f, hf, rfl, rfl⟩
  obtain ⟨he, h⟩ := ofCobordism_comp_flipCircles_univ f hf
  have hS := even_excess_sub hD (isPieceLabelling_true D) B
  have hT := even_excess_sub hD' (isPieceLabelling_true D') B'
  simp only [CommutesWithTwist, twistEntry, twistCircles_true, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, smul_smul]
  refine (congrArg (_ • ·) h).trans ((smul_smul _ _ _).trans ?_)
  congr 1
  simp only [twistSign, excess_true, ← Units.val_mul, ← Int.negOnePow_add] at hS hT ⊢
  refine congrArg Units.val ?_
  rw [Int.negOnePow_eq_iff]
  rw [Int.even_iff] at he hS hT ⊢
  omega

/-- **Homogeneous maps commute with the twist by all pieces**, up to one sign. -/
theorem comp_twistHom_true {d : ℤ}
    (φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket ℤ hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket ℤ hD')
    (hφ : IsHomogeneousMap d φ) :
    ∃ σ : ℤˣ, φ ≫ twistHom hD' _ (isPieceLabelling_true D') =
      (σ : ℤ) • (twistHom hD _ (isPieceLabelling_true D) ≫ φ) := by
  refine ⟨((((d + (VirtualTangleDiagram.ofLinkDiagram D').numNegative -
    (VirtualTangleDiagram.ofLinkDiagram D).numNegative) + excess hD (fun _ => true) ∅ -
      excess hD' (fun _ => true) ∅) / 2).negOnePow), ?_⟩
  refine comp_twistHom_of_entries hD hD' _ _ φ _ fun r B B' => ?_
  have h := commutesWithTwist_true hD hD' (B := layerState B) (B' := layerState B')
    (x := chainEntry ℤ hD hD' φ r B B') (hφ r B B')
  have hB := B.2
  have hB' := B'.2
  have e : d + (layerState B').card - (layerState B).card =
      d + (VirtualTangleDiagram.ofLinkDiagram D').numNegative -
        (VirtualTangleDiagram.ofLinkDiagram D).numNegative := by
    change (B.1.card : ℤ) - _ = r at hB
    change (B'.1.card : ℤ) - _ = r at hB'
    change d + (B'.1.card : ℤ) - (B.1.card : ℤ) = _
    linarith
  rwa [e] at h

end Canon.LinkHomology

end
