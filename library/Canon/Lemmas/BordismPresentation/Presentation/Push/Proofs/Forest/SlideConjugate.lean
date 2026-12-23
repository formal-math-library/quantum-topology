/-
Pants moved past two slots respect the braid relation.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SlideBraid
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SlideInverse

/-!
# Pants moved past two slots

Carrying cells which cancel compose to cancelling ones, and conjugating by such cells keeps a
respected cell respected.  So the cells which move pants past two slots respect the exchange of
these as the cells which move them back do.

## Main results

* `Push.Forest.Respects.comp_cancel`, `Push.Forest.Respects.conjugate`.
* `Push.Forest.respects_pantsSwap_braid`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y Z : M}
  {p : tensorObj a X ⟶ X} {r : tensorObj a Y ⟶ Y} {t : tensorObj a Z ⟶ Z} {F : X ⟶ Y}
  {F' : Y ⟶ X} {G : Y ⟶ Z} {G' : Z ⟶ Y}

/-- The cancellation of two composites of cancelling 1-morphisms. -/
abbrev cancelComp (ι : F ≫ F' ≅ 𝟙 X) (κ : G ≫ G' ≅ 𝟙 Y) : (F ≫ G) ≫ G' ≫ F' ≅ 𝟙 X :=
  α_ _ _ _ ≪≫ whiskerLeftIso F ((α_ _ _ _).symm ≪≫ whiskerRightIso κ F' ≪≫ λ_ _) ≪≫ ι

/-- Composites of cancelling carrying cells cancel. -/
theorem Respects.comp_cancel {e : Carries p r F} {e' : Carries r p F'} {f : Carries r t G}
    {f' : Carries t r G'} {ι : F ≫ F' ≅ 𝟙 X} {κ : G ≫ G' ≅ 𝟙 Y}
    (h : Respects ι (e.comp e') (Carries.id p)) (h' : Respects κ (f.comp f') (Carries.id r)) :
    Respects (cancelComp ι κ) ((e.comp f).comp (f'.comp e')) (Carries.id p) :=
  (respects_assoc e f _).trans
    ((((respects_assoc f f' e').symm.trans
      ((h'.whiskerRight e').trans (respects_leftUnitor e'))).whiskerLeft e).trans h)

variable {f : X ⟶ X} {g : Y ⟶ Y}

/-- A cell passing from one end to the other of a 1-morphism, conjugated by its inverse. -/
abbrev conjugatedCell (ι : F ≫ F' ≅ 𝟙 X) (κ : F' ≫ F ≅ 𝟙 Y) (φ : g ≫ F' ≅ F' ≫ f) :
    F ≫ g ≅ f ≫ F :=
  whiskerLeftIso F ((ρ_ _).symm ≪≫ whiskerLeftIso g κ.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso φ F ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ι _ ≪≫ λ_ _

/-- A respected cell conjugated by cancelling carrying cells is respected. -/
theorem Respects.conjugate {e : Carries p r F} {e' : Carries r p F'} {u : Carries p p f}
    {v : Carries r r g} {ι : F ≫ F' ≅ 𝟙 X} {κ : F' ≫ F ≅ 𝟙 Y} {φ : g ≫ F' ≅ F' ≫ f}
    (h : Respects ι (e.comp e') (Carries.id p)) (h' : Respects κ (e'.comp e) (Carries.id r))
    (hφ : Respects φ (v.comp e') (e'.comp u)) :
    Respects (conjugatedCell ι κ φ) (e.comp v) (u.comp e) :=
  (((respects_rightUnitor v).symm.trans ((h'.symm.whiskerLeft v).trans
    ((respects_assoc v e' e).symm.trans
      ((hφ.whiskerRight e).trans (respects_assoc e' u e))))).whiskerLeft e).trans
    ((respects_assoc e e' (u.comp e)).symm.trans
      ((h.whiskerRight (u.comp e)).trans (respects_leftUnitor (u.comp e))))

/-- On words of exchanges the conjugated braid relation is the braid relation. -/
theorem conjugatedCell_braid (L : List PUnit.{1}) :
    conjugatedCell
        (cancelComp (swapHeadInvolution a a (tensorObj a (nest (fun _ => a) L)))
          (cancelTensorLeft a (swapHeadInvolution a a (nest (fun _ => a) L))))
        (cancelComp (cancelTensorLeft a (swapHeadInvolution a a (nest (fun _ => a) L)))
          (swapHeadInvolution a a (tensorObj a (nest (fun _ => a) L))))
        (swapHeadBraid a a a (nest (fun _ => a) L) ≪≫ (α_ _ _ _).symm) =
      α_ _ _ _ ≪≫ swapHeadBraid a a a (nest (fun _ => a) L) := by
  let o : PUnit.{1} := PUnit.unit
  let B : SwapMove
      (.comp (.swap o o (o :: L)) (.comp (.lift o (.swap o o L)) (.swap o o (o :: L))))
      (.comp (.lift o (.swap o o L)) (.comp (.swap o o (o :: L)) (.lift o (.swap o o L)))) :=
    .braid o o o L
  let I : SwapMove (.comp (.swap o o (o :: L)) (.swap o o (o :: L))) (.id _) :=
    .involution o o (o :: L)
  let J : SwapMove (.comp (.lift o (.swap o o L)) (.lift o (.swap o o L))) (.id _) :=
    .trans (.liftComp o _ _) (.trans (.lift o (.involution o o L)) (.liftId o _))
  let ι : SwapMove
      (.comp (.comp (.swap o o (o :: L)) (.lift o (.swap o o L)))
        (.comp (.lift o (.swap o o L)) (.swap o o (o :: L)))) (.id _) :=
    .trans (.assoc _ _ _) (.trans (.whiskerLeft _
      (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight J _) (.leftUnit _)))) I)
  let κ : SwapMove
      (.comp (.comp (.lift o (.swap o o L)) (.swap o o (o :: L)))
        (.comp (.swap o o (o :: L)) (.lift o (.swap o o L)))) (.id _) :=
    .trans (.assoc _ _ _) (.trans (.whiskerLeft _
      (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight I _) (.leftUnit _)))) J)
  exact SwapMove.eval_eq (fun _ : PUnit.{1} => a)
    (.trans (.whiskerLeft _ (.trans (.symm (.rightUnit _)) (.trans (.whiskerLeft _ (.symm κ))
      (.trans (.symm (.assoc _ _ _))
        (.trans (.whiskerRight (.trans B (.symm (.assoc _ _ _))) _) (.assoc _ _ _))))))
      (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight ι _) (.leftUnit _))))
    (.trans (.assoc _ _ _) B)

variable (m : tensorObj a a ⟶ a)

/-- Moving pants past two slots commutes with their exchange. -/
theorem respects_pantsSwap_braid (q : ℕ) :
    Respects (α_ _ _ _ ≪≫ swapHeadBraid a a a (slots a q))
      (((pantsSwap m (slots a (q + 1))).comp (pantsSwap m (slots a q)).shift).comp
        (swapCarries (pantsHead m (slots a q))))
      (Carries.comp (pantsHeadNat m (swapHead a a (slots a q)))
        ((pantsSwap m (slots a (q + 1))).comp (pantsSwap m (slots a q)).shift)) := by
  have h := (respects_pantsSwap_pantsSwapBack m (slots a (q + 1))).comp_cancel
    (respects_pantsSwap_pantsSwapBack m (slots a q)).shift_cancel
  have h' := (respects_pantsSwapBack_pantsSwap m (slots a q)).shift_cancel.comp_cancel
    (respects_pantsSwapBack_pantsSwap m (slots a (q + 1)))
  have k := h.conjugate h' ((respects_pantsSwapBack_braid m q).trans
    (respects_assoc (pantsSwapBack m (slots a q)).shift (pantsSwapBack m (slots a (q + 1)))
      (pantsHeadNat m (swapHead a a (slots a q)))).symm)
  rw [forall_slots (a := a) (P := fun X => conjugatedCell
      (cancelComp (swapHeadInvolution a a (tensorObj a X))
        (cancelTensorLeft a (swapHeadInvolution a a X)))
      (cancelComp (cancelTensorLeft a (swapHeadInvolution a a X))
        (swapHeadInvolution a a (tensorObj a X)))
      (swapHeadBraid a a a X ≪≫ (α_ _ _ _).symm) = α_ _ _ _ ≪≫ swapHeadBraid a a a X)
    (fun L => conjugatedCell_braid L) q] at k
  exact k

end BordismPresentation.Push.Forest
