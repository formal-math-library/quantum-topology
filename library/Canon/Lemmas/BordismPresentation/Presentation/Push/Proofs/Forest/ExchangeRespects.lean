/-
The braid relation of exchanges of slots respects shifted actions.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ShiftedWords
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.WordSquares

/-!
# The braid relation respects shifted actions

The braid relation of three slots respects the cells by which exchanges carry shifted actions: on
the words of exchanges this is coherence, past the action it is the naturality of the relation.

## Main results

* `Push.Forest.respects_swapHeadBraid`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}

variable (a X) in
/-- The two sides of the braid relation behind a factor, compared. -/
abbrev braidBehind :
    tensorHom (𝟙 a) (swapHead a a (tensorObj a X)) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead a a X)) ≫
          tensorHom (𝟙 a) (swapHead a a (tensorObj a X)) ≅
      tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead a a X)) ≫
        tensorHom (𝟙 a) (swapHead a a (tensorObj a X)) ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead a a X)) :=
  whiskerLeftIso _ (compTensorLeft a _ _) ≪≫ compTensorLeft a _ _ ≪≫
    tensorIso (Iso.refl _) (swapHeadBraid a a a X) ≪≫
      (whiskerLeftIso _ (compTensorLeft a _ _) ≪≫ compTensorLeft a _ _).symm

/-- The braid relation commutes with the exchanges at the words. -/
theorem isNatural_swapOuter_swapInner (L : List PUnit.{1}) :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapOuter a (nest (fun _ => a) L))
        (BicatSquare.comp (swapInner a (nest (fun _ => a) L))
          (swapOuter a (nest (fun _ => a) L))))
      (BicatSquare.comp (swapInner a (nest (fun _ => a) L))
        (BicatSquare.comp (swapOuter a (nest (fun _ => a) L))
          (swapInner a (nest (fun _ => a) L))))
      (braidBehind a (nest (fun _ => a) L)).hom
      (swapHeadBraid a a a (tensorObj a (nest (fun _ => a) L))).hom := by
  let o : PUnit.{1} := PUnit.unit
  let past : ∀ l : List PUnit.{1}, WordSquare
      (.comp (.swap o o (o :: l)) (.lift o (.swap o o l)))
      (.comp (.swap o o (o :: l)) (.lift o (.swap o o l)))
      (.lift o (.swap o o l)) (.swap o o (o :: l)) :=
    fun l => .trans (.symm (.braid o o o l)) (.symm (.assoc _ _ _))
  let regroup : SwapMove
      (.comp (.comp (.swap o o (o :: o :: L)) (.lift o (.swap o o (o :: L))))
        (.lift o (.lift o (.swap o o L))))
      (.comp (.swap o o (o :: o :: L))
        (.lift o (.comp (.swap o o (o :: L)) (.lift o (.swap o o L))))) :=
    .trans (.assoc _ _ _) (.whiskerLeft _ (.liftComp o _ _))
  let outer := WordSquare.changeEnds regroup regroup
    ((past (o :: L)).paste (.slide o o (.swap o o L)))
  let inner := WordSquare.paste (.symm (.slide o o (.swap o o L))) ((past L).behind o)
  let side : SwapMove
      (.comp (.lift o (.swap o o (o :: L)))
        (.comp (.lift o (.lift o (.swap o o L))) (.lift o (.swap o o (o :: L)))))
      (.comp (.lift o (.lift o (.swap o o L)))
        (.comp (.lift o (.swap o o (o :: L))) (.lift o (.lift o (.swap o o L))))) :=
    .trans (.whiskerLeft _ (.liftComp o _ _)) <| .trans (.liftComp o _ _) <|
      .trans (.lift o (.braid o o o L))
        (.symm (.trans (.whiskerLeft _ (.liftComp o _ _)) (.liftComp o _ _)))
  have h := congrArg Iso.hom (SwapMove.eval_eq (fun _ : PUnit.{1} => a)
    (.trans (.whiskerRight side _) (inner.comp (outer.comp inner)))
    (.trans (outer.comp (inner.comp outer)) (.whiskerLeft _ (.braid o o o (o :: L)))))
  have ho : outer.eval (fun _ : PUnit.{1} => a) = swapOuter a (nest (fun _ => a) L) := rfl
  have hi : inner.eval (fun _ : PUnit.{1} => a) = swapInner a (nest (fun _ => a) L) := by
    change BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) _).symm.symm
      (((past L).behind o).eval (fun _ : PUnit.{1} => a)) = _
    rw [eval_behind]
    rfl
  simp only [SwapMove.eval] at h
  rw [ho, hi] at h
  exact h

/-- The braid relation respects the exchanges of a triply shifted action. -/
theorem respects_swapHeadBraid {q : ℕ} (p : tensorObj a (slots a q) ⟶ slots a q) :
    Respects (swapHeadBraid a a a (slots a q))
      ((swapCarries (Forest.shift p)).comp
        ((swapCarries p).shift.comp (swapCarries (Forest.shift p))))
      ((swapCarries p).shift.comp
        ((swapCarries (Forest.shift p)).comp (swapCarries p).shift)) := by
  have hi : ∀ {x y x' y' : M} {u : x ⟶ y} {v : x' ⟶ y'} {f : x ⟶ x'} {g : y ⟶ y'}
      (S : BicatSquare u v f g),
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) S).symm =
        BicatSquare.tensor (BicatSquare.id (𝟙 a)) S.symm := fun S => by
    rw [BicatSquare.tensor_symm]
    congr 1
    ext
    simp [unitors_equal]
  have hN := (swapHeadBraid_natural (𝟙 a) (𝟙 a) (𝟙 a) p).isNatural_symm
  simp only [BicatSquare.paste_symm, hi] at hN
  have hS := forall_slots (a := a) (P := fun X => BicatSquare.IsNatural
      (BicatSquare.comp (swapOuter a X) (BicatSquare.comp (swapInner a X) (swapOuter a X)))
      (BicatSquare.comp (swapInner a X) (BicatSquare.comp (swapOuter a X) (swapInner a X)))
      (braidBehind a X).hom (swapHeadBraid a a a (tensorObj a X)).hom)
    (fun L => isNatural_swapOuter_swapInner L) q
  have h := hS.paste hN
  rw [BicatSquare.comp_paste, BicatSquare.comp_paste, BicatSquare.comp_paste,
    BicatSquare.comp_paste] at h
  have ho := isCompatible_swapOuter p
  have hi' := isCompatible_swapInner p
  have k := h.congr (ho.comp (hi'.comp ho)) (hi'.comp (ho.comp hi'))
  simp only [Respects, Carries.comp]
  rw [BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides,
    BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides]
  refine k.changeSides ?_ (by simp)
  simp only [braidBehind]
  generalize compTensorLeft a (tensorHom (𝟙 a) (swapHead a a (slots a q)))
    (swapHead a a (tensorObj a (slots a q))) = C₁
  generalize compTensorLeft a (swapHead a a (tensorObj a (slots a q)))
    (tensorHom (𝟙 a) (swapHead a a (slots a q))) = C₂
  generalize compTensorLeft a (swapHead a a (tensorObj a (slots a q))) _ = C₃
  generalize compTensorLeft a (tensorHom (𝟙 a) (swapHead a a (slots a q))) _ = C₄
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id,
    Category.comp_id]

end BordismPresentation.Push.Forest
