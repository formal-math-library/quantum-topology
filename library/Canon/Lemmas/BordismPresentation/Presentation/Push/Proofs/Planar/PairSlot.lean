/-
Automorphisms of the cup of a pair of one colour respect a colour carried past the pair.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SlotLoop
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.CoevPants

/-!
# Loops of the cup of a pair past a carried colour

A pair of one colour is, through the merge of that colour, the cup of the pair followed by its
action.  A colour carried past the pair is thereby carried past this cup, and the slide of a cup
is natural in automorphisms of it.  So these automorphisms, seen on the slots, respect what is
carried, and their squares at the pair commute with them.  The hypothesis on the merge holds by
`Push.Forest.respects_merge_pass`.

## Main results

* `Push.Forest.respects_slotLoop`: the loop respects a colour carried past the pair.
* `Push.Forest.isNatural_pairSquare_slotLoop`: the loop commutes with the square of the pair.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

open MappingClass

/-- The slide of a cup is natural in automorphisms of the cup. -/
theorem isCompatible_cupSlide_loop {i : unit ⟶ a} (ξ : Aut i) (X : M) :
    IsCompatible (cupSlide i X) (cupSlide i X)
      (tensorIso (Iso.refl (𝟙 a)) (cupLoop i X ξ)) (cupLoop i (tensorObj a X) ξ) := by
  have hc := BicatSquare.isCompatible_changeEnds
    (compTensorLeft a (SymmetricMonoidalBicategoryData.leftUnitor X).inv (tensorHom i (𝟙 X)))
    (Iso.refl _)
    (BicatSquare.paste
      (λ_ _ ≪≫ (leftUnitorInvSwapHead a X).symm :
        BicatSquare (tensorHom (𝟙 a) (SymmetricMonoidalBicategoryData.leftUnitor X).inv)
          (SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a X)).inv
          (𝟙 (tensorObj a X)) (swapHead a unit X))
      (swapElbowSquare i a X))
  have h := hc.symm.trans (((swapElbowSquare_natural (ξ : i ≅ i)).pasteLeft _).trans hc)
  have hn := HomFunctor.compTensorLeft_natural_right a
    (SymmetricMonoidalBicategoryData.leftUnitor X).inv (tensorHom₂ ξ.hom (𝟙 (𝟙 X)))
  have e₁ : (tensorIso (Iso.refl (𝟙 a)) (cupLoop i X ξ) : Iso _ _) =
      (compTensorLeft a _ _).symm ≪≫ whiskerLeftIso
          (tensorHom (𝟙 a) (SymmetricMonoidalBicategoryData.leftUnitor X).inv)
          (tensorIso (Iso.refl (𝟙 a)) (tensorIso ξ (Iso.refl (𝟙 X)))) ≪≫
        compTensorLeft a _ _ := by
    refine Iso.ext ?_
    change tensorHom₂ (𝟙 (𝟙 a)) _ = (compTensorLeft a _ _).inv ≫
      (_ ◁ tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ ξ.hom (𝟙 (𝟙 X))) ≫
        (compTensorLeft a _ _).hom)
    rw [hn, Iso.inv_hom_id_assoc]
    rfl
  have e₂ : (cupLoop i (tensorObj a X) ξ : Iso _ _) = (Iso.refl _).symm ≪≫ whiskerLeftIso
      (SymmetricMonoidalBicategoryData.leftUnitor (tensorObj a X)).inv
      (tensorIso ξ (Iso.refl (𝟙 (tensorObj a X)))) ≪≫ Iso.refl _ := by
    ext
    simp [cupLoop]
    rfl
  rw [e₁, e₂]
  exact h

/-- An automorphism of a cup respects what the cup carries. -/
theorem respects_cupLoop {i : unit ⟶ a} (ξ : Aut i) {X : M} (p : tensorObj a X ⟶ X) :
    Respects (cupLoop i X ξ) (cupCarries i p) (cupCarries i p) := by
  have h := (isCompatible_cupSlide_loop ξ X).isNatural_symm.paste (cupHeadNat_cell ξ.hom p)
  have k := h.congr (BicatSquare.isCompatible_changeEnds (λ_ p) (Iso.refl (Forest.shift p)) _)
    (BicatSquare.isCompatible_changeEnds (λ_ p) (Iso.refl (Forest.shift p)) _)
  exact k

variable {m : tensorObj a a ⟶ a}

/-- **An automorphism of the cup of a pair of one colour respects carrying a colour past the
pair**, when the merge of that colour respects the passages of the carried one past it. -/
theorem respects_slotLoop
    (α : tensorHom m (𝟙 a) ≫ m ≅
      (SymmetricMonoidalBicategoryData.associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
    (β : m ≅ braiding a a ≫ m) (k : unit ⟶ tensorObj a a) {q : ℕ} {x c : Fin q}
    (hM : Respects (merge m α q c) ((pass m α β q x c).shift.comp (pass m α β q x c))
      ((pantsCarries m (act m q x)).comp (pass m α β q x c)))
    (ξ : Aut (k ≫ m)) :
    Respects (slotLoop α k c ξ) (pairCarries m α β k c c x) (pairCarries m α β k c c x) := by
  rw [pairCarries_eq α β k c c x, pairCarriesOf]
  have hL := ((hM.whiskerLeft (pairShiftCarries k (act m q x))).trans
    (respects_assoc (pairShiftCarries k (act m q x)) (pantsCarries m (act m q x))
      (pass m α β q x c)).symm).trans
    ((respects_coevPants k m (act m q x)).whiskerRight (pass m α β q x c))
  have e : (slotLoop α k c ξ : Iso _ _) = loopPadded m α k c ≪≫
      whiskerRightIso (cupLoop (k ≫ m) (slots a q) ξ) (act m q c) ≪≫
        (loopPadded m α k c).symm := by
    ext
    simp [slotLoop]
    rfl
  rw [e, loopPadded, ← Iso.trans_assoc (whiskerLeftIso _ (merge m α q c))]
  exact hL.trans
    (((respects_cupLoop ξ (act m q x)).whiskerRight (pass m α β q x c)).trans hL.symm)

/-- A cell respecting a carried colour commutes with the square of its pair. -/
theorem isNatural_pairSquare (k : unit ⟶ tensorObj a a) {q q' : ℕ} {c : Fin q} {c' : Fin q'}
    {F F' : slots a q ⟶ slots a q'} {φ : F ≅ F'} {e : Carries (act m q c) (act m q' c') F}
    {e' : Carries (act m q c) (act m q' c') F'} (h : Respects φ e e') :
    BicatSquare.IsNatural (pairSquare k e e) (pairSquare k e' e') φ.hom φ.hom :=
  (coevHeadNat_natural _ φ.hom).paste (((isNatural_id (𝟙 (𝟙 a))).tensor h).paste h)

/-- **An automorphism of the cup of a pair of one colour commutes with the square of the pair**
of the colour carried past the pair. -/
theorem isNatural_pairSquare_slotLoop
    (α : tensorHom m (𝟙 a) ≫ m ≅
      (SymmetricMonoidalBicategoryData.associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
    (β : m ≅ braiding a a ≫ m) (k : unit ⟶ tensorObj a a) {q : ℕ} {x c : Fin q}
    (hM : Respects (merge m α q c) ((pass m α β q x c).shift.comp (pass m α β q x c))
      ((pantsCarries m (act m q x)).comp (pass m α β q x c)))
    (ξ : Aut (k ≫ m)) :
    BicatSquare.IsNatural
      (pairSquare k (pairCarries m α β k c c x) (pairCarries m α β k c c x))
      (pairSquare k (pairCarries m α β k c c x) (pairCarries m α β k c c x))
      (slotLoop α k c ξ).hom (slotLoop α k c ξ).hom :=
  isNatural_pairSquare k (respects_slotLoop α β k hM ξ)

end BordismPresentation.Push.Forest
