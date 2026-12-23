/-
The slide past the pants is natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Heads
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SwapNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Laws

/-!
# Pants respect shifted actions

The square by which the pants at the head commute with a 1-morphism behind them respects doubly
shifted actions: the slide past the pants is natural in what follows them, and the square of the
pants commutes with squares.

## Main results

* `Push.Forest.pantsSlide_natural`, `Push.Forest.isCompatible_pantsHeadNat_squares`.
* `Push.Forest.respects_pantsHeadNat`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}
  (m : tensorObj a a ⟶ a) (F : X ⟶ Y)

/-- The slide past the pants as a pasting of the exchange with their factors, an associator and
the square of the exchange. -/
theorem pantsSlide_eq :
    pantsSlide m X =
      whiskerRightIso (blockExchange a a a X) _ ≪⊗≫
        whiskerLeftIso (tensorHom (𝟙 a) (associator a a X).inv ≫ swapHead a (tensorObj a a) X)
          (whiskerRightIso (associator a a (tensorObj a X)).unit.symm
            (tensorHom m (𝟙 (tensorObj a X)))) ≪⊗≫
        whiskerLeftIso (tensorHom (𝟙 a) (associator a a X).inv)
          (whiskerLeftIso _ (tensorIso (Iso.refl m) (tensorId a X).symm) ≪≫
            (swapHeadNat (𝟙 a) m (𝟙 X)).symm) ≪⊗≫
        whiskerRightIso (compTensorLeft a (associator a a X).inv (tensorHom m (𝟙 X)))
          (swapHead a a X) := by
  ext
  simp only [pantsSlide, swapPairSquare, swapElbowSquare]
  generalize blockExchange a a a X = B
  generalize swapHeadNat (𝟙 a) m (𝟙 X) = N
  generalize tensorIso (Iso.refl m) (tensorId a X).symm = T
  generalize compTensorLeft a (associator a a X).inv (tensorHom m (𝟙 X)) = C
  generalize (associator a a (tensorObj a X)).unit = U
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The slide past the pants is natural in what follows them. -/
theorem pantsSlide_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapPairNat a F) (pantsHeadNat m (tensorHom (𝟙 a) F)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsHeadNat m F))
        (swapHeadNat (𝟙 a) (𝟙 a) F))
      (pantsSlide m X) (pantsSlide m Y) := by
  rw [pantsSlide_eq, pantsSlide_eq]
  dsimp only [swapPairNat, pantsHeadNat, bicategoricalIsoComp, bicategoricalIso,
    WeakInverse.ofEquivalence, WeakInverse.tensorLeft]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso, left_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_compTensorLeft _ _ _
      | exact blockExchange_natural _ _ _ _
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact (isCompatible_tensor_id _ _).symm
      | exact (isCompatible_associator_unit _ _ _).symm
      | apply IsCompatible.tensor
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact (isCompatible_swapHeadNat_squares _ _ _).symm

section Squares

variable {b b' c c' d d' : M} {u : c ⟶ d} {v : c' ⟶ d'} {f : c ⟶ c'} {g : d ⟶ d'}

/-- The squares of the inverse associator commute with squares in the three variables. -/
theorem isCompatible_associatorInvNat_squares {e e' x x' y y' z z' : M} {u₂ : e ⟶ x}
    {v₂ : e' ⟶ x'} {f₂ : e ⟶ e'} {g₂ : x ⟶ x'} {u₃ : y ⟶ z} {v₃ : y' ⟶ z'} {f₃ : y ⟶ y'}
    {g₃ : z ⟶ z'} (s : BicatSquare u v f g) (t : BicatSquare u₂ v₂ f₂ g₂)
    (r : BicatSquare u₃ v₃ f₃ g₃) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor s (BicatSquare.tensor t r))
        (associatorInvNat g g₂ g₃))
      (BicatSquare.paste (associatorInvNat f f₂ f₃)
        (BicatSquare.tensor (BicatSquare.tensor s t) r))
      (associatorInvNat u u₂ u₃) (associatorInvNat v v₂ v₃) := by
  apply IsNatural.isCompatible_paste
  have h := associatorInvNat_natural s.hom t.hom r.hom
  rw [SwapWord.associatorInvNat_comp, SwapWord.associatorInvNat_comp] at h
  convert (isNatural_changeSides _ _ _).trans
    (h.trans (isNatural_changeSides _ _ _).inv_cells) using 1
  all_goals
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.refl_hom, Iso.refl_inv]
    erw [← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _),
      ← reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _)]
    simp

/-- The square of the pants at the head commutes with squares behind them. -/
theorem isCompatible_pantsHeadNat_squares (s : BicatSquare u v f g) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s)) (pantsHeadNat m g))
      (BicatSquare.paste (pantsHeadNat m f) (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s))
      (pantsHeadNat m u) (pantsHeadNat m v) := by
  let S : BicatSquare m m (tensorHom (𝟙 a) (𝟙 a)) (𝟙 a) :=
    whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm
  have hS : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.id (𝟙 a))) S)
      (BicatSquare.paste S (BicatSquare.id (𝟙 a))) S S := by
    have k := isCompatible_tensor_id (𝟙 a) (𝟙 a)
    simp only [IsCompatible, S] at k ⊢
    generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.id (𝟙 a)) = I at k ⊢
    generalize tensorId a a = J at k ⊢
    have hI : I.hom = (tensorHom (𝟙 a) (𝟙 a) ◁ J.hom ≫ (ρ_ _).hom ≫ (λ_ _).inv) ≫
        J.inv ▷ tensorHom (𝟙 a) (𝟙 a) := by
      rw [← cancel_mono (J.hom ▷ tensorHom (𝟙 a) (𝟙 a)), ← k]
      simp
    dsimp [whiskerLeftIso, whiskerRightIso]
    rw [hI]
    symm
    calc
      _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) (𝟙 a) ◁ J.hom ▷ m ⊗≫
            (J.inv ▷ (tensorHom (𝟙 a) (𝟙 a) ≫ m) ≫
              tensorHom (𝟙 a) (𝟙 a) ◁ J.hom ▷ m) ⊗≫ J.hom ▷ m ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) (𝟙 a) ◁ J.hom ▷ m ⊗≫
            J.hom ▷ m ⊗≫ (J.inv ≫ J.hom) ▷ m ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have hu : IsCompatible (BicatSquare.paste s (BicatSquare.id g))
      (BicatSquare.paste (BicatSquare.id f) s) (BicatSquare.id u) (BicatSquare.id v) := by
    simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  have hT := (isCompatible_tensor_paste _ _ _ _).symm.trans
    ((hS.tensor hu).trans (isCompatible_tensor_paste _ _ _ _))
  have hA := isCompatible_associatorInvNat_squares (BicatSquare.id (𝟙 a)) (BicatSquare.id (𝟙 a)) s
  exact (isCompatible_paste_assoc _ _ _).symm.trans ((hA.pasteRight _).trans
    ((isCompatible_paste_assoc _ _ _).trans ((hT.pasteLeft _).trans
      (isCompatible_paste_assoc _ _ _).symm)))

end Squares

section Respects

variable {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y}

/-- The slide past the pants commutes with squares of exchanges, naturally. -/
theorem isNatural_pantsSlide :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapPairNat a F)
        (Iso.symm (pantsSlide m Y) :
          BicatSquare (swapPair a a a Y) (swapHead a a Y) (tensorHom (𝟙 a) (pantsHead m Y))
            (pantsHead m (tensorObj a Y))))
      (BicatSquare.comp
        (Iso.symm (pantsSlide m X) :
          BicatSquare (swapPair a a a X) (swapHead a a X) (tensorHom (𝟙 a) (pantsHead m X))
            (pantsHead m (tensorObj a X)))
        (swapHeadNat (𝟙 a) (𝟙 a) F))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsHeadNat m F)).hom
      (pantsHeadNat m (tensorHom (𝟙 a) F)).hom := by
  have k := (pantsSlide_natural m F).symm.flip.isNatural_symm
  convert k using 1 <;> (ext; simp)

/-- The square of the pants commutes with a carried square, naturally. -/
theorem isNatural_pantsHeadNat (e : Carries p p' F) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e))
        (Iso.symm (pantsHeadNat m p') :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p')) (tensorHom (𝟙 a) p')
            (pantsHead m (tensorObj a Y)) (pantsHead m Y)))
      (BicatSquare.comp
        (Iso.symm (pantsHeadNat m p) :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) (tensorHom (𝟙 a) p)
            (pantsHead m (tensorObj a X)) (pantsHead m X))
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e))
      (pantsHeadNat m (tensorHom (𝟙 a) F)).hom (pantsHeadNat m F).hom := by
  have k := (isCompatible_pantsHeadNat_squares m e).symm.flip.isNatural_symm
  convert k using 1 <;> (ext; simp)

/-- The square of the pants respects the shifted actions. -/
theorem respects_pantsHeadNat (e : Carries p p' F) :
    Respects
      (show tensorHom (𝟙 a) (tensorHom (𝟙 a) F) ≫ pantsHead m Y ≅
          pantsHead m X ≫ tensorHom (𝟙 a) F from
        pantsHeadNat m F)
      (e.shift.shift.comp (pantsCarries m p')) ((pantsCarries m p).comp e.shift) := by
  have h := (isNatural_pantsSlide m F).paste (isNatural_pantsHeadNat m F e)
  rw [BicatSquare.comp_paste, BicatSquare.comp_paste] at h
  have k := h.congr
    ((isCompatible_shiftTwice e).comp (BicatSquare.isCompatible_changeEnds _ _ _))
    ((BicatSquare.isCompatible_changeEnds _ _ _).comp (isCompatible_refl _))
  refine k.changeSides ?_ (by simp)
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Iso.symm_hom, Category.assoc]
  erw [← HomFunctor.tensorHom₂_comp]
  simp [unitors_equal]
  erw [← HomFunctor.tensorHom₂_comp]
  simp

end Respects

end BordismPresentation.Push.Forest
