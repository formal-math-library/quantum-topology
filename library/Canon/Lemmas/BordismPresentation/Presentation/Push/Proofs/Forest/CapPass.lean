/-
The cap at the head commutes with the passages of older colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BraidSlide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ElbowPrism
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.UnitPrism

/-!
# The cap commutes with passages

Two factors slide past the cap at the head in either order, so the exchange of two factors in front
of a shifted action is carried by the cap to the identity.  The cap thus carries the passage of two
colours behind a further slot to their passage.

## Main results

* `Push.Forest.capSlide_exchange`, `Push.Forest.isCompatible_swapCarries_cap`.
* `Push.Forest.isCompatible_capPass`: the cap at the head commutes with passages.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

/-- A square of identities is the exchange past units between their comparisons. -/
theorem idSides_eq_units {B : Type u} [Bicategory.{w, v} B] {A C : B} (s : A ⟶ A) {I : A ⟶ A}
    (ι : I ≅ 𝟙 A) (q : A ⟶ C) :
    BicatSquare.changeSides ι.symm (Iso.refl (𝟙 C)) (BicatSquare.idSides (s ≫ q)) =
      whiskerLeftIso I (α_ (𝟙 A) s q ≪≫ λ_ (s ≫ q)).symm ≪≫
        BicatSquare.paste
          ((α_ s I (𝟙 A) ≪≫ (whiskerLeftIso s (ρ_ I ≪≫ ι) ≪≫ ρ_ s ≪≫ (λ_ s).symm ≪≫
            whiskerRightIso (ρ_ I ≪≫ ι).symm s) ≪≫ α_ I (𝟙 A) s).symm :
              BicatSquare (s ≫ I) (𝟙 A ≫ s) I (𝟙 A))
          (Iso.symm (BicatSquare.id q) : BicatSquare q q (𝟙 A) (𝟙 C)) ≪≫
        whiskerRightIso (α_ s I q ≪≫ whiskerLeftIso s (whiskerRightIso ι q ≪≫ λ_ q)) (𝟙 C) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso, BicatSquare.idSides, BicatSquare.id]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ι.hom ▷ (s ≫ q) ⊗≫ s ◁ (ι.inv ≫ ι.hom) ▷ q ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (e : a ⟶ unit)

/-- Two factors slide past the cap at the head in either order. -/
theorem capSlide_exchange (X : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (u := tensorHom (𝟙 a) (tensorHom (𝟙 a) (capHead e X)))
        (swapHeadNat (𝟙 a) (𝟙 a) (capHead e X)).symm
        (secondFirst a (capSlide e X) (capSlide e (tensorObj a X))))
      (BicatSquare.comp (secondFirst a (capSlide e X) (capSlide e (tensorObj a X)))
        (capHeadNat e (swapHead a a X)))
      (swapHeadBraid a a a X ≪≫ (α_ _ _ _).symm).hom (exchangePastUnits a a X).hom := by
  have h := (swapElbowSquare_exchange e a a X).paste (swapUnitSquare_exchange a a X)
  simp only [secondFirst, BicatSquare.comp_paste] at h
  have hs : ∀ Y : M, BicatSquare.IsCompatible
      (BicatSquare.paste (swapElbowSquare e a Y) (swapUnitSquare a Y)) (capSlide e Y)
      (compTensorLeft a _ _) (Iso.refl _) :=
    fun Y => BicatSquare.isCompatible_changeEnds _ _ _
  have hT := (isCompatible_compTensorLeft (𝟙 a) (swapElbowSquare e a X)
    (swapUnitSquare a X)).trans ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
      (hs X))
  simp only [tensorIso_refl, Iso.trans_refl] at hT
  exact h.congr (P := compTensorLeftTwice a a _ _) (Q := Iso.refl _)
    ((swapHeadNat_symm_paste a a _ _).comp (hT.comp (hs (tensorObj a X))))
    ((hT.comp (hs (tensorObj a X))).comp (BicatSquare.isCompatible_refl _))

variable {X : M}

/-- The exchange of two factors in front of a shifted action is carried by the cap to the
identity. -/
theorem isCompatible_swapCarries_cap (p : tensorObj a X ⟶ X) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (Iso.symm (capSlide e X) :
            BicatSquare (swapHead a a X) (𝟙 (tensorObj a X)) (tensorHom (𝟙 a) (capHead e X))
              (capHead e (tensorObj a X))))
        (capCarries e (Forest.shift p)))
      (BicatSquare.paste (capCarries e p).shift
        (Iso.symm (capSlide e X) :
          BicatSquare (swapHead a a X) (𝟙 (tensorObj a X)) (tensorHom (𝟙 a) (capHead e X))
            (capHead e (tensorObj a X))))
      (swapCarries p) (Carries.id (Forest.shift p)) := by
  let T₁ : BicatSquare (swapHead a a X ≫ tensorHom (𝟙 a) (𝟙 (tensorObj a X)))
      (𝟙 (tensorObj a (tensorObj a X)) ≫ swapHead a a X)
      (tensorHom (𝟙 a) (𝟙 (tensorObj a X))) (𝟙 (tensorObj a (tensorObj a X))) :=
    (α_ _ _ _ ≪≫ exchangePastUnits a a X ≪≫ α_ _ _ _).symm
  let Sl : ∀ Y : M, BicatSquare (swapHead a a Y) (𝟙 (tensorObj a Y))
      (tensorHom (𝟙 a) (capHead e Y)) (capHead e (tensorObj a Y)) := fun Y => (capSlide e Y).symm
  have h₀ : BicatSquare.IsNatural
      (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (capSlide e X))
        (BicatSquare.comp (capSlide e (tensorObj a X)) (capHeadNat e (swapHead a a X))))
      (BicatSquare.comp
        (BicatSquare.comp (u := tensorHom (𝟙 a) (tensorHom (𝟙 a) (capHead e X)))
          (swapHeadNat (𝟙 a) (𝟙 a) (capHead e X)).symm
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (capSlide e X)))
        (capSlide e (tensorObj a X)))
      (swapPast a X).hom T₁.hom := by
    have k := ((BicatSquare.isNatural_comp_assoc _ _ _).trans (capSlide_exchange e X)).trans
      (BicatSquare.isNatural_comp_assoc _ _ _)
    have k' := BicatSquare.IsNatural.inv_cells (p := α_ _ _ _ ≪≫ (swapHeadBraid a a a X ≪≫
        (α_ _ _ _).symm) ≪≫ α_ _ _ _) (q := α_ _ _ _ ≪≫ exchangePastUnits a a X ≪≫ α_ _ _ _)
      (by simpa only [Iso.trans_hom, Category.assoc] using k)
    convert k' using 1
    · simp [swapPast]
    · rfl
  have c₁ := h₀.isCompatible_paste.flip
  have c₂ := (capSlide_natural e p).flip.symm
  have c := c₁.pasteFaces c₂
  simp only [BicatSquare.comp_symm, Iso.symm_symm_eq] at c
  have hid : (BicatSquare.id (𝟙 a) : BicatSquare (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)).symm =
      BicatSquare.id (𝟙 a) := by ext; simp [unitors_equal]
  simp only [BicatSquare.tensor_symm, hid] at c
  have hν : BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.paste (u := swapHead a a (tensorObj a X))
          (v := 𝟙 (tensorObj a (tensorObj a X))) (capSlide e (tensorObj a X)).symm
          (capHeadNat e (swapHead a a X)).symm)
        (capHeadNat e (tensorHom (𝟙 a) p)).symm)
      (capCarries e (Forest.shift p)) (α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft a _ _))
      (α_ _ _ _ ≪≫ λ_ _) := by
    have hN := (BicatSquare.isNatural_changeSides
      (BicatSquare.comp (capHeadNat e (swapHead a a X)) (capHeadNat e (tensorHom (𝟙 a) p)))
      (compTensorLeft a _ _) (Iso.refl _)).isCompatible_symm
    rw [← capHeadNat_comp, BicatSquare.comp_symm] at hN
    convert (BicatSquare.isCompatible_paste_assoc _ _ _).trans ((hN.pasteLeft _).trans
      (BicatSquare.isCompatible_changeEnds (Iso.refl _) (λ_ _) _)) using 1
    all_goals first
      | rfl
      | (ext; simp)
  have hμ : BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) (capHead e X))
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (Sl X)))
        (BicatSquare.tensor (u' := tensorHom (𝟙 a) p) (v' := p) (f' := capHead e (tensorObj a X))
          (g' := capHead e X) (BicatSquare.id (𝟙 a)) (capHeadNat e p).symm))
      (capCarries e p).shift (α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft a _ _))
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (λ_ p))) := by
    have hT := (isCompatible_compTensorLeft (𝟙 a) (Sl X)
      (Iso.symm (capHeadNat e p) : BicatSquare (tensorHom (𝟙 a) p) p
        (capHead e (tensorObj a X)) (capHead e X))).trans
      ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
        (BicatSquare.isCompatible_changeEnds (Iso.refl _) (λ_ p) _))
    simp only [tensorIso_refl, Iso.trans_refl] at hT
    exact (BicatSquare.isCompatible_paste_assoc _ _ _).trans (hT.pasteLeft _)
  convert (hν.symm.pasteLeft _).trans (c.trans (hμ.pasteRight _)) using 1
  · rfl
  · have hK : compTensorLeft a (𝟙 (tensorObj a X)) p ≪≫ tensorIso (Iso.refl (𝟙 a)) (λ_ p) =
        whiskerRightIso (tensorId a (tensorObj a X)) _ ≪≫ λ_ _ := by
      ext
      simp only [Iso.trans_hom, whiskerRightIso_hom]
      rw [← compTensorLeft_id_comp a p, hom_inv_whiskerRight_assoc]
      rfl
    rw [hK]
    exact (idSides_eq_units (swapHead a a X) (tensorId a (tensorObj a X)) _)

/-- The cap carries a passage behind a further slot to the passage. -/
theorem isCompatible_capPass {p r : tensorObj a X ⟶ X} (P : Carries (Forest.shift p) p r) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (capCarries e r))
        (capCarries e p))
      (BicatSquare.paste (capCarries e p).shift (capCarries e r))
      ((swapCarries p).comp P.shift) P := by
  have hid : (BicatSquare.id (𝟙 a) : BicatSquare (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)).symm =
      BicatSquare.id (𝟙 a) := by ext; simp [unitors_equal]
  have hP : BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (u' := tensorHom (𝟙 a) r) (v' := r)
          (f' := capHead e (tensorObj a X)) (g' := capHead e X) (BicatSquare.id (𝟙 a))
          (capHeadNat e r).symm)
        (capCarries e p))
      (BicatSquare.paste (capCarries e (Forest.shift p))
        (Iso.symm (capHeadNat e r) :
          BicatSquare (tensorHom (𝟙 a) r) r (capHead e (tensorObj a X)) (capHead e X)))
      P.shift P := by
    refine BicatSquare.IsNatural.isCompatible_paste ?_
    have h := (isCompatible_capCarries e P).rotate
    rw [← Iso.symm_hom, ← Iso.symm_hom, BicatSquare.tensor_symm, hid] at h
    exact h
  have h := (isCompatible_carriesComp (isCompatible_swapCarries_cap e p) hP).changeFaces
    ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
      (BicatSquare.isCompatible_changeEnds (Iso.refl _) (λ_ r) _))
    (BicatSquare.isCompatible_changeEnds (Iso.refl _) (λ_ r) _)
  rw [(respects_leftUnitor P).changeSides_eq, tensorIso_refl, BicatSquare.changeSides_refl] at h
  exact h

end BordismPresentation.Push.Forest
