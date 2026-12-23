/-
A pair carried past a cap at the head.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.UnitSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairShifted
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ElbowPrism

/-!
# A pair carried past a cap

An inserted pair passes a cap at the head as it is inserted behind the slot of the cap: both layers
of the cap, the elbow and the unit removed, slide back past the two members of the pair.  So the
square of a pair of carried actions at a cap is the square by which the pair passes the cap.

## Main definitions

* `Push.Forest.pullCapSquare`: a cap slid back past two slots.

## Main results

* `Push.Forest.isCompatible_coevBehind_cap`: an inserted pair passes a cap.
* `Push.Forest.isCompatible_pairRunSquare_cap`: so does a pair absorbed by two actions.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}
  (k : unit ⟶ tensorObj a a)

/-- An elbow slid back past two slots. -/
def pullElbowSquare {x y : M} (e : x ⟶ y) (a X : M) :
    BicatSquare (pullPair x a a X) (pullPair y a a X)
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom e (𝟙 X))))
      (tensorHom e (𝟙 (tensorObj a (tensorObj a X)))) :=
  BicatSquare.paste
    (BicatSquare.tensor (BicatSquare.id (𝟙 a))
      (Iso.symm (swapElbowSquare e a X) :
        BicatSquare (swapHead a x X) (swapHead a y X) (tensorHom (𝟙 a) (tensorHom e (𝟙 X)))
          (tensorHom e (𝟙 (tensorObj a X)))))
    (Iso.symm (swapElbowSquare e a (tensorObj a X)) :
      BicatSquare (swapHead a x (tensorObj a X)) (swapHead a y (tensorObj a X))
        (tensorHom (𝟙 a) (tensorHom e (𝟙 (tensorObj a X))))
        (tensorHom e (𝟙 (tensorObj a (tensorObj a X)))))

/-- A removed unit slid back past two slots. -/
def pullUnitSquare (a X : M) :
    BicatSquare (pullPair unit a a X)
      (tensorHom (𝟙 a) (𝟙 (tensorObj a X)) ≫ 𝟙 (tensorObj a (tensorObj a X)))
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (leftUnitor X).hom))
      (leftUnitor (tensorObj a (tensorObj a X))).hom :=
  BicatSquare.paste
    (BicatSquare.tensor (BicatSquare.id (𝟙 a))
      (Iso.symm (swapUnitSquare a X) :
        BicatSquare (swapHead a unit X) (𝟙 (tensorObj a X))
          (tensorHom (𝟙 a) (leftUnitor X).hom) (leftUnitor (tensorObj a X)).hom))
    (Iso.symm (swapUnitSquare a (tensorObj a X)) :
      BicatSquare (swapHead a unit (tensorObj a X)) (𝟙 (tensorObj a (tensorObj a X)))
        (tensorHom (𝟙 a) (leftUnitor (tensorObj a X)).hom)
        (leftUnitor (tensorObj a (tensorObj a X))).hom)

/-- A cap slid back past two slots. -/
def pullCapSquare (e : a ⟶ unit) (X : M) :
    BicatSquare (pullPair a a a X)
      (tensorHom (𝟙 a) (𝟙 (tensorObj a X)) ≫ 𝟙 (tensorObj a (tensorObj a X)))
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (capHead e X))) (capHead e (tensorObj a (tensorObj a X))) :=
  BicatSquare.paste
    (BicatSquare.tensor (BicatSquare.id (𝟙 a))
      (Iso.symm (capSlide e X) :
        BicatSquare (swapHead a a X) (𝟙 (tensorObj a X))
          (tensorHom (𝟙 a) (capHead e X)) (capHead e (tensorObj a X))))
    (Iso.symm (capSlide e (tensorObj a X)) :
      BicatSquare (swapHead a a (tensorObj a X)) (𝟙 (tensorObj a (tensorObj a X)))
        (tensorHom (𝟙 a) (capHead e (tensorObj a X))) (capHead e (tensorObj a (tensorObj a X))))

/-- An identity behind a slot, then an identity, is the identity. -/
abbrev idPair (a X : M) :
    tensorHom (𝟙 a) (𝟙 (tensorObj a X)) ≫ 𝟙 (tensorObj a (tensorObj a X)) ≅
      𝟙 (tensorObj a (tensorObj a X)) :=
  whiskerRightIso (tensorId a (tensorObj a X)) _ ≪≫ λ_ _

/-- An inserted pair passes an elbow in front as it is inserted behind it. -/
theorem isCompatible_coevBehind_elbow {x y : M} (e : x ⟶ y) (X : M) :
    BicatSquare.IsCompatible
      (Iso.symm (elbowExchangeSquare e (coevHead k X)) :
        BicatSquare (tensorHom (𝟙 x) (coevHead k X)) (tensorHom (𝟙 y) (coevHead k X))
          (tensorHom e (𝟙 X)) (tensorHom e (𝟙 (tensorObj a (tensorObj a X)))))
      (BicatSquare.paste (coevHeadNat k (tensorHom e (𝟙 X))) (pullElbowSquare e a X))
      (coevBehind k x X) (coevBehind k y X) := by
  let q := tensorIso (Iso.refl (𝟙 a)) (tensorId a X) ≪≫ tensorId a (tensorObj a X)
  let Q := tensorIso (Iso.refl e) q
  have h := (isCompatible_coevBehind k (𝟙 X) e).changeSides (Iso.refl (tensorHom e (𝟙 X))) Q
  have hT : BicatSquare.changeSides (Iso.refl _) Q
      (BicatSquare.tensor (BicatSquare.id e) (coevHeadNat k (𝟙 X))) =
      (elbowExchangeSquare e (coevHead k X)).symm := by
    rw [coevHeadNat_id, ← BicatSquare.changeSides_refl (BicatSquare.id e),
      BicatSquare.tensor_changeSides,
      BicatSquare.tensor_symm]
    rw [show (BicatSquare.idSides e).symm = BicatSquare.id e from Iso.ext rfl,
      show (BicatSquare.id (coevHead k X)).symm = BicatSquare.idSides (coevHead k X) from
        Iso.ext rfl, BicatSquare.changeSides_changeSides]
    simp only [Q, q, tensorIso_trans_tensorIso, Iso.symm_self_id, Iso.trans_refl,
      tensorIso_refl, BicatSquare.changeSides_refl]
  have hN : BicatSquare.changeSides (Iso.refl _) Q (pullPairNat e (𝟙 X) a a) =
      pullElbowSquare e a X := by
    have hS := ((swapHeadNat_symm_swapElbowSquare_tensor e a a X).comp
      (swapHeadNat_symm_swapElbowSquare_tensorHom e a a X))
    rw [← BicatSquare.paste_symm] at hS
    have h' := (hS.isNatural_symm).changeSides_eq
    refine h'.trans ?_
    rw [pullElbowSquare, BicatSquare.comp_symm, BicatSquare.tensor_symm]
    congr 2
    ext
    simp [unitors_equal]
  have hC : BicatSquare.changeSides (Iso.refl _) Q
      (BicatSquare.paste (coevHeadNat k (tensorHom e (𝟙 X))) (pullPairNat e (𝟙 X) a a)) =
      BicatSquare.paste (coevHeadNat k (tensorHom e (𝟙 X))) (pullElbowSquare e a X) := by
    rw [← hN, ← BicatSquare.paste_changeSides (Iso.refl _) (Iso.refl _) Q,
      BicatSquare.changeSides_refl]
  rwa [hT, hC] at h

/-- An inserted pair passes a removed unit in front as it is inserted behind it. -/
theorem isCompatible_coevBehind_unit (X : M) :
    BicatSquare.IsCompatible
      (Iso.symm (leftUnitorNat (coevHead k X)) :
        BicatSquare (tensorHom (𝟙 unit) (coevHead k X)) (coevHead k X)
          (leftUnitor X).hom (leftUnitor (tensorObj a (tensorObj a X))).hom)
      (BicatSquare.paste (coevHeadNat k (leftUnitor X).hom) (pullUnitSquare a X))
      (coevBehind k unit X) ((ρ_ _).symm ≪≫ whiskerLeftIso _ (idPair a X).symm) := by
  have h := congrArg Iso.hom (CobordismLow.leftUnitorNat_coevHeadNat k X)
  have hs : (pullUnitSquare a X).symm =
      BicatSquare.secondFirst a (swapUnitSquare a X) (swapUnitSquare a (tensorObj a X)) := by
    rw [pullUnitSquare, BicatSquare.paste_symm, BicatSquare.tensor_symm]
    congr 2
    ext
    simp [unitors_equal]
  rw [← hs] at h
  unfold coevBehind BicatSquare.IsCompatible
  generalize pullUnitSquare a X = P, coevHeadSlide k unit X = S,
    coevHeadNat k (leftUnitor X).hom = C, leftUnitorNat (coevHead k X) = N,
    (SymmetricMonoidalBicategoryData.swapPairInverse unit a a X).unit = η at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso, idPair] at h ⊢
  rw [← Iso.eq_inv_comp] at h
  let l := (leftUnitor (tensorObj a (tensorObj a X))).hom
  let G := tensorHom (𝟙 a) (tensorHom (𝟙 a) (leftUnitor X).hom)
  let T := tensorHom (𝟙 a) (𝟙 (tensorObj a X))
  let τ := tensorId a (tensorObj a X)
  let U := tensorHom (𝟙 unit) (coevHead k X)
  let sp := swapPair unit a a X
  calc
    _ = 𝟙 _ ⊗≫ (((leftUnitor X).hom ≫ coevHead k X) ◁ τ.inv ≫ C.hom ▷ T) ⊗≫
          coevHead k (tensorObj unit X) ◁ P.hom ⊗≫ 𝟙 _ := by
      dsimp [l, G, T, τ]; bicategory
    _ = 𝟙 _ ⊗≫ C.hom ⊗≫ (coevHead k (tensorObj unit X) ≫ G) ◁ τ.inv ⊗≫
          coevHead k (tensorObj unit X) ◁ P.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp [l, G, T, τ]; bicategory
    _ = 𝟙 _ ⊗≫ N.inv ⊗≫ U ◁ η.hom ▷ l ⊗≫ U ◁ sp ◁ P.inv ⊗≫ U ◁ sp ◁ G ◁ τ.hom ⊗≫
          (S.hom ▷ G ▷ 𝟙 _ ≫ (coevHead k (tensorObj unit X) ≫ G) ◁ τ.inv) ⊗≫
          coevHead k (tensorObj unit X) ◁ P.hom ⊗≫ 𝟙 _ := by
      rw [h]; dsimp [l, G, T, τ, U, sp]; bicategory
    _ = 𝟙 _ ⊗≫ N.inv ⊗≫ U ◁ η.hom ▷ l ⊗≫ U ◁ sp ◁ P.inv ⊗≫ U ◁ sp ◁ G ◁ (τ.hom ≫ τ.inv) ⊗≫
          (S.hom ▷ (G ≫ T ≫ 𝟙 _) ≫
            coevHead k (tensorObj unit X) ◁ P.hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp [l, G, T, τ, U, sp]; bicategory
    _ = 𝟙 _ ⊗≫ N.inv ⊗≫ U ◁ η.hom ▷ l ⊗≫ U ◁ sp ◁ (P.inv ≫ P.hom) ⊗≫
          S.hom ▷ (pullPair unit a a X ≫ l) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.hom_inv_id]; dsimp [l, G, T, τ, U, sp]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; dsimp [l, G, T, τ, U, sp]; bicategory

/-- The slide past a cap, turned over, is the composite of the slides of its two layers. -/
theorem capSlide_symm (e : a ⟶ unit) (Z : M) :
    (Iso.symm (capSlide e Z) :
      BicatSquare (swapHead a a Z) (𝟙 (tensorObj a Z)) (tensorHom (𝟙 a) (capHead e Z))
        (capHead e (tensorObj a Z))) =
      BicatSquare.changeSides (compTensorLeft a _ _) (Iso.refl _)
        (BicatSquare.comp
          (Iso.symm (swapElbowSquare e a Z) :
            BicatSquare (swapHead a a Z) (swapHead a unit Z)
              (tensorHom (𝟙 a) (tensorHom e (𝟙 Z))) (tensorHom e (𝟙 (tensorObj a Z))))
          (Iso.symm (swapUnitSquare a Z) :
            BicatSquare (swapHead a unit Z) (𝟙 (tensorObj a Z))
              (tensorHom (𝟙 a) (leftUnitor Z).hom) (leftUnitor (tensorObj a Z)).hom)) := by
  ext
  simp [capSlide]

/-- **An inserted pair passes a cap.** -/
theorem isCompatible_coevBehind_cap (e : a ⟶ unit) (X : M) :
    BicatSquare.IsCompatible
      (Iso.symm (capHeadNat e (coevHead k X)) :
        BicatSquare (tensorHom (𝟙 a) (coevHead k X)) (coevHead k X)
          (capHead e X) (capHead e (tensorObj a (tensorObj a X))))
      (BicatSquare.paste (coevHeadNat k (capHead e X)) (pullCapSquare e X))
      (coevBehind k a X) ((ρ_ _).symm ≪≫ whiskerLeftIso _ (idPair a X).symm) := by
  have h := (isCompatible_coevBehind_elbow k e X).comp (isCompatible_coevBehind_unit k X)
  rw [← BicatSquare.paste_symm, ← BicatSquare.comp_paste] at h
  refine Eq.mp ?_ h
  congr 1
  rw [coevHeadNat_comp, pullCapSquare, capSlide_symm, capSlide_symm]
  conv_rhs => rw [id_eq_changeSides a, BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
    BicatSquare.changeSides_changeSides]
  simp only [compTensorLeft]
  rw [BicatSquare.paste_changeSides, BicatSquare.paste_changeSides, BicatSquare.changeSides_refl,
    pullElbowSquare, pullUnitSquare, ← BicatSquare.comp_paste]

/-- A cap passes two actions as it passes the exchanges with the two slots, carrying each. -/
theorem isCompatible_actsBehind_cap (e : a ⟶ unit) (p p' : tensorObj a X ⟶ X) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (pullCapSquare e X)
        (Iso.symm (capHeadNat e (tensorHom (𝟙 a) p' ≫ p)) :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p' ≫ p)) (tensorHom (𝟙 a) p' ≫ p)
            (capHead e (tensorObj a (tensorObj a X))) (capHead e X)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (capCarries e p'))
        (capCarries e p))
      (actsBehind p p') (whiskerRightIso (idPair a X) _ ≪≫ λ_ _) := by
  have hN := (BicatSquare.isNatural_changeSides
    (BicatSquare.comp (capHeadNat e (tensorHom (𝟙 a) p')) (capHeadNat e p))
    (compTensorLeft a _ _) (Iso.refl _)).isCompatible_symm
  rw [← capHeadNat_comp, BicatSquare.comp_symm] at hN
  have hF := IsCompatible.flip (capSlide_natural e p')
  have hc : ∀ r : tensorObj a X ⟶ X, IsCompatible
      (BicatSquare.paste
        (Iso.symm (capSlide e X) :
          BicatSquare (swapHead a a X) (𝟙 (tensorObj a X)) (tensorHom (𝟙 a) (capHead e X))
            (capHead e (tensorObj a X)))
        (Iso.symm (capHeadNat e r) :
          BicatSquare (tensorHom (𝟙 a) r) r (capHead e (tensorObj a X)) (capHead e X)))
      (capCarries e r) (Iso.refl _) (λ_ r) :=
    fun r => BicatSquare.isCompatible_changeEnds _ _ _
  have hT : Iso.symm (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (capHeadNat e p')) =
      BicatSquare.tensor (BicatSquare.id (𝟙 a)) (Iso.symm (capHeadNat e p') :
          BicatSquare (tensorHom (𝟙 a) p') p' (capHead e (tensorObj a X)) (capHead e X)) := by
    rw [BicatSquare.tensor_symm]
    congr 1
    ext
    simp [unitors_equal]
  rw [hT] at hF
  have h := (((isCompatible_paste_assoc _ _ _).trans
    ((((hN.symm.pasteLeft _).trans
      ((isCompatible_paste_assoc _ _ _).symm.trans
        ((hF.symm.pasteRight _).trans (isCompatible_paste_assoc _ _ _)))).pasteLeft
      (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        (Iso.symm (capSlide e X) :
          BicatSquare (swapHead a a X) (𝟙 (tensorObj a X)) (tensorHom (𝟙 a) (capHead e X))
            (capHead e (tensorObj a X))))).trans
      (isCompatible_paste_assoc _ _ _).symm)).trans
    (((isCompatible_compTensorLeft (𝟙 a) _ _).trans
      ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor (hc p'))).paste (hc p)))
  refine Eq.mp ?_ h
  congr 1
  · simp only [actsBehind, tensorIso_refl, Iso.trans_refl]
    ext
    simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom,
      Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc]
  · have hl : compTensorLeft a (𝟙 (tensorObj a X)) p' ≪≫ tensorIso (Iso.refl (𝟙 a)) (λ_ p') =
        whiskerRightIso (tensorId a (tensorObj a X)) _ ≪≫ λ_ _ := by
      ext
      simp only [Iso.trans_hom, whiskerRightIso_hom]
      rw [← compTensorLeft_id_comp a p', hom_inv_whiskerRight_assoc]
      rfl
    rw [hl]
    ext
    dsimp [whiskerLeftIso, whiskerRightIso, idPair]
    bicategory

/-- **The square of a pair of carried actions at a cap** is the square by which the pair passes
the cap. -/
theorem isCompatible_pairRunSquare_cap (e : a ⟶ unit) (p p' : tensorObj a X ⟶ X) :
    BicatSquare.IsCompatible
      (Iso.symm (capHeadNat e (pairRun k p p')) :
        BicatSquare (tensorHom (𝟙 a) (pairRun k p p')) (pairRun k p p') (capHead e X) (capHead e X))
      (pairRunSquare k (capCarries e p) (capCarries e p'))
      (pairBehindShift k p p') (Iso.refl _) := by
  have hN := (BicatSquare.isNatural_changeSides
    (BicatSquare.comp (capHeadNat e (coevHead k X)) (capHeadNat e (tensorHom (𝟙 a) p' ≫ p)))
    (compTensorLeft a _ _) (Iso.refl _)).isCompatible_symm
  rw [← capHeadNat_comp, BicatSquare.comp_symm] at hN
  have h := hN.symm.trans (((isCompatible_coevBehind_cap k e X).pasteRight _).trans
    ((isCompatible_paste_assoc _ _ _).trans ((isCompatible_actsBehind_cap e p p').pasteLeft _)))
  refine Eq.mp ?_ h
  congr 1
  ext
  dsimp [whiskerLeftIso, whiskerRightIso, idPair]
  simp only [Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ coevHead k X ◁ ((tensorId a (tensorObj a X)).inv ≫
          (tensorId a (tensorObj a X)).hom) ▷ (tensorHom (𝟙 a) p' ≫ p) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end BordismPresentation.Push.Forest
