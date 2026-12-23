import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ProductSlide
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.UnitSlide
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Exchange

/-!
# The interchange of a removal and an insertion through slides

A pair removed and another pair inserted change places by sliding both letters of the inserted one
behind the removed one and back. The removal has three layers: its bracketing, its 1-morphism and
the left unitor.

## Main results

* `CobordismLow.exists_evHeadNat_coevHead`: the interchange of a removal and an insertion through
  slides.
-/

namespace CobordismLow

open CategoryTheory Bicategory CategoryTheory.Prod Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.BicatSquare

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- The layer of a 1-morphism to the unit past a pair. -/
abbrev elbowPassSquare (e : tensorObj a b ⟶ unit) (z : M) :
    BicatSquare (swapPair (tensorObj a b) a b z) (swapPair unit a b z)
      (tensorHom e (𝟙 (tensorObj a (tensorObj b z))))
      (tensorHom (𝟙 a) (tensorHom (𝟙 b) (tensorHom e (𝟙 z)))) :=
  BicatSquare.changeSides
    (tensorIso (Iso.refl e)
      (tensorIso (Iso.refl _) (tensorId b z) ≪≫ tensorId a (tensorObj b z))) (Iso.refl _)
    (swapPairNat e (𝟙 z) a b)

/-- A slide natural along an edge, solved for the interchange. -/
theorem eq_of_slide_natural {B : Type u} [Bicategory.{w, v} B] {p q r s : B} {F : p ⟶ q}
    {S' : q ⟶ r} {S : p ⟶ s} {F' : s ⟶ r} {t₀ : q ⟶ r}
    (P : BicatSquare S S' F F') {cp : p ⟶ s} (X : S ≅ cp) (Y : S' ≅ t₀)
    (C : BicatSquare cp t₀ F F') (h : IsCompatible P C X Y) :
    C = whiskerLeftIso F Y.symm ≪≫ P ≪≫ whiskerRightIso X F' := by
  ext
  simp only [IsCompatible] at h
  simp [← h]

/-- An interchange at the head, seen along an elbow through the slides. -/
theorem coevHeadNat_elbow (e : tensorObj a b ⟶ unit) (d : unit ⟶ tensorObj a b) (z : M) :
    coevHeadNat d (tensorHom e (𝟙 z)) =
      whiskerLeftIso _ (coevHeadSlide d unit z).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (elbowExchangeSquare e (coevHead d z)).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (elbowPassSquare e z) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (coevHeadSlide d (tensorObj a b) z) _ := by
  let q := tensorIso (Iso.refl (𝟙 a)) (tensorId b z) ≪≫ tensorId a (tensorObj b z)
  have hT : BicatSquare.tensor (BicatSquare.id e) (coevHeadNat d (𝟙 z)) =
      BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl e) q).symm
        (elbowExchangeSquare e (coevHead d z)).symm := by
    rw [coevHeadNat_id, ← BicatSquare.changeSides_refl (BicatSquare.id e),
      BicatSquare.tensor_changeSides,
      BicatSquare.tensor_symm]
    rw [show (BicatSquare.idSides e).symm = BicatSquare.id e from Iso.ext rfl,
      show (BicatSquare.id (coevHead d z)).symm = BicatSquare.idSides (coevHead d z) from
        Iso.ext rfl]
    congr 1
    ext; exact HomFunctor.tensorHom₂_id _ _
  refine (eq_of_slide_natural _ _ _ _ (coevHeadSlide_natural d e (𝟙 z))).trans ?_
  rw [hT]
  simp only [elbowPassSquare, swapPairNat]
  generalize coevHeadSlide d unit z = Su, coevHeadSlide d (tensorObj a b) z = Sp,
    elbowExchangeSquare e (coevHead d z) = EE
  generalize BicatSquare.paste (swapHeadNat e (𝟙 a) (tensorHom (𝟙 b) (𝟙 z))) _ = N
  generalize tensorIso (Iso.refl e) q = p
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The pass of an elbow past a pair, undone by the pass the other way. -/
theorem elbowPass_pull (e : tensorObj a b ⟶ unit) (z : M) :
    (ρ_ _).symm ≪≫ whiskerLeftIso _ (swapPairInverse unit a b z).unit ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (elbowPassSquare e z) _ ≪≫ α_ _ _ _ =
      (λ_ _).symm ≪≫
        whiskerRightIso (swapPairInverse (tensorObj a b) a b z).unit
          (tensorHom e (𝟙 (tensorObj a (tensorObj b z)))) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (secondFirst a (swapElbowSquare e b z)
          (swapElbowSquare e a (tensorObj b z))) := by
  have hS : BicatSquare.IsCompatible
      (BicatSquare.comp
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 b) e (𝟙 z))).symm
        (swapHeadNat (𝟙 a) e (tensorHom (𝟙 b) (𝟙 z))).symm)
      (secondFirst a (swapElbowSquare e b z) (swapElbowSquare e a (tensorObj b z))) (Iso.refl _)
      (tensorIso (Iso.refl e)
        (tensorIso (Iso.refl _) (tensorId b z) ≪≫ tensorId a (tensorObj b z))) :=
    (swapHeadNat_symm_swapElbowSquare_tensor e a b z).comp
      (swapHeadNat_symm_swapElbowSquare_tensorHom e a b z)
  rw [← BicatSquare.paste_symm] at hS
  change BicatSquare.IsCompatible (pullPairNat e (𝟙 z) a b).symm _ _ _ at hS
  have hU : BicatSquare.IsCompatible (BicatSquare.id (tensorHom e (tensorHom (𝟙 a)
        (tensorHom (𝟙 b) (𝟙 z)))))
      (BicatSquare.paste (swapPairNat e (𝟙 z) a b) (pullPairNat e (𝟙 z) a b))
      (swapPairInverse (tensorObj a b) a b z).unit (swapPairInverse unit a b z).unit := by
    refine isCompatible_comp_unit (swapHeadInvolution_natural _ _ _).symm ?_
    exact (isCompatible_tensor_id (𝟙 a) _).symm.trans
      (((isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
          (swapHeadInvolution_natural e (𝟙 b) (𝟙 z)).symm).trans
        (isCompatible_compTensorLeft (𝟙 a) _ _).symm)
  rw [elbowPassSquare]
  generalize secondFirst a (swapElbowSquare e b z) (swapElbowSquare e a (tensorObj b z)) = ES
    at hS ⊢
  generalize swapPairNat e (𝟙 z) a b = N at hU ⊢
  generalize pullPairNat e (𝟙 z) a b = N' at hS hU
  generalize tensorIso (Iso.refl e)
    (tensorIso (Iso.refl (𝟙 a)) (tensorId b z) ≪≫ tensorId a (tensorObj b z)) = P at hS ⊢
  generalize (swapPairInverse unit a b z).unit = ηu at hU ⊢
  generalize (swapPairInverse (tensorObj a b) a b z).unit = ηp at hU ⊢
  simp only [BicatSquare.IsCompatible] at hS hU
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at hS hU ⊢
  simp only [id_whiskerRight, Category.comp_id] at hS
  calc
    _ = 𝟙 _ ⊗≫ (tensorHom e (𝟙 (tensorObj a (tensorObj b z))) ◁ ηu.hom ≫
          P.inv ▷ (swapPair unit a b z ≫ pullPair unit a b z)) ⊗≫
          N.hom ▷ pullPair unit a b z ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P.inv ⊗≫
        (tensorHom e (tensorHom (𝟙 a) (tensorHom (𝟙 b) (𝟙 z))) ◁ ηu.hom ≫ (α_ _ _ _).inv ≫
          N.hom ▷ pullPair unit a b z ≫ (α_ _ _ _).hom) ⊗≫
        swapPair (tensorObj a b) a b z ◁ (N'.hom ≫ N'.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.hom_inv_id]
      bicategory
    _ = 𝟙 _ ⊗≫ P.inv ⊗≫
        (tensorHom e (tensorHom (𝟙 a) (tensorHom (𝟙 b) (𝟙 z))) ◁ ηu.hom ≫ (α_ _ _ _).inv ≫
          N.hom ▷ pullPair unit a b z ≫ (α_ _ _ _).hom ≫
          swapPair (tensorObj a b) a b z ◁ N'.hom ≫ (α_ _ _ _).inv) ⊗≫
        swapPair (tensorObj a b) a b z ◁ N'.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 _ ◁ P.inv ≫ ηp.hom ▷ _) ⊗≫
        swapPair (tensorObj a b) a b z ◁ N'.inv ⊗≫ 𝟙 _ := by
      rw [hU]; bicategory
    _ = _ := by
      have hES : ES.hom = pullPair (tensorObj a b) a b z ◁ P.inv ≫ N'.inv := by
        rw [← hS, whiskerLeft_inv_hom_assoc]
      rw [whisker_exchange, hES]
      bicategory

/-- Layers of a removal past an insertion, put together. -/
theorem layers_exchange {B : Type u} [Bicategory.{w, v} B]
    {Z X Y PZ UZ PX UX GP GU : B} {T : X ⟶ Y} {ai : X ⟶ PZ} {ax : Y ⟶ PX} {gi : Y ⟶ GP}
    {ez : PZ ⟶ UZ} {ex : PX ⟶ UX} {ge : GP ⟶ GU} {lz : UZ ⟶ Z} {lx : UX ⟶ X} {gl : GU ⟶ X}
    {fP : PZ ⟶ PX} {fU : UZ ⟶ UX} {D₀ : Z ⟶ X} {D : X ⟶ Y} {Dp : PZ ⟶ GP} {Du : UZ ⟶ GU}
    {Te : Y ⟶ X} {W : Y ⟶ Y} {g' : X ⟶ X} {sp : PX ⟶ GP} {su : UX ⟶ GU} {pp : GP ⟶ PX}
    {pu : GU ⟶ UX} (PE : BicatSquare ai ax T fP) (EE : BicatSquare ez ex fP fU)
    (LU : BicatSquare lz lx fU D₀) (nα : BicatSquare D Dp ai gi) (ne : BicatSquare Dp Du ez ge)
    (nl : BicatSquare Du D₀ lz gl) (γ : gi ≫ ge ≫ gl ≅ Te) (n : W ≫ W ≅ 𝟙 Y) (P : T ≫ W ≅ D)
    (PS : BicatSquare gi ax W pp) (ES : BicatSquare ge ex pp pu) (US : BicatSquare gl lx pu g')
    (ι : g' ≅ 𝟙 X) (Sp : fP ≫ sp ≅ Dp) (Su : fU ≫ su ≅ Du) (σe : BicatSquare sp su ex ge)
    (ηp : 𝟙 PX ≅ sp ≫ pp) (ηu : 𝟙 UX ≅ su ≫ pu)
    (hB : PE ≪≫ whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _ ηp ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso Sp _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso nα _ ≪≫ α_ _ _ _ =
      whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso n.symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ PS) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso P _)
    (hC : (ρ_ ex).symm ≪≫ whiskerLeftIso ex ηu ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso σe pu ≪≫ α_ _ _ _ =
      (λ_ ex).symm ≪≫ whiskerRightIso ηp ex ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso sp ES)
    (he : ne = whiskerLeftIso ez Su.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso EE.symm su ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso fP σe ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso Sp ge)
    (hl : LU ≪≫ nl = whiskerLeftIso fU ((λ_ lx).symm ≪≫ whiskerRightIso ηu lx ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso su (US ≪≫ whiskerLeftIso gl ι ≪≫ ρ_ gl)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso Su gl) :
    BicatSquare.paste PE (BicatSquare.paste EE LU) ≪≫
        BicatSquare.changeSides (Iso.refl _) γ
          (BicatSquare.comp nα (BicatSquare.comp ne nl)) =
      whiskerLeftIso T ((λ_ _).symm ≪≫ whiskerRightIso n.symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso W (BicatSquare.paste PS (BicatSquare.paste ES US) ≪≫
            whiskerLeftIso _ ι ≪≫ ρ_ _ ≪≫ γ)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso P Te := by
  subst he
  have hB' := congrArg Iso.hom hB
  have hC' := congrArg Iso.hom hC
  have hl' := congrArg Iso.hom hl
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at hB' hC' hl' ⊢
  calc
    _ = 𝟙 _ ⊗≫ PE.hom ▷ (ex ≫ lx) ⊗≫ ai ◁ EE.hom ▷ lx ⊗≫
          ai ◁ ez ◁ (LU.hom ≫ nl.hom) ⊗≫
          ai ◁ (ez ◁ Su.inv ⊗≫ EE.inv ▷ su ⊗≫ fP ◁ σe.hom ⊗≫ Sp.hom ▷ ge) ▷ gl ⊗≫
          nα.hom ▷ (ge ≫ gl) ⊗≫ D ◁ γ.hom := by bicategory
    _ = 𝟙 _ ⊗≫ PE.hom ▷ (ex ≫ lx) ⊗≫ ai ◁ EE.hom ▷ lx ⊗≫
          ai ◁ ez ◁ fU ◁ (ηu.hom ▷ lx ⊗≫ su ◁ (US.hom ≫ gl ◁ ι.hom ≫ (ρ_ gl).hom)) ⊗≫
          ai ◁ ez ◁ (Su.hom ≫ Su.inv) ▷ gl ⊗≫ ai ◁ EE.inv ▷ (su ≫ gl) ⊗≫
          ai ◁ fP ◁ σe.hom ▷ gl ⊗≫ ai ◁ Sp.hom ▷ (ge ≫ gl) ⊗≫
          nα.hom ▷ (ge ≫ gl) ⊗≫ D ◁ γ.hom := by rw [hl']; bicategory
    _ = 𝟙 _ ⊗≫ PE.hom ▷ (ex ≫ lx) ⊗≫
          (ai ◁ EE.hom ▷ lx ⊗≫
            ai ◁ ez ◁ fU ◁ (ηu.hom ▷ lx ⊗≫ su ◁ (US.hom ≫ gl ◁ ι.hom ≫ (ρ_ gl).hom)) ⊗≫
            ai ◁ EE.inv ▷ (su ≫ gl)) ⊗≫
          ai ◁ fP ◁ σe.hom ▷ gl ⊗≫ ai ◁ Sp.hom ▷ (ge ≫ gl) ⊗≫
          nα.hom ▷ (ge ≫ gl) ⊗≫ D ◁ γ.hom := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ PE.hom ▷ (ex ≫ lx) ⊗≫
          ai ◁ (EE.hom ▷ lx ≫ (ez ≫ fU) ◁
            ((λ_ lx).inv ≫ ηu.hom ▷ lx ≫ (α_ _ _ _).hom ≫
              su ◁ (US.hom ≫ gl ◁ ι.hom ≫ (ρ_ gl).hom))) ⊗≫
          ai ◁ EE.inv ▷ (su ≫ gl) ⊗≫
          ai ◁ fP ◁ σe.hom ▷ gl ⊗≫ ai ◁ Sp.hom ▷ (ge ≫ gl) ⊗≫
          nα.hom ▷ (ge ≫ gl) ⊗≫ D ◁ γ.hom := by bicategory
    _ = 𝟙 _ ⊗≫ PE.hom ▷ (ex ≫ lx) ⊗≫
          ai ◁ fP ◁ ex ◁ (ηu.hom ▷ lx ⊗≫ su ◁ (US.hom ≫ gl ◁ ι.hom ≫ (ρ_ gl).hom)) ⊗≫
          ai ◁ (EE.hom ≫ EE.inv) ▷ (su ≫ gl) ⊗≫
          ai ◁ fP ◁ σe.hom ▷ gl ⊗≫ ai ◁ Sp.hom ▷ (ge ≫ gl) ⊗≫
          nα.hom ▷ (ge ≫ gl) ⊗≫ D ◁ γ.hom := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ PE.hom ▷ (ex ≫ lx) ⊗≫ ai ◁ fP ◁ ex ◁ ηu.hom ▷ lx ⊗≫
          ai ◁ fP ◁ ((ex ≫ su) ◁ (US.hom ≫ gl ◁ ι.hom ≫ (ρ_ gl).hom) ≫ σe.hom ▷ gl) ⊗≫
          ai ◁ Sp.hom ▷ (ge ≫ gl) ⊗≫ nα.hom ▷ (ge ≫ gl) ⊗≫ D ◁ γ.hom := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ PE.hom ▷ (ex ≫ lx) ⊗≫
          ai ◁ fP ◁ ((ρ_ ex).inv ≫ ex ◁ ηu.hom ≫ (α_ _ _ _).inv ≫ σe.hom ▷ pu ≫
            (α_ _ _ _).hom) ▷ lx ⊗≫
          (ai ◁ fP ◁ sp ◁ ge ◁ (US.hom ≫ gl ◁ ι.hom ≫ (ρ_ gl).hom) ⊗≫
            ai ◁ Sp.hom ▷ (ge ≫ gl)) ⊗≫
          nα.hom ▷ (ge ≫ gl) ⊗≫ D ◁ γ.hom := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ PE.hom ▷ (ex ≫ lx) ⊗≫ ai ◁ fP ◁ ηp.hom ▷ (ex ≫ lx) ⊗≫
          ai ◁ ((fP ≫ sp) ◁ (ES.hom ▷ lx ⊗≫ ge ◁ (US.hom ≫ gl ◁ ι.hom ≫ (ρ_ gl).hom)) ≫
            Sp.hom ▷ (ge ≫ gl)) ⊗≫
          nα.hom ▷ (ge ≫ gl) ⊗≫ D ◁ γ.hom := by rw [hC']; bicategory
    _ = 𝟙 _ ⊗≫ PE.hom ▷ (ex ≫ lx) ⊗≫ ai ◁ fP ◁ ηp.hom ▷ (ex ≫ lx) ⊗≫
          ai ◁ Sp.hom ▷ (pp ≫ ex ≫ lx) ⊗≫
          ((ai ≫ Dp) ◁ (ES.hom ▷ lx ⊗≫ ge ◁ (US.hom ≫ gl ◁ ι.hom ≫ (ρ_ gl).hom)) ⊗≫
            nα.hom ▷ (ge ≫ gl)) ⊗≫ D ◁ γ.hom := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ PE.hom ▷ (ex ≫ lx) ⊗≫ ai ◁ fP ◁ ηp.hom ▷ (ex ≫ lx) ⊗≫
          ai ◁ Sp.hom ▷ (pp ≫ ex ≫ lx) ⊗≫
          ((ai ≫ Dp) ◁ ((α_ pp ex lx).inv ≫ ES.hom ▷ lx ≫ (α_ _ _ _).hom ≫
              ge ◁ (US.hom ≫ gl ◁ ι.hom ≫ (ρ_ gl).hom)) ≫
            nα.hom ▷ (ge ≫ gl)) ⊗≫ D ◁ γ.hom := by bicategory
    _ = 𝟙 _ ⊗≫ (PE.hom ≫ ai ◁ ((ρ_ fP).inv ≫ fP ◁ ηp.hom ≫ (α_ _ _ _).inv ≫ Sp.hom ▷ pp) ≫
            (α_ _ _ _).inv ≫ nα.hom ▷ pp ≫ (α_ _ _ _).hom) ▷ (ex ≫ lx) ⊗≫
          D ◁ gi ◁ (ES.hom ▷ lx ⊗≫ ge ◁ (US.hom ≫ gl ◁ ι.hom ≫ (ρ_ gl).hom)) ⊗≫
          D ◁ γ.hom := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ T ◁ n.inv ▷ (ax ≫ ex ≫ lx) ⊗≫ T ◁ W ◁ PS.hom ▷ (ex ≫ lx) ⊗≫
          (P.hom ▷ (gi ≫ pp ≫ ex ≫ lx) ≫
            D ◁ (gi ◁ ((α_ pp ex lx).inv ≫ ES.hom ▷ lx ≫ (α_ _ _ _).hom ≫
              ge ◁ (US.hom ≫ gl ◁ ι.hom ≫ (ρ_ gl).hom)) ≫ γ.hom)) := by
      rw [hB']; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A removal and an insertion change places through slides of both letters. -/
theorem evHeadNat_coevHead (e : tensorObj a b ⟶ unit) (d : unit ⟶ tensorObj a b) (z : M) :
    evHeadNat e (coevHead d z) ≪≫ coevHeadNat d (evHead e z) =
      whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (passesCancel a b z).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _
            (α_ (tensorHom (𝟙 a) (swapPair b a b z)) (swapPair a a b (tensorObj b z)) (evHead e _)
                ≪≫
              whiskerLeftIso _ (α_ _ _ _ ≪≫ evHeadSlide e a (tensorObj b z)) ≪≫
              compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (α_ _ _ _ ≪≫ evHeadSlide e b z))) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (coevSlideTwice d a b z) _ := by
  rw [evHeadSlide_comp_evHeadSlide, evHeadNat_eq, coevHeadNat_comp₃]
  exact layers_exchange _ _ _ _ _ _ _ (passesCancel a b z) (coevSlideTwice d a b z) _ _ _
    (whiskerRightIso (tensorId a (tensorObj b z)) _ ≪≫ λ_ _)
    (coevHeadSlide d (tensorObj a b) z) (coevHeadSlide d unit z) (elbowPassSquare e z)
    (swapPairInverse (tensorObj a b) a b z).unit (swapPairInverse unit a b z).unit
    (pairExchangeSquare_passes d z) (elbowPass_pull e z) (coevHeadNat_elbow e d z)
    (leftUnitorNat_coevHeadNat d z)

section Letters

/-- Slides undone by a move are slides done after their cancellation. -/
theorem slides_of_cancel {B : Type u} [Bicategory.{w, v} B] {o q r : B} {T D : o ⟶ q}
    {W R : q ⟶ q} {E Te : q ⟶ r} (P : T ≫ W ≅ D) (J : W ≫ R ≅ 𝟙 q) (m : R ≅ W)
    (n : W ≫ W ≅ 𝟙 q) (hm : J.symm ≪≫ whiskerLeftIso W m = n.symm) (Ev : W ≫ E ≅ Te) :
    whiskerLeftIso T ((λ_ E).symm ≪≫ whiskerRightIso n.symm E ≪≫ α_ W W E ≪≫
          whiskerLeftIso W Ev) ≪≫
        (α_ T W Te).symm ≪≫ whiskerRightIso P Te =
      whiskerRightIso (whiskerRightIso P.symm R ≪≫ α_ T W R ≪≫ whiskerLeftIso T J ≪≫ ρ_ T).symm E
        ≪≫ α_ D R E ≪≫ whiskerLeftIso D (whiskerRightIso m E ≪≫ Ev) := by
  rw [← hm]
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ T ◁ J.inv ▷ E ⊗≫ (P.hom ▷ (R ≫ E) ≫ D ◁ (m.hom ▷ E ≫ Ev.hom)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable {O : Type o} {obj : O → M} {a b : O}

/-- A pair removed and another inserted change places through slides of both letters, by moves of
words. -/
theorem exists_evHeadNat_coevHead (e : tensorObj (obj a) (obj b) ⟶ unit)
    (d : unit ⟶ tensorObj (obj a) (obj b)) (L : List O) :
    ∃ m : SwapMove (slideTwiceBackWord a b a b L) (slideTwiceWord a b a b L),
      evHeadNat e (coevHead d (nest obj L)) =
        whiskerRightIso (coevHeadSlideTwice obj d a b L).symm (evHead e _) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (whiskerRightIso (m.eval obj) (evHead e _) ≪≫
            evHeadSlideTwice obj e a b L) ≪≫
          (coevHeadNat d (evHead e (nest obj L))).symm := by
  obtain ⟨ks, hs⟩ := exists_eval_pairsSlide obj a b L
  obtain ⟨kκ, hκ⟩ := exists_eval_cancelPasses obj a b L
  let W := slideTwiceWord a b a b L
  let R := slideTwiceBackWord a b a b L
  let n : SwapMove (.comp W W) (.id _) := .trans (.whiskerLeft W ks) kκ
  let J := slideTwiceBackMove a b a b L
  let m : SwapMove R W :=
    .trans (.symm (.leftUnit R)) (.trans (.whiskerRight (.symm n) R)
      (.trans (.assoc W W R) (.trans (.whiskerLeft W J) (.rightUnit W))))
  refine ⟨m, ?_⟩
  have hn : n.eval obj = passesCancel (obj a) (obj b) (nest obj L) := by
    simp only [n, SwapMove.eval, hs, hκ]; rfl
  have hm : (J.eval obj).symm ≪≫ whiskerLeftIso _ (m.eval obj) = (n.eval obj).symm :=
    SwapMove.eval_eq obj (.trans (.symm J) (.whiskerLeft W m)) (.symm n)
  have h := evHeadNat_coevHead e d (nest obj L)
  rw [← hn] at h
  have e₁ := slides_of_cancel (E := evHead e (nest obj (a :: b :: L)))
    (coevSlideTwice d (obj a) (obj b) (nest obj L)) (J.eval obj) (m.eval obj) (n.eval obj) hm
    (evHeadSlideTwice obj e a b L)
  rw [coevHeadSlideTwice_eq]
  refine Eq.trans ?_ (congrArg (· ≪≫ (coevHeadNat d (evHead e (nest obj L))).symm)
    ((h.trans ?_).trans e₁) |>.trans ?_)
  · rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  · rfl
  · simp only [Iso.trans_assoc]; rfl

end Letters

end CobordismLow
