import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.LetterPassages
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ScalarPassagePair

/-!
# A product slides past an inserted pair as its factors do

Behind its bracketing, the product of a pair slides past an inserted pair as both letters of the
pair do, one after the other. So the bracketing layer of a removed pair passes an insertion by the
slides of both letters and their cancellation.

## Main results

* `CobordismLow.pairExchangeSquare_passes`: the bracketing layer passes an insertion.
-/

namespace CobordismLow

open CategoryTheory Bicategory CategoryTheory.Prod Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.BicatSquare

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b : M}

/-- Two slides past an inserted pair are the passages of both letters. -/
theorem coevSlideTwice_eq_pairPass (d : unit ⟶ tensorObj a b) (z : M) :
    coevSlideTwice d a b z =
      BicatSquare.changeEdge (pairPass d z) (idTensorComp a (tensorObj b z)) ≪≫ λ_ _ := by
  have hs := tensor_id_leftUnitor a (slideSquare d b z)
  rw [show (slideSquare d b z).hom ≫ (λ_ _).hom = (coevHeadSlide d b z).hom by
    simp [slideSquare]] at hs
  simp only [pairPass, coevSlideTwice]
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) _ = s at hs ⊢
  simp only [slideSquare, idTensorComp]
  generalize coevHeadSlide d a (tensorObj b z) = t
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at hs ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ s.hom ▷ swapPair a a b (tensorObj b z) ⊗≫
          (tensorHom (𝟙 a) (𝟙 (tensorObj b z)) ◁ t.hom ≫ (tensorId a (tensorObj b z)).hom ▷ _) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (s.hom ≫ (tensorId a (tensorObj b z)).hom ▷ _ ≫ (λ_ _).hom) ▷
            swapPair a a b (tensorObj b z) ⊗≫ t.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [hs]; bicategory

/-- A changed first side of a composite is changed in its first square. -/
theorem changeEdge_changeSides_comp {B : Type u} [Bicategory.{w, v} B] {a a' a'' b b' b'' : B}
    {u u₁ : a ⟶ b} {v : a' ⟶ b'} {w : a'' ⟶ b''} {f : a ⟶ a'} {g : b ⟶ b'} {f' : a' ⟶ a''}
    {g' : b' ⟶ b''} {F : a ⟶ a''} (C : f ≫ f' ≅ F) (U : BicatSquare u v f g)
    (R : BicatSquare v w f' g') (ι : u ≅ u₁) :
    BicatSquare.changeEdge (BicatSquare.changeSides C (Iso.refl _) (BicatSquare.comp U R)) ι =
      BicatSquare.changeSides C (Iso.refl _)
        (BicatSquare.comp (BicatSquare.changeEdge U ι) R) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The slide of a product past an inserted pair is that of its factors. -/
theorem isNatural_slide_product (d : unit ⟶ tensorObj a b) (z : M) :
    BicatSquare.IsNatural
      (BicatSquare.comp (slideSquare d (tensorObj a b) z) (productPassSquare a b z))
      (BicatSquare.comp (BicatSquare.id (associator a b z).hom)
        (BicatSquare.changeEdge (pairPass d z) (idTensorComp a (tensorObj b z))))
      (associatorNatThird a b (coevHead d z)).hom
      (coevHeadNat d (associator a b z).hom).inv := by
  have hk := blockPull_coevPull d a b z
  have hU := unitPassSplits a b z
  have hL := isNatural_pairInsert_productPass a b z
  have hS : slideSquare d (tensorObj a b) z = BicatSquare.changeSides
      (comp₃TensorLeft (tensorObj a b) (leftUnitor z).inv (tensorHom d (𝟙 z))
        (associator a b z).hom) (Iso.refl _) (slideLayers d (tensorObj a b) z) := by
    ext
    simp [coevHeadSlide_eq]
  have hP : BicatSquare.changeEdge (pairPass d z) (idTensorComp a (tensorObj b z)) =
      BicatSquare.changeSides (coevHeadTensorTwice d z) (Iso.refl _)
        (BicatSquare.comp (unitPullSquare a b z)
          (BicatSquare.comp (coevPullSquare d a b z) (pairSplit a b z))) := by
    rw [pairPass_eq]
    exact changeEdge_changeSides_comp _ _ _ _
  let uI := unitInsertSquare (tensorObj a b) z
  let cP := coevPassSquare d (tensorObj a b) z
  let A := BicatSquare.id (associator a b z).hom
  let MS := BicatSquare.comp (coevPullSquare d a b z) (pairSplit a b z)
  have s₁ := (isNatural_comp_assoc uI (BicatSquare.comp cP (pairInsertSquare (tensorObj a b) a b z))
    (productPassSquare a b z)).trans ((isNatural_refl uI).comp
      ((isNatural_comp_assoc cP (pairInsertSquare (tensorObj a b) a b z)
        (productPassSquare a b z)).trans ((isNatural_refl cP).comp hL)))
  have s₂ := (isNatural_refl uI).comp
    (((isNatural_comp_assoc cP (blockPull (tensorObj a b) a b z) (pairSplit a b z)).inv_cells).trans
      ((hk.comp (isNatural_refl (pairSplit a b z))).trans
        (isNatural_comp_assoc (blockPull unit a b z) (coevPullSquare d a b z) (pairSplit a b z))))
  have s₃ := (isNatural_comp_assoc uI (blockPull unit a b z) MS).inv_cells.trans
    ((hU.comp (isNatural_refl MS)).trans (isNatural_comp_assoc A (unitPullSquare a b z) MS))
  have t := s₁.trans (s₂.trans s₃)
  rw [hS, hP, BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right]
  refine t.changeSides ?_ ?_
  · have h₃ := isCompatible_associatorNatThird₃ a b (leftUnitor z).inv (tensorHom d (𝟙 z))
      (associator a b z).hom
    simp only [BicatSquare.IsCompatible, Iso.symm_hom] at h₃
    generalize associatorNatThird a b (leftUnitor z).inv = A₁,
      associatorNatThird a b (tensorHom d (𝟙 z)) = A₂,
      associatorNatThird a b (associator a b z).hom = A₃,
      associatorNatThird a b (coevHead d z) = A₀ at h₃ ⊢
    simp only [coevHeadTensorTwice] at h₃ ⊢
    generalize comp₃TensorLeft (tensorObj a b) (leftUnitor z).inv (tensorHom d (𝟙 z))
      (associator a b z).hom = C at h₃ ⊢
    generalize comp₃TensorLeft a (tensorHom (𝟙 b) (leftUnitor z).inv)
        (tensorHom (𝟙 b) (tensorHom d (𝟙 z))) (tensorHom (𝟙 b) (associator a b z).hom) ≪≫
      tensorIso (Iso.refl (𝟙 a)) (comp₃TensorLeft b (leftUnitor z).inv (tensorHom d (𝟙 z))
        (associator a b z).hom) = C' at h₃ ⊢
    rw [whiskerRightIso_hom, show C.hom ▷ _ = _ from ((Iso.inv_comp_eq _).2 h₃).symm]
    dsimp [whiskerLeftIso, whiskerRightIso]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    bicategory
  · rw [coevHeadNat_eq]
    generalize (leftUnitorNat (associator a b z).hom).mate = L,
      interchange d (associator a b z).hom = I,
      associatorNatThird a b (associator a b z).hom = A
    dsimp [whiskerLeftIso, whiskerRightIso]
    bicategory

/-- An exchange of layers from the passage of a product, whiskered by the bracketing. -/
theorem exchange_of_product {B : Type u} [Bicategory.{w, v} B] {PZ X Y PX GP : B} {al : PZ ⟶ X}
    {ai : X ⟶ PZ} {A : PX ⟶ Y} {ax : Y ⟶ PX} {Ga : GP ⟶ Y} {gi : Y ⟶ GP} {T D : X ⟶ Y}
    {fP : PZ ⟶ PX} {W : Y ⟶ Y} {sp : PX ⟶ GP} {pp : GP ⟶ PX} {Dp : PZ ⟶ GP}
    (ε : ai ≫ al ≅ 𝟙 X) (ηX : 𝟙 PX ≅ A ≫ ax) (ηG : 𝟙 GP ≅ Ga ≫ gi) (ηp : 𝟙 PX ≅ sp ≫ pp)
    (θ : ax ≅ W ≫ gi ≫ pp) (aT : fP ≫ A ≅ al ≫ T) (cn : al ≫ D ≅ Dp ≫ Ga)
    (PE : T ≫ ax ≅ ai ≫ fP) (nα : ai ≫ Dp ≅ D ≫ gi) (Sp : fP ≫ sp ≅ Dp) (P : T ≫ W ≅ D)
    (πW : A ≫ W ≅ sp ≫ Ga)
    (hPE : PE = whiskerRightIso ((λ_ T).symm ≪≫ whiskerRightIso ε.symm T ≪≫ α_ ai al T ≪≫
        whiskerLeftIso ai aT.symm) ax ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso ai (α_ fP A ax ≪≫
          whiskerLeftIso fP ηX.symm ≪≫ ρ_ fP))
    (hn : nα = whiskerLeftIso ai ((ρ_ Dp).symm ≪≫ whiskerLeftIso Dp ηG ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso cn.symm gi) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso ε D ≪≫ λ_ D) gi)
    (hS : whiskerRightIso aT W ≪≫ α_ al T W ≪≫ whiskerLeftIso al P =
      α_ fP A W ≪≫ whiskerLeftIso fP πW ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso Sp Ga ≪≫ cn.symm)
    (hθ : whiskerLeftIso A θ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso πW (gi ≫ pp) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso sp ((α_ _ _ _).symm ≪≫ whiskerRightIso ηG.symm pp ≪≫ λ_ pp) =
      ηX.symm ≪≫ ηp) :
    PE ≪≫ whiskerLeftIso ai ((ρ_ fP).symm ≪≫ whiskerLeftIso fP ηp ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso Sp pp) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso nα pp ≪≫ α_ _ _ _ =
      whiskerLeftIso T θ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso P (gi ≫ pp) := by
  subst hPE hn
  have hS' := congrArg Iso.hom hS
  have hθ' := congrArg Iso.hom hθ
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at hS' hθ' ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ T ◁ θ.hom ⊗≫ (ε.inv ▷ (T ≫ W) ≫ (ai ≫ al) ◁ P.hom) ▷ (gi ≫ pp) ⊗≫
          ε.hom ▷ (D ≫ gi ≫ pp) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange ε.inv P.hom]
      calc
        _ = 𝟙 _ ⊗≫ T ◁ θ.hom ⊗≫ P.hom ▷ (gi ≫ pp) ⊗≫
              (ε.inv ≫ ε.hom) ▷ (D ≫ gi ≫ pp) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 X ◁ T ◁ θ.hom ≫ ε.inv ▷ (T ≫ W ≫ gi ≫ pp)) ⊗≫
          ai ◁ (al ◁ P.hom) ▷ (gi ≫ pp) ⊗≫ ε.hom ▷ (D ≫ gi ≫ pp) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ε.inv ▷ (T ≫ ax) ⊗≫ ai ◁ ((al ≫ T) ◁ θ.hom ≫ aT.inv ▷ (W ≫ gi ≫ pp)) ⊗≫
          ai ◁ ((α_ fP A W).hom ≫ fP ◁ πW.hom ≫ (α_ _ _ _).inv ≫ Sp.hom ▷ Ga ≫ cn.inv) ▷
            (gi ≫ pp) ⊗≫ ε.hom ▷ (D ≫ gi ≫ pp) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← hS']
      calc
        _ = 𝟙 _ ⊗≫ ε.inv ▷ (T ≫ ax) ⊗≫ ai ◁ (al ≫ T) ◁ θ.hom ⊗≫
              ai ◁ (aT.inv ≫ aT.hom) ▷ (W ≫ gi ≫ pp) ⊗≫
              ai ◁ (al ◁ P.hom) ▷ (gi ≫ pp) ⊗≫ ε.hom ▷ (D ≫ gi ≫ pp) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; bicategory
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ ε.inv ▷ (T ≫ ax) ⊗≫ ai ◁ aT.inv ▷ ax ⊗≫
          ai ◁ fP ◁ (A ◁ θ.hom ⊗≫ πW.hom ▷ (gi ≫ pp)) ⊗≫ ai ◁ Sp.hom ▷ (Ga ≫ gi ≫ pp) ⊗≫
          ai ◁ cn.inv ▷ (gi ≫ pp) ⊗≫ ε.hom ▷ (D ≫ gi ≫ pp) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ε.inv ▷ (T ≫ ax) ⊗≫ ai ◁ aT.inv ▷ ax ⊗≫
          ai ◁ fP ◁ (A ◁ θ.hom ≫ (α_ _ _ _).inv ≫ πW.hom ▷ (gi ≫ pp) ≫ (α_ _ _ _).hom ≫
            sp ◁ ((α_ _ _ _).inv ≫ ηG.inv ▷ pp ≫ (λ_ pp).hom)) ⊗≫
          ai ◁ fP ◁ sp ◁ ηG.hom ▷ pp ⊗≫ ai ◁ Sp.hom ▷ (Ga ≫ gi ≫ pp) ⊗≫
          ai ◁ cn.inv ▷ (gi ≫ pp) ⊗≫ ε.hom ▷ (D ≫ gi ≫ pp) ⊗≫ 𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ ε.inv ▷ (T ≫ ax) ⊗≫ ai ◁ aT.inv ▷ ax ⊗≫
              ai ◁ fP ◁ (A ◁ θ.hom ⊗≫ πW.hom ▷ (gi ≫ pp)) ⊗≫
              ai ◁ fP ◁ sp ◁ (ηG.inv ≫ ηG.hom) ▷ pp ⊗≫ ai ◁ Sp.hom ▷ (Ga ≫ gi ≫ pp) ⊗≫
              ai ◁ cn.inv ▷ (gi ≫ pp) ⊗≫ ε.hom ▷ (D ≫ gi ≫ pp) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; bicategory
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ ε.inv ▷ (T ≫ ax) ⊗≫ ai ◁ aT.inv ▷ ax ⊗≫ ai ◁ fP ◁ ηX.inv ⊗≫
          ai ◁ fP ◁ ηp.hom ⊗≫ ai ◁ (((fP ≫ sp) ◁ ηG.hom ≫ Sp.hom ▷ (Ga ≫ gi)) ▷ pp) ⊗≫
          ai ◁ cn.inv ▷ (gi ≫ pp) ⊗≫ ε.hom ▷ (D ≫ gi ≫ pp) ⊗≫ 𝟙 _ := by
      rw [hθ']; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The inverse bracketing against a 1-morphism behind it undoes the bracketing. -/
theorem pairExchangeSquare_eq (a b : M) {c c' : M} (h : c ⟶ c') :
    pairExchangeSquare a b h =
      whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso (associator a b c).counit.symm _ ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso _ (associatorNatThird a b h).symm) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (associator a b c').unit.symm ≪≫ ρ_ _) := by
  simp only [pairExchangeSquare, associatorInvNat, associatorNatThird]
  generalize associatorNat (𝟙 a) (𝟙 b) h = s
  have ht : tensorIso (tensorId a b) (Iso.refl h) =
      (tensorIso (tensorId a b).symm (Iso.refl h)).symm := Iso.ext rfl
  rw [ht]
  generalize tensorIso (tensorId a b).symm (Iso.refl h) = τ
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (associator a b c).counit.inv ▷
          (tensorHom (𝟙 a) (tensorHom (𝟙 b) h) ≫ (associator a b c').inv) ⊗≫
        (associator a b c).inv ◁ s.inv ▷ (associator a b c').inv ⊗≫
        (associator a b c).inv ◁ (τ.inv ▷ ((associator a b c').hom ≫ (associator a b c').inv) ≫
          tensorHom (𝟙 (tensorObj a b)) h ◁ (associator a b c').unit.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A transformation at an inverse is computed from the one at the 1-morphism. -/
theorem passage_inverse {B : Type u} [Bicategory.{w, v} B] {x y x' y' : B} {q : x ⟶ y}
    {qi : y ⟶ x} {Gq : x' ⟶ y'} {Gi : y' ⟶ x'} {Dx : x ⟶ x'} {Dy : y ⟶ y'} (u : 𝟙 x ≅ q ≫ qi)
    (ε : qi ≫ q ≅ 𝟙 y) (η : 𝟙 x' ≅ Gq ≫ Gi) (cq : q ≫ Dy ≅ Dx ≫ Gq) (ci : qi ≫ Dx ≅ Dy ≫ Gi)
    (hz : ε.hom ▷ qi ≫ (λ_ qi).hom = (α_ qi q qi).hom ≫ qi ◁ u.inv ≫ (ρ_ qi).hom)
    (h : u.hom ▷ Dx ≫ (α_ _ _ _).hom ≫ q ◁ ci.hom ≫ (α_ _ _ _).inv ≫ cq.hom ▷ Gi ≫
        (α_ _ _ _).hom = (λ_ Dx).hom ≫ (ρ_ Dx).inv ≫ Dx ◁ η.hom) :
    ci = whiskerLeftIso qi ((ρ_ _).symm ≪≫ whiskerLeftIso _ η ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso cq.symm _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso ε _ ≪≫ λ_ _) _ := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ qi ◁ ((λ_ Dx).hom ≫ (ρ_ Dx).inv ≫ Dx ◁ η.hom) ⊗≫ qi ◁ cq.inv ▷ Gi ⊗≫
          ε.hom ▷ (Dy ≫ Gi) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ qi ◁ u.hom ▷ Dx ⊗≫ qi ◁ q ◁ ci.hom ⊗≫ qi ◁ (cq.hom ≫ cq.inv) ▷ Gi ⊗≫
          ε.hom ▷ (Dy ≫ Gi) ⊗≫ 𝟙 _ := by rw [← h]; bicategory
    _ = 𝟙 _ ⊗≫ qi ◁ u.hom ▷ Dx ⊗≫ ((qi ≫ q) ◁ ci.hom ≫ ε.hom ▷ (Dy ≫ Gi)) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ qi ◁ u.hom ▷ Dx ⊗≫ (ε.hom ▷ qi ≫ (λ_ qi).hom) ▷ Dx ⊗≫ ci.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ qi ◁ (u.hom ≫ u.inv) ▷ Dx ⊗≫ ci.hom ⊗≫ 𝟙 _ := by rw [hz]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An inserted pair passes the inverse of an equivalence by passing the equivalence back. -/
theorem coevHeadNat_inv (d : unit ⟶ tensorObj a b) {x y : M} (q : x ≌ y) :
    coevHeadNat d q.inv =
      whiskerLeftIso q.inv ((ρ_ _).symm ≪≫ whiskerLeftIso _ (pairUnit a b q) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (coevHeadNat d q.hom).symm _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso q.counit _ ≪≫ λ_ _) _ := by
  have h := coevHeadNat_natural d q.unit.hom
  rw [coevHeadNat_id, coevHeadNat_comp] at h
  simp only [BicatSquare.IsNatural] at h
  have hz := isZigzag_equivalence_inv q
  simp only [IsZigzag, Iso.symm_hom] at hz
  refine passage_inverse q.unit q.counit _ _ _ hz ?_
  simp only [pairUnit, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  generalize tensorIso (Iso.refl (𝟙 a)) (tensorId b x) ≪≫ tensorId a (tensorObj b x) = ι at h ⊢
  generalize tensorComp (𝟙 a) (tensorHom (𝟙 b) q.hom) (𝟙 a) (tensorHom (𝟙 b) q.inv) ≪≫
    tensorIso (λ_ (𝟙 a)) (compTensorLeft b q.hom q.inv) = κ at h ⊢
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  rw [← cancel_mono (coevHead d x ◁ κ.hom)]
  simp only [Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Category.comp_id]
  simp at h ⊢
  exact h

/-- The bracketing layer of a removal passes an insertion by the slides of both letters. -/
theorem pairExchangeSquare_passes (d : unit ⟶ tensorObj a b) (z : M) :
    pairExchangeSquare a b (coevHead d z) ≪≫
        whiskerLeftIso _ ((ρ_ _).symm ≪≫
          whiskerLeftIso _ (swapPairInverse (tensorObj a b) a b z).unit ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (coevHeadSlide d (tensorObj a b) z) _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (coevHeadNat d (associator a b z).inv) _ ≪≫ α_ _ _ _ =
      whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (passesCancel a b z).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _
            (secondFirst a (swapPairSquare b a b z) (swapPairSquare a a b (tensorObj b z)))) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (coevSlideTwice d a b z) _ := by
  refine exchange_of_product (associator a b z).counit
    (associator a b (tensorObj a (tensorObj b z))).unit (pairUnit a b (associator a b z))
    (swapPairInverse (tensorObj a b) a b z).unit _
    (associatorNatThird a b (coevHead d z)) (coevHeadNat d (associator a b z).hom) _ _
    (coevHeadSlide d (tensorObj a b) z) _ (productPassSquare a b z)
    (pairExchangeSquare_eq a b _) (coevHeadNat_inv d _) ?_ (productPass_cancel a b z)
  have h := isNatural_slide_product d z
  rw [coevSlideTwice_eq_pairPass]
  simp only [BicatSquare.IsNatural] at h
  generalize BicatSquare.changeEdge (pairPass d z) (idTensorComp a (tensorObj b z)) = P at h ⊢
  simp only [slideSquare] at h
  generalize productPassSquare a b z = π, coevHeadSlide d (tensorObj a b) z = S,
    associatorNatThird a b (coevHead d z) = aT,
    coevHeadNat d (associator a b z).hom = cn at h ⊢
  ext
  dsimp [whiskerLeftIso, whiskerRightIso] at h ⊢
  calc
    _ = (aT.hom ▷ swapPairTwice a b z ≫ (α_ _ _ _).hom ≫ (associator a b z).hom ◁ P.hom ≫
          (α_ _ _ _).inv ≫ ((ρ_ _).hom ≫ (λ_ _).inv) ▷ coevHead d _ ≫ (α_ _ _ _).hom) ≫
        (λ_ _).hom := by bicategory
    _ = _ := by rw [h]; bicategory

end CobordismLow
