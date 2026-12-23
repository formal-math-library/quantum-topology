/-
A cap and a cup dying at the head of an open forest join the newest colour.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinUnit
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.UnitKelly
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinMates

/-!
# `μ` at the head

In front of an open forest of the newest colour a cap adds a colour and a cup forgets that of the
new letter.  When they die by `μ` the new colour is joined to the newest, given the triangle and
the compatibility of the braiding with the unit at the head.

## Main results

* `Push.Forest.mapStep_join`: the join on a new letter of a new colour undoes the cap's insertion.
* `Push.Forest.capCupMu_openForest`, `Push.Forest.capCupSplit_openForest`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {n S T n₁ : B} {F : n ⟶ S} {tF tFp' : n₁ ⟶ T}
  {C : T ⟶ S} {U : S ⟶ T} {C₀ : n₁ ⟶ n} {U₀ : n ⟶ n₁} {P : T ⟶ S} {G : n₁ ⟶ T}

/-- Cap, cup and a dying cell in front of a forest, given the cube of the dying cell. -/
theorem capCupMu_eq (nC : BicatSquare C₀ C tF F) (nU : BicatSquare U₀ U F tF) (L : U ≫ P ≅ 𝟙 S)
    (ψ : tF ≅ G) (μ₀ : C₀ ≫ U₀ ⟶ 𝟙 n₁) (μ : C ≫ U ⟶ 𝟙 T)
    (hn : tF ◁ μ ≫ (BicatSquare.id tF).hom = (BicatSquare.paste nC nU).hom ≫ μ₀ ▷ tF) :
    (nC.symm ≪≫ whiskerRightIso ψ C).inv ≫
      C₀ ◁ ((α_ U₀ tF P).symm ≪≫ whiskerRightIso nU.symm P ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso F L ≪≫ ρ_ F).inv ≫ (α_ _ _ _).inv ≫ μ₀ ▷ (tF ≫ P) ≫ (λ_ _).hom =
      G ◁ mateForward L μ ≫ ψ.inv ▷ P := by
  simp only [BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hn
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  dsimp only [mateForward]
  calc _ = 𝟙 _ ⊗≫ ψ.inv ▷ C ⊗≫ (nC.hom ▷ 𝟙 S ≫ (C₀ ≫ F) ◁ L.inv) ⊗≫
        C₀ ◁ nU.hom ▷ P ⊗≫ μ₀ ▷ (tF ≫ P) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ψ.inv ▷ C ⊗≫ (tF ≫ C) ◁ L.inv ⊗≫
        ((α_ tF C U).inv ≫ nC.hom ▷ U ≫ (α_ C₀ F U).hom ≫ C₀ ◁ nU.hom ≫ (α_ C₀ U₀ tF).inv ≫
          μ₀ ▷ tF) ▷ P ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ψ.inv ▷ C ⊗≫ (tF ≫ C) ◁ L.inv ⊗≫
        (tF ◁ μ ≫ (ρ_ tF).hom ≫ (λ_ tF).inv) ▷ P ⊗≫ 𝟙 _ := by
        rw [hn]; bicategory
    _ = 𝟙 _ ⊗≫ (ψ.inv ▷ C ≫
        tF ◁ ((ρ_ C).inv ≫ C ◁ L.inv ≫ (α_ _ _ _).inv ≫ μ ▷ P ≫ (λ_ P).hom)) ⊗≫ 𝟙 _ := by
        bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A born cap and cup in front of a forest, given the cube of the born cell. -/
theorem capCupSplit_eq (nC : BicatSquare C₀ C tF F) (nU : BicatSquare U₀ U F tF)
    (L : U ≫ P ≅ 𝟙 S) (ψ : tF ≅ G) (μ₀ : 𝟙 n₁ ⟶ C₀ ≫ U₀) (μ : 𝟙 T ⟶ C ≫ U)
    (hn : tF ◁ μ ≫ (BicatSquare.paste nC nU).hom = (BicatSquare.id tF).hom ≫ μ₀ ▷ tF) :
    (λ_ _).inv ≫ μ₀ ▷ (tF ≫ P) ≫ (α_ _ _ _).hom ≫
        C₀ ◁ ((α_ U₀ tF P).symm ≪≫ whiskerRightIso nU.symm P ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso F L ≪≫ ρ_ F).hom ≫ (nC.symm ≪≫ whiskerRightIso ψ C).hom =
      ψ.hom ▷ P ≫ G ◁ mateBackward L μ := by
  simp only [BicatSquare.paste, BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at hn
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  dsimp only [mateBackward]
  calc _ = 𝟙 _ ⊗≫ (((ρ_ tF).hom ≫ (λ_ tF).inv) ≫ μ₀ ▷ tF) ▷ P ⊗≫
        C₀ ◁ nU.inv ▷ P ⊗≫ (C₀ ≫ F) ◁ L.hom ⊗≫ nC.inv ⊗≫ ψ.hom ▷ C ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ tF ◁ μ ▷ P ⊗≫ nC.hom ▷ U ▷ P ⊗≫ C₀ ◁ (nU.hom ≫ nU.inv) ▷ P ⊗≫
        (C₀ ≫ F) ◁ L.hom ⊗≫ nC.inv ⊗≫ ψ.hom ▷ C ⊗≫ 𝟙 _ := by
        rw [← hn]; bicategory
    _ = 𝟙 _ ⊗≫ tF ◁ μ ▷ P ⊗≫ (nC.hom ▷ (U ≫ P) ≫ (C₀ ≫ F) ◁ L.hom) ⊗≫ nC.inv ⊗≫
        ψ.hom ▷ C ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ tF ◁ μ ▷ P ⊗≫ (tF ≫ C) ◁ L.hom ⊗≫ (nC.hom ≫ nC.inv) ⊗≫
        ψ.hom ▷ C ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (tF ◁ ((λ_ P).inv ≫ μ ▷ P ≫ (α_ _ _ _).hom ≫ C ◁ L.hom ≫ (ρ_ C).hom) ≫
        ψ.hom ▷ C) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {S₂ : B} {tU : T ⟶ S₂} {P₁ : S₂ ⟶ T} {tFp : n₁ ⟶ S₂} {tP : S₂ ⟶ T}

/-- Two insertions of a letter compare by the triangle. -/
theorem insert_cancel (R : tU ≫ P₁ ≅ 𝟙 T) (a₁ : tP ≫ P ≅ P₁ ≫ P) (v : tU ≫ tP ≅ 𝟙 T)
    (x : tF ≫ tU ≅ tFp) (y : tFp ≫ tP ≅ tF)
    (hxy : (α_ _ _ _).inv ≫ x.hom ▷ tP ≫ y.hom = tF ◁ v.hom ≫ (ρ_ tF).hom)
    (hT : tU ◁ a₁.hom ≫ (α_ _ _ _).inv ≫ R.hom ▷ P = (α_ _ _ _).inv ≫ v.hom ▷ P) :
    (α_ _ _ _ ≪≫ whiskerLeftIso tFp a₁.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso y P) =
      (whiskerRightIso ((ρ_ tF).symm ≪≫ whiskerLeftIso tF R.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso x P₁) P).symm := by
  refine Iso.ext ((cancel_epi (whiskerRightIso ((ρ_ tF).symm ≪≫ whiskerLeftIso tF R.symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso x P₁) P).hom).1 ?_)
  rw [Iso.symm_hom, Iso.hom_inv_id]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  have hT' : R.inv ▷ P ≫ (α_ _ _ _).hom ≫ tU ◁ a₁.inv ≫ (α_ _ _ _).inv ≫ v.hom ▷ P = 𝟙 _ := by
    rw [← hT, whiskerLeft_inv_hom_assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight]
  calc _ = 𝟙 _ ⊗≫ tF ◁ R.inv ▷ P ⊗≫ (x.hom ▷ (P₁ ≫ P) ≫ tFp ◁ a₁.inv) ⊗≫ y.hom ▷ P ⊗≫
        𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ tF ◁ R.inv ▷ P ⊗≫ (tF ≫ tU) ◁ a₁.inv ⊗≫
        ((α_ _ _ _).inv ≫ x.hom ▷ tP ≫ y.hom) ▷ P ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ tF ◁ (R.inv ▷ P ≫ (α_ _ _ _).hom ≫ tU ◁ a₁.inv ≫ (α_ _ _ _).inv ≫
        v.hom ▷ P) ⊗≫ 𝟙 _ := by rw [hxy]; bicategory
    _ = _ := by rw [hT']; bicategory

end Abstract

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {e : a ⟶ unit}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom}
  {r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv}

/-- Cells behind a slot whose composite is a whiskered unit. -/
theorem tensor_step {W X Y : M} {F : W ⟶ X} {U : X ⟶ Y} {P : Y ⟶ X} {Fp : W ⟶ Y}
    (mA : F ≫ U ≅ Fp) (mJ : Fp ≫ P ≅ F) (L : U ≫ P ≅ 𝟙 X)
    (h : (α_ _ _ _).symm ≪≫ whiskerRightIso mA P ≪≫ mJ = whiskerLeftIso F L ≪≫ ρ_ F) :
    (α_ _ _ _).inv ≫ (compTensorLeft a F U ≪≫ tensorIso (Iso.refl _) mA).hom ▷ _ ≫
        (compTensorLeft a Fp P ≪≫ tensorIso (Iso.refl _) mJ).hom =
      tensorHom (𝟙 a) F ◁
          (compTensorLeft a U P ≪≫ tensorIso (Iso.refl _) L ≪≫ tensorId a X).hom ≫
        (ρ_ _).hom := by
  have hT : ∀ {x y : M} {k k₁ k₂ : x ⟶ y} (η : k ⟶ k₁) (θ : k₁ ⟶ k₂),
      tensorHom₂ (𝟙 (𝟙 a)) (η ≫ θ) = tensorHom₂ (𝟙 (𝟙 a)) η ≫ tensorHom₂ (𝟙 (𝟙 a)) θ := by
    intro x y k k₁ k₂ η θ
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]
  have hA : (compTensorLeft a F U).hom ▷ tensorHom (𝟙 a) P ≫ (compTensorLeft a (F ≫ U) P).hom ≫
      tensorHom₂ (𝟙 (𝟙 a)) (α_ F U P).hom =
      (α_ _ _ _).hom ≫ tensorHom (𝟙 a) F ◁ (compTensorLeft a U P).hom ≫
        (compTensorLeft a F (U ≫ P)).hom := compTensorLeft_assoc a F U P
  have hn := HomFunctor.compTensorLeft_natural_left a mA.hom P
  have hn' := HomFunctor.compTensorLeft_natural_right a F L.hom
  have hc : tensorHom (𝟙 a) F ◁ (tensorId a X).hom ≫ (ρ_ _).hom =
      (compTensorLeft a F (𝟙 X)).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (ρ_ F).hom := by
    rw [← compTensorLeft_comp_id a F, whiskerLeft_hom_inv_assoc]
  generalize compTensorLeft a F U = C₁, compTensorLeft a Fp P = C₂, compTensorLeft a U P = C₃,
    compTensorLeft a (F ≫ U) P = C₄, compTensorLeft a F (U ≫ P) = C₅,
    compTensorLeft a F (𝟙 X) = C₆ at hA hn hn' hc ⊢
  simp only [Iso.trans_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  change _ ≫ _ ≫ tensorHom₂ (𝟙 (𝟙 a)) mA.hom ▷ _ ≫ _ ≫ tensorHom₂ (𝟙 (𝟙 a)) mJ.hom =
    _ ≫ tensorHom (𝟙 a) F ◁ tensorHom₂ (𝟙 (𝟙 a)) L.hom ≫ _
  rw [hc, reassoc_of% hn, reassoc_of% hn', ← hT, ← hT]
  have e : (α_ F U P).inv ≫ mA.hom ▷ P ≫ mJ.hom = F ◁ L.hom ≫ (ρ_ F).hom := by
    simpa using congrArg Iso.hom h
  rw [← e, hT (α_ F U P).inv, Iso.inv_comp_eq]
  simp only [← reassoc_of% hA]
  rw [← hT, ← hT, Iso.hom_inv_id_assoc]

/-- The join on a new letter of a new colour undoes the insertion of the cap, given a cell of the
join on the other letters. -/
theorem mapStep_join {q : ℕ} (ht : HeadTriangle α l r (slots a q)) {W : M}
    {F : W ⟶ slots a (q + 1)} {Fp : W ⟶ slots a (q + 2)}
    (mA : F ≫ cupHead i (slots a (q + 1)) ≅ Fp) (mJ : Fp ≫ pantsHead m (slots a q) ≅ F)
    (h : (α_ _ _ _).symm ≪≫ whiskerRightIso mA _ ≪≫ mJ =
      whiskerLeftIso F (pantsLeftUnit l (slots a q)) ≪≫ ρ_ F) :
    mapStep (pantsAssoc α (slots a q)) mJ =
      (whiskerRightIso ((ρ_ _).symm ≪≫
        whiskerLeftIso _ (pantsRightUnit r (slots a (q + 1))).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) mA) _) _).symm :=
  insert_cancel (pantsRightUnit r (slots a (q + 1))) (pantsAssoc α (slots a q))
    (unitBehind l (slots a q)) _ _ (tensor_step mA mJ _ h) ht

variable {β : m ≅ braiding a a ≫ m} {L : List PUnit.{o + 1}} {q : ℕ}

/-- **A cap and a cup dying at the head join the newest colour.** -/
theorem capCupMu_openForest (μ : e ≫ i ⟶ 𝟙 a) (ht : HeadTriangle α l r (slots a q))
    (hb : BraidUnit α l β) (hs : (ColourMap.transpose (m := m) q).IsNatural α l)
    (cs : NestColouring (q + 1) L) :
    (⟨((0 : Fin (q + 1)), cs),
      (capCell e r cs).inv ≫ capHead e _ ◁ (unitCell l (0 : Fin (q + 1)) cs).inv ≫
        (α_ _ _ _).inv ≫ capMu μ _ ▷ _ ≫ (λ_ _).hom⟩ :
      Σ ds : NestColouring (q + 1) (PUnit.unit :: L),
        openForest m i (q + 2) (L := PUnit.unit :: L) (0, cs.map Fin.succ) ≫
          capHead e (slots a (q + 1)) ⟶ openForest m i (q + 1) ds) =
      ⟨NestColouring.map (L := PUnit.unit :: L) (joinFun q) (0, cs.map Fin.succ),
        openForest m i (q + 2) (L := PUnit.unit :: L) (0, cs.map Fin.succ) ◁
          mergeHead l μ (slots a q) ≫
        (mapCell (ColourMap.join α β q) (addJoin l q) (L := PUnit.unit :: L)
          (0, cs.map Fin.succ)).hom⟩ := by
  let Fp := openForest m i (q + 2) (cs.map Fin.succ)
  let step : (Σ ds : NestColouring (q + 1) L,
        Fp ≫ pantsHead m (slots a q) ≅ openForest m i (q + 1) ds) →
      Σ ds : NestColouring (q + 1) (PUnit.unit :: L),
        openForest m i (q + 2) (L := PUnit.unit :: L) (0, cs.map Fin.succ) ≫
          capHead e (slots a (q + 1)) ⟶ openForest m i (q + 1) ds :=
    fun z => ⟨((0 : Fin (q + 1)), z.1),
      openForest m i (q + 2) (L := PUnit.unit :: L) (0, cs.map Fin.succ) ◁
        mergeHead l μ (slots a q) ≫ (mapStep (pantsAssoc α (slots a q)) z.2).hom⟩
  suffices key : ∀ (ds : NestColouring (q + 1) L)
      (j : Fp ≫ pantsHead m (slots a q) ≅ openForest m i (q + 1) ds),
      (⟨ds, (α_ _ _ _).symm ≪≫ whiskerRightIso
          (mapCell (ColourMap.add m i (q + 1)) (Iso.refl _) cs) _ ≪≫ j⟩ :
        Σ ds : NestColouring (q + 1) L, openForest m i (q + 1) cs ≫
          cupHead i (slots a (q + 1)) ≫ pantsHead m (slots a q) ≅ openForest m i (q + 1) ds) =
        ⟨cs, whiskerLeftIso _ (pantsLeftUnit l (slots a q)) ≪≫ ρ_ _⟩ →
      _ = step ⟨ds, j⟩ from key _ _ (mapped_add_join hb hs cs)
  intro ds j h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  refine Sigma.ext rfl (heq_of_eq ?_)
  simp only [step]
  rw [mapStep_join ht _ j (eq_of_heq h), Iso.symm_hom, whiskerRightIso_inv]
  exact capCupMu_eq (capHeadNat e _) (cupHeadNat i _) (pantsLeftUnit l (slots a q)) _ _ _
    (capMu_natural μ _)

/-- **A born cap and cup at the head split the newest colour.** -/
theorem capCupSplit_openForest (μ' : 𝟙 a ⟶ e ≫ i) (ht : HeadTriangle α l r (slots a q))
    (hb : BraidUnit α l β) (hs : (ColourMap.transpose (m := m) q).IsNatural α l)
    (cs : NestColouring (q + 1) L) :
    (⟨((0 : Fin (q + 1)), cs),
      (λ_ _).inv ≫ capSplit μ' _ ▷ _ ≫ (α_ _ _ _).hom ≫
        capHead e _ ◁ (unitCell l (0 : Fin (q + 1)) cs).hom ≫ (capCell e r cs).hom⟩ :
      Σ ds : NestColouring (q + 1) (PUnit.unit :: L), openForest m i (q + 1) ds ⟶
        openForest m i (q + 2) (L := PUnit.unit :: L) (0, cs.map Fin.succ) ≫
          capHead e (slots a (q + 1))) =
      ⟨NestColouring.map (L := PUnit.unit :: L) (joinFun q) (0, cs.map Fin.succ),
        (mapCell (ColourMap.join α β q) (addJoin l q) (L := PUnit.unit :: L)
          (0, cs.map Fin.succ)).inv ≫
        openForest m i (q + 2) (L := PUnit.unit :: L) (0, cs.map Fin.succ) ◁
          splitHead l μ' (slots a q)⟩ := by
  let Fp := openForest m i (q + 2) (cs.map Fin.succ)
  let step : (Σ ds : NestColouring (q + 1) L,
        Fp ≫ pantsHead m (slots a q) ≅ openForest m i (q + 1) ds) →
      Σ ds : NestColouring (q + 1) (PUnit.unit :: L), openForest m i (q + 1) ds ⟶
        openForest m i (q + 2) (L := PUnit.unit :: L) (0, cs.map Fin.succ) ≫
          capHead e (slots a (q + 1)) :=
    fun z => ⟨((0 : Fin (q + 1)), z.1), (mapStep (pantsAssoc α (slots a q)) z.2).inv ≫
      openForest m i (q + 2) (L := PUnit.unit :: L) (0, cs.map Fin.succ) ◁
        splitHead l μ' (slots a q)⟩
  suffices key : ∀ (ds : NestColouring (q + 1) L)
      (j : Fp ≫ pantsHead m (slots a q) ≅ openForest m i (q + 1) ds),
      (⟨ds, (α_ _ _ _).symm ≪≫ whiskerRightIso
          (mapCell (ColourMap.add m i (q + 1)) (Iso.refl _) cs) _ ≪≫ j⟩ :
        Σ ds : NestColouring (q + 1) L, openForest m i (q + 1) cs ≫
          cupHead i (slots a (q + 1)) ≫ pantsHead m (slots a q) ≅ openForest m i (q + 1) ds) =
        ⟨cs, whiskerLeftIso _ (pantsLeftUnit l (slots a q)) ≪≫ ρ_ _⟩ →
      _ = step ⟨ds, j⟩ from key _ _ (mapped_add_join hb hs cs)
  intro ds j h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj h
  refine Sigma.ext rfl (heq_of_eq ?_)
  simp only [step]
  rw [mapStep_join ht _ j (eq_of_heq h), Iso.symm_inv, whiskerRightIso_hom]
  exact capCupSplit_eq (capHeadNat e _) (cupHeadNat i _) (pantsLeftUnit l (slots a q)) _ _ _
    (capSplit_natural μ' _)

end BordismPresentation.Push.Forest
