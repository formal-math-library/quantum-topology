import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Members
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.ExchangeMoves

/-!
# Letters past the new pair

A letter in front of the new pair, and then a second, slide past it along words of exchanges. So
the slide of two letters past the new pair agrees, its member being the cell of a move of words.

## Main results

* `CobordismLow.Inserted.slide_ins`: the slide of an exchange past the new pair.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u o g

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {G : List O → List O → Type g}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {d : unit ⟶ tensorObj (obj a) (obj b)}
  {C : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}

/-- The word by which a letter behind an inserted pair comes to its front. -/
@[reducible]
def shiftWord (a b x : O) (L : List O) : SwapWord (a :: b :: x :: L) (x :: a :: b :: L) :=
  .comp (.lift a (.swap b x L)) (.swap a x (b :: L))

/-- The path of the word of a shift names it by the unitors. -/
theorem pathIso_shiftWord (x : O) (L : List O) :
    ((shiftWord a b x L).pathIso hom).hom =
      tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj x) (nest obj L)) ◁
        (ρ_ (swapHead (obj a) (obj x) (tensorObj (obj b) (nest obj L)))).inv := by
  have hl : tensorIso (Iso.refl (𝟙 (obj a))) (ρ_ ((SwapWord.swap b x L).eval obj)).symm ≪≫
      ((SwapWord.swap b x L).path.evalLift obj hom a).symm =
      (ρ_ (tensorHom (𝟙 (obj a)) ((SwapWord.swap b x L).eval obj))).symm := by
    rw [evalLift_single, Iso.trans_symm, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
  simp only [shiftWord, SwapWord.pathIso, Layers.evalAppend]
  rw [hl]
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The new pair behind a letter is shifted to the head. -/
theorem insertSplitIso_cons_ins (x : O) (L : List O) :
    (insertSplitIso (G := G) hom d (.cons x (.of (.ins L)))).hom =
      (coevHeadShift d (obj x) (nest obj L)).hom ≫ coevHead d (tensorObj (obj x) (nest obj L)) ◁
        ((shiftWord a b x L).pathIso hom).hom := by
  have h : tensorHom₂ (𝟙 (𝟙 (obj x))) (ρ_ (coevHead d (nest obj L))).inv ≫
      (compTensorLeft (obj x) (coevHead d (nest obj L)) (𝟙 _)).inv =
      (ρ_ (tensorHom (𝟙 (obj x)) (coevHead d (nest obj L)))).inv ≫
        tensorHom (𝟙 (obj x)) (coevHead d (nest obj L)) ◁ (tensorId (obj x) _).inv := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
      ← compTensorLeft_comp_id (obj x) (coevHead d (nest obj L)), Category.assoc, Category.assoc,
      ← tensorLeft_comp, Iso.hom_inv_id, HomFunctor.tensorHom₂_id, Category.comp_id]
  rw [pathIso_shiftWord]
  simp only [insertSplitIso, InsertSplit.consIso]
  generalize coevHeadShift d (obj x) (nest obj L) = S
  generalize
    compTensorLeft (obj x) (coevHead d (nest obj L)) (𝟙 (nest obj (a :: b :: L))) = K at h ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Layers.evalLift, Iso.symm_inv, tensorIso_left_hom]
  erw [reassoc_of% h]
  generalize tensorId (obj x) (tensorObj (obj a) (tensorObj (obj b) (nest obj L))) = t
  calc
    _ = 𝟙 _ ⊗≫ (tensorHom (𝟙 (obj x)) (coevHead d (nest obj L)) ◁ t.inv ≫
          S.hom ▷ tensorHom (𝟙 (obj x)) (𝟙 _)) ⊗≫
          coevHead d _ ◁ tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj x) (nest obj L)) ◁
            swapHead (obj a) (obj x) (tensorObj (obj b) (nest obj L)) ◁ t.hom ⊗≫ 𝟙 _ := by
        bicategory
    _ = 𝟙 _ ⊗≫ S.hom ⊗≫ coevHead d _ ◁ tensorHom (𝟙 (obj a)) (swapHead (obj b) (obj x)
          (nest obj L)) ◁ swapHead (obj a) (obj x) (tensorObj (obj b) (nest obj L)) ◁
            (t.inv ≫ t.hom) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A shifted pair behind a second letter, the inner shift through a comparison of paths. -/
theorem shift_twice_step (x : M) {p q r s t : M} {P : p ⟶ q} {F : p ⟶ r} {W A : q ⟶ r}
    {C' : tensorObj x p ⟶ s} {f₁ : s ⟶ t} {f₂ : t ⟶ tensorObj x q}
    {Al : tensorObj x q ⟶ tensorObj x r} (j : F ≅ P ≫ W) (π : W ≅ A)
    (S : tensorHom (𝟙 x) P ≅ C' ≫ f₁ ≫ f₂) (E : Al ≅ tensorHom (𝟙 x) A) :
    tensorHom₂ (𝟙 (𝟙 x)) (j.hom ≫ P ◁ π.hom) ≫ (compTensorLeft x P A).inv ≫ S.hom ▷ _ ≫
        (α_ _ _ _).hom ≫ C' ◁ ((α_ _ _ _).hom ≫ f₁ ◁ f₂ ◁ E.inv) =
      ((α_ _ _ _).symm ≪≫ whiskerRightIso S.symm _ ≪≫ compTensorLeft x P W ≪≫
          tensorIso (Iso.refl _) j.symm).inv ≫
        C' ◁ ((f₁ ◁ (ρ_ f₂).inv) ▷ _ ≫ (f₁ ≫ f₂ ≫ 𝟙 _) ◁ (tensorHom₂ (𝟙 (𝟙 x)) π.hom ≫ E.inv) ≫
          (α_ _ _ _).hom ≫ f₁ ◁ ((α_ _ _ _).hom ≫ f₂ ◁ (λ_ _).hom)) := by
  have h := HomFunctor.compTensorLeft_natural_right x P π.hom
  generalize compTensorLeft x P W = K, compTensorLeft x P A = K' at h ⊢
  rw [tensorLeft_comp]
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Category.assoc]
  change _ = (tensorHom₂ (𝟙 (𝟙 x)) j.hom) ≫ _
  congr 1
  rw [← cancel_epi K.hom, ← reassoc_of% h, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
    whisker_exchange_assoc]
  bicategory

/-- Two letters in front of the new pair slide past it. -/
theorem insertSplitIso_cons_cons_ins (y x : O) (L : List O) :
    (insertSplitIso (G := G) hom d (.cons y (.cons x (.of (.ins L))))).hom =
      (coevHeadSlideTwice obj d y x L).inv ≫
        coevHead d (nest obj (y :: x :: L)) ◁ ((slideTwiceBackWord a b y x L).pathIso hom).hom := by
  have h₁ := insertSplitIso_cons_ins (G := G) (hom := hom) (d := d) x L
  have hp := pathIso_shiftWord (hom := hom) (a := a) (b := b) y (x :: L)
  have hs := shift_twice_step (obj y) (coevHeadShift d (obj x) (nest obj L))
    ((shiftWord a b x L).pathIso hom) (coevHeadShift d (obj y) (nest obj (x :: L)))
    (Layers.evalLift obj hom y (shiftWord a b x L).path)
  have e : (slideTwiceBackWord a b y x L).pathIso hom =
      whiskerRightIso ((shiftWord a b y (x :: L)).pathIso hom) _ ≪≫
        whiskerLeftIso _ (tensorIso (Iso.refl _) ((shiftWord a b x L).pathIso hom) ≪≫
          (Layers.evalLift obj hom y (shiftWord a b x L).path).symm) ≪≫
        ((shiftWord a b y (x :: L)).path.evalAppend obj hom _).symm := rfl
  refine Eq.trans ?_ (hs.trans ?_)
  · exact congrArg (fun z => tensorHom₂ (𝟙 (𝟙 (obj y))) z ≫ _) h₁
  · rw [e, Iso.trans_hom, Iso.trans_hom, whiskerRightIso_hom, hp]
    rfl

/-- An exchange passing a shifted pair, through comparisons of words and paths. -/
theorem slide_ins_step {B : Type u} [Bicategory.{w, v} B] {x₀ x₁ y₀ y₁ p₀ p₁ : B} {σ : x₀ ⟶ y₀}
    {σ' : x₁ ⟶ y₁} {F : y₀ ⟶ y₁} {F' : x₀ ⟶ x₁} {C₁ : y₀ ⟶ p₁} {C₀ : x₀ ⟶ p₀} {H Hp : p₀ ⟶ p₁}
    {W V : p₁ ⟶ y₁} {W' V' : p₀ ⟶ x₁} {V'σ : p₀ ⟶ y₁} {N : σ ≫ C₁ ≅ C₀ ≫ H}
    (S : C₁ ≫ W ≅ F) (S' : C₀ ≫ W' ≅ F') (π : W ≅ V) (π' : W' ≅ V') (πH : H ≅ Hp)
    (EH : H ≫ V ≅ Hp ≫ V) (hEH : EH.hom = πH.hom ▷ V) (E' : V'σ ≅ V' ≫ σ' ≫ 𝟙 y₁)
    (m : H ≫ W ≅ W' ≫ σ')
    (X : σ ≫ F ⟶ F' ≫ σ') (hm : σ ◁ S.inv ≫ (α_ _ _ _).inv ≫ N.hom ▷ W ≫ (α_ _ _ _).hom ≫
      C₀ ◁ m.hom ≫ (α_ _ _ _).inv ≫ S'.hom ▷ σ' = X) :
    σ ◁ ((S.inv ≫ C₁ ◁ π.hom) ▷ 𝟙 y₁ ≫ (α_ _ _ _).hom ≫ C₁ ◁ (ρ_ V).hom) ≫ (α_ _ _ _).inv ≫
        N.hom ▷ V ≫ (α_ _ _ _).hom ≫
        C₀ ◁ ((whiskerRightIso πH W ≪≫ whiskerLeftIso Hp π ≪≫ EH.symm).inv ≫ m.hom ≫
          (whiskerRightIso π' σ' ≪≫ whiskerLeftIso V' (ρ_ σ').symm ≪≫ E'.symm).hom) =
      σ ◁ (ρ_ F).hom ≫ X ≫ F' ◁ (ρ_ σ').inv ≫ (S'.inv ≫ C₀ ◁ π'.hom) ▷ (σ' ≫ 𝟙 y₁) ≫
        (α_ _ _ _).hom ≫ C₀ ◁ E'.inv := by
  subst hm
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, hEH]
  calc
    _ = 𝟙 _ ⊗≫ σ ◁ S.inv ⊗≫ ((σ ≫ C₁) ◁ π.hom ≫ N.hom ▷ V) ⊗≫
          C₀ ◁ ((πH.hom ▷ V ≫ Hp ◁ π.inv) ≫ πH.inv ▷ W) ⊗≫
          C₀ ◁ m.hom ⊗≫ C₀ ◁ π'.hom ▷ σ' ⊗≫ C₀ ◁ E'.inv := by bicategory
    _ = 𝟙 _ ⊗≫ σ ◁ S.inv ⊗≫ N.hom ▷ W ⊗≫ C₀ ◁ H ◁ (π.hom ≫ π.inv) ⊗≫
          C₀ ◁ (πH.hom ≫ πH.inv) ▷ W ⊗≫
          C₀ ◁ m.hom ⊗≫ C₀ ◁ π'.hom ▷ σ' ⊗≫ C₀ ◁ E'.inv := by
        rw [whisker_exchange, ← whisker_exchange πH.hom]; bicategory
    _ = 𝟙 _ ⊗≫ σ ◁ S.inv ⊗≫ N.hom ▷ W ⊗≫ C₀ ◁ m.hom ⊗≫ (S'.hom ≫ S'.inv) ▷ σ' ⊗≫
          C₀ ◁ π'.hom ▷ σ' ⊗≫ C₀ ◁ E'.inv := by
        rw [Iso.hom_inv_id π, Iso.hom_inv_id πH, Iso.hom_inv_id S']; bicategory
    _ = _ := by bicategory

/-- An exchange slides past the new pair, by the move of the slides of both letters. -/
theorem Inserted.slide_ins (hsw : SlideTwiceCoev obj d)
    (hw : ∀ {L L' : List O} {u u' : SwapWord L L'} (m : SwapMove u u'),
      C ((u.pathIso hom).symm ≪≫ m.eval obj ≪≫ u'.pathIso hom))
    (x y : O) (L : List O) :
    Inserted d C ((Move.slide (G := InsertLayer a b G) x y (.of (.ins L))).eval obj
      (InsertLayer.eval hom d)) := by
  obtain ⟨m, hm⟩ := hsw x y L
  refine (Agrees.once (hw m)).of_eq ?_
  replace hm := congrArg Iso.hom hm
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at hm
  have hEH : ((SwapWord.lift a (SwapWord.lift b (.swap x y L))).path.evalAppend obj hom
      ((slideTwiceBackWord a b y x L).path (G := G))).hom =
      (SwapWord.pathIso hom (G := G) (.lift a (.lift b (.swap x y L)))).hom ▷
        (slideTwiceBackWord a b y x L).path.eval obj hom := by
    have e : ∀ (u : O) {K K' : List O} (f : Layer G K K'),
        tensorIso (Iso.refl (𝟙 (obj u))) (ρ_ (f.eval obj hom)).symm ≪≫
          ((Layers.single f).evalLift obj hom u).symm = (ρ_ _).symm := by
      intro u K K' f
      rw [evalLift_single, Iso.trans_symm, ← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans]
    simp only [SwapWord.pathIso]
    erw [e b (.swap x y L), e a (.cons b (.swap x y L))]
    have e₂ : ∀ {K K' K'' : List O} (f : Layer G K K') (r : Layers G K' K''),
        ((Layers.single f).evalAppend obj hom r).hom =
          (ρ_ (f.eval obj hom)).inv ▷ r.eval obj hom := by
      intro K K' K'' f r
      simp only [Layers.evalAppend, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
        Layers.eval]
      bicategory
    exact e₂ _ _
  have hev : (ρ_ ((slideTwiceBackWord a b y x L).path.eval obj hom)).hom =
      ((slideTwiceBackWord a b y x L).path.evalAppend obj hom (Layers.nil (G := G) _)).inv := by
    rw [← cancel_epi ((slideTwiceBackWord a b y x L).path.evalAppend obj hom (.nil _)).hom,
      Iso.hom_inv_id]
    exact (Layers.evalAppend_nil _).trans (eqToHom_refl _ _)
  have key := slide_ins_step (coevHeadSlideTwice obj d y x L) (coevHeadSlideTwice obj d x y L)
    ((slideTwiceBackWord a b y x L).pathIso hom (G := G))
    ((slideTwiceBackWord a b x y L).pathIso hom (G := G))
    ((SwapWord.lift a (SwapWord.lift b (.swap x y L))).pathIso hom (G := G))
    (((SwapWord.lift a (SwapWord.lift b (.swap x y L))).path (G := G)).evalAppend obj hom
      (slideTwiceBackWord a b y x L).path) hEH
    ((slideTwiceBackWord a b x y L).path.evalAppend obj hom (Layers.single (G := G) (.swap x y _)))
    (m.eval obj) _ hm
  rw [← insertSplitIso_cons_cons_ins y x L, ← insertSplitIso_cons_cons_ins x y L, hev] at key
  rw [Iso.trans_hom, Iso.symm_hom, Iso.eq_inv_comp]
  refine (Eq.trans ?_ key).trans ?_
  · simp only [extractIso, Extracted.consIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id, Category.assoc,
      show insertSplitIso (G := G) hom d (.swap x y L) = Iso.refl _ from rfl]
    rfl
  · simp only [extractIso, Extracted.consIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.comp_id, Category.assoc,
      show insertSplitIso (G := G) hom d (.swap x y (a :: b :: L)) = Iso.refl _ from rfl, Move.eval]

end CobordismLow
