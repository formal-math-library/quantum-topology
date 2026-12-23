/-
The laws of the merge and the exchange of one colour in front of any product of letters.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ActNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadIdentities
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HexagonHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.IdNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairBehind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassMerge
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PentagonHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Triangles
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.JoinInputs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ExchangeMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TripleLantern

/-!
# The laws of merges and exchanges of one colour

In front of any product of letters merges commute with what follows them, merges of one colour are
associative and absorb an exchange before them, and a letter passes a merged pair as it passes the
two letters.  For the last law the square of the product into the slots carries the passage at
the slots to the passage in front of the product.  With the lantern these laws keep the twists of
segments.

## Main definitions

* `Push.Move.exchangeBase`, `Push.Move.mergeBase`, `Push.productSquare`: the exchange and the merge
  at the target and the square of a product to it.

## Main results

* `Push.Move.pull_merge_natural`: a merge commutes with what follows it.
* `Push.Move.agrees_merge_pass`: a letter passes a merged pair as it passes the two letters.
* `Push.isMergeAssociative_merge`, `Push.isExchangeAbsorbed_merge`,
  `Push.isCompatible_pass_merge_of_ribbon`: the inputs for the data of a presentation.
* `Push.hasSegmentLaws`: the laws of segments of one colour.
-/

universe w v u₁

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

variable {M : Type u₁} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y Y' : M}
  {p : tensorObj a X ⟶ X} {m : tensorObj a a ⟶ a} {f : Y ⟶ X} {f' : Y' ⟶ X}

/-- Identity squares of an action commute with any merge of it. -/
theorem isCompatible_carriesId_merge (μ : Forest.Carries (Forest.pantsHead m X) p p) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (Forest.Carries.id p))
        (Forest.Carries.id p))
      (BicatSquare.paste (Forest.pantsHeadNat m (𝟙 X)) (Forest.Carries.id p)) μ μ := by
  rw [Forest.tensor_carriesId, Forest.pantsHeadNat_id, BicatSquare.paste_changeSides,
    BicatSquare.paste_changeSides, BicatSquare.paste_idSides, BicatSquare.paste_idSides]
  exact BicatSquare.isCompatible_changeSides_idSides _

/-- **A merge commutes with what follows it.** -/
theorem Move.pull_merge_natural (μ : Forest.Carries (Forest.pantsHead m X) p p) (ν : Move f f')
    (x : Aut (cons p f)) :
    (ν.lift.lift).pull ((Move.merge f μ).pull x) =
      (Move.merge f' μ).pull ((ν.lift (p := p)).pull x) := by
  have h : Move.Agrees ((Move.merge f μ).comp (ν.lift.lift))
      ((ν.lift (p := p)).comp (Move.merge f' μ)) := by
    refine Move.agrees_of_square _ _ _ _ (Forest.pantsHeadNat m ν.map) ?_
    simp only [Move.square_lift]
    exact Forest.isCompatible_mergeHead ν.square (Forest.Carries.id p)
      (isCompatible_carriesId_merge μ)
  rw [← Move.pull_comp, h.pull_eq, Move.pull_comp]

/-- The iso of a merge is a composite of carrying squares, inverted. -/
theorem Move.merge_iso_eq (μ : Forest.Carries (Forest.pantsHead m X) p p) (f : Y ⟶ X) :
    (Move.merge f μ).iso = (Forest.Carries.comp (Forest.pantsHeadNat m f) μ).symm := by
  ext
  simp [Move.merge, BicatSquare.comp]

variable (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)

/-- An associative merge is associative in front of any product. -/
theorem Move.merge_assoc_iso {μ : Forest.Carries (Forest.pantsHead m X) p p}
    (hA : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) μ) μ)
      (BicatSquare.paste (Forest.pantsHeadNat m p) μ) (Forest.pantsAssoc α X) μ)
    (f : Y ⟶ X) :
    ((Move.merge f μ).comp (Move.merge f μ).lift).iso =
      whiskerRightIso (Forest.pantsAssoc α Y) (cons p f) ≪≫
        ((Move.merge f μ).comp (Move.merge (cons p f) μ)).iso := by
  refine Iso.ext ?_
  change (α_ _ _ _).hom ≫ tensorHom (𝟙 a) (Forest.pantsHead m Y) ◁ (Move.merge f μ).iso.hom ≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft a _ _ ≪≫
        tensorIso (Iso.refl (𝟙 a)) (Move.merge f μ).iso) p).hom =
    (Forest.pantsAssoc α Y).hom ▷ cons p f ≫ (α_ _ _ _).hom ≫
      Forest.pantsHead m (tensorObj a Y) ◁ (Move.merge f μ).iso.hom ≫
        (Move.merge (cons p f) μ).iso.hom
  simp only [Move.merge_iso_eq]
  refine (cancel_epi ((Forest.pantsAssoc α Y).inv ▷ cons p f)).1 ?_
  simp only [inv_hom_whiskerRight_assoc]
  exact Forest.pantsCarries_assoc α hA f

/-- A merge absorbs the passage of its colour by itself in front of any product. -/
theorem Move.merge_exchange_iso (β : m ≅ braiding a a ≫ m) {q : ℕ} (c : Fin q)
    (f : Y ⟶ Forest.slots a q) :
    ((Move.merge f (Forest.merge m α q c)).comp (Move.exchange f (Forest.pass m α β q c c))).iso =
      whiskerRightIso (Forest.pantsBraid m β Y).symm (cons (Forest.act m q c) f) ≪≫
        (Move.merge f (Forest.merge m α q c)).iso := by
  refine Iso.ext ?_
  change (α_ _ _ _).hom ≫
      swapHead a a Y ◁ (Move.merge f (Forest.merge m α q c)).iso.hom ≫
        (Move.exchange f (Forest.pass m α β q c c)).iso.hom =
    (Forest.pantsBraid m β Y).inv ▷ cons (Forest.act m q c) f ≫
      (Move.merge f (Forest.merge m α q c)).iso.hom
  refine (cancel_epi ((Forest.pantsBraid m β Y).hom ▷ cons (Forest.act m q c) f)).1 ?_
  refine Eq.trans ?_ (hom_inv_whiskerRight_assoc _ _ _).symm
  rw [show Forest.pass m α β q c c = Forest.passSelf m α β q c from dif_pos rfl]
  exact Forest.exchange_absorbed _ _ _ _ _ _ (Forest.pantsBraid_natural β f)

section Pass

variable {r : tensorObj a X ⟶ X} (μ : Forest.Carries (Forest.pantsHead m X) p p)
  (σ : Forest.Carries (Forest.shift r) r p)

/-- The exchange at the target itself. -/
abbrev Move.exchangeBase : Move (cons p r) (cons r p) where
  map := swapHead a a X
  iso := (α_ _ _ _).symm ≪≫ σ.symm

/-- The merge at the target itself. -/
abbrev Move.mergeBase : Move p (cons p p) where
  map := Forest.pantsHead m X
  iso := μ.symm

/-- A product as a square to the target. -/
abbrev productSquare (r : tensorObj a X ⟶ X) (f : Y ⟶ X) :
    BicatSquare (cons r f) r (tensorHom (𝟙 a) f) (𝟙 X) :=
  (ρ_ _).symm

omit [SymmetricMonoidalBicategory M] in
/-- Compatible squares of moves one after the other. -/
theorem isCompatible_moveComp {Z Z' Z'' : M} {g : Z ⟶ X} {g' : Z' ⟶ X} {g'' : Z'' ⟶ X}
    {W W' W'' : M} {k : W ⟶ X} {k' : W' ⟶ X} {k'' : W'' ⟶ X} {ν : Move g g'} {ν' : Move g' g''}
    {η : Move k k'} {η' : Move k' k''} {u : W ⟶ Z} {u' : W' ⟶ Z'} {u'' : W'' ⟶ Z''}
    {U : BicatSquare k g u (𝟙 X)} {U' : BicatSquare k' g' u' (𝟙 X)}
    {U'' : BicatSquare k'' g'' u'' (𝟙 X)} {s : BicatSquare η.map ν.map u' u}
    {s' : BicatSquare η'.map ν'.map u'' u'}
    (h : BicatSquare.IsCompatible (BicatSquare.paste s U) U' η.iso ν.iso)
    (h' : BicatSquare.IsCompatible (BicatSquare.paste s' U') U'' η'.iso ν'.iso) :
    BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.paste s' s) U) U''
      (η.comp η').iso (ν.comp ν').iso :=
  (BicatSquare.isCompatible_paste_assoc s' s U).trans ((h.pasteLeft s').trans h')

/-- Compatible squares of a move behind a letter. -/
theorem isCompatible_moveLift {Z Z' : M} {g : Z ⟶ X} {g' : Z' ⟶ X} {W W' : M} {k : W ⟶ X}
    {k' : W' ⟶ X} {ν : Move g g'} {η : Move k k'} {u : W ⟶ Z} {u' : W' ⟶ Z'}
    {U : BicatSquare k g u (𝟙 X)} {U' : BicatSquare k' g' u' (𝟙 X)}
    {s : BicatSquare η.map ν.map u' u} (e : Forest.Carries r r (𝟙 X))
    (h : BicatSquare.IsCompatible (BicatSquare.paste s U) U' η.iso ν.iso) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s) (Forest.stepSquare U e))
      (Forest.stepSquare U' e) (η.lift (p := r)).iso (ν.lift (p := r)).iso :=
  (BicatSquare.isCompatible_paste_assoc _ _ _).symm.trans
    (((isCompatible_compTensorLeft _ _ _).trans
      ((BicatSquare.isCompatible_refl _).tensor h)).pasteRight e)

/-- The exchange in front of a product lies over that at the target. -/
theorem isCompatible_exchangeBase (f : Y ⟶ X) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) f)
        (Forest.stepSquare (productSquare r f) (Forest.Carries.id p)))
      (Forest.stepSquare (productSquare p f) (Forest.Carries.id r))
      (Move.exchange f σ).iso (Move.exchangeBase σ).iso := by
  have hq : ∀ (q r : tensorObj a X ⟶ X),
      Forest.stepSquare (productSquare r f) (Forest.Carries.id q) =
        (Move.lift (p := q)
          ({ map := tensorHom (𝟙 a) f, iso := Iso.refl _ } : Move r (cons r f))).square := by
    intro q r
    rw [Move.square_lift]
    congr 1
    ext; simp [Move.square]
  rw [hq, hq]
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, Move.square, Move.lift, Move.exchange,
    Iso.trans_refl, tensorIso_refl]
  generalize swapHeadNat (𝟙 a) (𝟙 a) f = S
  generalize compTensorLeft a (tensorHom (𝟙 a) f) r = C, compTensorLeft a (tensorHom (𝟙 a) f) p = G
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ S.hom ▷ (tensorHom (𝟙 a) r ≫ p) ⊗≫
          swapHead a a Y ◁ (C.hom ≫ C.inv) ▷ p ⊗≫ S.inv ▷ (tensorHom (𝟙 a) r ≫ p) ⊗≫
          tensorHom (𝟙 a) (tensorHom (𝟙 a) f) ◁ σ.inv ⊗≫ G.hom ▷ r ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (S.hom ≫ S.inv) ▷ (tensorHom (𝟙 a) r ≫ p) ⊗≫
          tensorHom (𝟙 a) (tensorHom (𝟙 a) f) ◁ σ.inv ⊗≫ G.hom ▷ r ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The merge in front of a product lies over that at the target. -/
theorem isCompatible_mergeBase (f : Y ⟶ X) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (Forest.pantsHeadNat m f) (productSquare p f))
      (Forest.stepSquare (productSquare p f) (Forest.Carries.id p))
      (Move.merge f μ).iso (Move.mergeBase μ).iso := by
  have hq : Forest.stepSquare (productSquare p f) (Forest.Carries.id p) =
      (Move.lift (p := p)
        ({ map := tensorHom (𝟙 a) f, iso := Iso.refl _ } : Move p (cons p f))).square := by
    rw [Move.square_lift]
    congr 1
    ext; simp [Move.square]
  rw [hq]
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, Move.square, Move.lift, Move.merge,
    Iso.trans_refl, tensorIso_refl]
  generalize Forest.pantsHeadNat m f = S
  generalize compTensorLeft a (tensorHom (𝟙 a) f) p = C
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (S.hom ≫ S.inv) ▷ p ⊗≫
          tensorHom (𝟙 a) (tensorHom (𝟙 a) f) ◁ μ.inv ⊗≫ C.hom ▷ p ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A letter passes a merged pair at the target as it passes the two letters. -/
theorem merge_pass_base
    (hM : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) μ) σ)
      (BicatSquare.paste σ.shift μ) (Forest.pantsCarries m r) σ) :
    ((Move.merge r μ).comp (((Move.exchangeBase σ).lift (p := p)).comp (Move.exchange p σ))).iso =
      whiskerRightIso (Forest.pantsSlide m X) (cons p r) ≪≫
        ((Move.exchangeBase σ).comp ((Move.mergeBase μ).lift (p := r))).iso := by
  have hσ := congrArg Iso.inv (Forest.tensor_id_eq_compTensorLeft (a := a) σ)
  have hμ := congrArg Iso.inv (Forest.tensor_id_eq_compTensorLeft (a := a) μ)
  have hA := compTensorLeft_assoc a (swapHead a a X) (tensorHom (𝟙 a) r) p
  refine Iso.ext ?_
  replace hM : whiskerLeftIso _ σ ≪≫ BicatSquare.paste σ.shift μ =
      BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) μ) σ ≪≫
        whiskerRightIso (Forest.pantsCarries m r) p := Iso.ext hM
  replace hM := congrArg Iso.inv hM
  simp only [Forest.pantsCarries, Forest.shiftTwice, Forest.Carries.shift] at hM
  simp only [Move.comp, Move.lift, Move.merge, Move.exchange, Move.exchangeBase, Move.mergeBase]
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) σ = T,
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) μ = U at hσ hμ hM
  generalize Forest.pantsHeadNat m r = N, Forest.pantsSlide m X = θ,
    swapHeadNat (𝟙 a) (𝟙 a) p = S at hM ⊢
  generalize compTensorLeft a (swapHead a a X) (tensorHom (𝟙 a) r) = C₁,
    compTensorLeft a (swapHead a a X ≫ tensorHom (𝟙 a) r) p = C₂,
    compTensorLeft a (tensorHom (𝟙 a) r) p = C₃,
    compTensorLeft a (swapHead a a X) (tensorHom (𝟙 a) r ≫ p) = C₄,
    compTensorLeft a (tensorHom (𝟙 a) p) r = C₆,
    compTensorLeft a (tensorHom (𝟙 a) p) p = C₇,
    compTensorLeft a (Forest.pantsHead m X) p = C₈ at hσ hμ hA hM ⊢
  simp only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc] at hσ hμ
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Bicategory.whiskerLeft_id,
    whiskerLeftIso_inv, whiskerRightIso_inv, Iso.trans_inv, Iso.symm_inv] at hM ⊢
  change _ ≫ _ ≫ _ ≫ _ ◁ (_ ≫
      (C₄.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ _).inv ≫ σ.inv)) ▷ p) ≫ _ =
    _ ≫ _ ≫ _ ≫ _ ≫ (C₈.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) μ.inv) ▷ r
  have e₁ : C₄.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ _).inv ≫ σ.inv) =
      tensorHom (𝟙 a) (swapHead a a X) ◁ C₃.inv ≫ (α_ _ _ _).inv ≫
        C₁.hom ▷ tensorHom (𝟙 a) p ≫ T.inv ≫ C₆.hom := by
    have hA' : C₄.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv =
        tensorHom (𝟙 a) (swapHead a a X) ◁ C₃.inv ≫ (α_ _ _ _).inv ≫
          C₁.hom ▷ tensorHom (𝟙 a) p ≫ C₂.hom := by
      refine (Iso.cancel_iso_hom_right _ _
        (tensorIso (Iso.refl (𝟙 a)) (α_ (swapHead a a X) (tensorHom (𝟙 a) r) p))).1 ?_
      change (C₄.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv) ≫
          tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom =
        (_ ◁ C₃.inv ≫ _ ≫ _ ≫ C₂.hom) ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom
      simp only [Category.assoc]
      rw [hA, ← Forest.tensorId_comp₂, Iso.inv_hom_id, HomFunctor.tensorHom₂_id, Category.comp_id,
        Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
    rw [Forest.tensorId_comp₂, reassoc_of% hA', hσ]
    simp
  have e₂ : C₈.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) μ.inv = U.inv ≫ C₇.hom := by
    rw [hμ]; simp
  rw [e₁, e₂]
  let s' := swapHead a a (tensorObj a X)
  let w := tensorHom (𝟙 a) (swapHead a a X)
  let R₂ := tensorHom (𝟙 a) (tensorHom (𝟙 a) r)
  let P₁ := tensorHom (𝟙 a) (Forest.pantsHead m X)
  let P₂ := tensorHom (𝟙 a) (tensorHom (𝟙 a) p)
  have hK : 𝟙 (Forest.shift (Forest.shift r) ≫ Forest.pantsHead m X ≫ p) ⊗≫
      Forest.shift (Forest.shift r) ◁ μ.inv ⊗≫ s' ◁ T.inv ▷ p ⊗≫
      S.inv ▷ (tensorHom (𝟙 a) r ≫ p) ⊗≫ P₂ ◁ σ.inv ⊗≫ 𝟙 (P₂ ≫ tensorHom (𝟙 a) p ≫ r) =
      𝟙 (Forest.shift (Forest.shift r) ≫ Forest.pantsHead m X ≫ p) ⊗≫
        s' ◁ C₁.inv ▷ (Forest.pantsHead m X ≫ p) ⊗≫ (s' ≫ w) ◁ N.hom ▷ p ⊗≫
        θ.hom ▷ (tensorHom (𝟙 a) r ≫ p) ⊗≫ P₁ ◁ σ.inv ⊗≫ U.inv ▷ r ⊗≫
          𝟙 (P₂ ≫ tensorHom (𝟙 a) p ≫ r) := by
    refine Eq.trans ?_ ((congrArg (fun t =>
      𝟙 (Forest.shift (Forest.shift r) ≫ Forest.pantsHead m X ≫ p) ⊗≫ t ⊗≫
        𝟙 (P₂ ≫ tensorHom (𝟙 a) p ≫ r)) hM).trans ?_) <;>
      · dsimp [s', w, R₂, P₁, P₂]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ (s' ≫ w) ◁ N.inv ▷ p ⊗≫ (s' ≫ w ≫ R₂) ◁ μ.inv ⊗≫
          (s' ≫ w) ◁ (C₃.hom ≫ C₃.inv) ▷ p ⊗≫ s' ◁ C₁.hom ▷ (tensorHom (𝟙 a) p ≫ p) ⊗≫
          s' ◁ T.inv ▷ p ⊗≫ s' ◁ (C₆.hom ≫ C₆.inv) ▷ p ⊗≫
          S.inv ▷ (tensorHom (𝟙 a) r ≫ p) ⊗≫ P₂ ◁ σ.inv ⊗≫ C₇.hom ▷ r ⊗≫ 𝟙 _ := by
      dsimp [s', w, R₂, P₁, P₂]; bicategory
    _ = 𝟙 _ ⊗≫ (s' ≫ w) ◁ N.inv ▷ p ⊗≫
          s' ◁ ((w ≫ R₂) ◁ μ.inv ≫ C₁.hom ▷ (tensorHom (𝟙 a) p ≫ p)) ⊗≫
          s' ◁ T.inv ▷ p ⊗≫
          S.inv ▷ (tensorHom (𝟙 a) r ≫ p) ⊗≫ P₂ ◁ σ.inv ⊗≫ C₇.hom ▷ r ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id]; dsimp [s', w, R₂, P₁, P₂]; bicategory
    _ = 𝟙 _ ⊗≫ (s' ≫ w) ◁ N.inv ▷ p ⊗≫ s' ◁ C₁.hom ▷ (Forest.pantsHead m X ≫ p) ⊗≫
          (𝟙 (Forest.shift (Forest.shift r) ≫ Forest.pantsHead m X ≫ p) ⊗≫
            Forest.shift (Forest.shift r) ◁ μ.inv ⊗≫ s' ◁ T.inv ▷ p ⊗≫
            S.inv ▷ (tensorHom (𝟙 a) r ≫ p) ⊗≫ P₂ ◁ σ.inv ⊗≫
              𝟙 (P₂ ≫ tensorHom (𝟙 a) p ≫ r)) ⊗≫ C₇.hom ▷ r ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp [s', w, R₂, P₁, P₂]; bicategory
    _ = 𝟙 _ ⊗≫ (s' ≫ w) ◁ N.inv ▷ p ⊗≫
          s' ◁ (C₁.hom ≫ C₁.inv) ▷ (Forest.pantsHead m X ≫ p) ⊗≫ (s' ≫ w) ◁ N.hom ▷ p ⊗≫
          θ.hom ▷ (tensorHom (𝟙 a) r ≫ p) ⊗≫ P₁ ◁ σ.inv ⊗≫ U.inv ▷ r ⊗≫
            C₇.hom ▷ r ⊗≫ 𝟙 _ := by
      rw [hK]; dsimp [s', w, R₂, P₁, P₂]; bicategory
    _ = 𝟙 _ ⊗≫ (s' ≫ w) ◁ (N.inv ≫ N.hom) ▷ p ⊗≫
          θ.hom ▷ (tensorHom (𝟙 a) r ≫ p) ⊗≫ P₁ ◁ σ.inv ⊗≫ U.inv ▷ r ⊗≫
            C₇.hom ▷ r ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; dsimp [s', w, R₂, P₁, P₂]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; dsimp [s', w, R₂, P₁, P₂]; bicategory

variable
  (hM : BicatSquare.IsCompatible
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) μ) σ)
    (BicatSquare.paste σ.shift μ) (Forest.pantsCarries m r) σ)
include hM

/-- **A letter passes a merged pair as it passes the two letters.** -/
theorem Move.agrees_merge_pass (f : Y ⟶ X) :
    Move.Agrees
      ((Move.merge (cons r f) μ).comp
        (((Move.exchange f σ).lift (p := p)).comp (Move.exchange (cons p f) σ)))
      ((Move.exchange f σ).comp ((Move.merge f μ).lift (p := r))) := by
  have h₁ := isCompatible_moveLift (ν := Move.exchangeBase σ) (η := Move.exchange f σ)
    (s := swapHeadNat (𝟙 a) (𝟙 a) f) (Forest.Carries.id p) (isCompatible_exchangeBase σ f)
  have h₂ := Forest.isCompatible_exchangeHead (productSquare p f) (Forest.Carries.id r)
    (Forest.Carries.id p) (isCompatible_carriesId_pass σ)
  have h₃ := isCompatible_moveComp (ν := (Move.exchangeBase σ).lift (p := p))
    (ν' := Move.exchange p σ) (η := (Move.exchange f σ).lift (p := p))
    (η' := Move.exchange (cons p f) σ) h₁ h₂
  have h₄ := Forest.isCompatible_mergeHead (productSquare r f) (Forest.Carries.id p)
    (isCompatible_carriesId_merge μ)
  have hA := isCompatible_moveComp (ν := Move.merge r μ)
    (ν' := ((Move.exchangeBase σ).lift (p := p)).comp (Move.exchange p σ))
    (η := Move.merge (cons r f) μ)
    (η' := ((Move.exchange f σ).lift (p := p)).comp (Move.exchange (cons p f) σ)) h₄ h₃
  have h₅ := isCompatible_moveLift (ν := Move.mergeBase μ) (η := Move.merge f μ)
    (s := Forest.pantsHeadNat m f) (Forest.Carries.id r) (isCompatible_mergeBase μ f)
  have hB := isCompatible_moveComp (ν := Move.exchangeBase σ)
    (ν' := (Move.mergeBase μ).lift (p := r)) (η := Move.exchange f σ)
    (η' := (Move.merge f μ).lift (p := r)) (isCompatible_exchangeBase σ f) h₅
  rw [merge_pass_base μ σ hM] at hA
  have hθ := ((Forest.pantsSlide_natural m f).pasteRight
    (Forest.stepSquare (productSquare r f) (Forest.Carries.id p))).trans hB
  refine ⟨Forest.pantsSlide m Y, Iso.ext ?_⟩
  simp only [BicatSquare.IsCompatible] at hA hθ
  have k := hA.symm.trans hθ
  erw [cancel_epi] at k
  simp only [Bicategory.whiskerRight_id] at k
  exact (Iso.cancel_iso_inv_right _ _ (ρ_ _)).1 ((Iso.cancel_iso_hom_left (ρ_ _) _ _).1 k)

/-- The automorphisms of a letter and a merged pair are carried past each other alike. -/
theorem Move.pull_merge_pass (f : Y ⟶ X) (x : Aut (cons p (cons r f))) :
    (Move.exchange (cons p f) σ).pull (((Move.exchange f σ).lift (p := p)).pull
        ((Move.merge (cons r f) μ).pull x)) =
      ((Move.merge f μ).lift (p := r)).pull ((Move.exchange f σ).pull x) := by
  rw [← Move.pull_comp, ← Move.pull_comp, ← Move.pull_comp,
    ← (Move.agrees_merge_pass μ σ hM f).pull_eq]

end Pass

section Laws

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- The merges of a colour are associative in front of any product. -/
theorem isMergeAssociative_merge (hR : D.IsRibbon)
    (ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit)
    (c : Fin q) {Y : N.carrier} (f : Y ⟶ Forest.slots D.obj q) :
    IsMergeAssociative D (Forest.merge D.mul D.assoc q c) f :=
  Move.merge_assoc_iso D.assoc (Forest.isCompatible_merge_act
    (fun k => headPentagon_slots D (rigidityLaw_of_isRibbon hR) (pentagonLaw_of_isRibbon hR) k)
      ht q c) f

/-- The merges of a colour absorb its passage by itself in front of any product. -/
theorem isExchangeAbsorbed_merge (c : Fin q) {Y : N.carrier} (f : Y ⟶ Forest.slots D.obj q) :
    IsExchangeAbsorbed D (Forest.merge D.mul D.assoc q c)
      (Forest.pass D.mul D.assoc D.braid q c c) f :=
  Move.merge_exchange_iso D.assoc D.braid c f

/-- For ribbon data with natural transpositions, a colour passes two merged letters of any colour
as it passes the two letters. -/
theorem isCompatible_pass_merge_of_ribbon (hR : D.IsRibbon)
    (ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit)
    (x c : Fin q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (Forest.merge D.mul D.assoc q c))
        (Forest.pass D.mul D.assoc D.braid q x c))
      (BicatSquare.paste (Forest.pass D.mul D.assoc D.braid q x c).shift
        (Forest.merge D.mul D.assoc q c))
      (Forest.pantsCarries D.mul (Forest.act D.mul q x))
      (Forest.pass D.mul D.assoc D.braid q x c) := by
  have hγ : ∀ k, Forest.pantsBraid D.mul
      (Planar.reverseBraid N.symmetric.syllepsis D.mul D.braid :
        D.mul ≅ braiding D.obj D.obj ≫ D.mul) k =
      Forest.reverseAlong (swapHeadInvolution D.obj D.obj k)
        (Forest.pantsBraid D.mul D.braid k) := fun k => by
    rw [reverseBraid_eq]; exact Forest.pantsBraid_reverse D.braid k
  have hβ : ∀ k, Forest.pantsBraid D.mul D.braid k = Forest.reverseAlong
      (swapHeadInvolution D.obj D.obj k) (Forest.pantsBraid D.mul
        (Planar.reverseBraid N.symmetric.syllepsis D.mul D.braid :
          D.mul ≅ braiding D.obj D.obj ≫ D.mul) k) := fun k => by
    rw [hγ]
    exact (Forest.reverseAlong_reverseAlong _ (isZigzag_swapHeadInvolution _ _ k) _).symm
  have h := rigidityLaw_of_isRibbon hR
  exact Forest.isCompatible_pass_merge ht
    (fun k => Forest.isNatural_join (headPentagon_slots D h (pentagonLaw_of_isRibbon hR) 0)
      (headTriangle_slots D h (triangleLaw_of_isRibbon hR) 0)
      (headTriangle_slots D h (triangleLaw_of_isRibbon hR) 1) ht
      (headHexagon_slots D h D.braid (hexagonLaw_of_isRibbon hR) 0) (hβ _) k)
    (fun k => hγ _) x c

/-- **The laws of segments of one colour.**  For ribbon data whose braiding satisfies both
hexagons, with natural transpositions, merges and exchanges of one colour keep the twists of
segments. -/
theorem hasSegmentLaws (hR : D.IsRibbon)
    (h' : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    (ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit)
    (c : Fin q) :
    HasSegmentLaws D.mul c D.twist (Forest.merge D.mul D.assoc q c)
      (Forest.pass D.mul D.assoc D.braid q c c) where
  merge_natural ν x := Move.pull_merge_natural _ ν x
  exchange_natural ν x := Move.pull_exchange_natural _ ν x
  merge_assoc f x := by
    have h : Move.Agrees
        ((Move.merge f (Forest.merge D.mul D.assoc q c)).comp
          (Move.merge f (Forest.merge D.mul D.assoc q c)).lift)
        ((Move.merge f (Forest.merge D.mul D.assoc q c)).comp
          (Move.merge (cons (Forest.act D.mul q c) f) (Forest.merge D.mul D.assoc q c))) :=
      ⟨_, isMergeAssociative_merge hR ht c f⟩
    rw [← Move.pull_comp, ← Move.pull_comp, h.pull_eq]
  exchange_merge f := ⟨_, isExchangeAbsorbed_merge c f⟩
  skip_first f := skip_first_mem hR h' (isMergeAssociative_merge hR ht c f)
    (isExchangeAbsorbed_merge c _)
  skip_last f := skip_last_mem hR h' (isMergeAssociative_merge hR ht c f)
    (isExchangeAbsorbed_merge c _)
    (Move.pull_merge_pass _ _ (isCompatible_pass_merge_of_ribbon hR ht c c) f)

end Laws

end BordismPresentation.Push
