/-
Automorphisms of products of letters: a letter in front, loops of the first letter, merges.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Moves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PantsNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Basic
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths

/-!
# Products of letters

For an action `p : a ⊗ X ⟶ X` a 1-cell `f : Y ⟶ X` becomes `(1 ⊗ f) ≫ p` by a letter in front, as
an open forest does.  Automorphisms and moves of `f` are carried behind the letter, a loop of `a`
acts at the letter and commutes with everything, and the merge, the exchange and a pair at the
head carry the automorphisms of `f` to themselves.

## Main definitions

* `Push.cons`, `Push.behindLetter`, `Push.Move.lift`: a letter in front.
* `Push.letterLoop`: a loop at the first letter.
* `Push.Move.refl`: the move which changes nothing.
* `Push.Move.merge`, `Push.Move.exchange`: the two moves at the head.

## Main results

* `Push.Move.pull_lift`, `Push.Move.pull_lift_letterLoop`.
* `Push.commute_letterLoop`, `Push.letterLoop_hom`.
* `Push.Move.agrees_lift_comp`, `Push.Move.Agrees.lift`: lifting respects composites.
* `Push.Move.pull_merge_behind`, `Push.Move.pull_exchange_behind`,
  `Push.Move.pull_exchange_first`, `Push.Move.pull_exchange_second`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y Y' : M}
  (p : tensorObj a X ⟶ X)

/-- A letter in front of a product. -/
abbrev cons (f : Y ⟶ X) : tensorObj a Y ⟶ X :=
  tensorHom (𝟙 a) f ≫ p

/-- An automorphism of a product, behind a further letter. -/
def behindLetter (f : Y ⟶ X) : Aut f →* Aut (cons p f) where
  toFun x := whiskerRightIso (tensorIso (Iso.refl _) x) p
  map_one' := by
    refine Iso.ext ?_
    show tensorHom₂ (𝟙 (𝟙 a)) (𝟙 f) ▷ p = 𝟙 _
    rw [HomFunctor.tensorHom₂_id, id_whiskerRight]
  map_mul' x y := Iso.ext (by
    show tensorHom₂ (𝟙 (𝟙 a)) (y.hom ≫ x.hom) ▷ p =
      tensorHom₂ (𝟙 (𝟙 a)) y.hom ▷ p ≫ tensorHom₂ (𝟙 (𝟙 a)) x.hom ▷ p
    rw [← comp_whiskerRight, ← HomFunctor.tensorHom₂_comp, Category.id_comp])

@[simp]
theorem behindLetter_hom (f : Y ⟶ X) (x : Aut f) :
    (behindLetter p f x).hom = tensorHom₂ (𝟙 (𝟙 a)) x.hom ▷ p :=
  rfl

/-- A loop at the first letter. -/
def letterLoop (f : Y ⟶ X) : Aut (𝟙 a) →* Aut (cons p f) where
  toFun x := whiskerRightIso (tensorIso x (Iso.refl f)) p
  map_one' := by
    refine Iso.ext ?_
    show tensorHom₂ (𝟙 (𝟙 a)) (𝟙 f) ▷ p = 𝟙 _
    rw [HomFunctor.tensorHom₂_id, id_whiskerRight]
  map_mul' x y := Iso.ext (by
    show tensorHom₂ (y.hom ≫ x.hom) (𝟙 f) ▷ p =
      tensorHom₂ y.hom (𝟙 f) ▷ p ≫ tensorHom₂ x.hom (𝟙 f) ▷ p
    rw [← comp_whiskerRight, ← HomFunctor.tensorHom₂_comp, Category.id_comp])

/-- A loop of `a` as a loop of `a ⊗ Y`. -/
def headLoop (x : 𝟙 a ⟶ 𝟙 a) (Y : M) : 𝟙 (tensorObj a Y) ⟶ 𝟙 (tensorObj a Y) :=
  (tensorId a Y).inv ≫ tensorHom₂ x (𝟙 (𝟙 Y)) ≫ (tensorId a Y).hom

/-- A loop at the first letter is a loop at the source. -/
theorem tensorHom₂_eq_inLoop (x : 𝟙 a ⟶ 𝟙 a) (f : Y ⟶ X) :
    tensorHom₂ x (𝟙 f) = inLoop (headLoop x Y) (tensorHom (𝟙 a) f) := by
  have h := HomFunctor.tensorComp_natural x (𝟙 (𝟙 Y)) (𝟙 (𝟙 a)) (𝟙 f)
  simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, id_whiskerRight,
    Category.comp_id, Category.id_comp] at h
  have hl : (tensorComp (𝟙 a) (𝟙 Y) (𝟙 a) f).hom ≫ tensorHom₂ (λ_ (𝟙 a)).hom (λ_ f).hom =
      (tensorId a Y).hom ▷ tensorHom (𝟙 a) f ≫ (λ_ _).hom := by
    show _ ≫ tensor.map₂ (λ_ (𝟙 a ×ₘ f)).hom = _
    rw [tensor.map₂_left_unitor (𝟙 a ×ₘ f)]
    exact Iso.inv_hom_id_assoc _ _
  have hx : tensorHom₂ (x ▷ 𝟙 a) (𝟙 (𝟙 Y ≫ f)) ≫ tensorHom₂ (λ_ (𝟙 a)).hom (λ_ f).hom =
      tensorHom₂ (λ_ (𝟙 a)).hom (λ_ f).hom ≫ tensorHom₂ x (𝟙 f) := by
    rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp [unitors_equal]
  have e : (tensorHom₂ x (𝟙 (𝟙 Y))) ▷ tensorHom (𝟙 a) f ≫
        (tensorId a Y).hom ▷ tensorHom (𝟙 a) f ≫ (λ_ _).hom =
      ((tensorId a Y).hom ▷ tensorHom (𝟙 a) f ≫ (λ_ _).hom) ≫ tensorHom₂ x (𝟙 f) := by
    rw [← hl, reassoc_of% h, hx, Category.assoc]
  rw [inLoop, headLoop, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, e]
  simp

/-- The loop at the first letter, at the source of the product. -/
theorem letterLoop_hom (f : Y ⟶ X) (x : Aut (𝟙 a)) :
    (letterLoop p f x).hom = inLoop (headLoop x.hom Y) (cons p f) := by
  rw [inLoop_comp₁, ← tensorHom₂_eq_inLoop]
  rfl

/-- A loop at the first letter commutes with every automorphism of the product. -/
theorem commute_letterLoop (f : Y ⟶ X) (x : Aut (𝟙 a)) (y : Aut (cons p f)) :
    Commute (letterLoop p f x) y :=
  Iso.ext (by
    simp only [aut_mul_hom, letterLoop_hom, inLoop_natural])

variable {p} {f : Y ⟶ X} {f' : Y' ⟶ X}

/-- A move behind a further letter. -/
def Move.lift (μ : Move f f') : Move (cons p f) (cons p f') where
  map := tensorHom (𝟙 a) μ.map
  iso := (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) μ.iso) p

/-- Cells of a lifted move in front of the letter and the cells before it. -/
theorem Move.lift_natural (μ : Move f f') {η : 𝟙 a ⟶ 𝟙 a} {y : f ⟶ f} {y' : f' ⟶ f'}
    (h : μ.map ◁ y ≫ μ.iso.hom = μ.iso.hom ≫ y') :
    tensorHom (𝟙 a) μ.map ◁ (tensorHom₂ η y ▷ p) ≫ (μ.lift (p := p)).iso.hom =
      (μ.lift (p := p)).iso.hom ≫ tensorHom₂ η y' ▷ p := by
  have k := HomFunctor.tensorComp_natural (𝟙 (𝟙 a)) (𝟙 μ.map) η y
  simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp, Iso.symm_hom] at k
  simp only [Move.lift, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  congr 2
  rw [← Category.assoc, ← Category.assoc, k]
  simp only [Category.assoc]
  erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp,
    ← HomFunctor.tensorHom₂_comp]
  simp [h]

/-- A lifted move carries behind the letter what the move carries. -/
theorem Move.pull_lift (μ : Move f f') (x : Aut f) :
    (μ.lift (p := p)).pull (behindLetter p f x) = behindLetter p f' (μ.pull x) := by
  refine Iso.ext ?_
  rw [Move.pull_hom, Iso.inv_comp_eq, behindLetter_hom, behindLetter_hom]
  exact μ.lift_natural (by simp)

/-- A lifted move keeps the loops of the letter. -/
theorem Move.pull_lift_letterLoop (μ : Move f f') (x : Aut (𝟙 a)) :
    (μ.lift (p := p)).pull (letterLoop p f x) = letterLoop p f' x := by
  refine Iso.ext ?_
  rw [Move.pull_hom, Iso.inv_comp_eq]
  exact μ.lift_natural (by simp)

/-- A composite behind a letter, along the comparison of a composite tensored. -/
theorem Move.lift_comp_iso {Y'' : M} {f'' : Y'' ⟶ X} (μ : Move f f') (ν : Move f' f'') :
    ((μ.comp ν).lift (p := p)).iso =
      whiskerRightIso (compTensorLeft a ν.map μ.map).symm (cons p f) ≪≫
        ((μ.lift (p := p)).comp (ν.lift (p := p))).iso := by
  refine Iso.ext ?_
  have h := compTensorLeft_assoc a ν.map μ.map f
  have n := HomFunctor.compTensorLeft_natural_right a ν.map μ.iso.hom
  simp only [Move.comp, Move.lift]
  generalize compTensorLeft a ν.map μ.map = C₁ at h ⊢
  generalize compTensorLeft a (ν.map ≫ μ.map) f = C₂ at h ⊢
  generalize compTensorLeft a μ.map f = C₃ at h ⊢
  generalize compTensorLeft a ν.map (μ.map ≫ f) = C₄ at h n ⊢
  generalize compTensorLeft a ν.map f' = C₅ at n ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp]
  have e : C₂.hom ≫ tensorHom₂ (𝟙 (𝟙 a))
        ((α_ ν.map μ.map f).hom ≫ ν.map ◁ μ.iso.hom ≫ ν.iso.hom) =
      C₁.inv ▷ tensorHom (𝟙 a) f ≫ (α_ _ _ _).hom ≫ tensorHom (𝟙 a) ν.map ◁ C₃.hom ≫
        tensorHom (𝟙 a) ν.map ◁ tensorHom₂ (𝟙 (𝟙 a)) μ.iso.hom ≫ C₅.hom ≫
          tensorHom₂ (𝟙 (𝟙 a)) ν.iso.hom := by
    rw [reassoc_of% n, ← reassoc_of% h, inv_hom_whiskerRight_assoc]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  have e' := congrArg (fun t => (α_ (tensorHom (𝟙 a) (ν.map ≫ μ.map)) (tensorHom (𝟙 a) f) p).inv ≫
    t ▷ p) e
  simp only [comp_whiskerRight] at e'
  refine e'.trans ?_
  bicategory

/-- A composite behind a letter is the composite of the moves behind it. -/
theorem Move.agrees_lift_comp {Y'' : M} {f'' : Y'' ⟶ X} (μ : Move f f') (ν : Move f' f'') :
    Agrees ((μ.comp ν).lift (p := p)) ((μ.lift (p := p)).comp (ν.lift (p := p))) :=
  ⟨(compTensorLeft a ν.map μ.map).symm, μ.lift_comp_iso ν⟩

/-- A lifted composite carries automorphisms by the lifted moves in turn. -/
theorem Move.pull_lift_comp {Y'' : M} {f'' : Y'' ⟶ X} (μ : Move f f') (ν : Move f' f'')
    (x : Aut (cons p f)) :
    ((μ.comp ν).lift (p := p)).pull x = (ν.lift (p := p)).pull ((μ.lift (p := p)).pull x) := by
  rw [(Move.agrees_lift_comp μ ν).pull_eq, Move.pull_comp]

/-- Moves which agree agree behind a letter. -/
theorem Move.Agrees.lift {μ ν : Move f f'} (h : Agrees μ ν) :
    Agrees (μ.lift (p := p)) (ν.lift (p := p)) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨tensorIso (Iso.refl _) θ, Iso.ext ?_⟩
  have n := HomFunctor.compTensorLeft_natural_left a θ.hom f
  simp only [Move.lift, hθ]
  generalize compTensorLeft a μ.map f = C₁ at n ⊢
  generalize compTensorLeft a ν.map f = C₂ at n ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom, comp_whiskerRight]
  have e : C₁.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (θ.hom ▷ f ≫ ν.iso.hom) =
      tensorHom₂ (𝟙 (𝟙 a)) θ.hom ▷ tensorHom (𝟙 a) f ≫ C₂.hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) ν.iso.hom := by
    rw [reassoc_of% n]
    erw [← HomFunctor.tensorHom₂_comp]
    simp
  have e' := congrArg (fun t => (α_ (tensorHom (𝟙 a) μ.map) (tensorHom (𝟙 a) f) p).inv ≫ t ▷ p) e
  simp only [comp_whiskerRight] at e'
  refine e'.trans ?_
  rw [associator_inv_naturality_left_assoc]

/-- The move which changes nothing. -/
def Move.refl (f : Y ⟶ X) : Move f f where
  map := 𝟙 Y
  iso := λ_ f

omit [SymmetricMonoidalBicategory M] in
/-- The move which changes nothing keeps each automorphism. -/
@[simp]
theorem Move.pull_refl (f : Y ⟶ X) (x : Aut f) : (Move.refl f).pull x = x :=
  Iso.ext (by simp [Move.refl])

/-- The move which changes nothing does so behind a letter. -/
theorem Move.agrees_lift_refl (f : Y ⟶ X) :
    Agrees ((Move.refl f).lift (p := p)) (Move.refl (cons p f)) := by
  refine ⟨tensorId a Y, Iso.ext ?_⟩
  have hl : (compTensorLeft a (𝟙 Y) f).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (λ_ f).hom =
      (tensorId a Y).hom ▷ tensorHom (𝟙 a) f ≫ (λ_ _).hom := by
    have k : tensor.map₂ (λ_ (𝟙 a ×ₘ f)).hom = tensorHom₂ (λ_ (𝟙 a)).hom (λ_ f).hom := rfl
    rw [tensor.map₂_left_unitor (𝟙 a ×ₘ f)] at k
    simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      Category.assoc]
    erw [← HomFunctor.tensorHom₂_comp, Category.comp_id, Category.id_comp, ← k]
    exact Iso.inv_hom_id_assoc _ _
  simp only [Move.refl, Move.lift, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom] at hl ⊢
  rw [hl]
  bicategory

/-- Moves which undo each other undo each other behind a letter. -/
theorem Move.pull_lift_cancel {μ : Move f f'} {ν : Move f' f}
    (h : Agrees (μ.comp ν) (Move.refl f)) (x : Aut (cons p f)) :
    (ν.lift (p := p)).pull ((μ.lift (p := p)).pull x) = x := by
  rw [← Move.pull_lift_comp, h.lift.pull_eq]
  rw [(Move.agrees_lift_refl f).pull_eq, Move.pull_refl]

/-- The pants at the head are natural in cells behind them. -/
theorem pantsHeadNat_natural (m : tensorObj a a ⟶ a) {c c' : M} {h h' : c ⟶ c'} (ζ : h ⟶ h') :
    BicatSquare.IsNatural (Forest.pantsHeadNat m h) (Forest.pantsHeadNat m h')
      (tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ (𝟙 (𝟙 a)) ζ)) (tensorHom₂ (𝟙 (𝟙 a)) ζ) := by
  have hm : BicatSquare.IsNatural
      (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a))
      (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a))
      (tensorHom₂ (𝟙 (𝟙 a)) (𝟙 (𝟙 a))) (𝟙 (𝟙 a)) := by
    rw [HomFunctor.tensorHom₂_id]
    exact BicatSquare.isNatural_refl _
  exact (associatorInvNat_natural (𝟙 (𝟙 a)) (𝟙 (𝟙 a)) ζ).paste
    (hm.tensor (BicatSquare.isNatural_id ζ))

variable {m : tensorObj a a ⟶ a} (μ₀ : Forest.Carries (Forest.pantsHead m X) p p) (f)

/-- The merge of the first two letters. -/
def Move.merge : Move (cons p f) (cons p (cons p f)) where
  map := Forest.pantsHead m Y
  iso := (α_ _ _ _).symm ≪≫ whiskerRightIso (Forest.pantsHeadNat m f).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ μ₀.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _) _

/-- The exchange of the first two letters, acting by actions which pass each other. -/
def Move.exchange {p' : tensorObj a X ⟶ X} (σ₀ : Forest.Carries (Forest.shift p) p p') :
    Move (cons p' (cons p f)) (cons p (cons p' f)) where
  map := swapHead a a Y
  iso := (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerLeftIso _ (compTensorLeft a _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (swapHeadNat (𝟙 a) (𝟙 a) f).symm _ ≪≫ α_ _ _ _) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ σ₀.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _) _

variable {f}

/-- The merge carries what is behind the first letter behind both. -/
theorem Move.pull_merge_behind (x : Aut f) :
    (Move.merge f μ₀).pull (behindLetter p f x) =
      behindLetter p _ (behindLetter p f x) := by
  have h := pantsHeadNat_natural m x.hom
  have c := HomFunctor.compTensorLeft_natural_left a (tensorHom₂ (𝟙 (𝟙 a)) x.hom) p
  simp only [BicatSquare.IsNatural] at h
  refine Iso.ext ?_
  rw [Move.pull_hom, Iso.inv_comp_eq, behindLetter_hom, behindLetter_hom, behindLetter_hom]
  simp only [Move.merge]
  generalize Forest.pantsHeadNat m f = S at h ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) f) p = C at c ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  have h' : Forest.pantsHead m Y ◁ tensorHom₂ (𝟙 (𝟙 a)) x.hom ≫ S.inv =
      S.inv ≫ tensorHom₂ (𝟙 (𝟙 a)) (tensorHom₂ (𝟙 (𝟙 a)) x.hom) ▷ Forest.pantsHead m X := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h]
    simp
  rw [associator_inv_naturality_middle_assoc]
  congr 1
  rw [← comp_whiskerRight_assoc, h', comp_whiskerRight_assoc]
  congr 1
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, c, comp_whiskerRight]

/-- The exchange of the first two letters exchanges cells at them. -/
theorem Move.exchange_natural {p' : tensorObj a X ⟶ X}
    (σ₀ : Forest.Carries (Forest.shift p) p p') (η θ : 𝟙 a ⟶ 𝟙 a)
    (ζ : f ⟶ f) :
    swapHead a a Y ◁ (tensorHom₂ η (tensorHom₂ θ ζ ▷ p) ▷ p') ≫ (Move.exchange f σ₀).iso.hom =
      (Move.exchange f σ₀).iso.hom ≫ tensorHom₂ θ (tensorHom₂ η ζ ▷ p') ▷ p := by
  have h := swapHeadNat_natural θ η ζ
  have c : ∀ (r : tensorObj a X ⟶ X) (ω : 𝟙 a ⟶ 𝟙 a)
      (Z : tensorHom (𝟙 a) f ⟶ tensorHom (𝟙 a) f),
      tensorHom₂ ω Z ▷ tensorHom (𝟙 a) r ≫ (compTensorLeft a (tensorHom (𝟙 a) f) r).hom =
        (compTensorLeft a (tensorHom (𝟙 a) f) r).hom ≫ tensorHom₂ ω (Z ▷ r) := fun r ω Z => by
    have k := HomFunctor.tensorComp_natural ω Z (𝟙 (𝟙 a)) (𝟙 r)
    simp only [HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.comp_id] at k
    simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    rw [reassoc_of% k, Category.assoc]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp [unitors_equal]
  have cη := c p η (tensorHom₂ θ ζ)
  have cθ := c p' θ (tensorHom₂ η ζ)
  simp only [BicatSquare.IsNatural] at h
  simp only [Move.exchange]
  generalize swapHeadNat (𝟙 a) (𝟙 a) f = S at h ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) f) p = C at cη ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) f) p' = C' at cθ ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    comp_whiskerRight]
  set X₂ := tensorHom₂ η (tensorHom₂ θ ζ) with hX
  set X₂' := tensorHom₂ θ (tensorHom₂ η ζ) with hX'
  have h' : swapHead a a Y ◁ X₂ ≫ S.inv = S.inv ≫ X₂' ▷ swapHead a a X := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h]
    simp
  have c' : tensorHom₂ η (tensorHom₂ θ ζ ▷ p) ≫ C.inv = C.inv ≫ X₂ ▷ tensorHom (𝟙 a) p := by
    rw [Iso.comp_inv_eq, Category.assoc, cη, Iso.inv_hom_id_assoc]
  rw [associator_inv_naturality_middle_assoc]
  congr 1
  rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp, c', whiskerLeft_comp,
    comp_whiskerRight_assoc]
  congr 1
  rw [← comp_whiskerRight_assoc, associator_inv_naturality_middle, comp_whiskerRight_assoc]
  congr 1
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, h', comp_whiskerRight, comp_whiskerRight,
    Category.assoc]
  congr 1
  rw [← comp_whiskerRight_assoc, associator_naturality_left, comp_whiskerRight_assoc]
  congr 1
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, cθ, comp_whiskerRight]

/-- The exchange carries what is behind two letters to itself. -/
theorem Move.pull_exchange_behind {p' : tensorObj a X ⟶ X}
    (σ₀ : Forest.Carries (Forest.shift p) p p') (x : Aut f) :
    (Move.exchange f σ₀).pull (behindLetter p' _ (behindLetter p f x)) =
      behindLetter p _ (behindLetter p' f x) := by
  refine Iso.ext ?_
  rw [Move.pull_hom, Iso.inv_comp_eq]
  exact Move.exchange_natural σ₀ _ _ x.hom

/-- The exchange carries a loop at the first letter to the second. -/
theorem Move.pull_exchange_first {p' : tensorObj a X ⟶ X}
    (σ₀ : Forest.Carries (Forest.shift p) p p') (x : Aut (𝟙 a)) :
    (Move.exchange f σ₀).pull (letterLoop p' _ x) = behindLetter p _ (letterLoop p' f x) := by
  refine Iso.ext ?_
  rw [Move.pull_hom, Iso.inv_comp_eq]
  have h := Move.exchange_natural σ₀ x.hom (𝟙 (𝟙 a)) (𝟙 f)
  rw [HomFunctor.tensorHom₂_id, id_whiskerRight] at h
  exact h

/-- The exchange carries a loop at the second letter to the first. -/
theorem Move.pull_exchange_second {p' : tensorObj a X ⟶ X}
    (σ₀ : Forest.Carries (Forest.shift p) p p') (x : Aut (𝟙 a)) :
    (Move.exchange f σ₀).pull (behindLetter p' _ (letterLoop p f x)) = letterLoop p _ x := by
  refine Iso.ext ?_
  rw [Move.pull_hom, Iso.inv_comp_eq]
  have h := Move.exchange_natural σ₀ (𝟙 (𝟙 a)) x.hom (𝟙 f)
  rw [HomFunctor.tensorHom₂_id _ f, id_whiskerRight] at h
  exact h

end BordismPresentation.Push
