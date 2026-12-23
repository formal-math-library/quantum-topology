/-
Models of the oriented bordism computad and of the oriented presentation by elbows and cusps.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Relations
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Models

/-!
# Matching models of the two oriented presentations

A model of `Canon.Bord2.Oriented.presentation` matches one of
`Bordism.bordTwoOrientedComputad`, as the translated relations hold in it, and the values of the
generators of a model of the latter are cell data in which they hold. Every generator of the
former is the image of a paragraph of the latter.

## Main definitions

* `Canon.Bridge.OrientedDictionary.modelData`: the cell data of a model.

## Main results

* `Canon.Bridge.OrientedDictionary.isImage_cell`: every generator is an image.
* `Canon.Bridge.OrientedDictionary.exists_matches_presentation`: a model of the computad matches
  a given one of the presentation.
* `Canon.Bridge.OrientedDictionary.relationsHold_modelData`.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.Bridge.OrientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 Canon.Bord2.Oriented
open Bordism (BordTwoOrientedGen₁ BordTwoOrientedGen₂ bordTwoOrientedComputad)
open Bordism.BordTwoOriented (zigzag pt)

attribute [local instance] symMon

universe w v u

section Images

/-- The class of generators of the free presentation with no generator. -/
abbrev noGens : GeneratorClass computad.freePresentation := noGenerators computad.freePresentation

/-- The bicategory of sentences and coherence cells. -/
abbrev CoherenceFree : Type := (restrict noGens).Free

/-- A pasting of coherence cells in the generators is an image. -/
theorem isImage_out {x y : Gen} {f g : x ⟶ y} {η : f ⟶ g} (h : IsPastingOf noGens η) :
    IsImage (P' := computad.freePresentation) point elbow cell (Quotient.out η) :=
  isImage_of_isPastingOf bijective_word bijective_sentence (by
    show IsPastingOf noGens (Quotient.mk _ (Quotient.out η))
    rw [Quotient.out_eq]; exact h)

/-- The comparisons of the cusps with those on zigzags of binary sentences are pastings. -/
theorem isPastingOf_comparisons :
    (IsPastingOf noGens zigzagIsoPlus.hom ∧ IsPastingOf noGens zigzagIsoPlus.inv) ∧
    (IsPastingOf noGens zigzagIsoMinus.hom ∧ IsPastingOf noGens zigzagIsoMinus.inv) ∧
    (IsPastingOf noGens ((zigzagFlip (braiding ptMinus ptPlus ≫ Oriented.ev) Oriented.coev).symm ≪≫
        zigzagSndCongr (evBraidTwice Oriented.ev).symm
          (Iso.refl (Oriented.coev ≫ braiding ptPlus ptMinus))).hom ∧
      IsPastingOf noGens ((zigzagFlip (braiding ptMinus ptPlus ≫ Oriented.ev) Oriented.coev).symm ≪≫
        zigzagSndCongr (evBraidTwice Oriented.ev).symm
          (Iso.refl (Oriented.coev ≫ braiding ptPlus ptMinus))).inv) := by
  let p₀ : CoherenceFree := ⟨plusWord⟩
  let m₀ : CoherenceFree := ⟨minusWord⟩
  let e : tensorObj p₀ m₀ ⟶ unit :=
    Free.ofHom (P := restrict noGens) (a := .tensor plusWord minusWord) Elbow.ev
  let c : unit ⟶ tensorObj p₀ m₀ :=
    Free.ofHom (P := restrict noGens) (b := .tensor plusWord minusWord) Elbow.coev
  let i := rebracket (SymmetricMonoidalBicategoryData.rightUnitor p₀).hom
    (tensorHom (𝟙 p₀) (c ≫ braiding p₀ m₀))
    (SymmetricMonoidalBicategoryData.associator p₀ m₀ p₀).inv
    (tensorHom e (𝟙 p₀)) (SymmetricMonoidalBicategoryData.leftUnitor p₀).hom
  let j := rebracket (SymmetricMonoidalBicategoryData.rightUnitor m₀).hom
    (tensorHom (𝟙 m₀) c)
    (SymmetricMonoidalBicategoryData.associator m₀ p₀ m₀).inv
    (tensorHom (braiding m₀ p₀ ≫ e) (𝟙 m₀)) (SymmetricMonoidalBicategoryData.leftUnitor m₀).hom
  let k := (zigzagFlip (a := m₀) (b := p₀) (braiding m₀ p₀ ≫ e) c).symm ≪≫
    zigzagSndCongr (evBraidTwice e).symm (Iso.refl (c ≫ braiding p₀ m₀))
  exact ⟨⟨isPastingOf_includeCell (P := computad.freePresentation) (p := noGens)
      (a := ptPlus) (b := ptPlus) i.hom, isPastingOf_includeCell (P := computad.freePresentation)
      (p := noGens) (a := ptPlus) (b := ptPlus) i.inv⟩,
    ⟨isPastingOf_includeCell (P := computad.freePresentation) (p := noGens)
      (a := ptMinus) (b := ptMinus) j.hom, isPastingOf_includeCell (P := computad.freePresentation)
      (p := noGens) (a := ptMinus) (b := ptMinus) j.inv⟩,
    isPastingOf_includeCell (P := computad.freePresentation) (p := noGens)
      (a := ptMinus) (b := ptMinus) k.hom, isPastingOf_includeCell (P := computad.freePresentation)
      (p := noGens) (a := ptMinus) (b := ptMinus) k.inv⟩

/-- Classes of composites of representatives. -/
theorem mk_comp_out {x y : Gen} {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    cellMk (P := computad.freePresentation) (a := x) (b := y)
      (.comp (Quotient.out η) (Quotient.out θ)) = η ≫ θ :=
  congrArg₂ (fun (u : f ⟶ g) (v : g ⟶ h) => u ≫ v) (Quotient.out_eq η) (Quotient.out_eq θ)

/-- A composite of images in the generators is an image. -/
theorem isImage_out_comp {x y : Gen} {f g h : x ⟶ y} {η : f ⟶ g} {θ : g ⟶ h}
    (hη : IsImage (P' := computad.freePresentation) point elbow cell (Quotient.out η))
    (hθ : IsImage (P' := computad.freePresentation) point elbow cell (Quotient.out θ)) :
    IsImage (P' := computad.freePresentation) point elbow cell (Quotient.out (η ≫ θ)) :=
  (hη.comp bijective_word bijective_sentence hθ).of_eq
    ((Quotient.out_eq _).trans (mk_comp_out η θ).symm)

/-- The translations of the generators are images. -/
theorem isImage_gen {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} (e : BordTwoOrientedGen₂ f g) :
    IsImage (P' := computad.freePresentation) point elbow cell (cell e) :=
  isImage_translate (P' := computad.freePresentation) (o₀ := point) (h₁ := elbow) (h₂ := cell) e

/-- A pair of cells is recovered from the one on a moved source. -/
theorem congr_recover {x y : Gen} {f f' g : x ⟶ y} (p : CellPair f g) (i : f' ≅ f) :
    p.hom = i.inv ≫ (p.congr i (Iso.refl g)).hom ∧
      p.inv = (p.congr i (Iso.refl g)).inv ≫ i.hom :=
  ⟨((Iso.inv_hom_id_assoc i _).trans (Category.comp_id _)).symm,
    (((Category.assoc _ _ _).trans (congrArg (fun z => 𝟙 g ≫ z)
      ((Category.assoc _ _ _).trans ((congrArg (p.inv ≫ ·) i.inv_hom_id).trans
        (Category.comp_id _))))).trans (Category.id_comp _)).symm⟩

/-- The cusps of the binary sentences are images. -/
theorem isImage_cusp (s : Bool) :
    IsImage (P' := computad.freePresentation) point elbow cell (Quotient.out (cusp s).hom) ∧
      IsImage (P' := computad.freePresentation) point elbow cell (Quotient.out (cusp s).inv) :=
  ⟨isImage_gen (.cusp s), isImage_gen (.cuspInv s)⟩

/-- Every generator is an image. -/
theorem isImage_cell {A B : Word Point} {G H : Sentence Elbow A B} (η : Cell G H) :
    IsImage (P' := computad.freePresentation) point elbow cell (.of η) := by
  have h : ∀ {x y : Gen} {f g : x ⟶ y} {η : Cell f g} {θ : f ⟶ g},
      IsImage (P' := computad.freePresentation) point elbow cell (Quotient.out θ) →
        gen η = θ → IsImage (P' := computad.freePresentation) point elbow cell (.of η) :=
    fun hθ e => hθ.of_eq (e.trans (Quotient.out_eq _).symm)
  obtain ⟨⟨p₁, p₂⟩, ⟨m₁, m₂⟩, k₁, k₂⟩ := isPastingOf_comparisons
  cases η with
  | circleBirth => exact isImage_gen .birth
  | circleDeath => exact isImage_gen .death
  | saddle => exact isImage_gen .saddle
  | saddle' => exact isImage_gen .cosaddle
  | cuspPlusDeath =>
    exact h (isImage_out_comp (isImage_out p₂) (isImage_cusp true).1)
      (congr_recover cells.cuspFst zigzagIsoPlus).1
  | cuspPlusBirth =>
    exact h (isImage_out_comp (isImage_cusp true).2 (isImage_out p₁))
      (congr_recover cells.cuspFst zigzagIsoPlus).2
  | cuspMinusDeath =>
    exact h (isImage_out_comp (isImage_out k₂)
        (isImage_out_comp (isImage_out m₂) (isImage_cusp false).1))
      ((congr_recover cells.cuspSnd _).1.trans
        (congrArg (_ ≫ ·) (congr_recover cells.cuspSnd' zigzagIsoMinus).1))
  | cuspMinusBirth =>
    exact h (isImage_out_comp (isImage_out_comp (isImage_cusp false).2 (isImage_out m₁))
        (isImage_out k₁))
      ((congr_recover cells.cuspSnd _).2.trans
        (congrArg (· ≫ _) (congr_recover cells.cuspSnd' zigzagIsoMinus).2))

/-- An image in the generators is one in the oriented presentation. -/
theorem isImage_relations {A B : Word computad.freePresentation.Obj}
    {G H : Sentence computad.freePresentation.Hom A B}
    {η : computad.freePresentation.toSymmetricMonoidalComputad.Paragraph G H}
    (h : IsImage (P' := computad.freePresentation) point elbow cell η) :
    IsImage (P' := presentation) point elbow cell η := by
  cases h with
  | intro p h =>
    exact ⟨p, Free.cell_eq fun _ _ _ I =>
      Free.eval_eq (Quotient.exact h) (freeModel I.toInterpretation)⟩

/-- Every generator is an image in the oriented presentation. -/
theorem isImage_presentation {A B : Word Point} {G H : Sentence Elbow A B} (η : Cell G H) :
    IsImage (P' := presentation) point elbow cell (.of η) :=
  isImage_relations (isImage_cell η)

end Images

section Models

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Coherent cell data are reduced. -/
theorem isReduced_of_isCoherent {D : CellData M} (h : D.IsCoherent) : D.IsReduced :=
  { h with }

/-- Cell data are determined by, and determine, an interpretation. -/
theorem interpretation_ofModel (I : presentation.Model M) :
    (CellData.ofModel I).interpretation = I.toInterpretation := by
  obtain ⟨⟨o, m, t⟩, hr⟩ := I
  obtain ⟨x, y, rfl⟩ : ∃ x y : M, o = fun p => match p with | .plus => x | .minus => y :=
    ⟨o .plus, o .minus, funext fun p => by cases p <;> rfl⟩
  obtain ⟨e, c, hm⟩ : ∃ (e : tensorObj x y ⟶ unit) (c : unit ⟶ tensorObj x y),
      @m = fun {a b} (f : Elbow a b) => match a, b, f with | _, _, .ev => e | _, _, .coev => c :=
    ⟨m .ev, m .coev, funext fun a => funext fun b => funext fun f => by cases f <;> rfl⟩
  subst hm
  show (⟨_, _, _⟩ : computad.Interpretation M) = ⟨_, _, _⟩
  congr 1
  funext a b f g η
  cases η <;> rfl

end Models

variable {N : SymMonBicat.{w, v, u}}

/-- A model of the presentation matches a model of the computad. -/
theorem exists_matches_presentation (J : presentation.Model N.carrier) :
    ∃ φ : bordTwoOrientedComputad.Model N,
      Matches (Q := bordTwoOrientedComputad) (P := presentation) point elbow cell φ J :=
  exists_matches (Q := bordTwoOrientedComputad) (P := presentation) point elbow cell J
    fun r s h => by
    have hD := relationsHold_of_isReduced (isReduced_of_isCoherent
      (CellData.isCoherent_ofModel J)) r s h
    rwa [interpretation_ofModel] at hD

section Data

/-- A cell moved along two isomorphisms and back. -/
theorem cancel_pair {C : Type*} [Category C] {a b c d : C} (i : a ≅ b) (j : b ≅ c) (n : a ⟶ d) :
    n = i.hom ≫ (j.hom ≫ (j.inv ≫ i.inv ≫ n) ≫ 𝟙 d) := by simp

/-- A cell into a moved target and back. -/
theorem cancel_pair' {C : Type*} [Category C] {a b c d : C} (i : a ≅ b) (j : b ≅ c) (n : d ⟶ a) :
    n = (𝟙 d ≫ ((n ≫ i.hom) ≫ j.hom) ≫ j.inv) ≫ i.inv := by simp

variable (κ : bordTwoOrientedComputad.Model N)

/-- The normalised value of a generating 2-morphism in a model. -/
abbrev normValue {a b : FreeMonoidalCategory (ULift.{1} Bool)}
    {f g : BinarySentence BordTwoOrientedGen₁ a b} (e : BordTwoOrientedGen₂ f g) :
    N.normHom κ.obj κ.hom f ⟶ N.normHom κ.obj κ.hom g :=
  N.normCell κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) κ.hom (κ.hom₂ e)

/-- The cell data of a model: its normalised values, the cusps moved to the zigzags on elbows. -/
def modelData : CellData N.carrier where
  plus := κ.obj ⟨true⟩
  minus := κ.obj ⟨false⟩
  ev := κ.hom .ev
  coev := κ.hom .coev
  saddle := ⟨normValue κ .saddle, normValue κ .cosaddle⟩
  cup := normValue κ .birth
  cap := normValue κ .death
  cuspPlus := ⟨(rebracket _ _ _ _ _).inv ≫ normValue κ (.cusp true),
    normValue κ (.cuspInv true) ≫ (rebracket _ _ _ _ _).hom⟩
  cuspMinus :=
    let e : tensorObj (κ.obj ⟨true⟩) (κ.obj ⟨false⟩) ⟶ unit := κ.hom .ev
    let c : unit ⟶ tensorObj (κ.obj ⟨true⟩) (κ.obj ⟨false⟩) := κ.hom .coev
    let k := (zigzagFlip (braiding (κ.obj ⟨false⟩) (κ.obj ⟨true⟩) ≫ e) c).symm ≪≫
      zigzagSndCongr (evBraidTwice e).symm
        (Iso.refl (c ≫ braiding (κ.obj ⟨true⟩) (κ.obj ⟨false⟩)))
    ⟨k.inv ≫ (rebracket _ _ _ _ _).inv ≫ normValue κ (.cusp false),
      (normValue κ (.cuspInv false) ≫ (rebracket _ _ _ _ _).hom) ≫ k.hom⟩

/-- The cell data of a model match it. -/
theorem matches_modelData : Matches (Q := bordTwoOrientedComputad) (P := computad.freePresentation)
    point elbow cell κ (freeModel (modelData κ).interpretation) where
  obj x := match x with
    | ⟨true⟩ => rfl
    | ⟨false⟩ => rfl
  hom f := by cases f <;> exact HEq.rfl
  hom₂ e := by
    have hc := eval₂_cell_cusp (modelData κ)
    cases e with
    | birth => exact HEq.rfl
    | death => exact HEq.rfl
    | saddle => exact HEq.rfl
    | cosaddle => exact HEq.rfl
    | cusp s =>
      cases s
      · refine HEq.trans (heq_of_eq ?_) (heq_of_eq hc.2.2.1.symm)
        exact cancel_pair _ _ _
      · refine HEq.trans (heq_of_eq ?_) (heq_of_eq hc.1.symm)
        exact (Iso.hom_inv_id_assoc _ _).symm
    | cuspInv s =>
      cases s
      · refine HEq.trans (heq_of_eq ?_) (heq_of_eq hc.2.2.2.symm)
        exact cancel_pair' _ _ _
      · refine HEq.trans (heq_of_eq ?_) (heq_of_eq hc.2.1.symm)
        exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans
          (Category.comp_id _))).symm

/-- The translated relations hold in the cell data of a model. -/
theorem relationsHold_modelData : RelationsHold (modelData κ) := fun r s h => by
  have h' := congrArg (N.normCell κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) κ.hom)
    (κ.rel_eq r s h)
  exact eq_of_heq (((matches_modelData κ).paragraph r).symm.trans
    ((heq_of_eq h').trans ((matches_modelData κ).paragraph s)))

end Data

end Canon.Bridge.OrientedDictionary
