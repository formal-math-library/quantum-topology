/-
Models of the unoriented bordism presentation and of the presentation by elbows, cusps and twists.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.Relations
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Models

/-!
# Matching models of the two unoriented presentations

Every generator of `Canon.Bord2.Unoriented.presentation` is the image of a paragraph of
`FurtherNotions.UnorientedBordism.presentation`, a generator up to a rebracketing. A model of the
former matches one of the latter, as the translated relations hold in it, and a model of the
latter matches values of the ten generators in which they hold.

## Main definitions

* `Canon.Bridge.UnorientedDictionary.plainData`: the values of the generators in a model.

## Main results

* `Canon.Bridge.UnorientedDictionary.isImage_cell`: every generator is an image.
* `Canon.Bridge.UnorientedDictionary.exists_matches_presentation`: a model of the bordism
  presentation matches a given one of the presentation by elbows, cusps and twists.
* `Canon.Bridge.UnorientedDictionary.relationsHold_plainData`.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.Bridge.UnorientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 Canon.Bord2.Unoriented
open Bordism (BordTwoGen₁)
open FurtherNotions.UnorientedBordism (Generator)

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

/-- The comparison of the zigzag of binary sentences with the first zigzag is a pasting. -/
theorem isPastingOf_zigzagIsoFst :
    IsPastingOf noGens zigzagIsoFst.hom ∧ IsPastingOf noGens zigzagIsoFst.inv := by
  let p₀ : CoherenceFree := ⟨ptWord⟩
  let e : tensorObj p₀ p₀ ⟶ unit :=
    Free.ofHom (P := restrict noGens) (a := .tensor ptWord ptWord) Elbow.ev
  let c : unit ⟶ tensorObj p₀ p₀ :=
    Free.ofHom (P := restrict noGens) (b := .tensor ptWord ptWord) Elbow.coev
  let i := rebracket (SymmetricMonoidalBicategoryData.rightUnitor p₀).hom
    (tensorHom (𝟙 p₀) c)
    (SymmetricMonoidalBicategoryData.associator p₀ p₀ p₀).inv
    (tensorHom e (𝟙 p₀)) (SymmetricMonoidalBicategoryData.leftUnitor p₀).hom
  exact ⟨isPastingOf_includeCell (P := computad.freePresentation) (p := noGens)
      (a := Unoriented.pt) (b := Unoriented.pt) i.hom,
    isPastingOf_includeCell (P := computad.freePresentation) (p := noGens)
      (a := Unoriented.pt) (b := Unoriented.pt) i.inv⟩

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
theorem isImage_gen {a b : FreeMonoidalCategory (PUnit.{2})}
    {f g : BinarySentence BordTwoGen₁ a b} (e : Generator f g) :
    IsImage (P' := computad.freePresentation) point elbow cell (cell e) :=
  isImage_translate (P' := computad.freePresentation) (o₀ := point) (h₁ := elbow) (h₂ := cell)
    e

/-- A pair of cells is recovered from the one on a moved source. -/
theorem congr_recover {x y : Gen} {f f' g : x ⟶ y} (p : CellPair f g) (i : f' ≅ f) :
    p.hom = i.inv ≫ (p.congr i (Iso.refl g)).hom ∧
      p.inv = (p.congr i (Iso.refl g)).inv ≫ i.hom :=
  ⟨((Iso.inv_hom_id_assoc i _).trans (Category.comp_id _)).symm,
    (((Category.assoc _ _ _).trans (congrArg (fun z => 𝟙 g ≫ z)
      ((Category.assoc _ _ _).trans ((congrArg (p.inv ≫ ·) i.inv_hom_id).trans
        (Category.comp_id _))))).trans (Category.id_comp _)).symm⟩

/-- The cup, cap, saddles, cusps and twists are images. -/
theorem isImage_cell {A B : Word Unit} {G H : Sentence Elbow A B} (η : Cell G H) :
    IsImage (P' := presentation) point elbow cell (.of η) := by
  have up : ∀ {A B : Word computad.freePresentation.Obj}
      {G H : Sentence computad.freePresentation.Hom A B}
      {η : computad.freePresentation.toSymmetricMonoidalComputad.Paragraph G H},
      IsImage (P' := computad.freePresentation) point elbow cell η →
        IsImage (P' := presentation) point elbow cell η := fun {A B G H η} h => by
    cases h with
    | intro p h =>
      exact ⟨p, Free.cell_eq fun _ _ _ I =>
        Free.eval_eq (Quotient.exact h) (freeModel I.toInterpretation)⟩
  have h : ∀ {x y : Gen} {f g : x ⟶ y} {η : Cell f g} {θ : f ⟶ g},
      IsImage (P' := computad.freePresentation) point elbow cell (Quotient.out θ) →
        Unoriented.gen η = θ → IsImage (P' := presentation) point elbow cell (.of η) :=
    fun hθ e => up (hθ.of_eq (e.trans (Quotient.out_eq _).symm))
  obtain ⟨p₁, p₂⟩ := isPastingOf_zigzagIsoFst
  cases η with
  | cup => exact up (isImage_gen .birth)
  | cap => exact up (isImage_gen .death)
  | saddle => exact up (isImage_gen .saddle)
  | saddle' => exact up (isImage_gen .cosaddle)
  | evUntwist => exact up (isImage_gen .symmetryL)
  | evTwist => exact up (isImage_gen .symmetryLInv)
  | coevUntwist => exact up (isImage_gen .symmetryR)
  | coevTwist => exact up (isImage_gen .symmetryRInv)
  | cuspDeath =>
    exact h (isImage_out_comp (isImage_out p₂) (isImage_gen .cusp))
      (congr_recover cells.cuspFst zigzagIsoFst).1
  | cuspBirth =>
    exact h (isImage_out_comp (isImage_gen .cuspInv) (isImage_out p₁))
      (congr_recover cells.cuspFst zigzagIsoFst).2

end Images

variable {N : SymMonBicat.{w, v, u}}

/-- A model of the presentation by elbows, cusps and twists matches a model of the bordism
presentation. -/
theorem exists_matches_presentation (J : presentation.Model N.carrier) :
    ∃ φ : FurtherNotions.UnorientedBordism.presentation.Model N,
      Matches (Q := FurtherNotions.UnorientedBordism.presentation) (P := presentation)
        point elbow cell φ J :=
  exists_matches (Q := FurtherNotions.UnorientedBordism.presentation) (P := presentation)
    point elbow cell J fun r s h => relationsHold_of_model J r s h

section Data

variable (κ : FurtherNotions.UnorientedBordism.presentation.Model N)

/-- The normalised value of a generating 2-morphism in a model. -/
abbrev normValue {a b : FreeMonoidalCategory PUnit.{2}}
    {f g : BinarySentence BordTwoGen₁ a b} (e : Generator f g) :
    N.normHom κ.obj κ.hom f ⟶ N.normHom κ.obj κ.hom g :=
  N.normCell κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) κ.hom (κ.hom₂ e)

/-- The values of the ten generators in a model. -/
def plainData : plainComputad.Interpretation N.carrier where
  obj _ := κ.obj PUnit.unit
  hom {_ _} f := match f with
    | .ev => κ.hom .right
    | .coev => κ.hom .left
  hom₂ {_ _ _ _} η := match η with
    | .birth => normValue κ .birth
    | .death => normValue κ .death
    | .saddle => normValue κ .saddle
    | .cosaddle => normValue κ .cosaddle
    | .cusp => normValue κ .cusp
    | .cuspInv => normValue κ .cuspInv
    | .symmetryR => normValue κ .symmetryR
    | .symmetryRInv => normValue κ .symmetryRInv
    | .symmetryL => normValue κ .symmetryL
    | .symmetryLInv => normValue κ .symmetryLInv

/-- The values of the generators of a model match it. -/
theorem matches_plainData :
    Matches (Q := FurtherNotions.UnorientedBordism.presentation) (P := plainComputad.freePresentation)
      point elbow plainCell κ ⟨plainData κ, fun h => h.elim⟩ where
  obj x := by cases x; rfl
  hom f := by cases f <;> exact HEq.rfl
  hom₂ e := by cases e <;> exact HEq.rfl

/-- The translated relations hold for the values of the generators of a model. -/
theorem relationsHold_plainData {a b : FreeMonoidalCategory PUnit.{2}}
    {f g : BinarySentence BordTwoGen₁ a b} (r s : Paragraph @Generator f g)
    (h : FurtherNotions.UnorientedBordism.presentation.rel r s) :
    (plainData κ).eval₂ (toParagraph (G' := plainComputad) point elbow plainCell r) =
      (plainData κ).eval₂ (toParagraph (G' := plainComputad) point elbow plainCell s) :=
  eq_of_heq (((matches_plainData κ).paragraph r).symm.trans
    ((heq_of_eq (congrArg (N.normCell κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) κ.hom)
      (κ.rel_eq r s h))).trans ((matches_plainData κ).paragraph s)))

end Data

end Canon.Bridge.UnorientedDictionary
