/-
Coherence paragraphs for the relations of the unoriented bordism presentation.
-/
import Canon.Bridge.Proofs.Bord2.Presentation.Unoriented.PlainCells

/-!
# Coherence paragraphs between swallowtails and folds

The relations of the unoriented bordism presentation hold for all coherence paragraphs joining
their sides. Here are the paragraphs whose values are the comparisons in the two permuted
swallowtails and the reversed cusp flip. The first zigzag on turned elbows takes the place of the
second zigzag there.

## Main definitions

* `Canon.Bridge.UnorientedDictionary.turnedZigzagIso`: the comparison of these two zigzags.

## Main results

* `Canon.Bridge.UnorientedDictionary.exists_swallowtail_paragraphs`,
  `Canon.Bridge.UnorientedDictionary.exists_flip_paragraphs`.
-/

noncomputable section

open CategoryTheory Bicategory

namespace Canon.Bridge.UnorientedDictionary

open Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
  Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free
open Canon.Bord2 Canon.Bord2.Unoriented
open Bordism.BordTwo (zigzagOne zigzagOneTwisted leftElbow rightElbow lowerCap upperCap onLast)
open FurtherNotions.UnorientedBordism (Generator)

universe w v t

variable {M : Type t} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {P : plainComputad.Interpretation M}

/-- The first zigzag on turned elbows, bracketed from the left, is the second zigzag. -/
abbrev turnedZigzagIso {x : M} (e : tensorObj x x ⟶ unit) (c : unit ⟶ tensorObj x x) :
    ((((SymmetricMonoidalBicategoryData.rightUnitor x).hom ≫
      tensorHom (𝟙 x) (c ≫ braiding x x)) ≫
      (SymmetricMonoidalBicategoryData.associator x x x).inv) ≫
      tensorHom (braiding x x ≫ e) (𝟙 x)) ≫ (SymmetricMonoidalBicategoryData.leftUnitor x).hom ≅
      zigzagSnd e c :=
  rebracket _ _ _ _ _ ≪≫ (zigzagFlip (braiding x x ≫ e) (c ≫ braiding x x)).symm ≪≫
    (zigzagSndCongr (evBraidTwice e) (coevBraidTwice c)).symm

set_option maxHeartbeats 4000000 in
-- The values of the comparisons of swallowtails have to be unfolded.
/-- Coherence paragraphs between the two sides of each permuted swallowtail. -/
theorem exists_swallowtail_paragraphs :
    let x := P.obj ()
    let e := plainEv P
    let c := plainCoev P
    let R₂ := turnedZigzagIso e c
    let R₁ := rebracket (SymmetricMonoidalBicategoryData.rightUnitor x).hom (tensorHom (𝟙 x) c)
      (SymmetricMonoidalBicategoryData.associator x x x).inv (tensorHom e (𝟙 x))
      (SymmetricMonoidalBicategoryData.leftUnitor x).hom
    (∃ φ : Paragraph @Generator
        ((zigzagOneTwisted.tensor (.id Bordism.BordTwo.pt)).comp rightElbow)
        (((BinarySentence.id Bordism.BordTwo.pt).tensor zigzagOne).comp rightElbow),
      φ.IsCoherence ∧ P.eval₂ (plainParagraph φ) =
        c ◁ tensorHom₂ R₂.hom (𝟙 (𝟙 x)) ≫ (zigzagCoevIso e c).inv ≫
          c ◁ tensorHom₂ (𝟙 (𝟙 x)) R₁.inv) ∧
    ∃ φ : Paragraph @Generator
        (leftElbow.comp ((BinarySentence.id Bordism.BordTwo.pt).tensor zigzagOneTwisted))
        (leftElbow.comp (zigzagOne.tensor (.id Bordism.BordTwo.pt))),
      φ.IsCoherence ∧ P.eval₂ (plainParagraph φ) =
        tensorHom₂ (𝟙 (𝟙 x)) R₂.hom ▷ e ≫ (zigzagEvIso e c).inv ≫
          tensorHom₂ R₁.inv (𝟙 (𝟙 x)) ▷ e := by
  intro x e c R₂ R₁
  let q : CohFree := ⟨ptWord⟩
  let e₀ : tensorObj q q ⟶ unit := Free.ofHom
    (P := restrict (noGenerators plainComputad.freePresentation)) (a := .tensor ptWord ptWord)
    Elbow.ev
  let c₀ : unit ⟶ tensorObj q q := Free.ofHom
    (P := restrict (noGenerators plainComputad.freePresentation)) (b := .tensor ptWord ptWord)
    Elbow.coev
  let fst := fun (y : CohFree) (f : tensorObj y y ⟶ unit) (g : unit ⟶ tensorObj y y) =>
    rebracket (SymmetricMonoidalBicategoryData.rightUnitor y).hom (tensorHom (𝟙 y) g)
      (SymmetricMonoidalBicategoryData.associator y y y).inv (tensorHom f (𝟙 y))
      (SymmetricMonoidalBicategoryData.leftUnitor y).hom
  constructor
  · obtain ⟨φ, hφ, hv⟩ := exists_coherence_value P
      (f := (zigzagOneTwisted.tensor (.id Bordism.BordTwo.pt)).comp rightElbow)
      (g := ((BinarySentence.id Bordism.BordTwo.pt).tensor zigzagOne).comp rightElbow)
      (c₀ ◁ tensorHom₂ (turnedZigzagIso e₀ c₀).hom (𝟙 (𝟙 q)) ≫ (zigzagCoevIso e₀ c₀).inv ≫
        c₀ ◁ tensorHom₂ (𝟙 (𝟙 q)) (fst q e₀ c₀).inv)
    exact ⟨φ, hφ, hv⟩
  · obtain ⟨φ, hφ, hv⟩ := exists_coherence_value P
      (f := leftElbow.comp ((BinarySentence.id Bordism.BordTwo.pt).tensor zigzagOneTwisted))
      (g := leftElbow.comp (zigzagOne.tensor (.id Bordism.BordTwo.pt)))
      (tensorHom₂ (𝟙 (𝟙 q)) (turnedZigzagIso e₀ c₀).hom ▷ e₀ ≫ (zigzagEvIso e₀ c₀).inv ≫
        tensorHom₂ (fst q e₀ c₀).inv (𝟙 (𝟙 q)) ▷ e₀)
    exact ⟨φ, hφ, hv⟩

/-- The coherence cells of the reversed flip after its saddle. -/
abbrev flipLast {x : M} (e : tensorObj x x ⟶ unit) (c : unit ⟶ tensorObj x x) :=
  let α := SymmetricMonoidalBicategoryData.associator x x x
  𝟙 ((tensorHom (e ≫ c) (𝟙 x) ≫
      ((α.hom ≫ tensorHom (𝟙 x) e) ≫ (SymmetricMonoidalBicategoryData.rightUnitor x).inv)) ≫ 𝟙 x)
    ⊗≫ (compTensorRight e c x).inv ▷ ElbowCells.foldRight e ⊗≫
    tensorHom e (𝟙 x) ◁ (SymmetricMonoidalBicategoryData.leftUnitor x).unit.hom ▷
      (tensorHom c (𝟙 x) ≫ ElbowCells.foldRight e) ⊗≫
    α.unit.hom ▷ (ElbowCells.foldLeft e ≫ zigzagSnd e c) ⊗≫
    (α.hom ◁ ((tensorId x (tensorObj x x)).inv ▷ α.inv)) ▷
      (ElbowCells.foldLeft e ≫ zigzagSnd e c) ⊗≫
    𝟙 (((α.hom ≫ (tensorHom (𝟙 x) (𝟙 (tensorObj x x)) ≫ α.inv)) ≫
        (tensorHom e (𝟙 x) ≫ (SymmetricMonoidalBicategoryData.leftUnitor x).hom)) ≫ zigzagSnd e c)

/-- The coherence cells of the reversed flip between its cusp and its saddle. -/
abbrev flipFirst {x : M} (e : tensorObj x x ⟶ unit) (c : unit ⟶ tensorObj x x) :=
  let α := SymmetricMonoidalBicategoryData.associator x x x
  let I := tensorHom (𝟙 (tensorObj x x)) (𝟙 x)
  𝟙 ((I ≫ ((α.hom ≫ tensorHom (𝟙 x) e) ≫ (SymmetricMonoidalBicategoryData.rightUnitor x).inv)) ≫
      (((((SymmetricMonoidalBicategoryData.rightUnitor x).hom ≫ tensorHom (𝟙 x) c) ≫ α.inv) ≫
        tensorHom e (𝟙 x)) ≫ (SymmetricMonoidalBicategoryData.leftUnitor x).hom))
    ⊗≫ (tensorId (tensorObj x x) x).hom ▷ (ElbowCells.foldRight e ≫ zigzagFst e c) ⊗≫
    (α.hom ≫ tensorHom (𝟙 x) e) ◁ (SymmetricMonoidalBicategoryData.rightUnitor x).counit.hom ▷
      (tensorHom (𝟙 x) c ≫ α.inv ≫ ElbowCells.foldLeft e) ⊗≫
    α.hom ◁ (compTensorLeft x e c).hom ▷ (α.inv ≫ ElbowCells.foldLeft e) ⊗≫
    𝟙 (((α.hom ≫ (tensorHom (𝟙 x) (e ≫ c) ≫ α.inv)) ≫
        (tensorHom e (𝟙 x) ≫ (SymmetricMonoidalBicategoryData.leftUnitor x).hom)) ≫ 𝟙 x)

set_option maxHeartbeats 4000000 in
-- The values of the comparisons of folds have to be unfolded.
/-- Coherence paragraphs between the two sides of the reversed cusp flip. -/
theorem exists_flip_paragraphs :
    (∃ φ : Paragraph @Generator
        ((BinarySentence.id Bordism.BordTwo.pt).comp
          (upperCap.comp ((rightElbow.comp leftElbow).tensor (.id Bordism.BordTwo.pt))))
        (zigzagOneTwisted.comp (lowerCap.comp
          (onLast (.id (Bordism.BordTwo.pt.tensor Bordism.BordTwo.pt))))),
      φ.IsCoherence ∧ P.eval₂ (plainParagraph φ) = flipLast (plainEv P) (plainCoev P) ≫
        _ ◁ (turnedZigzagIso (plainEv P) (plainCoev P)).inv) ∧
    ∃ ψ : Paragraph @Generator
        (zigzagOne.comp (upperCap.comp
          ((BinarySentence.id (Bordism.BordTwo.pt.tensor Bordism.BordTwo.pt)).tensor
            (.id Bordism.BordTwo.pt))))
        ((BinarySentence.id Bordism.BordTwo.pt).comp
          (lowerCap.comp (onLast (rightElbow.comp leftElbow)))),
      ψ.IsCoherence ∧ P.eval₂ (plainParagraph ψ) = flipFirst (plainEv P) (plainCoev P) := by
  let q : CohFree := ⟨ptWord⟩
  let e₀ : tensorObj q q ⟶ unit := Free.ofHom
    (P := restrict (noGenerators plainComputad.freePresentation)) (a := .tensor ptWord ptWord)
    Elbow.ev
  let c₀ : unit ⟶ tensorObj q q := Free.ofHom
    (P := restrict (noGenerators plainComputad.freePresentation)) (b := .tensor ptWord ptWord)
    Elbow.coev
  constructor
  · obtain ⟨φ, hφ, hv⟩ := exists_coherence_value P
      (f := (BinarySentence.id Bordism.BordTwo.pt).comp
        (upperCap.comp ((rightElbow.comp leftElbow).tensor (.id Bordism.BordTwo.pt))))
      (g := zigzagOneTwisted.comp (lowerCap.comp
        (onLast (.id (Bordism.BordTwo.pt.tensor Bordism.BordTwo.pt)))))
      (flipLast e₀ c₀ ≫ _ ◁ (turnedZigzagIso e₀ c₀).inv)
    exact ⟨φ, hφ, hv⟩
  · obtain ⟨ψ, hψ, hv⟩ := exists_coherence_value P
      (f := zigzagOne.comp (upperCap.comp
        ((BinarySentence.id (Bordism.BordTwo.pt.tensor Bordism.BordTwo.pt)).tensor
          (.id Bordism.BordTwo.pt))))
      (g := (BinarySentence.id Bordism.BordTwo.pt).comp
        (lowerCap.comp (onLast (rightElbow.comp leftElbow)))) (flipFirst e₀ c₀)
    exact ⟨ψ, hψ, hv⟩

end Canon.Bridge.UnorientedDictionary
