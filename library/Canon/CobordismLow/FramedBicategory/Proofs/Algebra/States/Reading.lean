import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ColourLayers
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Colours
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.MatchesBraidings
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Syllepsis
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.SentenceReading

/-!
# Pastings of coloured cusps are matched by moves of paths

Read as paths of exchanges, removals and coloured insertions, sentences of coloured elbows slide
in a congruence of cells of paths which contains the moves of exchanges and the interchanges of
the removal and of every insertion with layers.  When it also contains their slides and the moves
which straighten the zigzags of the coevaluation, the value of every paragraph of coloured cusps
is matched by a member.

## Main definitions

* `CobordismLow.FreeFramed.colouredReading`: the reading of coloured elbows.
* `CobordismLow.FreeFramed.HasColouredMoves`: the moves asked of a congruence.

## Main results

* `CobordismLow.FreeFramed.HasColouredMoves.exists_isMatched_eval₂`.
-/

namespace CobordismLow.FreeFramed

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad Canon.SymmetricMonoidalPresentation
open Canon.Bord2.Oriented (Point plusWord minusWord)

universe w v u

variable {ι : Type} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  (I : (colouredCusps ι).Interpretation M)

/-- The value of the evaluation. -/
abbrev colouredEv : tensorObj (I.obj Point.plus) (I.obj Point.minus) ⟶ unit :=
  I.hom ColouredElbow.ev

/-- The values of the coevaluation and of the colours. -/
@[reducible]
def colouredInsert : Option ι → (unit ⟶ tensorObj (I.obj Point.plus) (I.obj Point.minus))
  | none => I.hom ColouredElbow.coev
  | some i => I.hom (ColouredElbow.ins i)

variable (ι) in
/-- The layers of coloured elbows. -/
abbrev ColouredLayer : List Point → List Point → Type :=
  ColourLayer Point.plus Point.minus (Option ι)

/-- The 1-morphism named by a layer of coloured elbows. -/
abbrev colouredEval {L L' : List Point} (f : ColouredLayer ι L L') :
    nest I.obj L ⟶ nest I.obj L' :=
  ColourLayer.eval I.obj (colouredEv I) (colouredInsert I) f

/-- The paths and squares of a coloured elbow. -/
@[reducible]
def colouredPathReading : ∀ {x y : Word Point} (h : ColouredElbow ι x y),
    PathReading I.obj (ColouredLayer ι) (colouredEval I) x y (I.hom h)
  | _, _, .ev => evalReading I.obj (colouredEv I) (colouredInsert I)
  | _, _, .coev => colourReading I.obj (colouredEv I) (colouredInsert I) none
  | _, _, .ins i => colourReading I.obj (colouredEv I) (colouredInsert I) (some i)

/-- Coloured elbows are read as layers and braidings as exchanges. -/
@[reducible]
def colouredReading : LayerReading I.obj I.hom (ColouredLayer ι) (colouredEval I) :=
  .ofGenerators (fun h => (colouredPathReading I h).path)
    (fun h => (colouredPathReading I h).square)

/-- The reading of the zigzag of the positive point. -/
theorem pathReading_colouredZigzagPlus :
    (colouredReading I).pathReading colouredZigzagPlus =
      zigzagFstColourReading I.obj (colouredEv I) (colouredInsert I) none := by
  rfl

/-- The reading of the zigzag of the negative point. -/
theorem pathReading_colouredZigzagMinus :
    (colouredReading I).pathReading colouredZigzagMinus =
      zigzagSndColourReading I.obj (colouredEv I) (colouredInsert I) none := by
  rfl

/-- An interpretation of coloured cusps, as a model without relations. -/
abbrev colouredModel : (colouredCusps ι).freePresentation.Model M := ⟨I, fun h => h.elim⟩

variable {I}
  (φ' : SymmetricMonoidalBicategoryData.zigzagFst (colouredEv I)
    (colouredInsert I none ≫ braiding (I.obj Point.plus) (I.obj Point.minus)) ≅
      𝟙 (I.obj Point.plus))
  (φ : SymmetricMonoidalBicategoryData.zigzagSnd (colouredEv I)
    (colouredInsert I none ≫ braiding (I.obj Point.plus) (I.obj Point.minus)) ≅
      𝟙 (I.obj Point.minus))
  (P : ∀ {L L' : List Point} {p q : Layers (ColouredLayer ι) L L'},
    (p.eval I.obj (colouredEval I) ≅ q.eval I.obj (colouredEval I)) → Prop)

/-- A congruence of cells of paths of coloured layers containing the moves of exchanges, the
interchanges and slides of the removal and of every insertion, and the straightenings of the
zigzags of the coevaluation. -/
structure HasColouredMoves : Prop where
  /-- The cells form a congruence. -/
  congruence : IsLayerCongruence (obj := I.obj) (hom := colouredEval I) P
  /-- An exchange slides past a layer. -/
  slide (x y : Point) {L L' : List Point} (f : Layer (ColouredLayer ι) L L') :
    P ((Move.slide x y f).eval I.obj (colouredEval I))
  /-- Two opposite exchanges cancel. -/
  involution (x y : Point) (L : List Point) :
    P ((Move.involution (G := ColouredLayer ι) x y L).eval I.obj (colouredEval I))
  /-- The braid move. -/
  braid (x y z : Point) (L : List Point) :
    P ((Move.braid (G := ColouredLayer ι) x y z L).eval I.obj (colouredEval I))
  /-- The removal commutes with a layer further to the right. -/
  natEv {L L' : List Point} (f : Layer (ColouredLayer ι) L L') :
    P (p := .cons (.cons Point.plus (.cons Point.minus f)) (.single (.of (.ev L'))))
      (q := .cons (.of (.ev L)) (.single f))
      (whiskerLeftIso _ (ρ_ _) ≪≫ evHeadNat (colouredEv I) (f.eval I.obj (colouredEval I)) ≪≫
        whiskerLeftIso _ (ρ_ _).symm)
  /-- An insertion commutes with a layer further to the right. -/
  natIns (k : Option ι) {L L' : List Point} (f : Layer (ColouredLayer ι) L L') :
    P (p := .cons f (.single (.of (.ins k L'))))
      (q := .cons (.of (.ins k L)) (.single (.cons Point.plus (.cons Point.minus f))))
      (whiskerLeftIso _ (ρ_ _) ≪≫
        coevHeadNat (colouredInsert I k) (f.eval I.obj (colouredEval I)) ≪≫
        whiskerLeftIso _ (ρ_ _).symm)
  /-- A letter slides past a removed pair. -/
  slideEv (x : Point) (L : List Point) :
    P (p := .cons (.swap x Point.plus (Point.minus :: L))
          (.cons (.cons Point.plus (.swap x Point.minus L)) (.single (.of (.ev (x :: L))))))
      (q := .single (.cons x (.of (.ev L))))
      (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
        evHeadSlide (colouredEv I) (I.obj x) (nest I.obj L) ≪≫ (ρ_ _).symm)
  /-- A letter slides past an inserted pair. -/
  slideIns (k : Option ι) (x : Point) (L : List Point) :
    P (p := .cons (.cons x (.of (.ins k L)))
          (.cons (.swap x Point.plus (Point.minus :: L))
            (.single (.cons Point.plus (.swap x Point.minus L)))))
      (q := .single (.of (.ins k (x :: L))))
      (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) ≪≫
        coevHeadSlide (colouredInsert I k) (I.obj x) (nest I.obj L) ≪≫ (ρ_ _).symm)
  /-- The zigzag of the coevaluation on the first letter is straightened. -/
  zigzagFst (L : List Point) :
    P (p := .cons (.cons Point.plus (.of (.ins none L)))
          (.cons (.cons Point.plus (.swap Point.plus Point.minus L))
            (.single (.of (.ev (Point.plus :: L))))))
      (q := .nil _) ((ElbowMove.zigzagFst L).eval (ElbowIsos.ofCusps φ' φ))
  /-- The zigzag of the coevaluation on the second letter is straightened. -/
  zigzagSnd (L : List Point) :
    P (p := .cons (.of (.ins none (Point.minus :: L)))
          (.cons (.swap Point.plus Point.minus (Point.minus :: L))
            (.single (.cons Point.minus (.of (.ev L))))))
      (q := .nil _) ((ElbowMove.zigzagSnd L).eval (ElbowIsos.ofCusps φ' φ))

variable {φ' φ P}

/-- Sentences of coloured elbows slide. -/
theorem HasColouredMoves.isSlidingReading (hP : HasColouredMoves φ' φ P) :
    LayerReading.IsSlidingReading (I := colouredModel I) (colouredReading I) P :=
  LayerReading.isSlidingReading_ofGenerators (I := colouredModel I) hP.congruence
    (fun x y _ _ f => hP.slide x y f) fun g =>
      match g with
        | .ev => fun q => mem_exchange_evalReading hP.congruence (fun f => hP.natEv f) q
        | .coev => fun q =>
            mem_exchange_colourReading hP.congruence none (fun f => hP.natIns none f) q
        | .ins i => fun q =>
            mem_exchange_colourReading hP.congruence (some i) (fun f => hP.natIns (some i) f) q

/-- The square of the braiding at a point and a coloured elbow is matched. -/
theorem HasColouredMoves.isMatched_braidingNat (hP : HasColouredMoves φ' φ P) :
    ∀ {x y : Word Point} (f : ColouredElbow ι x y) (z : Point),
      (colouredReading I).IsMatched P
        (f := .comp (.tensor (.id (.of z)) (.of f)) (.braiding (.of z) y))
        (g := .comp (.braiding (.of z) x) (.tensor (.of f) (.id (.of z))))
        (braidingNat (𝟙 (I.obj z)) (I.hom f))
  | _, _, .ev, z => (colouredReading I).isMatched_of_pathReading rfl rfl fun l =>
      exists_matches_braidingNat_eval hP.congruence none (fun x L => hP.slideEv x L) z l
  | _, _, .coev, z => (colouredReading I).isMatched_of_pathReading rfl rfl fun l =>
      exists_matches_braidingNat_colour none (fun x L => hP.slideIns none x L) z l
  | _, _, .ins i, z => (colouredReading I).isMatched_of_pathReading rfl rfl fun l =>
      exists_matches_braidingNat_colour (some i) (fun x L => hP.slideIns (some i) x L) z l

/-- The cells of the braidings of words are matched. -/
theorem HasColouredMoves.matchesBraidings (hP : HasColouredMoves φ' φ P) :
    (colouredReading I).MatchesBraidings P :=
  have hs := hP.isSlidingReading
  have hσ := LayerReading.isMatchedClass_syllepsis (I := colouredModel I) (hR := hs)
    (fun x y l => hP.involution x y l)
  LayerReading.matchesBraidings_ofGenerators (I := colouredModel I) (hR := hs) (hσ := hσ)
    (fun {a b} f z =>
      have : LayerReading.IsMatchedClass (I := colouredModel I) (colouredReading I) P
          (braidingNat (𝟙 (ClassWords.mk (.of z) : ModelWords (colouredModel I)))
            (Sentence.of f : (ClassWords.mk a : ModelWords (colouredModel I)) ⟶
              ClassWords.mk b)).hom :=
        ⟨⟨_, hP.isMatched_braidingNat f z, rfl⟩⟩
      LayerReading.isMatchedClass_braidingNat_idRight (R := colouredReading I) (hR := hs)
        (hσ := hσ)
        (Sentence.of f : (ClassWords.mk a : ModelWords (colouredModel I)) ⟶ ClassWords.mk b) _)
    fun x y z => ⟨⟨_, LayerReading.isMatched_braidingNat_braiding_letters hP.congruence
      (fun x y z L => hP.braid x y z L) x y z, rfl⟩⟩

/-- When the cusps have invertible values, those the congruence straightens, the value of every
paragraph of coloured cusps is invertible and matched by a member. -/
theorem HasColouredMoves.exists_isMatched_eval₂ (hP : HasColouredMoves φ' φ P)
    (hplus : I.hom₂ ColouredCusp.plusDeath = φ'.hom)
    (hplus' : I.hom₂ ColouredCusp.plusBirth = φ'.inv)
    (hminus : I.hom₂ ColouredCusp.minusDeath = φ.hom)
    (hminus' : I.hom₂ ColouredCusp.minusBirth = φ.inv)
    {x y : Word Point} {f g : Sentence (ColouredElbow ι) x y}
    (π : (colouredCusps ι).Paragraph f g) :
    ∃ θ : I.evalHom f ≅ I.evalHom g,
      θ.hom = I.eval₂ π ∧ (colouredReading I).IsMatched P (f := f) (g := g) θ := by
  have h₁ : (colouredReading I).IsMatched P (f := colouredZigzagPlus) (g := .id plusWord) φ' :=
    (colouredReading I).isMatched_of_pathReading (pathReading_colouredZigzagPlus I) rfl fun l =>
      ⟨_, hP.zigzagFst l, isNatural_zigzagFst_colour φ' φ l⟩
  have h₂ : (colouredReading I).IsMatched P (f := colouredZigzagMinus) (g := .id minusWord) φ :=
    (colouredReading I).isMatched_of_pathReading (pathReading_colouredZigzagMinus I) rfl fun l =>
      ⟨_, hP.zigzagSnd l, isNatural_zigzagSnd_colour φ' φ l⟩
  exact LayerReading.exists_isMatched_eval₂ hP.congruence (hP.isSlidingReading.slides)
    hP.matchesBraidings (fun η => by
      cases η with
      | plusDeath => exact ⟨φ', hplus.symm, h₁⟩
      | plusBirth => exact ⟨φ'.symm, hplus'.symm, h₁.symm hP.congruence⟩
      | minusDeath => exact ⟨φ, hminus.symm, h₂⟩
      | minusBirth => exact ⟨φ.symm, hminus'.symm, h₂.symm hP.congruence⟩) π

end CobordismLow.FreeFramed
