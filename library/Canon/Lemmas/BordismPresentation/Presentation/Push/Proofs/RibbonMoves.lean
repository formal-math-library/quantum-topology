/-
Paragraphs of the presentation are matched by moves of paths of layers.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Layers
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.Syllepsis
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Relations
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.BraidMove
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Closed

/-!
# Paragraphs as cells of paths

A class of cells of paths of layers, closed under composition and under further layers, contains
a match for the value of every paragraph as soon as it contains the moves of exchanges, the
slides of the generators and their exchanges with a letter, and a match for each generating
2-morphism.  In particular the value of a closed paragraph is, along the readings of its
sentences, a member of the class.

## Main definitions

* `Push.IsCellCongruence`, `Push.IsInvertible`: classes of cells of paths.
* `Push.IsMatchedCell`: cells of sentences matched in a class.
* `Push.HasStructuralMoves`, `Push.HasRibbonMoves`: the hypotheses.
* `Push.closedPathIso`: a closed binary sentence and its path.

## Main results

* `Push.HasRibbonMoves.isMatchedCell_eval₂`, `Push.HasRibbonMoves.exists_closedPath`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers Move IsLayerCongruence)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading ModelWords)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The 1-cell of a path of layers. -/
abbrev pathValue {L L' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L') :
    nest (letterValue D) L ⟶ nest (letterValue D) L' :=
  p.eval (letterValue D) fun f => layerValue D f

/-- A class of 2-cells between paths. -/
abbrev CellClass : Type (max u w) :=
  ∀ ⦃L L' : List PUnit.{u + 1}⦄ ⦃p q : Layers RibbonLayer L L'⦄,
    (pathValue D p ⟶ pathValue D q) → Prop

/-- A class containing the identities and closed under composition, further layers and lifts. -/
structure IsCellCongruence (Q : CellClass.{w, v, u₁, u} D) : Prop where
  /-- Identities. -/
  id {L L' : List PUnit.{u + 1}} (p : Layers RibbonLayer L L') : Q (p := p) (q := p) (𝟙 _)
  /-- Composites. -/
  comp {L L' : List PUnit.{u + 1}} {p q r : Layers RibbonLayer L L'}
    {m : pathValue D p ⟶ pathValue D q} {n : pathValue D q ⟶ pathValue D r} :
    Q m → Q n → Q (p := p) (q := r) (m ≫ n)
  /-- A further layer in front. -/
  prepend {L L' L'' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    {p q : Layers RibbonLayer L' L''} {m : pathValue D p ⟶ pathValue D q} :
    Q m → Q (p := .cons f p) (q := .cons f q)
      (f.eval (letterValue D) (fun g => layerValue D g) ◁ m)
  /-- A further path behind. -/
  append {L L' L'' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'}
    {m : pathValue D p ⟶ pathValue D q} (r : Layers RibbonLayer L' L'') :
    Q m → Q (p := p.append r) (q := q.append r)
      ((p.evalAppend _ _ r).hom ≫ m ▷ pathValue D r ≫ (q.evalAppend _ _ r).inv)
  /-- A letter in front. -/
  lift (x : PUnit.{u + 1}) {L L' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'}
    {m : pathValue D p ⟶ pathValue D q} :
    Q m → Q (p := p.lift x) (q := q.lift x)
      ((p.evalLift _ _ x).hom ≫
        SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 (letterValue D x))) m ≫
          (q.evalLift _ _ x).inv)

variable {D}

/-- The invertible cells of a class whose inverses are in it as well. -/
def IsInvertible (Q : CellClass.{w, v, u₁, u} D) {L L' : List PUnit.{u + 1}}
    {p q : Layers RibbonLayer L L'} (m : pathValue D p ≅ pathValue D q) : Prop :=
  Q m.hom ∧ Q m.inv

variable {Q : CellClass.{w, v, u₁, u} D}

/-- The invertible cells of a congruence form a congruence of moves. -/
theorem IsCellCongruence.isLayerCongruence (hQ : IsCellCongruence D Q) :
    IsLayerCongruence (obj := letterValue D) (hom := fun f => layerValue D f)
      (fun {_ _ _ _} m => IsInvertible Q m) where
  refl p := ⟨hQ.id p, hQ.id p⟩
  symm h := ⟨h.2, h.1⟩
  trans h h' := ⟨hQ.comp h.1 h'.1, hQ.comp h'.2 h.2⟩
  prepend f _ _ _ h := ⟨hQ.prepend f h.1, hQ.prepend f h.2⟩
  append {_ _ _ _ _ m} r h := ⟨hQ.append r h.1, by simpa using hQ.append r h.2⟩
  lift x {_ _ _ _ m} h := ⟨hQ.lift x h.1, by simpa using hQ.lift x h.2⟩

/-- A class closed under further layers in front is closed under further paths in front. -/
theorem IsCellCongruence.prependPath (hQ : IsCellCongruence D Q) :
    ∀ {L L' L'' : List PUnit.{u + 1}} (r : Layers RibbonLayer L L')
      {p q : Layers RibbonLayer L' L''} {m : pathValue D p ⟶ pathValue D q}, Q m →
      Q (p := r.append p) (q := r.append q)
        ((r.evalAppend _ _ p).hom ≫ pathValue D r ◁ m ≫ (r.evalAppend _ _ q).inv)
  | _, _, _, .nil _, p, q, m, hm => by
      convert hm using 1
      simp [Layers.evalAppend]
  | _, _, _, .cons f r, p, q, m, hm => by
      convert hQ.prepend f (prependPath hQ r hm) using 1
      simp only [Layers.evalAppend, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
        Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
      bicategory

/-- A congruence contains cells with the letters of a word put in front. -/
theorem IsCellCongruence.liftCell (hQ : IsCellCongruence D Q) :
    ∀ (x : Word PUnit.{u + 1}) {L L' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'}
      {m : pathValue D p ⟶ pathValue D q}, Q m →
      Q (p := x.liftLayers p) (q := x.liftLayers q) (x.liftCell m)
  | .unit, _, _, _, _, _, hm => hm
  | .of a, _, _, _, _, _, hm => hQ.lift a hm
  | .tensor x y, _, _, _, _, _, hm => liftCell hQ x (liftCell hQ y hm)

variable (D Q) in
/-- The interpretation as a model without relations. -/
abbrev interpretationModel : generatorComputad.{u}.freePresentation.Model N.carrier :=
  ⟨interpretation D, fun h => h.elim⟩

variable (h : D.RigidityLaw)

variable (Q) in
/-- A cell between sentences matches, in front of every list, a member of the class. -/
def IsMatchedCell {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
    (η : (interpretation D).evalHom f ⟶ (interpretation D).evalHom g) : Prop :=
  ∀ l : List PUnit.{u + 1}, ∃ m, Q (p := (ribbonReading D h).layers f l)
    (q := (ribbonReading D h).layers g l) m ∧ (ribbonReading D h).Matches η l m

variable {h}

/-- A matched invertible cell is matched in both directions. -/
theorem isMatchedCell_of_isMatched {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
    {η : (interpretation D).evalHom f ≅ (interpretation D).evalHom g}
    (hη : (ribbonReading D h).IsMatched (fun {_ _ _ _} m => IsInvertible Q m) η) :
    IsMatchedCell Q h η.hom ∧ IsMatchedCell Q h η.inv :=
  ⟨fun l => let ⟨m, hm, hl⟩ := hη l; ⟨m.hom, hm.1, hl⟩,
    fun l => let ⟨m, hm, hl⟩ := hη l; ⟨m.inv, hm.2, LayerReading.Matches.inv hl⟩⟩

variable (Q h) in
/-- A congruence of cells of paths with the moves of exchanges, the slides of the generators and
their exchanges with a letter. -/
structure HasStructuralMoves : Prop where
  /-- The class is a congruence. -/
  congruence : IsCellCongruence D Q
  /-- An exchange slides past a layer. -/
  slide {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L') :
    IsInvertible Q ((Move.slide letter letter f).eval (letterValue D) fun g => layerValue D g)
  /-- Two opposite exchanges cancel. -/
  involution (L : List PUnit.{u + 1}) :
    IsInvertible Q ((Move.involution (G := RibbonLayer) letter letter L).eval (letterValue D)
      fun g => layerValue D g)
  /-- The braid move. -/
  braid (L : List PUnit.{u + 1}) :
    IsInvertible Q ((Move.braid (G := RibbonLayer) letter letter letter L).eval (letterValue D)
      fun g => layerValue D g)
  /-- The generators slide. -/
  slides {x y : Word PUnit.{u + 1}} (g : GeneratorHom x y) :
    (ribbonReading D h).Slides (fun {_ _ _ _} m => IsInvertible Q m) (.of g)
  /-- A letter passes each generator. -/
  braidGenerator {x y : Word PUnit.{u + 1}} (g : GeneratorHom x y) :
    (ribbonReading D h).IsMatched (fun {_ _ _ _} m => IsInvertible Q m)
      (f := .comp (.tensor (.id circle) (.of g)) (.braiding circle y))
      (g := .comp (.braiding circle x) (.tensor (.of g) (.id circle)))
      (SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) (generatorValue D g))

variable (Q h) in
/-- A congruence of cells of paths with the structural moves and the generating 2-morphisms. -/
structure HasRibbonMoves : Prop extends HasStructuralMoves Q h where
  /-- The generating 2-morphisms. -/
  cell {a b : FreeMonoidalCategory PUnit.{u + 1}} {f g : BinarySentence RibbonGen₁.{u} a b}
    (e : RibbonGen₂ f g) : IsMatchedCell Q h ((interpretation D).hom₂ (.gen e))

namespace HasStructuralMoves

variable (hQ : HasStructuralMoves Q h)
include hQ

/-- Sentences slide. -/
theorem isSlidingReading :
    LayerReading.IsSlidingReading (I := interpretationModel D) (ribbonReading D h)
      (fun {_ _ _ _} m => IsInvertible Q m) :=
  LayerReading.isSlidingReading_ofGenerators (I := interpretationModel D)
    hQ.congruence.isLayerCongruence (fun _ _ _ _ f => hQ.slide f) fun g => hQ.slides g

/-- The cells of the braidings of words are matched. -/
theorem matchesBraidings :
    (ribbonReading D h).MatchesBraidings (fun {_ _ _ _} m => IsInvertible Q m) :=
  have hs := hQ.isSlidingReading
  have hσ := LayerReading.isMatchedClass_syllepsis (I := interpretationModel D) (hR := hs)
    (fun _ _ l => hQ.involution l)
  LayerReading.matchesBraidings_ofGenerators (I := interpretationModel D) (hR := hs) (hσ := hσ)
    (fun {a b} g z => by
      have : LayerReading.IsMatchedClass (I := interpretationModel D) (ribbonReading D h)
          (fun {_ _ _ _} m => IsInvertible Q m)
          (SymmetricMonoidalBicategoryData.braidingNat
            (𝟙 (Canon.SymmetricMonoidalPresentation.ClassWords.mk (.of z) :
              ModelWords (interpretationModel D)))
            (Sentence.of g : (Canon.SymmetricMonoidalPresentation.ClassWords.mk a :
              ModelWords (interpretationModel D)) ⟶
              Canon.SymmetricMonoidalPresentation.ClassWords.mk b)).hom :=
        ⟨⟨_, hQ.braidGenerator g, rfl⟩⟩
      exact LayerReading.isMatchedClass_braidingNat_idRight (I := interpretationModel D)
        (R := ribbonReading D h) (hR := hs)
        (hσ := hσ)
        (Sentence.of g : (Canon.SymmetricMonoidalPresentation.ClassWords.mk a :
          ModelWords (interpretationModel D)) ⟶
            Canon.SymmetricMonoidalPresentation.ClassWords.mk b) _)
    fun x y z => ⟨⟨_, LayerReading.isMatched_braidingNat_braiding_letters
      hQ.congruence.isLayerCongruence (fun _ _ _ L => hQ.braid L) x y z, rfl⟩⟩

/-- A coherence cell is matched. -/
theorem isMatchedCell_coh {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
    (c : Canon.SymmetricMonoidalComputad.Coherence (G := generatorComputad) f g) :
    IsMatchedCell Q h ((interpretation D).eval₂ (.coh c : generatorComputad.Paragraph f g)) ∧
      IsMatchedCell Q h ((interpretation D).eval₂ (.cohInv c : generatorComputad.Paragraph g f)) :=
  isMatchedCell_of_isMatched (LayerReading.isMatched_evalCoherence
    (I := (interpretation D)) hQ.congruence.isLayerCongruence
    hQ.isSlidingReading.slides hQ.matchesBraidings c)

/-- Composites of matched cells are matched. -/
theorem isMatchedCell_comp {x y : Word PUnit.{u + 1}} {f g k : Sentence GeneratorHom x y}
    {η : generatorComputad.Paragraph f g} {θ : generatorComputad.Paragraph g k}
    (hη : IsMatchedCell Q h ((interpretation D).eval₂ η))
    (hθ : IsMatchedCell Q h ((interpretation D).eval₂ θ)) :
    IsMatchedCell Q h ((interpretation D).eval₂ (.comp η θ)) := fun l => by
  obtain ⟨m, hm, hl⟩ := hη l
  obtain ⟨n, hn, hl'⟩ := hθ l
  exact ⟨m ≫ n, hQ.congruence.comp hm hn, hl.trans hl'⟩

/-- A matched cell whiskered by a sentence in front is matched. -/
theorem isMatchedCell_whiskerLeft {x y z : Word PUnit.{u + 1}} (f : Sentence GeneratorHom x y)
    {g g' : Sentence GeneratorHom y z} {η : generatorComputad.Paragraph g g'}
    (hη : IsMatchedCell Q h ((interpretation D).eval₂ η)) :
    IsMatchedCell Q h ((interpretation D).eval₂ (.whiskerLeft f η)) := fun l => by
  obtain ⟨n, hn, hl⟩ := hη l
  refine ⟨_, hQ.congruence.prependPath _ hn, ?_⟩
  simpa [Canon.SymmetricMonoidalComputad.Interpretation.eval₂] using
    (LayerReading.Matches.refl f l).hcomp hl

/-- A matched cell whiskered by a sentence behind is matched. -/
theorem isMatchedCell_whiskerRight {x y z : Word PUnit.{u + 1}} {f f' : Sentence GeneratorHom x y}
    {η : generatorComputad.Paragraph f f'} (g : Sentence GeneratorHom y z)
    (hη : IsMatchedCell Q h ((interpretation D).eval₂ η)) :
    IsMatchedCell Q h ((interpretation D).eval₂ (.whiskerRight η g)) := fun l => by
  obtain ⟨m, hm, hl⟩ := hη l
  refine ⟨_, hQ.congruence.append _ hm, ?_⟩
  simpa [Canon.SymmetricMonoidalComputad.Interpretation.eval₂] using
    hl.hcomp (LayerReading.Matches.refl g l)

/-- A tensor product of matched cells is matched. -/
theorem isMatchedCell_tensor {x y x' y' : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
    {f' g' : Sentence GeneratorHom x' y'} {η : generatorComputad.Paragraph f g}
    {θ : generatorComputad.Paragraph f' g'}
    (hη : IsMatchedCell Q h ((interpretation D).eval₂ η))
    (hθ : IsMatchedCell Q h ((interpretation D).eval₂ θ)) :
    IsMatchedCell Q h ((interpretation D).eval₂ (.tensor η θ)) := fun l => by
  obtain ⟨m, hm, hl⟩ := hη (x'.flatten l)
  obtain ⟨n, hn, hl'⟩ := hθ l
  refine ⟨_, ?_, hl.tensor hl'⟩
  have := hQ.congruence.comp
    (hQ.congruence.append (y.liftLayers ((ribbonReading D h).layers f' l)) hm)
    (hQ.congruence.prependPath ((ribbonReading D h).layers g (x'.flatten l))
      (hQ.congruence.liftCell y hn))
  simpa [Category.assoc] using this

end HasStructuralMoves

namespace HasRibbonMoves

variable (hQ : HasRibbonMoves Q h)
include hQ

/-- The value of every paragraph is matched. -/
theorem isMatchedCell_eval₂ : ∀ {x y : Word PUnit.{u + 1}} {f g : Sentence GeneratorHom x y}
    (π : generatorComputad.{u}.Paragraph f g),
    IsMatchedCell Q h ((interpretation D).eval₂ π)
  | _, _, _, _, .of (.gen e) => hQ.cell e
  | _, _, _, _, .id f => fun _ =>
    ⟨_, hQ.congruence.id _, LayerReading.Matches.refl f _⟩
  | _, _, _, _, .coh c => (hQ.toHasStructuralMoves.isMatchedCell_coh c).1
  | _, _, _, _, .cohInv c => (hQ.toHasStructuralMoves.isMatchedCell_coh c).2
  | _, _, _, _, .comp η θ =>
    hQ.toHasStructuralMoves.isMatchedCell_comp (isMatchedCell_eval₂ η) (isMatchedCell_eval₂ θ)
  | _, _, _, _, .whiskerLeft f η => hQ.toHasStructuralMoves.isMatchedCell_whiskerLeft f
    (isMatchedCell_eval₂ η)
  | _, _, _, _, .whiskerRight η g => hQ.toHasStructuralMoves.isMatchedCell_whiskerRight g
    (isMatchedCell_eval₂ η)
  | _, _, _, _, .tensor η θ =>
    hQ.toHasStructuralMoves.isMatchedCell_tensor (isMatchedCell_eval₂ η) (isMatchedCell_eval₂ θ)

end HasRibbonMoves

variable (h) in
/-- A closed binary sentence and its path of layers. -/
def closedPathIso (f : BinarySentence RibbonGen₁.{u} .unit .unit) :
    N.evalSentence (fun _ => D.obj) (dataHom D) f ≅
      pathValue D ((ribbonReading D h).layers (toLayered f) []) :=
  N.normIso (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom D) f ≪≫
    eqToIso (eq_of_heq (toLayered_eval D f)) ≪≫ (ribbonReading D h).closedCell (toLayered f)

/-- The value of a closed paragraph is, between the paths of its sentences, a member. -/
theorem HasRibbonMoves.exists_closedPath (hQ : HasRibbonMoves Q h)
    {f g : BinarySentence RibbonGen₁.{u} .unit .unit} (p : Paragraph RibbonGen₂.{u} f g) :
    ∃ m, Q (p := (ribbonReading D h).layers (toLayered f) [])
        (q := (ribbonReading D h).layers (toLayered g) []) m ∧
      dataValue D p ≫ (closedPathIso h g).hom = (closedPathIso h f).hom ≫ m := by
  obtain ⟨m, hm, hl⟩ := hQ.isMatchedCell_eval₂ (translate p) []
  have hv : ∀ {X Y X' Y' X'' Y'' S T : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (v : X ⟶ Y) (i : X ≅ X') (j : Y ≅ Y') (hX : X' = X'') (hY : Y' = Y'') (z : X'' ⟶ Y'')
      (a : X'' ≅ S) (b : Y'' ≅ T) (k : S ⟶ T),
      HEq (i.inv ≫ v ≫ j.hom) z → z ≫ b.hom = a.hom ≫ k →
      v ≫ (j ≪≫ eqToIso hY ≪≫ b).hom = (i ≪≫ eqToIso hX ≪≫ a).hom ≫ k := by
    intro X Y X' Y' X'' Y'' S T v i j hX hY z a b k e e'
    subst hX hY
    obtain rfl := eq_of_heq e
    rw [← cancel_epi i.inv]
    simpa using e'
  exact ⟨m, hm, hv (dataValue D p) _ _ _ _ _ _ _ m (eval₂_translate D p) hl.closedCell⟩

end BordismPresentation.Push
