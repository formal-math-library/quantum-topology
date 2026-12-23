/-
A letter passes the generators once it passes pants, cups, caps and pairs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerSlides
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.RibbonMoves

/-!
# A letter passes the generators

The naturality square of the braiding at a letter and a generator is matched in a congruence as
soon as this holds at pants, cups, caps and pairs: the copants are their left frame, whose
unitor, associator and identities a letter passes by the coherence of the strict layers.

## Main definitions

* `Push.HasPassage`: the square of the braiding at a letter and a reading is matched.

## Main results

* `Push.isMatched_braidGenerator`: a letter passes each generator.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers Move IsLayerCongruence)
open Canon.SymmetricMonoidalComputad (Word Sentence PathReading LayerReading ModelWords)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)
  (P : ∀ {L L' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'},
    (p.eval (letterValue D) (fun f => layerValue D f) ≅
      q.eval (letterValue D) (fun f => layerValue D f)) → Prop)

/-- In front of every list the square of the braiding at a letter and a reading matches a member
of the class. -/
def HasPassage {x y : Word PUnit.{u + 1}} {g : x.eval (letterValue D) ⟶ y.eval (letterValue D)}
    (r : PathReading (letterValue D) RibbonLayer (fun f => layerValue D f) x y g) : Prop :=
  ∀ l : List PUnit.{u + 1}, ∃ m,
    P (p := (((PathReading.id circle).tensor r).comp
        (Canon.SymmetricMonoidalComputad.braidReading circle y)).path l)
      (q := ((Canon.SymmetricMonoidalComputad.braidReading circle x).comp
        (r.tensor (PathReading.id circle))).path l) m ∧
      BicatSquare.IsNatural
        ((((PathReading.id circle).tensor r).comp
          (Canon.SymmetricMonoidalComputad.braidReading circle y)).square l)
        (((Canon.SymmetricMonoidalComputad.braidReading circle x).comp
          (r.tensor (PathReading.id circle))).square l)
        (SymmetricMonoidalBicategoryData.tensorHom₂
          (SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) g).hom
          (𝟙 (𝟙 (nest (letterValue D) l)))) m.hom

/-- The generators of the left frame as an unbundled computad. -/
abbrev frameComputad : Canon.SymmetricMonoidalComputad.{u} where
  Obj := PUnit
  Hom := FrameHom
  Hom₂ := fun _ _ => PEmpty

/-- The values of the generators of the left frame, as a model without relations. -/
abbrev frameModel : frameComputad.{u}.freePresentation.Model N.carrier :=
  ⟨{ obj := letterValue D, hom := frameValue D, hom₂ := fun z => z.elim }, fun h => h.elim⟩

variable {P}

/-- A passage is a matched square of sentences. -/
theorem isMatched_passage {H : Word PUnit.{u + 1} → Word PUnit.{u + 1} → Type u}
    {val : ∀ {a b : Word PUnit.{u + 1}}, H a b →
      (a.eval (letterValue D) ⟶ b.eval (letterValue D))}
    {gen : ∀ {a b : Word PUnit.{u + 1}} (g : H a b), PathReading (letterValue D) RibbonLayer
      (fun f => layerValue D f) a b (val g)}
    {x y : Word PUnit.{u + 1}} (g : H x y) (k : HasPassage D P (gen g)) :
    (LayerReading.ofGenerators (fun g => (gen g).path) (fun g => (gen g).square)).IsMatched P
      (f := .comp (.tensor (.id circle) (.of g)) (.braiding circle y))
      (g := .comp (.braiding circle x) (.tensor (.of g) (.id circle)))
      (SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) (val g)) :=
  LayerReading.isMatched_of_pathReading _ rfl rfl k

/-- The letter of the circle as a class of words. -/
abbrev frameCircle : ModelWords (frameModel D) :=
  Canon.SymmetricMonoidalPresentation.ClassWords.mk circle

/-- The reading of the left frame, over the model of its generators. -/
abbrev frameModelReading (hR : D.RigidityLaw) :
    LayerReading (frameModel D).obj (frameModel D).hom RibbonLayer (fun f => layerValue D f) :=
  LayerReading.ofGenerators (obj := (frameModel D).obj) (fun g => (frameGenerator D hR g).path)
    (fun g => (frameGenerator D hR g).square)

/-- A letter passes the left frame. -/
theorem isMatched_passage_frame (hR : D.RigidityLaw)
    [hs : LayerReading.IsSlidingReading (I := frameModel D) (frameModelReading D hR) P]
    [hσ : ∀ a b : ModelWords (frameModel D), (frameModelReading D hR).IsMatchedClass
      (I := frameModel D) P (SymmetricMonoidalBicategoryData.syllepsis a b).hom]
    (kpants : HasPassage D P (pantsReading D)) (kpair : HasPassage D P (pairReading D)) :
    (frameModelReading D hR).IsMatched P
      (f := .comp (.tensor (.id circle) frameSentence) (.braiding circle (.tensor circle circle)))
      (g := .comp (.braiding circle circle) (.tensor frameSentence (.id circle)))
      (SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) (MappingClass.leftFrame D)) := by
  have hex : ∀ a b c : ModelWords (frameModel D), (frameModelReading D hR).IsMatchedClass
      (I := frameModel D) P (SymmetricMonoidalBicategoryData.hexagonatorReverse a b c).hom :=
    fun a b c => LayerReading.isMatchedClass_hexagonatorReverse (I := frameModel D) a b c
  let m₀ : SymmetricMonoidalBicategoryData.tensorObj (frameCircle D) (frameCircle D) ⟶
      frameCircle D := Sentence.of FrameHom.pants
  let p₀ : (SymmetricMonoidalBicategoryData.unit : ModelWords (frameModel D)) ⟶
      SymmetricMonoidalBicategoryData.tensorObj (frameCircle D) (frameCircle D) :=
    Sentence.of FrameHom.pair
  have : (frameModelReading D hR).IsMatchedClass (I := frameModel D) P
      (SymmetricMonoidalBicategoryData.braidingNat (𝟙 (frameCircle D)) m₀).hom :=
    ⟨⟨SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) D.mul,
      isMatched_passage D (gen := frameGenerator D hR) FrameHom.pants kpants, rfl⟩⟩
  have : (frameModelReading D hR).IsMatchedClass (I := frameModel D) P
      (SymmetricMonoidalBicategoryData.braidingNat (𝟙 (frameCircle D)) p₀).hom :=
    ⟨⟨SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) (D.unit ≫ D.comul),
      isMatched_passage D (gen := frameGenerator D hR) FrameHom.pair kpair, rfl⟩⟩
  have := LayerReading.isMatchedClass_braidingNat_idRight (I := frameModel D)
    (R := frameModelReading D hR) (P := P) m₀ (frameCircle D)
  have := LayerReading.isMatchedClass_braidingNat_idRight (I := frameModel D)
    (R := frameModelReading D hR) (P := P) p₀ (frameCircle D)
  have := LayerReading.isMatchedClass_braidingNat_rightUnitor (I := frameModel D)
    (R := frameModelReading D hR) (P := P)
    LayerReading.isMatchedClass_braidingNat_leftUnitor_one (frameCircle D) (frameCircle D)
  let F : frameCircle D ⟶
      SymmetricMonoidalBicategoryData.tensorObj (frameCircle D) (frameCircle D) :=
    (SymmetricMonoidalBicategoryData.rightUnitor (frameCircle D)).hom ≫
      SymmetricMonoidalBicategoryData.tensorHom (𝟙 (frameCircle D)) p₀ ≫
        (SymmetricMonoidalBicategoryData.associator (frameCircle D) (frameCircle D)
          (frameCircle D)).inv ≫
          SymmetricMonoidalBicategoryData.tensorHom m₀ (𝟙 (frameCircle D))
  have hF : (frameModelReading D hR).IsMatchedClass (I := frameModel D) P
      (SymmetricMonoidalBicategoryData.braidingNat F (𝟙 (frameCircle D))).hom := by
    have := LayerReading.isMatchedClass_braidingNat_id (I := frameModel D)
      (R := frameModelReading D hR) (P := P) (frameCircle D) (frameCircle D)
    have := LayerReading.isMatchedClass_braidingNat_associatorInv (I := frameModel D)
      (R := frameModelReading D hR) (P := P) (frameCircle D) (frameCircle D) (frameCircle D)
      (frameCircle D)
    have := LayerReading.isMatchedClass_braidingNat_tensor (I := frameModel D)
      (R := frameModelReading D hR) (P := P) (𝟙 (frameCircle D)) p₀ (frameCircle D)
    have := LayerReading.isMatchedClass_braidingNat_tensor (I := frameModel D)
      (R := frameModelReading D hR) (P := P) m₀ (𝟙 (frameCircle D)) (frameCircle D)
    have := LayerReading.isMatchedClass_braidingNat_comp_id (I := frameModel D)
      (R := frameModelReading D hR) (P := P)
      (SymmetricMonoidalBicategoryData.associator (frameCircle D) (frameCircle D)
        (frameCircle D)).inv
      (SymmetricMonoidalBicategoryData.tensorHom m₀ (𝟙 (frameCircle D))) (frameCircle D)
    have := LayerReading.isMatchedClass_braidingNat_comp_id (I := frameModel D)
      (R := frameModelReading D hR) (P := P)
      (SymmetricMonoidalBicategoryData.tensorHom (𝟙 (frameCircle D)) p₀)
      ((SymmetricMonoidalBicategoryData.associator (frameCircle D) (frameCircle D)
        (frameCircle D)).inv ≫
          SymmetricMonoidalBicategoryData.tensorHom m₀ (𝟙 (frameCircle D))) (frameCircle D)
    exact LayerReading.isMatchedClass_braidingNat_comp_id (I := frameModel D)
      (R := frameModelReading D hR) (P := P) _ _ (frameCircle D)
  have hF' := LayerReading.isMatchedClass_braidingNat_idLeft (I := frameModel D)
    (R := frameModelReading D hR) (P := P) F (frameCircle D)
  obtain ⟨θ, hθ, eθ⟩ := hF'.exists_iso
  have e : θ = SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) (MappingClass.leftFrame D) :=
    Iso.ext eθ
  exact e ▸ hθ

/-- A letter passes the copants once it passes pants and pairs and these slide. -/
theorem hasPassage_copants (hR : D.RigidityLaw)
    (h : IsLayerCongruence (obj := letterValue D) (hom := fun f => layerValue D f) P)
    (hslide : ∀ {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L'),
      P ((Move.slide letter letter f).eval (letterValue D) fun g => layerValue D g))
    (hinv : ∀ L : List PUnit.{u + 1},
      P ((Move.involution (G := RibbonLayer) letter letter L).eval (letterValue D)
        fun g => layerValue D g))
    (hpants : HasInterchanges D P (pantsReading D)) (hpair : HasInterchanges D P (pairReading D))
    (kpants : HasPassage D P (pantsReading D)) (kpair : HasPassage D P (pairReading D)) :
    HasPassage D P (generatorReading D hR .copants) := by
  have hs : LayerReading.IsSlidingReading (I := frameModel D) (frameModelReading D hR) P :=
    LayerReading.isSlidingReading_ofGenerators (I := frameModel D) h
      (fun _ _ _ _ f => hslide f) fun g => slides_frameHom D hR h hpants hpair g
  have hσ := LayerReading.isMatchedClass_syllepsis (I := frameModel D) (hR := hs)
    (fun _ _ l => hinv l)
  have hθ : (frameSentenceReading D hR).IsMatched P
      (f := .comp (.tensor (.id circle) frameSentence) (.braiding circle (.tensor circle circle)))
      (g := .comp (.braiding circle circle) (.tensor frameSentence (.id circle)))
      (SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) (MappingClass.leftFrame D)) :=
    isMatched_passage_frame D hR (hσ := hσ) kpants kpair
  have hη := isMatched_leftFrame D hR h
  have hm := (((LayerReading.IsMatched.refl h (.id circle)).tensor h (hη.symm h)).whiskerRight h
      (.braiding circle (.tensor circle circle))).trans h
    (hθ.trans h ((hη.tensor h (LayerReading.IsMatched.refl h (.id circle))).whiskerLeft h
      (.braiding circle circle)))
  intro l
  obtain ⟨m, hP, hl⟩ := hm l
  refine ⟨m, hP, ?_⟩
  have e :=
    (Canon.SymmetricMonoidalBicategory.isTransformation (B := N.carrier)).braidingNat_natural
    (𝟙 (𝟙 D.obj)) (MappingClass.leftFrameIso D hR).hom
  have e' : (SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) D.comul).hom =
      SymmetricMonoidalBicategoryData.tensorHom₂ (𝟙 (𝟙 D.obj))
          (MappingClass.leftFrameIso D hR).inv ▷ _ ≫
        (SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) (MappingClass.leftFrame D)).hom ≫
          _ ◁ SymmetricMonoidalBicategoryData.tensorHom₂ (MappingClass.leftFrameIso D hR).hom
            (𝟙 (𝟙 D.obj)) := by
    rw [← e, ← comp_whiskerRight_assoc, ← Canon.HomFunctor.tensorHom₂_comp, Category.id_comp,
      Iso.inv_hom_id, Canon.HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp]
  rw [show (SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj)
    (generatorValue D GeneratorHom.copants)).hom = _ from e']
  exact hl

/-- A letter passes each generator once it passes pants, cups, caps and pairs. -/
theorem isMatched_braidGenerator (hR : D.RigidityLaw)
    (h : IsLayerCongruence (obj := letterValue D) (hom := fun f => layerValue D f) P)
    (hslide : ∀ {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L'),
      P ((Move.slide letter letter f).eval (letterValue D) fun g => layerValue D g))
    (hinv : ∀ L : List PUnit.{u + 1},
      P ((Move.involution (G := RibbonLayer) letter letter L).eval (letterValue D)
        fun g => layerValue D g))
    (hpants : HasInterchanges D P (pantsReading D)) (hpair : HasInterchanges D P (pairReading D))
    (kpants : HasPassage D P (pantsReading D)) (kcup : HasPassage D P (cupReading D))
    (kcap : HasPassage D P (capReading D)) (kpair : HasPassage D P (pairReading D))
    {x y : Word PUnit.{u + 1}} (g : GeneratorHom x y) :
    (ribbonReading D hR).IsMatched P
      (f := .comp (.tensor (.id circle) (.of g)) (.braiding circle y))
      (g := .comp (.braiding circle x) (.tensor (.of g) (.id circle)))
      (SymmetricMonoidalBicategoryData.braidingNat (𝟙 D.obj) (generatorValue D g)) := by
  have k : HasPassage D P (generatorReading D hR g) := by
    cases g with
    | pants => exact kpants
    | cup => exact kcup
    | cap => exact kcap
    | copants => exact hasPassage_copants D hR h hslide hinv hpants hpair kpants kpair
  exact isMatched_passage D (gen := fun g => generatorReading D hR g) g k

end BordismPresentation.Push
