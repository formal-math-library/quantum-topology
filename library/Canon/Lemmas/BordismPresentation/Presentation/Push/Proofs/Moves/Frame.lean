/-
The left Frobeniusator is matched once the associator is.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Proofs.FrameSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerPassages
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.HeadCells

/-!
# The left Frobeniusator as a move

The left Frobeniusator is the frame slide, read between frames of the copants.  The slide consists
of structure cells and the associator, so a class with the structural moves which matches the
associator matches the left Frobeniusator and its inverse.

## Main definitions

* `Push.slideModel`: the frame with the associator, as a model without relations.
* `Push.valueIso`: the value of an invertible class.

## Main results

* `Push.isMatched_frameSlide`: the slide is matched.
* `Push.isMatchedParagraph_frobeniusatorLeft_of_slide`: so is a left Frobeniusator equal to it.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers Move IsLayerCongruence tensorHom
  tensorHom₂ tensorObj associator)
open Canon.SymmetricMonoidalComputad (Word Sentence PathReading LayerReading ModelWords)
open RibbonGen₁ RibbonGen₂ BordismPresentation.Planar
open BordismPresentation.Push.Forest (pantsHeadNat)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- The two sides of the associativity of pants. -/
inductive AssocCell : {x y : Word PUnit.{u + 1}} → Sentence FrameHom.{u} x y →
    Sentence FrameHom.{u} x y → Type u
  /-- The associator. -/
  | hom : AssocCell
      (.comp (.tensor (.of .pants) (.id circle)) (.of .pants))
      (.comp (.assoc circle circle circle)
        (.comp (.tensor (.id circle) (.of .pants)) (.of .pants)))
  /-- The inverse associator. -/
  | inv : AssocCell
      (.comp (.assoc circle circle circle)
        (.comp (.tensor (.id circle) (.of .pants)) (.of .pants)))
      (.comp (.tensor (.of .pants) (.id circle)) (.of .pants))

/-- The frame with the associativity of pants. -/
abbrev slideComputad : Canon.SymmetricMonoidalComputad.{u} where
  Obj := PUnit
  Hom := FrameHom
  Hom₂ := AssocCell

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The values of the frame and the associator, as a model without relations. -/
abbrev slideModel : slideComputad.{u}.freePresentation.Model N.carrier :=
  ⟨{ obj := letterValue D
     hom := frameValue D
     hom₂ := fun z => match z with
       | .hom => D.assoc.hom
       | .inv => D.assoc.inv }, fun h => h.elim⟩

/-- The reading of the frame, over that model. -/
abbrev slideReading (h : D.RigidityLaw) :
    LayerReading (slideModel D).obj (slideModel D).hom RibbonLayer (fun f => layerValue D f) :=
  LayerReading.ofGenerators (obj := (slideModel D).obj) (fun g => (frameGenerator D h g).path)
    (fun g => (frameGenerator D h g).square)

/-- The circle as a class of words. -/
abbrev slideCircle : ModelWords (slideModel D) :=
  Canon.SymmetricMonoidalPresentation.ClassWords.mk circle

/-- The pants as a class of sentences. -/
abbrev slidePants : tensorObj (slideCircle D) (slideCircle D) ⟶ slideCircle D :=
  Sentence.of FrameHom.pants

/-- The pair as a class of sentences. -/
abbrev slidePair : (SymmetricMonoidalBicategoryData.unit : ModelWords (slideModel D)) ⟶
    tensorObj (slideCircle D) (slideCircle D) :=
  Sentence.of FrameHom.pair

/-- The associator as a class. -/
def slideAssoc :
    tensorHom (slidePants D) (𝟙 (slideCircle D)) ≫ slidePants D ≅
      (associator (slideCircle D) (slideCircle D) (slideCircle D)).hom ≫
        tensorHom (𝟙 (slideCircle D)) (slidePants D) ≫ slidePants D where
  hom := Canon.SymmetricMonoidalPresentation.ClassWords.cellMk (.of AssocCell.hom)
  inv := Canon.SymmetricMonoidalPresentation.ClassWords.cellMk (.of AssocCell.inv)
  hom_inv_id := Canon.SymmetricMonoidalPresentation.ClassWords.cell_eq fun _ =>
    D.assoc.hom_inv_id
  inv_hom_id := Canon.SymmetricMonoidalPresentation.ClassWords.cell_eq fun _ =>
    D.assoc.inv_hom_id

variable {D} {Q : CellClass.{w, v, u₁, u} D} {h : D.RigidityLaw}

/-- The associator of the data is matched once its two paragraphs are. -/
theorem isMatched_assoc (hα : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alpha))
    (hαi : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alphaInv)) :
    (slideReading D h).IsMatched (fun {_ _ _ _} m => IsInvertible Q m)
      (f := .comp (.tensor (.of .pants) (.id circle)) (.of .pants))
      (g := .comp (.assoc circle circle circle)
        (.comp (.tensor (.id circle) (.of .pants)) (.of .pants)))
      D.assoc := by
  intro l
  obtain ⟨m, hm, hl⟩ := hα l
  obtain ⟨n, hn, hl'⟩ := hαi l
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.alpha)) l _ at hl
  change (ribbonReading D h).Matches ((interpretation D).hom₂ (.gen RibbonGen₂.alphaInv)) l _
    at hl'
  have e := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.alpha).trans (heq_normCell D _ rfl rfl
    (by
      simp only [SymMonBicat.normIso]
      repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
      exact HEq.rfl)
    (by
      simp only [SymMonBicat.normIso]
      repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
      exact HEq.rfl)))
  have e' := eq_of_heq ((heq_hom₂_gen D RibbonGen₂.alphaInv).trans (heq_normCell D _ rfl rfl
    (by
      simp only [SymMonBicat.normIso]
      repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
      exact HEq.rfl)
    (by
      simp only [SymMonBicat.normIso]
      repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
      exact HEq.rfl)))
  rw [e] at hl
  rw [e'] at hl'
  have e₁ : m ≫ n = 𝟙 _ := (hl.trans hl').move_eq
    ((congrArg (fun z => (ribbonReading D h).Matches z l (𝟙 _)) D.assoc.hom_inv_id).mpr
      (LayerReading.Matches.refl _ l))
  have e₂ : n ≫ m = 𝟙 _ := (hl'.trans hl).move_eq
    ((congrArg (fun z => (ribbonReading D h).Matches z l (𝟙 _)) D.assoc.inv_hom_id).mpr
      (LayerReading.Matches.refl _ l))
  exact ⟨⟨m, n, e₁, e₂⟩, ⟨hm, hn⟩, hl⟩

section Generic

variable {B : Type u₁} [Bicategory.{w, v} B] [Canon.SymmetricMonoidalBicategory B]
  {P : Canon.SymmetricMonoidalPresentation.{u}} {I : P.Model B}
  {G : List P.Obj → List P.Obj → Type u}
  {layerHom : ∀ {L L' : List P.Obj}, G L L' → (nest I.obj L ⟶ nest I.obj L')}
  {R : LayerReading I.obj I.hom G layerHom}
  {S : ∀ {L L' : List P.Obj} {p q : Layers G L L'},
    (p.eval I.obj layerHom ≅ q.eval I.obj layerHom) → Prop}

/-- In a sliding reading a cell between inverses is matched when its three cells are. -/
theorem isMatchedClass_isoInv [hR : R.IsSlidingReading S] {a b : ModelWords I} {f g : a ⟶ b}
    {f' g' : b ⟶ a} (i : Canon.WeakInverse f f') (j : Canon.WeakInverse g g') (p : f ≅ g)
    [R.IsMatchedClass S i.counit.hom] [R.IsMatchedClass S j.unit.hom]
    [R.IsMatchedClass S p.hom] :
    R.IsMatchedClass S (Canon.WeakInverse.isoInv i j p).hom := by
  infer_instance

/-- In a sliding reading the pentagonator of the inverse associators is matched. -/
instance isMatchedClass_pentagonatorInv [hR : R.IsSlidingReading S] (a b c d : ModelWords I) :
    R.IsMatchedClass S (SymmetricMonoidalBicategoryData.pentagonatorInv a b c d).hom := by
  have hi : R.IsMatchedClass S
      (((Canon.WeakInverse.ofEquivalence (associator a b c)).tensorRight d).comp₃
        (.ofEquivalence (associator a (tensorObj b c) d))
        (Canon.WeakInverse.tensorLeft a (.ofEquivalence (associator b c d)))).counit.hom := by
    dsimp only [Canon.WeakInverse.comp₃, Canon.WeakInverse.comp, Canon.WeakInverse.tensorRight,
      Canon.WeakInverse.tensorLeft, Canon.WeakInverse.ofEquivalence]
    infer_instance
  have hj : R.IsMatchedClass S
      ((Canon.WeakInverse.ofEquivalence (associator (tensorObj a b) c d)).comp
        (.ofEquivalence (associator a b (tensorObj c d)))).unit.hom := by
    dsimp only [Canon.WeakInverse.comp, Canon.WeakInverse.ofEquivalence]
    infer_instance
  exact isMatchedClass_isoInv (hR := hR) _ _ _

/-- In a sliding reading the frame slide is matched when its associator is. -/
theorem isMatchedClass_frameSlide [hR : R.IsSlidingReading S] {c : ModelWords I}
    (m : tensorObj c c ⟶ c)
    (p : (SymmetricMonoidalBicategoryData.unit : ModelWords I) ⟶ tensorObj c c)
    (α : tensorHom m (𝟙 c) ≫ m ≅ (associator c c c).hom ≫ tensorHom (𝟙 c) m ≫ m)
    [R.IsMatchedClass S α.hom] : R.IsMatchedClass S (frameSlide m p α).hom := by
  have : R.IsMatchedClass S (unitorShift (c := c)).hom := inferInstance
  have : R.IsMatchedClass S (unitorCarries m).hom := inferInstance
  have : R.IsMatchedClass S (pantsHeadNat m p).hom := by
    dsimp only [pantsHeadNat]; infer_instance
  have : R.IsMatchedClass S (productCarries m α).hom := by
    dsimp only [productCarries, actTwice, actAssoc, pentagonShift]
    repeat' first
      | infer_instance
      | apply +allowSynthFailures LayerReading.isMatchedClass_trans
      | apply +allowSynthFailures LayerReading.isMatchedClass_symm
  infer_instance

/-- The value of a whiskered class, behind a sentence. -/
theorem value_whiskerLeft {a b c : ModelWords I} (f : a ⟶ b) {g k : b ⟶ c} (η : g ⟶ k) :
    ModelWords.value (f ◁ η) = I.evalHom f ◁ ModelWords.value η := by
  induction η using Quotient.inductionOn
  rfl

/-- The value of a whiskered class, in front of a sentence. -/
theorem value_whiskerRight {a b c : ModelWords I} {f g : a ⟶ b} (η : f ⟶ g) (k : b ⟶ c) :
    ModelWords.value (η ▷ k) = ModelWords.value η ▷ I.evalHom k := by
  induction η using Quotient.inductionOn
  rfl

/-- The value of a tensor product of classes. -/
theorem value_tensorHom₂ {a a' b b' : ModelWords I} {f g : a ⟶ a'} {f' g' : b ⟶ b'} (η : f ⟶ g)
    (θ : f' ⟶ g') :
    ModelWords.value (tensorHom₂ η θ) = tensorHom₂ (ModelWords.value η) (ModelWords.value θ) := by
  induction η using Quotient.inductionOn
  induction θ using Quotient.inductionOn
  rfl

/-- The value of an invertible class. -/
def valueIso {a b : ModelWords I} {f g : a ⟶ b} (η : f ≅ g) : I.evalHom f ≅ I.evalHom g where
  hom := ModelWords.value η.hom
  inv := ModelWords.value η.inv
  hom_inv_id := by rw [← ModelWords.value_comp, η.hom_inv_id]; rfl
  inv_hom_id := by rw [← ModelWords.value_comp, η.inv_hom_id]; rfl

/-- Values of composites compose. -/
theorem valueIso_trans {a b : ModelWords I} {f g k : a ⟶ b} (η : f ≅ g) (θ : g ≅ k) :
    valueIso (η ≪≫ θ) = valueIso η ≪≫ valueIso θ :=
  Iso.ext (ModelWords.value_comp _ _)

/-- Values commute with whiskering behind a sentence. -/
theorem valueIso_whiskerLeftIso {a b c : ModelWords I} (f : a ⟶ b) {g k : b ⟶ c} (η : g ≅ k) :
    valueIso (whiskerLeftIso f η) = whiskerLeftIso (I.evalHom f) (valueIso η) :=
  Iso.ext (value_whiskerLeft _ _)

/-- Values commute with whiskering in front of a sentence. -/
theorem valueIso_whiskerRightIso {a b c : ModelWords I} {f g : a ⟶ b} (η : f ≅ g) (k : b ⟶ c) :
    valueIso (whiskerRightIso η k) = whiskerRightIso (valueIso η) (I.evalHom k) :=
  Iso.ext (value_whiskerRight _ _)

/-- Values commute with inverses. -/
theorem valueIso_symm {a b : ModelWords I} {f g : a ⟶ b} (η : f ≅ g) :
    valueIso η.symm = (valueIso η).symm :=
  rfl

/-- Values commute with tensor products. -/
theorem valueIso_tensorIso {a a' b b' : ModelWords I} {f g : a ⟶ a'} {f' g' : b ⟶ b'} (η : f ≅ g)
    (θ : f' ≅ g') :
    valueIso (SymmetricMonoidalBicategoryData.tensorIso η θ) =
      SymmetricMonoidalBicategoryData.tensorIso (valueIso η) (valueIso θ) :=
  Iso.ext (value_tensorHom₂ _ _)

/-- The value of an identity. -/
theorem valueIso_refl {a b : ModelWords I} (f : a ⟶ b) :
    valueIso (Iso.refl f) = Iso.refl (I.evalHom f) :=
  rfl

/-- The value of an associator. -/
theorem valueIso_associator {a b c d : ModelWords I} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d) :
    valueIso (α_ f g k) = α_ (I.evalHom f) (I.evalHom g) (I.evalHom k) :=
  rfl

/-- The value of a left unitor. -/
theorem valueIso_leftUnitor {a b : ModelWords I} (f : a ⟶ b) :
    valueIso (λ_ f) = λ_ (I.evalHom f) :=
  rfl

/-- The value of a right unitor. -/
theorem valueIso_rightUnitor {a b : ModelWords I} (f : a ⟶ b) :
    valueIso (ρ_ f) = ρ_ (I.evalHom f) :=
  rfl

/-- The value of the comparison of tensored identities. -/
theorem valueIso_tensorId (a b : ModelWords I) :
    valueIso (SymmetricMonoidalBicategoryData.tensorId a b) =
      SymmetricMonoidalBicategoryData.tensorId (B := B) (a.word.eval I.obj) (b.word.eval I.obj) :=
  rfl

/-- The value of the tensorator. -/
theorem valueIso_tensorComp {a₁ a₂ a₃ b₁ b₂ b₃ : ModelWords I} (f : a₁ ⟶ a₂) (g : b₁ ⟶ b₂)
    (f' : a₂ ⟶ a₃) (g' : b₂ ⟶ b₃) :
    valueIso (SymmetricMonoidalBicategoryData.tensor.mapComp (Prod.mkHom f g) (Prod.mkHom f' g')) =
      SymmetricMonoidalBicategoryData.tensor.mapComp (Prod.mkHom (I.evalHom f) (I.evalHom g))
        (Prod.mkHom (I.evalHom f') (I.evalHom g')) :=
  rfl

/-- The value of the unit of an associator. -/
theorem valueIso_associatorUnit (a b c : ModelWords I) :
    valueIso (associator a b c).unit =
      (associator (a.word.eval I.obj) (b.word.eval I.obj) (c.word.eval I.obj)).unit :=
  rfl

/-- The value of the counit of an associator. -/
theorem valueIso_associatorCounit (a b c : ModelWords I) :
    valueIso (associator a b c).counit =
      (associator (a.word.eval I.obj) (b.word.eval I.obj) (c.word.eval I.obj)).counit :=
  rfl

/-- The value of the pentagonator. -/
theorem valueIso_pentagonator (a b c d : ModelWords I) :
    valueIso (SymmetricMonoidalBicategoryData.pentagonator a b c d) =
      SymmetricMonoidalBicategoryData.pentagonator (B := B) (a.word.eval I.obj) (b.word.eval I.obj)
        (c.word.eval I.obj) (d.word.eval I.obj) :=
  rfl

/-- The value of an identity sentence. -/
theorem evalHom_id (a : ModelWords I) : I.evalHom (𝟙 a) = 𝟙 (a.word.eval I.obj) :=
  rfl

/-- The value of a composite sentence. -/
theorem evalHom_comp {a b e : ModelWords I} (f : a ⟶ b) (g : b ⟶ e) :
    I.evalHom (f ≫ g) = I.evalHom f ≫ I.evalHom g :=
  rfl

/-- The value of a tensored sentence. -/
theorem evalHom_tensorHom {a a' b b' : ModelWords I} (f : a ⟶ a') (g : b ⟶ b') :
    I.evalHom (tensorHom f g) = tensorHom (I.evalHom f) (I.evalHom g) :=
  rfl

/-- The value of an associator sentence. -/
theorem evalHom_associator (a b e : ModelWords I) :
    I.evalHom (associator a b e).hom =
      (associator (a.word.eval I.obj) (b.word.eval I.obj) (e.word.eval I.obj)).hom :=
  rfl

/-- The value of an inverse associator sentence. -/
theorem evalHom_associatorInv (a b e : ModelWords I) :
    I.evalHom (associator a b e).inv =
      (associator (a.word.eval I.obj) (b.word.eval I.obj) (e.word.eval I.obj)).inv :=
  rfl

/-- The value of a right unitor sentence. -/
theorem evalHom_rightUnitor (a : ModelWords I) :
    I.evalHom (SymmetricMonoidalBicategoryData.rightUnitor a).hom =
      (SymmetricMonoidalBicategoryData.rightUnitor (a.word.eval I.obj)).hom :=
  rfl

/-- The value of a tensored word. -/
theorem eval_tensorObj (a b : ModelWords I) :
    (tensorObj a b).word.eval I.obj = tensorObj (a.word.eval I.obj) (b.word.eval I.obj) :=
  rfl

/-- The value of the empty word. -/
theorem eval_unit :
    (SymmetricMonoidalBicategoryData.unit : ModelWords I).word.eval I.obj =
      (SymmetricMonoidalBicategoryData.unit : B) :=
  rfl

variable {c : ModelWords I} (m : tensorObj c c ⟶ c)
  (p : (SymmetricMonoidalBicategoryData.unit : ModelWords I) ⟶ tensorObj c c)
  (α : tensorHom m (𝟙 c) ≫ m ≅ (associator c c c).hom ≫ tensorHom (𝟙 c) m ≫ m)

/-- The value of the right unit 2-cell. -/
theorem valueIso_rightUnit (a b : ModelWords I) :
    valueIso (SymmetricMonoidalBicategoryData.rightUnit a b) =
      SymmetricMonoidalBicategoryData.rightUnit (B := B) (a.word.eval I.obj) (b.word.eval I.obj) :=
  rfl

/-- The value of the naturality of the right unitor. -/
theorem valueIso_rightUnitorNat {a b : ModelWords I} (f : a ⟶ b) :
    valueIso (SymmetricMonoidalBicategoryData.rightUnitorNat f) =
      SymmetricMonoidalBicategoryData.rightUnitorNat (I.evalHom f) :=
  rfl

/-- The value of the naturality of the associator. -/
theorem valueIso_associatorNat {a a' b b' e e' : ModelWords I} (f : a ⟶ a') (g : b ⟶ b')
    (k : e ⟶ e') :
    valueIso (SymmetricMonoidalBicategoryData.associatorNat f g k) =
      SymmetricMonoidalBicategoryData.associatorNat (I.evalHom f) (I.evalHom g) (I.evalHom k) :=
  rfl

/-- The value of the frame slide is the frame slide of the values. -/
theorem valueIso_frameSlide : valueIso (frameSlide m p α) =
      frameSlide (B := B) (c := c.word.eval I.obj) (I.evalHom m) (I.evalHom p) (valueIso α) := by
  simp only [valueIso_trans, valueIso_whiskerLeftIso, valueIso_whiskerRightIso, valueIso_symm,
    valueIso_tensorIso, valueIso_refl, valueIso_associator, valueIso_leftUnitor,
    valueIso_rightUnitor, valueIso_tensorId, valueIso_tensorComp, valueIso_associatorUnit,
    valueIso_associatorCounit, valueIso_pentagonator, valueIso_rightUnit,
    valueIso_rightUnitorNat, valueIso_associatorNat, pantsHeadNat, actTwice, actAssoc,
    pentagonShift]
  dsimp only [evalHom_id, evalHom_comp, evalHom_tensorHom, evalHom_associator,
    evalHom_associatorInv, evalHom_rightUnitor, eval_tensorObj, eval_unit]
  rfl

end Generic

/-- The frame slide is matched once the associator is. -/
theorem isMatched_frameSlide (hc : IsCellCongruence D Q)
    (hslide : ∀ {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L'),
      IsInvertible Q ((Move.slide letter letter f).eval (letterValue D) fun g => layerValue D g))
    (hpants : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (pantsReading D))
    (hpair : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (pairReading D))
    (hα : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alpha))
    (hαi : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alphaInv)) :
    (slideReading D h).IsMatched (fun {_ _ _ _} m => IsInvertible Q m)
      (f := .comp (.tensor (.id circle) frameSentence)
        (.comp (.assocInv circle circle circle) (.tensor (.of .pants) (.id circle))))
      (g := .comp (.of .pants) frameSentence)
      (frameSlide D.mul (D.unit ≫ D.comul) D.assoc) := by
  have hs : LayerReading.IsSlidingReading (I := slideModel D) (slideReading D h)
      (fun {_ _ _ _} m => IsInvertible Q m) :=
    LayerReading.isSlidingReading_ofGenerators (I := slideModel D)
      hc.isLayerCongruence (fun _ _ _ _ f => hslide f)
      fun g => slides_frameHom D h hc.isLayerCongruence hpants hpair g
  have ha : LayerReading.IsMatchedClass (I := slideModel D) (slideReading D h)
      (fun {_ _ _ _} m => IsInvertible Q m) (slideAssoc D).hom :=
    ⟨⟨D.assoc, isMatched_assoc hα hαi, rfl⟩⟩
  have hθ : LayerReading.IsMatchedClass (I := slideModel D) (slideReading D h)
      (fun {_ _ _ _} m => IsInvertible Q m)
      (frameSlide (slidePants D) (slidePair D) (slideAssoc D)).hom :=
    isMatchedClass_frameSlide (I := slideModel D) _ _ _
  obtain ⟨θ, hm, e⟩ := hθ.exists_iso
  have ea : valueIso (slideAssoc D) = D.assoc := Iso.ext rfl
  have e' : θ = frameSlide D.mul (D.unit ≫ D.comul) D.assoc :=
    (Iso.ext e : θ = valueIso (frameSlide (slidePants D) (slidePair D) (slideAssoc D))).trans
      ((valueIso_frameSlide (I := slideModel D) (slidePants D) (slidePair D) (slideAssoc D)).trans
        (congrArg (frameSlide D.mul (D.unit ≫ D.comul)) ea))
  exact e' ▸ hm

/-- A matched cell of the frame between sentences in pants and copants is matched in the reading
of the generators. -/
theorem isMatched_of_slide (hQ : IsCellCongruence D Q)
    (hslide : ∀ {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L'),
      IsInvertible Q ((Move.slide letter letter f).eval (letterValue D) fun g => layerValue D g))
    (hpants : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (pantsReading D))
    (hpair : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (pairReading D))
    (hα : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alpha))
    (hαi : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alphaInv)) :
    (ribbonReading D h).IsMatched (fun {_ _ _ _} m => IsInvertible Q m)
      (f := .comp (.tensor (.id circle) (.of .copants))
        (.comp (.assocInv circle circle circle) (.tensor (.of .pants) (.id circle))))
      (g := .comp (.of .pants) (.of .copants))
      (whiskerRightIso (SymmetricMonoidalBicategoryData.tensorIso (Iso.refl (𝟙 D.obj))
          (MappingClass.leftFrameIso D h).symm)
          ((associator D.obj D.obj D.obj).inv ≫ tensorHom D.mul (𝟙 D.obj)) ≪≫
        frameSlide D.mul (D.unit ≫ D.comul) D.assoc ≪≫
          whiskerLeftIso D.mul (MappingClass.leftFrameIso D h)) := by
  have hc := hQ.isLayerCongruence
  have hl : (slideReading D h).IsMatched (fun {_ _ _ _} m => IsInvertible Q m)
      (f := frameSentence) (g := .of .copants) (MappingClass.leftFrameIso D h) :=
    isMatched_leftFrame D h hc
  have hm := ((((LayerReading.IsMatched.refl (R := slideReading D h) hc (.id circle)).tensor hc
      (hl.symm hc)).whiskerRight hc
        (.comp (.assocInv circle circle circle) (.tensor (.of .pants) (.id circle)))).trans hc
    ((isMatched_frameSlide hQ hslide hpants hpair hα hαi).trans hc
      (hl.whiskerLeft hc (.of .pants))))
  intro l
  obtain ⟨m, hP, hM⟩ := hm l
  exact ⟨m, hP, hM⟩

/-- **The left Frobeniusator is matched** once the associator is, when it is the frame slide read
between frames. -/
theorem isMatchedParagraph_frobeniusatorLeft_of_slide (hQ : HasStructuralMoves Q h)
    (hpants : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (pantsReading D))
    (hpair : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (pairReading D))
    (hα : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alpha))
    (hαi : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alphaInv))
    (e : frobeniusatorLeftIso D h =
      whiskerRightIso (SymmetricMonoidalBicategoryData.tensorIso (Iso.refl (𝟙 D.obj))
          (MappingClass.leftFrameIso D h).symm)
          ((associator D.obj D.obj D.obj).inv ≫ tensorHom D.mul (𝟙 D.obj)) ≪≫
        frameSlide D.mul (D.unit ≫ D.comul) D.assoc ≪≫
          whiskerLeftIso D.mul (MappingClass.leftFrameIso D h)) :
    IsMatchedParagraph Q h frobeniusatorLeftPara.{u} ∧
      IsMatchedParagraph Q h frobeniusatorLeftInvPara.{u} := by
  obtain ⟨hf, hi⟩ := isMatchedCell_of_isMatched
    (isMatched_of_slide hQ.congruence hQ.slide hpants hpair hα hαi)
  rw [← e] at hf hi
  have he : ∀ {x y : FreeMonoidalCategory PUnit.{u + 1}}
      {f g : BinarySentence RibbonGen₁.{u} x y} (p : Paragraph RibbonGen₂.{u} f g),
      HEq (N.normCell (fun _ => D.obj) (fun _ => 𝟙 _) (fun _ => Iso.refl _) (dataHom D)
        (dataValue D p)) ((interpretation D).eval₂ (translate p)) :=
    fun p => eval₂_translate D p
  constructor
  · have e₁ := (he frobeniusatorLeftPara).symm.trans
      (heq_normCell D _ rfl rfl (by
        simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
        (by
          simp only [SymMonBicat.normIso]
          repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
          exact HEq.rfl))
    unfold IsMatchedParagraph
    rw [eq_of_heq e₁, (dataValue_frobeniusatorLeft D).1]
    exact hf
  · have e₁ := (he frobeniusatorLeftInvPara).symm.trans
      (heq_normCell D _ rfl rfl (by
        simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
        (by
          simp only [SymMonBicat.normIso]
          repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
          exact HEq.rfl))
    unfold IsMatchedParagraph
    rw [eq_of_heq e₁, (dataValue_frobeniusatorLeft D).2]
    exact hi

end BordismPresentation.Push
