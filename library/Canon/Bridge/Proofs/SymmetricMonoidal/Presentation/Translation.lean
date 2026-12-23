/-
Binary sentences and paragraphs read as sentences and paragraphs of an unbundled computad.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Data
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Normal
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel

/-!
# Translation of binary sentences and paragraphs

A map of generators from a computad in the sense of binary words, sentences and paragraphs to a
computad in the sense of `Canon.SymmetricMonoidalComputad` extends to all words, sentences and
paragraphs: composites change to diagrammatic order and a concatenation becomes a vertical
composite. In a bundled symmetric monoidal bicategory, read as unbundled data, the translation
has the normalised value of the original.

## Main definitions

* `Canon.Bridge.toWord`, `Canon.Bridge.toSentence`, `Canon.Bridge.toCoherence`,
  `Canon.Bridge.toParagraph`: the translations.

## Main results

* `Canon.Bridge.toWord_eval`, `Canon.Bridge.toSentence_eval`, `Canon.Bridge.toParagraph_eval`:
  the translations have the normalised values.
-/

universe w v u₁ u u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

attribute [local instance] symMonData

variable {G₀ : Type u} {O : Type u'} (o₀ : G₀ → O)

/-- A binary word read as a word. -/
def toWord : FreeMonoidalCategory G₀ → Canon.SymmetricMonoidalComputad.Word O
  | .of x => .of (o₀ x)
  | .unit => .unit
  | .tensor a b => .tensor (toWord a) (toWord b)

variable {H : Canon.SymmetricMonoidalComputad.Word O →
    Canon.SymmetricMonoidalComputad.Word O → Type u'}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (h₁ : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    Canon.SymmetricMonoidalComputad.Sentence H (toWord o₀ a) (toWord o₀ b))

/-- A structure symbol read as a sentence. -/
def toSym : {a b : FreeMonoidalCategory G₀} → BinaryWord₁.Symbol G₀ a b →
    Canon.SymmetricMonoidalComputad.Sentence H (toWord o₀ a) (toWord o₀ b)
  | _, _, .id _ => .id _
  | _, _, .assoc _ _ _ => .assoc _ _ _
  | _, _, .leftUnitor _ => .leftUnitor _
  | _, _, .rightUnitor _ => .rightUnitor _
  | _, _, .braid _ _ => .braiding _ _

/-- The formal inverse of a structure symbol read as a sentence. -/
def toSymInv : {a b : FreeMonoidalCategory G₀} → BinaryWord₁.Symbol G₀ a b →
    Canon.SymmetricMonoidalComputad.Sentence H (toWord o₀ b) (toWord o₀ a)
  | _, _, .id _ => .idInv _
  | _, _, .assoc _ _ _ => .assocInv _ _ _
  | _, _, .leftUnitor _ => .leftUnitorInv _
  | _, _, .rightUnitor _ => .rightUnitorInv _
  | _, _, .braid _ _ => .braidingInv _ _

/-- A binary sentence read as a sentence, in diagrammatic order. -/
def toSentence : {a b : FreeMonoidalCategory G₀} → BinarySentence G₁ a b →
    Canon.SymmetricMonoidalComputad.Sentence H (toWord o₀ a) (toWord o₀ b)
  | _, _, .word (.gen f) => h₁ f
  | _, _, .word (.sym x) => toSym o₀ x
  | _, _, .word (.symInv x) => toSymInv o₀ x
  | _, _, .comp f g => .comp (toSentence g) (toSentence f)
  | _, _, .tensor f g => .tensor (toSentence f) (toSentence g)

variable {G' : Canon.SymmetricMonoidalComputad.{u'}} (o₀ : G₀ → G'.Obj)
  (h₁ : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    Canon.SymmetricMonoidalComputad.Sentence G'.Hom (toWord o₀ a) (toWord o₀ b))

/-- A structure symbol of Table 2.5 read as a coherence cell. -/
def toCoherence : {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} →
    BinaryWord₂.Symbol G₁ f g → G'.Coherence (toSentence o₀ h₁ f) (toSentence o₀ h₁ g)
  | _, _, _, _, .id f => .identity _
  | _, _, _, _, .assocComp f f' f'' => .compAssoc _ _ _
  | _, _, _, _, .rightUnitComp f => .idComp _
  | _, _, _, _, .leftUnitComp f => .compId _
  | _, _, _, _, .unit (.id a) => .idUnit _
  | _, _, _, _, .unit (.assoc a b c) => .assocUnit _ _ _
  | _, _, _, _, .unit (.leftUnitor a) => .leftUnitorUnit _
  | _, _, _, _, .unit (.rightUnitor a) => .rightUnitorUnit _
  | _, _, _, _, .unit (.braid a b) => .braidingUnit _ _
  | _, _, _, _, .counit (.id a) => .idCounit _
  | _, _, _, _, .counit (.assoc a b c) => .assocCounit _ _ _
  | _, _, _, _, .counit (.leftUnitor a) => .leftUnitorCounit _
  | _, _, _, _, .counit (.rightUnitor a) => .rightUnitorCounit _
  | _, _, _, _, .counit (.braid a b) => .braidingCounit _ _
  | _, _, _, _, .tensorator f g f' g' => .tensorComp _ _ _ _
  | _, _, _, _, .tensorUnit a a' => .tensorId _ _
  | _, _, _, _, .assocNat f g h => .assocNat _ _ _
  | _, _, _, _, .leftUnitNat f => .leftUnitorNat _
  | _, _, _, _, .rightUnitNat f => .rightUnitorNat _
  | _, _, _, _, .braidNat f g => .braidingNat _ _
  | _, _, _, _, .pentagonator a b c d => .pentagonator _ _ _ _
  | _, _, _, _, .middleUnitor a b => .middleUnit _ _
  | _, _, _, _, .leftUnitor₂ a b => .leftUnit _ _
  | _, _, _, _, .rightUnitor₂ a b => .rightUnit _ _
  | _, _, _, _, .hexR a b c => .hexagonatorForward _ _ _
  | _, _, _, _, .hexS a b c => .hexagonatorReverse _ _ _
  | _, _, _, _, .syllepsis a b => .syllepsis _ _

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (h₂ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    G'.Paragraph (toSentence o₀ h₁ f) (toSentence o₀ h₁ g))

mutual
/-- A paragraph read as a paragraph. -/
def toParagraph : {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} →
    Paragraph G₂ f g → G'.Paragraph (toSentence o₀ h₁ f) (toSentence o₀ h₁ g)
  | _, _, _, _, .single x => toAtom x
  | _, _, _, _, .cons x p => .comp (toParagraph p) (toAtom x)

/-- An atom of a paragraph read as a paragraph. -/
def toAtom : {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} →
    Paragraph.Atom G₂ f g → G'.Paragraph (toSentence o₀ h₁ f) (toSentence o₀ h₁ g)
  | _, _, _, _, .word (.gen e) => h₂ e
  | _, _, _, _, .word (.sym x) => .coh (toCoherence o₀ h₁ x)
  | _, _, _, _, .word (.symInv x) => .cohInv (toCoherence o₀ h₁ x)
  | _, _, _, _, .hcomp p p' =>
    .comp (.whiskerRight (toParagraph p') _) (.whiskerLeft _ (toParagraph p))
  | _, _, _, _, .tensor p p' => .tensor (toParagraph p) (toParagraph p')
end

section Eval

open Canon.SymmetricMonoidalPresentation

variable {N : SymMonBicat.{w, v, u₁}} (I : G'.Interpretation N.carrier) (o : G₀ → N.carrier)
  (ho : ∀ x, o x = I.obj (o₀ x))

include ho in
/-- The translation of a word has the same value. -/
theorem toWord_eval : ∀ a : FreeMonoidalCategory G₀, N.evalWord o a = I.evalObj (toWord o₀ a)
  | .of x => ho x
  | .unit => rfl
  | .tensor a b => congrArg₂ N.monoidal.tensorObj (toWord_eval a) (toWord_eval b)

variable (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  (hm : ∀ {a b : FreeMonoidalCategory G₀} (f : G₁ a b), HEq (m f) (I.evalHom (h₁ f)))

include ho hm in
/-- The translation of a sentence has the normalised value. -/
theorem toSentence_eval : ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b),
    HEq (N.normHom o m f) (I.evalHom (toSentence o₀ h₁ f))
  | _, _, .word (.gen f) => hm f
  | _, _, .word (.sym x) => by
    have e := toWord_eval o₀ I o ho
    cases x with
    | id => exact congr_obj₁ (fun x : N.carrier => 𝟙 x) (e _)
    | assoc a b c =>
      exact congr_obj₃ (fun x y z => N.monoidal.assocApp x y z) (e a) (e b) (e c)
    | leftUnitor _ => exact congr_obj₁ (fun x => N.monoidal.tensorUnit.lApp x) (e _)
    | rightUnitor a => exact congr_obj₁ (fun x => N.rightUnitorInvApp x) (e _)
    | braid a b => exact congr_obj₂ (fun x y => N.symmetric.braiding.bApp x y) (e a) (e b)
  | _, _, .word (.symInv x) => by
    have e := toWord_eval o₀ I o ho
    cases x with
    | id => exact congr_obj₁ (fun x : N.carrier => 𝟙 x) (e _)
    | assoc a b c =>
      exact congr_obj₃ (fun x y z => N.monoidal.assocInvApp x y z) (e a) (e b) (e c)
    | leftUnitor a =>
      exact congr_obj₁ (fun x => N.monoidal.tensorUnit.leftUnitor.inv.app x) (e _)
    | rightUnitor a => exact congr_obj₁ (fun x => N.monoidal.tensorUnit.rApp x) (e _)
    | braid a b => exact congr_obj₂ (fun x y => N.symmetric.braiding.bApp x y) (e b) (e a)
  | _, _, .comp f g =>
    comp_heq (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _)
      (toSentence_eval g) (toSentence_eval f)
  | _, _, .tensor f g =>
    tensorHom_heq (M := N.carrier) (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _)
      (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _) (toSentence_eval f) (toSentence_eval g)

include ho hm in
/-- The coherence cell of a symbol has its normalised value. -/
theorem toCoherence_eval {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) :
    HEq (N.normSymbol o m x) (I.evalCoherence (toCoherence o₀ h₁ x)) := by
  have e := toWord_eval o₀ I o ho
  have s := fun {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) =>
    toSentence_eval o₀ h₁ I o ho m hm f
  cases x with
  | id f => exact iso_refl_heq (e _) (e _) (s f)
  | assocComp f f' f'' =>
    exact iso_symm_heq (assoc_heq (e _) (e _) (e _) (e _) (s f'') (s f') (s f))
      (e _) (e _) (s (f.comp (f'.comp f''))) (s ((f.comp f').comp f''))
  | rightUnitComp f => exact leftUnitorIso_heq (e _) (e _) (s _)
  | leftUnitComp f => exact rightUnitorIso_heq (e _) (e _) (s _)
  | unit x =>
    cases x with
    | id a => exact congr_obj₁ (fun x : N.carrier => (λ_ (𝟙 x)).symm) (e a)
    | assoc a b c =>
      exact congr_obj₃ (fun x y z => N.monoidal.associator.unitAppIso ((x, y), z))
        (e a) (e b) (e c)
    | leftUnitor a =>
      exact congr_obj₁ (fun x => N.monoidal.tensorUnit.leftUnitor.unitAppIso x) (e _)
    | rightUnitor a =>
      exact congr_obj₁ (fun x => (N.monoidal.tensorUnit.rightUnitor.counitAppIso x).symm) (e _)
    | braid a b =>
      exact congr_obj₂ (fun x y => (N.symmetric.syllepsis.fullTwistIso x y).symm) (e a) (e b)
  | counit x =>
    cases x with
    | id a => exact congr_obj₁ (fun x : N.carrier => λ_ (𝟙 x)) (e a)
    | assoc a b c =>
      exact congr_obj₃ (fun x y z => N.monoidal.associator.counitAppIso ((x, y), z))
        (e a) (e b) (e c)
    | leftUnitor a =>
      exact congr_obj₁ (fun x => N.monoidal.tensorUnit.leftUnitor.counitAppIso x) (e _)
    | rightUnitor a =>
      exact congr_obj₁ (fun x => (N.monoidal.tensorUnit.rightUnitor.unitAppIso x).symm) (e _)
    | braid a b =>
      exact congr_obj₂ (fun x y => N.symmetric.syllepsis.fullTwistIso x y) (e b) (e a)
  | @tensorator a b c a' b' c' f g f' g' =>
    exact iso_symm_heq (tensorMapComp_heq (M := N.carrier) (e a) (e a') (e b) (e b') (e c) (e c')
      (s f') (s g') (s f) (s g)) (e (.tensor a a')) (e (.tensor c c'))
      (s ((f.comp f').tensor (g.comp g'))) (s ((f.tensor g).comp (f'.tensor g')))
  | tensorUnit a a' =>
    exact congr_obj₂ (fun x y => (N.monoidal.tensorIdIso x y).symm) (e a) (e a')
  | @assocNat a b c a' b' c' f g h =>
    exact iso_symm_heq (associatorNat_heq (M := N.carrier) (e a) (e a') (e b) (e b') (e c) (e c')
      (s f) (s g) (s h)) (e (.tensor (.tensor a b) c)) (e (.tensor a' (.tensor b' c')))
      (s ((BinarySentence.word (.sym (.assoc a' b' c'))).comp ((f.tensor g).tensor h)))
      (s ((f.tensor (g.tensor h)).comp (.word (.sym (.assoc a b c)))))
  | @leftUnitNat a b f =>
    exact iso_symm_heq (leftUnitorNat_heq (M := N.carrier) (e a) (e b) (s f))
      (e (.tensor .unit a)) (e b)
      (s ((BinarySentence.word (.sym (.leftUnitor b))).comp ((BinarySentence.word (.sym (.id .unit))).tensor f)))
      (s (f.comp (.word (.sym (.leftUnitor a)))))
  | @rightUnitNat a b f =>
    exact iso_symm_heq (rightUnitorNat_heq (M := N.carrier) (e a) (e b) (s f))
      (e a) (e (.tensor b .unit))
      (s ((BinarySentence.word (.sym (.rightUnitor b))).comp f))
      (s ((f.tensor (BinarySentence.word (.sym (.id .unit)))).comp (.word (.sym (.rightUnitor a)))))
  | @braidNat a b a' b' f g =>
    exact iso_symm_heq (braidingNat_heq (M := N.carrier) (e a) (e a') (e b) (e b') (s f) (s g))
      (e (.tensor a b)) (e (.tensor b' a'))
      (s ((BinarySentence.word (.sym (.braid a' b'))).comp (f.tensor g)))
      (s ((g.tensor f).comp (.word (.sym (.braid a b)))))
  | pentagonator a b c d =>
    exact congr_obj₄ (fun x y z w => N.monoidal.pentagonator.app x y z w) (e a) (e b) (e c) (e d)
  | middleUnitor a b => exact congr_obj₂ (fun x y => N.middleUnitorIso x y) (e a) (e b)
  | leftUnitor₂ a b =>
    exact congr_obj₂ (fun x y => (N.monoidal.twoUnitors.leftApp x y).symm) (e a) (e b)
  | rightUnitor₂ a b => exact congr_obj₂ (fun x y => N.rightUnitorIso₂ x y) (e a) (e b)
  | hexR a b c =>
    exact congr_obj₃ (fun x y z => N.symmetric.hexagonators.hexR x y z) (e a) (e b) (e c)
  | hexS a b c =>
    exact congr_obj₃ (fun x y z => N.symmetric.hexagonators.hexS x y z) (e a) (e b) (e c)
  | syllepsis a b =>
    exact congr_obj₂ (fun x y => (N.symmetric.syllepsis.fullTwistIso x y).symm) (e a) (e b)

variable (j : ∀ a : FreeMonoidalCategory G₀, N.evalWord o a ⟶ N.evalWord o a)
  (θ : ∀ a : FreeMonoidalCategory G₀, 𝟙 (N.evalWord o a) ≅ j a)
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g))
  (ht : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g),
    HEq (N.normCell o j θ m (t e)) (I.eval₂ (h₂ e)))

include ho hm ht

mutual
/-- The translation of a paragraph has the normalised value. -/
theorem toParagraph_eval : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g),
    HEq (N.normParagraph o j θ m t p) (I.eval₂ (toParagraph o₀ h₁ h₂ p))
  | _, _, _, _, .single x => toAtom_eval x
  | _, _, _, _, .cons x p =>
    (heq_of_eq (N.normParagraph_cons o j θ m t x p)).trans
      (comp₂_heq (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _)
        (toSentence_eval o₀ h₁ I o ho m hm _) (toSentence_eval o₀ h₁ I o ho m hm _)
        (toSentence_eval o₀ h₁ I o ho m hm _) (toParagraph_eval p) (toAtom_eval x))

/-- The translation of an atom has the normalised value. -/
theorem toAtom_eval : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : Paragraph.Atom G₂ f g),
    HEq (N.normCell o j θ m (N.evalAtomWith o j θ m t x)) (I.eval₂ (toAtom o₀ h₁ h₂ x))
  | _, _, _, _, .word (.gen e) => ht e
  | _, _, _, _, .word (.sym x) =>
    (heq_of_eq (N.normCell_sym o j θ m x)).trans
      (hom_heq (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _)
        (toSentence_eval o₀ h₁ I o ho m hm _) (toSentence_eval o₀ h₁ I o ho m hm _)
        (toCoherence_eval o₀ h₁ I o ho m hm x))
  | _, _, _, _, .word (.symInv x) =>
    (heq_of_eq (N.normCell_symInv o j θ m x)).trans
      (inv_heq (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _)
        (toSentence_eval o₀ h₁ I o ho m hm _) (toSentence_eval o₀ h₁ I o ho m hm _)
        (toCoherence_eval o₀ h₁ I o ho m hm x))
  | _, _, _, _, @Paragraph.Atom.hcomp _ _ _ _ _ _ f g f' g' p p' =>
    (heq_of_eq (N.normCell_hcomp o j θ m _ _)).trans
      (comp₂_heq (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _)
        (toSentence_eval o₀ h₁ I o ho m hm (f.comp f'))
        (toSentence_eval o₀ h₁ I o ho m hm (f.comp g'))
        (toSentence_eval o₀ h₁ I o ho m hm (g.comp g'))
        (whiskerRight_heq (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _)
          (toWord_eval o₀ I o ho _) (toSentence_eval o₀ h₁ I o ho m hm _)
          (toSentence_eval o₀ h₁ I o ho m hm _) (toSentence_eval o₀ h₁ I o ho m hm _)
          (toParagraph_eval p'))
        (whiskerLeft_heq (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _)
          (toWord_eval o₀ I o ho _) (toSentence_eval o₀ h₁ I o ho m hm _)
          (toSentence_eval o₀ h₁ I o ho m hm _) (toSentence_eval o₀ h₁ I o ho m hm _)
          (toParagraph_eval p)))
  | _, _, _, _, .tensor p p' =>
    (heq_of_eq (N.normCell_tensor o j θ m _ _)).trans
      (tensorHom₂_heq (M := N.carrier) (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _)
        (toWord_eval o₀ I o ho _) (toWord_eval o₀ I o ho _)
        (toSentence_eval o₀ h₁ I o ho m hm _) (toSentence_eval o₀ h₁ I o ho m hm _)
        (toSentence_eval o₀ h₁ I o ho m hm _) (toSentence_eval o₀ h₁ I o ho m hm _)
        (toParagraph_eval p) (toParagraph_eval p'))
end

end Eval

end Canon.Bridge
