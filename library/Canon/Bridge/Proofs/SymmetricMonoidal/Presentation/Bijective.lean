/-
The translation of words and sentences is bijective when the translation of generators is.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Presentation.Translation

/-!
# The translation of sentences is bijective

If the generating objects correspond bijectively and the generating 1-morphisms of the second
computad are sent back to sentences inversely to the translation, then the translations of
binary words and of binary sentences are bijective.

## Main definitions

* `Canon.Bridge.ofWord`, `Canon.Bridge.ofSentence`: the translations back.

## Main results

* `Canon.Bridge.toWord_bijective`, `Canon.Bridge.toSentence_bijective`.
-/

universe u u'

open CategoryTheory Bicategory

namespace Canon.Bridge

variable {G₀ : Type u} {G' : Canon.SymmetricMonoidalComputad.{u'}} {o₀ : G₀ → G'.Obj}
  (k₀ : G'.Obj → G₀)

/-- A word read as a binary word. -/
def ofWord : Canon.SymmetricMonoidalComputad.Word G'.Obj → FreeMonoidalCategory G₀
  | .of x => .of (k₀ x)
  | .unit => .unit
  | .tensor a b => .tensor (ofWord a) (ofWord b)

variable {k₀}

/-- Reading back the translation of a binary word gives the word. -/
theorem ofWord_toWord (h : Function.LeftInverse k₀ o₀) :
    ∀ a : FreeMonoidalCategory G₀, ofWord k₀ (toWord o₀ a) = a
  | .of x => congrArg FreeMonoidalCategory.of (h x)
  | .unit => rfl
  | .tensor a b => congrArg₂ FreeMonoidalCategory.tensor (ofWord_toWord h a) (ofWord_toWord h b)

/-- Translating a word read back gives the word. -/
theorem toWord_ofWord (h : Function.RightInverse k₀ o₀) :
    ∀ a : Canon.SymmetricMonoidalComputad.Word G'.Obj, toWord o₀ (ofWord k₀ a) = a
  | .of x => congrArg Canon.SymmetricMonoidalComputad.Word.of (h x)
  | .unit => rfl
  | .tensor a b =>
    congrArg₂ Canon.SymmetricMonoidalComputad.Word.tensor (toWord_ofWord h a) (toWord_ofWord h b)

/-- The translation of words is bijective when that of objects is. -/
theorem toWord_bijective (h : Function.LeftInverse k₀ o₀) (h' : Function.RightInverse k₀ o₀) :
    Function.Bijective (toWord o₀) :=
  ⟨Function.LeftInverse.injective (ofWord_toWord h),
    Function.RightInverse.surjective (toWord_ofWord h')⟩

variable {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {h₁ : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    Canon.SymmetricMonoidalComputad.Sentence G'.Hom (toWord o₀ a) (toWord o₀ b)}
  (k₁ : ∀ {a b : Canon.SymmetricMonoidalComputad.Word G'.Obj}, G'.Hom a b →
    BinarySentence G₁ (ofWord k₀ a) (ofWord k₀ b))

/-- A sentence read as a binary sentence. -/
def ofSentence : {a b : Canon.SymmetricMonoidalComputad.Word G'.Obj} →
    Canon.SymmetricMonoidalComputad.Sentence G'.Hom a b →
      BinarySentence G₁ (ofWord k₀ a) (ofWord k₀ b)
  | _, _, .of f => k₁ f
  | _, _, .id _ => .word (.sym (.id _))
  | _, _, .idInv _ => .word (.symInv (.id _))
  | _, _, .assoc _ _ _ => .word (.sym (.assoc _ _ _))
  | _, _, .assocInv _ _ _ => .word (.symInv (.assoc _ _ _))
  | _, _, .leftUnitor _ => .word (.sym (.leftUnitor _))
  | _, _, .leftUnitorInv _ => .word (.symInv (.leftUnitor _))
  | _, _, .rightUnitor _ => .word (.sym (.rightUnitor _))
  | _, _, .rightUnitorInv _ => .word (.symInv (.rightUnitor _))
  | _, _, .braiding _ _ => .word (.sym (.braid _ _))
  | _, _, .braidingInv _ _ => .word (.symInv (.braid _ _))
  | _, _, .comp f g => .comp (ofSentence g) (ofSentence f)
  | _, _, .tensor f g => .tensor (ofSentence f) (ofSentence g)

section

variable {a b c d a' b' c' d' : FreeMonoidalCategory G₀}

/-- Equal binary sentences have equal composites. -/
theorem comp_heq_sentence (ha : a = a') (hb : b = b') (hc : c = c') {f : BinarySentence G₁ b c}
    {f' : BinarySentence G₁ b' c'} {g : BinarySentence G₁ a b} {g' : BinarySentence G₁ a' b'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f.comp g) (f'.comp g') := by
  subst ha hb hc; cases hf; cases hg; rfl

/-- Equal binary sentences have equal tensor products. -/
theorem tensor_heq_sentence (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {f : BinarySentence G₁ a b} {f' : BinarySentence G₁ a' b'} {g : BinarySentence G₁ c d}
    {g' : BinarySentence G₁ c' d'} (hf : HEq f f') (hg : HEq g g') :
    HEq (f.tensor g) (f'.tensor g') := by
  subst ha hb hc hd; cases hf; cases hg; rfl

end

section

variable {O : Type u'} {H : Canon.SymmetricMonoidalComputad.Word O →
    Canon.SymmetricMonoidalComputad.Word O → Type u'}
  {a b c d a' b' c' d' : Canon.SymmetricMonoidalComputad.Word O}

/-- Equal sentences have equal composites. -/
theorem comp_heq_sentence' (ha : a = a') (hb : b = b') (hc : c = c')
    {f : Canon.SymmetricMonoidalComputad.Sentence H a b}
    {f' : Canon.SymmetricMonoidalComputad.Sentence H a' b'}
    {g : Canon.SymmetricMonoidalComputad.Sentence H b c}
    {g' : Canon.SymmetricMonoidalComputad.Sentence H b' c'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f.comp g) (f'.comp g') := by
  subst ha hb hc; cases hf; cases hg; rfl

/-- Equal sentences have equal tensor products. -/
theorem tensor_heq_sentence' (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {f : Canon.SymmetricMonoidalComputad.Sentence H a b}
    {f' : Canon.SymmetricMonoidalComputad.Sentence H a' b'}
    {g : Canon.SymmetricMonoidalComputad.Sentence H c d}
    {g' : Canon.SymmetricMonoidalComputad.Sentence H c' d'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f.tensor g) (f'.tensor g') := by
  subst ha hb hc hd; cases hf; cases hg; rfl

end

variable {k₁}

/-- Reading back the translation of a binary sentence gives the sentence. -/
theorem ofSentence_toSentence (h : Function.LeftInverse k₀ o₀)
    (hk : ∀ {a b : FreeMonoidalCategory G₀} (f : G₁ a b),
      HEq (ofSentence k₁ (h₁ f)) (BinarySentence.word (.gen f))) :
    ∀ {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b),
      HEq (ofSentence k₁ (toSentence o₀ h₁ f)) f
  | _, _, .word (.gen f) => hk f
  | _, _, .word (.sym x) => by
    have e := ofWord_toWord h
    cases x <;> simp only [toSentence, toSym, ofSentence, ofWord, toWord] <;> rw [e]
    all_goals try rw [e]
    all_goals try rw [e]
  | _, _, .word (.symInv x) => by
    have e := ofWord_toWord h
    cases x <;> simp only [toSentence, toSymInv, ofSentence, ofWord, toWord] <;> rw [e]
    all_goals try rw [e]
    all_goals try rw [e]
  | _, _, .comp f g =>
    comp_heq_sentence (ofWord_toWord h _) (ofWord_toWord h _) (ofWord_toWord h _)
      (ofSentence_toSentence h hk f) (ofSentence_toSentence h hk g)
  | _, _, .tensor f g =>
    tensor_heq_sentence (ofWord_toWord h _) (ofWord_toWord h _) (ofWord_toWord h _)
      (ofWord_toWord h _) (ofSentence_toSentence h hk f) (ofSentence_toSentence h hk g)

/-- Translating a sentence read back gives the sentence. -/
theorem toSentence_ofSentence (h : Function.RightInverse k₀ o₀)
    (hk : ∀ {a b : Canon.SymmetricMonoidalComputad.Word G'.Obj} (f : G'.Hom a b),
      HEq (toSentence o₀ h₁ (k₁ f)) (Canon.SymmetricMonoidalComputad.Sentence.of f)) :
    ∀ {a b : Canon.SymmetricMonoidalComputad.Word G'.Obj}
      (f : Canon.SymmetricMonoidalComputad.Sentence G'.Hom a b),
      HEq (toSentence o₀ h₁ (ofSentence k₁ f)) f := by
  intro a b f
  have e := toWord_ofWord h
  induction f with
  | of f => exact hk f
  | comp f g ihf ihg => exact comp_heq_sentence' (e _) (e _) (e _) ihf ihg
  | tensor f g ihf ihg => exact tensor_heq_sentence' (e _) (e _) (e _) (e _) ihf ihg
  | _ =>
    simp only [toSentence, toSym, toSymInv, ofSentence, ofWord, toWord]
    rw [e]
    all_goals try rw [e]
    all_goals try rw [e]

/-- The translation of sentences is bijective when those of generators are inverse. -/
theorem toSentence_bijective (h : Function.LeftInverse k₀ o₀) (h' : Function.RightInverse k₀ o₀)
    (hk : ∀ {a b : FreeMonoidalCategory G₀} (f : G₁ a b),
      HEq (ofSentence k₁ (h₁ f)) (BinarySentence.word (.gen f)))
    (hk' : ∀ {a b : Canon.SymmetricMonoidalComputad.Word G'.Obj} (f : G'.Hom a b),
      HEq (toSentence o₀ h₁ (k₁ f)) (Canon.SymmetricMonoidalComputad.Sentence.of f))
    (a b : FreeMonoidalCategory G₀) :
    Function.Bijective fun f : BinarySentence G₁ a b => toSentence o₀ h₁ f := by
  refine ⟨fun f g e => ?_, fun F => ?_⟩
  · exact eq_of_heq (((ofSentence_toSentence h hk f).symm.trans (by simp only at e; rw [e])).trans
      (ofSentence_toSentence h hk g))
  · have e := toSentence_ofSentence (o₀ := o₀) h' hk' F
    revert e
    generalize ofSentence k₁ F = g
    revert g
    rw [ofWord_toWord h a, ofWord_toWord h b]
    exact fun g e => ⟨g, eq_of_heq e⟩

end Canon.Bridge
