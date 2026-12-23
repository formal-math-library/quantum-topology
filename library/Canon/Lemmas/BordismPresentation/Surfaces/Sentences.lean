/-
Every bordism between unions of circles is isomorphic to the value of a binary sentence in the
pair of pants, the reversed pair of pants, the disc and the cap.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.BordismPresentation.Surfaces.Classes
import Canon.Lemmas.BordismPresentation.Surfaces.Generated

/-!
# Binary sentences reach every surface

Values for the four generating 1-morphisms of the ribbon presentation in the oriented bordism
bicategory give every binary sentence a value.  If the classes of the four values are those of
the pair of pants, the reversed pair of pants, the disc and the cap, then the classes of the
values of sentences form a closed family, so every bordism between the values of two words is
isomorphic to the value of a sentence.

## Main results

* `BordismPresentation.Surfaces.exists_sentence_iso`: such values reach every bordism.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB

noncomputable section

namespace BordismPresentation.Surfaces

variable (m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, RibbonGen₁.{0} a b →
  ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
    (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))

/-- The classes of the values of binary sentences. -/
def IsSentenceClass (a b : FreeMonoidalCategory PUnit.{1}) (w : circles a ⟶ circles b) : Prop :=
  ∃ s : BinarySentence RibbonGen₁.{0} a b,
    classOf ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s) = w

/-- If the generators have the classes of the elementary surfaces, the classes of the values of
sentences form a closed family. -/
theorem isClosedFamily_isSentenceClass
    (hpants : classOf (m .pants) = BordismB.Hom.mk BordismB.pants)
    (hcopants : classOf (m .copants) = BordismB.Hom.mk BordismB.copants)
    (hcup : classOf (m .cup) = BordismB.Hom.mk BordismB.disc)
    (hcap : classOf (m .cap) = BordismB.Hom.mk BordismB.cap) :
    IsClosedFamily (IsSentenceClass m) where
  id a := ⟨.word (.sym (.id a)), rfl⟩
  comp := by
    rintro a b c f g ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.comp t s, classOf_comp _ _⟩
  tensor := by
    rintro a b a' b' f g ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.tensor s t, classOf_tensorHom _ _⟩
  assoc a b c := ⟨.word (.sym (.assoc a b c)), classOf_assocApp _ _ _⟩
  assocInv a b c := ⟨.word (.symInv (.assoc a b c)), classOf_assocInvApp _ _ _⟩
  leftUnitor a := ⟨.word (.sym (.leftUnitor a)), classOf_lApp _⟩
  leftUnitorInv a := ⟨.word (.symInv (.leftUnitor a)), classOf_leftUnitor_inv_app _⟩
  rightUnitor a := ⟨.word (.symInv (.rightUnitor a)), classOf_rApp _⟩
  rightUnitorInv a := ⟨.word (.sym (.rightUnitor a)), classOf_rightUnitorInvApp _⟩
  braiding a b := ⟨.word (.sym (.braid a b)), classOf_bApp _ _⟩
  pants := ⟨.word (.gen .pants), hpants⟩
  copants := ⟨.word (.gen .copants), hcopants⟩
  disc := ⟨.word (.gen .cup), hcup⟩
  cap := ⟨.word (.gen .cap), hcap⟩

/-- **Sentences reach every surface.**  For values of the pants, copants, cup and cap with the
classes of the pair of pants, the reversed pair of pants, the disc and the cap, every bordism
between the values of two binary words is isomorphic to the value of a binary sentence. -/
theorem exists_sentence_iso
    (hpants : classOf (m .pants) = BordismB.Hom.mk BordismB.pants)
    (hcopants : classOf (m .copants) = BordismB.Hom.mk BordismB.copants)
    (hcup : classOf (m .cup) = BordismB.Hom.mk BordismB.disc)
    (hcap : classOf (m .cap) = BordismB.Hom.mk BordismB.cap)
    {a b : FreeMonoidalCategory PUnit.{1}}
    (g : (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b) :
    ∃ s : BinarySentence RibbonGen₁.{0} a b,
      Nonempty ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s ≅ g) := by
  obtain ⟨s, hs⟩ := (isClosedFamily_isSentenceClass m hpants hcopants hcup hcap).mk_mem g
  exact ⟨s, nonempty_iso_of_classOf_eq hs⟩

end BordismPresentation.Surfaces
