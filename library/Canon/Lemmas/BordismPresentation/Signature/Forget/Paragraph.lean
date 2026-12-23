/-
Values of paragraphs, forwarded to the bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.Sentence

/-!
# Values of paragraphs, forwarded

When the values of the generating 2-morphisms in a bicategory of bordisms are forwarded to their
values in `BordismB.BordismBicat m`, so is the value of every paragraph.  So two paragraphs have
one class exactly when they have one value in `BordismB.BordismBicat m`; no relations are assumed.

## Main results

* `BordismB.MonoidalCells.forwards_evalParagraph`: paragraphs are forwarded.
* `BordismB.MonoidalCells.hom₂_evalParagraph_eq_iff`: equal classes are equal values.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismB

namespace MonoidalCells

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂)

include K

/-- Classes read between other manifolds are equal only when the classes are. -/
theorem forget_eq_iff {a b : M.carrier} {X Y : (BordismBicat m).carrier} {hx : obj a = X}
    {hy : obj b = Y} {f g : a ⟶ b} {η θ : f ⟶ g} :
    K.forget hx hy η = K.forget hx hy θ ↔ hom₂ η = hom₂ θ := by
  subst hx hy
  exact Iff.rfl

variable {G₀ : Type} {o : G₀ → M.carrier} {o' : G₀ → (BordismBicat m).carrier}
  (ho : ∀ x, obj (o x) = o' x)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type}
  {v : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (M.evalWord o a ⟶ M.evalWord o b)}
  {v' : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat m).evalWord o' a ⟶ (BordismBicat m).evalWord o' b)}
  (hv : ∀ {a b : FreeMonoidalCategory G₀} (e : G₁ a b),
    K.bord (K.obj_evalWord ho a) (K.obj_evalWord ho b) (v e) ≅ v' e)
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (M.evalSentence o v f ⟶ M.evalSentence o v g)}
  {t' : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat m).evalSentence o' v' f ⟶ (BordismBicat m).evalSentence o' v' g)}
  (ht : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g),
    K.Forwards (K.obj_evalWord ho a) (K.obj_evalWord ho b) (K.sentenceCmp ho hv f)
      (K.sentenceCmp ho hv g) (t e) (t' e))

include ho hv ht

set_option linter.unusedSectionVars false in
mutual
/-- **The value of every paragraph is forwarded to its value in the bordism bicategory.** -/
theorem forwards_evalParagraph : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g),
    K.Forwards (K.obj_evalWord ho a) (K.obj_evalWord ho b) (K.sentenceCmp ho hv f)
      (K.sentenceCmp ho hv g) (M.evalParagraph o v t p)
      ((BordismBicat m).evalParagraph o' v' t' p)
  | _, _, _, _, .single x => forwards_evalAtom x
  | _, _, _, _, .cons x p => (forwards_evalParagraph p).comp (forwards_evalAtom x)

/-- The value of every paragraph that is not a concatenation is forwarded. -/
theorem forwards_evalAtom : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : Paragraph.Atom G₂ f g),
    K.Forwards (K.obj_evalWord ho a) (K.obj_evalWord ho b) (K.sentenceCmp ho hv f)
      (K.sentenceCmp ho hv g) (M.evalAtomOf o (fun _ => 𝟙 _) v (fun x => M.evalSymbol₂ o v x) t x)
      ((BordismBicat m).evalAtomOf o' (fun _ => 𝟙 _) v'
        (fun x => (BordismBicat m).evalSymbol₂ o' v' x) t' x)
  | _, _, _, _, .word (.gen e) => ht e
  | _, _, _, _, .word (.sym x) => K.forwards_evalSymbol₂ ho hv x
  | _, _, _, _, .word (.symInv x) => (K.forwards_evalSymbol₂ ho hv x).inv
  | _, _, _, _, .hcomp p p' => (forwards_evalParagraph p').hcomp (forwards_evalParagraph p)
  | _, _, _, _, .tensor p p' => (forwards_evalParagraph p).tensor (forwards_evalParagraph p')
end

/-- Two paragraphs have one class exactly when they have one value in the bordism bicategory. -/
theorem hom₂_evalParagraph_eq_iff {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p q : Paragraph G₂ f g) :
    hom₂ (M.evalParagraph o v t p) = hom₂ (M.evalParagraph o v t q) ↔
      (BordismBicat m).evalParagraph o' v' t' p = (BordismBicat m).evalParagraph o' v' t' q := by
  have hp := K.forwards_evalParagraph ho hv ht p
  have hq := K.forwards_evalParagraph ho hv ht q
  rw [← K.forget_eq_iff (hx := K.obj_evalWord ho a) (hy := K.obj_evalWord ho b)]
  refine ⟨fun h => Forwards.unique hp ?_, fun h => Forwards.forget_eq hp ?_⟩ <;>
    unfold Forwards at hq ⊢ <;> rw [h] <;> exact hq

end MonoidalCells

end BordismB
