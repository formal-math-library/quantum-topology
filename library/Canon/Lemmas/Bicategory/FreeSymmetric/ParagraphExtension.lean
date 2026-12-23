/-
The evaluation of paragraphs as the canonical extension of the values of the generators.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval

/-!
# The canonical extension to paragraphs

Values of the generators of a symmetric monoidal computad in a symmetric monoidal bicategory extend
to the paragraphs in exactly one way that respects the symmetric monoidal structure, the evaluation
of paragraphs: `CategoryTheory.Bicategory.SymMonBicat.forall_eq_evalParagraph_iff`.
-/

universe w v u₁ u

namespace CategoryTheory.Bicategory.SymMonBicat

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- **The canonical extension.**  A 2-cell `Φ p` for every paragraph `p`, between the values of its
source and target, is the value of `p` for all `p` if and only if `Φ` extends the given values of
the generators, reads the structure symbols as the structure 2-cells of `N` and their formal
inverses as the inverse 2-cells, and carries concatenation, `∗` and `⊗` to vertical composition,
horizontal composition and the tensor product. -/
theorem forall_eq_evalParagraph_iff (Φ : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b}, Paragraph G₂ f g →
      (N.evalSentence o m f ⟶ N.evalSentence o m g)) :
    (∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g),
      Φ p = N.evalParagraph o m t p) ↔
      (∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g),
        Φ (.single (.word (.gen e))) = t e) ∧
      (∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
        (x : BinaryWord₂.Symbol G₁ f g),
        Φ (.single (.word (.sym x))) = (N.evalSymbol₂ o m x).hom ∧
          Φ (.single (.word (.symInv x))) = (N.evalSymbol₂ o m x).inv) ∧
      (∀ {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b} (p : Paragraph G₂ g h)
        (q : Paragraph G₂ f g), Φ (p.append q) = Φ q ≫ Φ p) ∧
      (∀ {a b c : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ b c}
        {f' g' : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g'),
        Φ (.single (.hcomp p p')) = Φ p' ▷ N.evalSentence o m f ≫ N.evalSentence o m g' ◁ Φ p) ∧
      ∀ {a b a' b' : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
        {f' g' : BinarySentence G₁ a' b'} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g'),
        Φ (.single (.tensor p p')) = tensorMap₂ N.monoidal.tensor (Φ p) (Φ p') := by
  constructor
  · intro h
    refine ⟨fun e => h _, fun x => ⟨h _, h _⟩, fun p q => ?_, fun p p' => ?_, fun p p' => ?_⟩
    · rw [h, h, h, N.evalParagraph_append]
    · rw [h, h, h]
      rfl
    · rw [h, h, h]
      rfl
  · rintro ⟨hgen, hsym, happend, hhcomp, htensor⟩ a b f g p
    exact Paragraph.rec
      (motive_1 := fun f g x => Φ (.single x) = N.evalParagraph o m t (.single x))
      (motive_2 := fun f g p => Φ p = N.evalParagraph o m t p)
      (fun e => match e with
        | .gen e => hgen e
        | .sym x => (hsym x).1
        | .symInv x => (hsym x).2)
      (fun p p' h h' => by rw [hhcomp, h, h']; rfl)
      (fun p p' h h' => by rw [htensor, h, h']; rfl)
      (fun x h => h)
      (fun x p h h' => (happend (.single x) p).trans (by rw [h, h']; rfl)) p

end CategoryTheory.Bicategory.SymMonBicat
