/-
Counting the generating 2-morphisms of a paragraph, with weights.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Paragraph
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bicategory.IntegerModel

/-!
# Weights of paragraphs

An integer `w e` for every generating 2-morphism `e` of a symmetric monoidal computad gives an
integer for every paragraph: the sum of the weights of the generating 2-morphisms which occur in
it, with multiplicity.  Weights add under concatenation, and coherence paragraphs, in which no
generating 2-morphism occurs, have weight `0`.  In the symmetric monoidal bicategory of integers
the value of a paragraph under a model is its weight for the values of the generators.  The file
also rewrites the two triangle identities of an adjunction in a bicategory in the bracketing in
which the relations of a presentation state them.
-/

universe u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}

mutual
/-- The weight of an atom: the sum of the weights `w e` of the generating 2-morphisms `e` which
occur in it, with multiplicity. -/
def Paragraph.Atom.weight
    (w : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g → ℤ) :
    {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} → Paragraph.Atom G₂ f g → ℤ
  | _, _, _, _, .word (.gen e) => w e
  | _, _, _, _, .word (.sym _) => 0
  | _, _, _, _, .word (.symInv _) => 0
  | _, _, _, _, .hcomp p p' => Paragraph.weight w p + Paragraph.weight w p'
  | _, _, _, _, .tensor p p' => Paragraph.weight w p + Paragraph.weight w p'

/-- The weight of a paragraph: the sum of the weights `w e` of the generating 2-morphisms `e`
which occur in it, with multiplicity. -/
def Paragraph.weight
    (w : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g → ℤ) :
    {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} → Paragraph G₂ f g → ℤ
  | _, _, _, _, .single x => Paragraph.Atom.weight w x
  | _, _, _, _, .cons x p => Paragraph.Atom.weight w x + Paragraph.weight w p
end

namespace Paragraph

variable (w : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g → ℤ)

/-- The weight of a concatenation is the sum of the weights. -/
theorem weight_append {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}
    (p : Paragraph G₂ g h) (q : Paragraph G₂ f g) :
    weight w (p.append q) = weight w p + weight w q :=
  Paragraph.rec (motive_1 := fun _ _ _ => True)
    (motive_2 := fun g _ p => ∀ {f} (q : Paragraph G₂ f g),
      weight w (p.append q) = weight w p + weight w q)
    (fun _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => by simp only [Paragraph.append, weight])
    (fun _ _ _ ih _ _ => by simp only [Paragraph.append, weight, ih, add_assoc]) p q

/-- A coherence paragraph has weight `0`. -/
theorem weight_of_isCoherence {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) (hp : p.IsCoherence) : weight w p = 0 :=
  Paragraph.rec (motive_1 := fun _ _ x => (Paragraph.single x).IsCoherence → x.weight w = 0)
    (motive_2 := fun _ _ p => p.IsCoherence → weight w p = 0)
    (fun e he => by
      cases e with
      | gen e => exact (he : False).elim
      | sym x => rfl
      | symInv x => rfl)
    (fun p p' ihp ihp' h => by
      have h' : p.IsCoherence ∧ p'.IsCoherence := h
      simp only [Atom.weight, ihp h'.1, ihp' h'.2, add_zero])
    (fun p p' ihp ihp' h => by
      have h' : p.IsCoherence ∧ p'.IsCoherence := h
      simp only [Atom.weight, ihp h'.1, ihp' h'.2, add_zero])
    (fun x ih h => by simpa only [weight] using ih h)
    (fun x p ihx ihp h => by
      have h' : (Paragraph.single x).IsCoherence ∧ p.IsCoherence := h
      simp only [weight, ihx h'.1, ihp h'.2, add_zero]) p hp

/-- The number of generating 2-morphisms which occur in a paragraph, its weight for the constant
weight `1`, is not negative, and it is `0` exactly for the coherence paragraphs. -/
theorem isCoherence_iff_weight_one {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) :
    0 ≤ weight (fun _ => (1 : ℤ)) p ∧ (p.IsCoherence ↔ weight (fun _ => (1 : ℤ)) p = 0) :=
  Paragraph.rec
    (motive_1 := fun _ _ x => 0 ≤ x.weight (fun _ => (1 : ℤ)) ∧
      ((Paragraph.single x).IsCoherence ↔ x.weight (fun _ => (1 : ℤ)) = 0))
    (motive_2 := fun _ _ p => 0 ≤ weight (fun _ => (1 : ℤ)) p ∧
      (p.IsCoherence ↔ weight (fun _ => (1 : ℤ)) p = 0))
    (fun e => by
      cases e with
      | gen e => exact ⟨zero_le_one, fun h => (h : False).elim, fun h => absurd h one_ne_zero⟩
      | sym x => exact ⟨le_rfl, fun _ => rfl, fun _ => trivial⟩
      | symInv x => exact ⟨le_rfl, fun _ => rfl, fun _ => trivial⟩)
    (fun p p' ihp ihp' => by
      have h : (Paragraph.single (.hcomp p p')).IsCoherence ↔ p.IsCoherence ∧ p'.IsCoherence :=
        Iff.rfl
      simp only [Atom.weight, h, ihp.2, ihp'.2]
      have := ihp.1
      have := ihp'.1
      constructor <;> [skip; constructor] <;> omega)
    (fun p p' ihp ihp' => by
      have h : (Paragraph.single (.tensor p p')).IsCoherence ↔ p.IsCoherence ∧ p'.IsCoherence :=
        Iff.rfl
      simp only [Atom.weight, h, ihp.2, ihp'.2]
      have := ihp.1
      have := ihp'.1
      constructor <;> [skip; constructor] <;> omega)
    (fun x ih => by simpa only [weight] using ih)
    (fun x p ihx ihp => by
      have h : (Paragraph.cons x p).IsCoherence ↔
          (Paragraph.single x).IsCoherence ∧ p.IsCoherence := Iff.rfl
      simp only [weight, h, ihx.2, ihp.2]
      have := ihx.1
      have := ihp.1
      constructor <;> [skip; constructor] <;> omega) p

/-- A concatenation is a coherence paragraph exactly when both parts are. -/
theorem isCoherence_append {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}
    (p : Paragraph G₂ g h) (q : Paragraph G₂ f g) :
    (p.append q).IsCoherence ↔ p.IsCoherence ∧ q.IsCoherence := by
  rw [(isCoherence_iff_weight_one _).2, (isCoherence_iff_weight_one p).2,
    (isCoherence_iff_weight_one q).2, weight_append]
  have := (isCoherence_iff_weight_one p).1
  have := (isCoherence_iff_weight_one q).1
  exact ⟨fun h => ⟨by omega, by omega⟩, fun ⟨h₁, h₂⟩ => by omega⟩

end Paragraph

namespace IntegerModel

/-- In the symmetric monoidal bicategory of integers every structure 2-cell has value `0`, when
the isomorphisms chosen for the formal inverses of the identity symbols have value `0`. -/
theorem val_evalSymbol₂ (o : G₀ → GModel.{u})
    (j : ∀ a : FreeMonoidalCategory G₀, intSym.{u}.evalWord o a ⟶ intSym.{u}.evalWord o a)
    (θ : ∀ a : FreeMonoidalCategory G₀, 𝟙 (intSym.{u}.evalWord o a) ≅ j a)
    (hθ : ∀ a, val (θ a).hom = 0)
    (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
      (intSym.{u}.evalWord o a ⟶ intSym.{u}.evalWord o b))
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) :
    val (intSym.{u}.evalSymbol₂With o j θ m x).hom = 0 ∧
      val (intSym.{u}.evalSymbol₂With o j θ m x).inv = 0 := by
  have key : val (intSym.{u}.evalSymbol₂With o j θ m x).hom = 0 := by
    cases x with
    | unit y =>
      cases y with
      | id a => exact (congrArg (· + 0) (hθ a)).trans rfl
      | _ => rfl
    | counit y =>
      cases y with
      | id a =>
        exact (congrArg (0 + ·) ((val_inv (θ a)).trans (congrArg Neg.neg (hθ a)))).trans rfl
      | _ => rfl
    | _ => rfl
  exact ⟨key, (val_inv _).trans ((congrArg Neg.neg key).trans rfl)⟩

/-- In the symmetric monoidal bicategory of integers the value of a paragraph is its weight for
the values of the generators, when the isomorphisms chosen for the formal inverses of the
identity symbols have value `0`: structure 2-cells have value `0`, and values add under vertical
composition, horizontal composition and tensor product. -/
theorem val_evalParagraph (o : G₀ → GModel.{u})
    (j : ∀ a : FreeMonoidalCategory G₀, intSym.{u}.evalWord o a ⟶ intSym.{u}.evalWord o a)
    (θ : ∀ a : FreeMonoidalCategory G₀, 𝟙 (intSym.{u}.evalWord o a) ≅ j a)
    (hθ : ∀ a, val (θ a).hom = 0)
    (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
      (intSym.{u}.evalWord o a ⟶ intSym.{u}.evalWord o b))
    (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
      (intSym.{u}.evalSentenceWith o j m f ⟶ intSym.{u}.evalSentenceWith o j m g))
    {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g) :
    val (intSym.{u}.evalParagraphWith o j θ m t p) = p.weight (fun e => val (t e)) :=
  Paragraph.rec
    (motive_1 := fun _ _ x =>
      val (intSym.{u}.evalAtomWith o j θ m t x) = x.weight (fun e => val (t e)))
    (motive_2 := fun _ _ p =>
      val (intSym.{u}.evalParagraphWith o j θ m t p) = p.weight (fun e => val (t e)))
    (fun e => by
      cases e with
      | gen e => rfl
      | sym x => exact (val_evalSymbol₂ o j θ hθ m x).1
      | symInv x => exact (val_evalSymbol₂ o j θ hθ m x).2)
    (fun p p' ihp ihp' => by
      simp only [SymMonBicat.evalAtomOf, Paragraph.Atom.weight]
      exact ((congrArg₂ (· + ·) ihp' ihp :)).trans (add_comm _ _))
    (fun p p' ihp ihp' => by
      simp only [SymMonBicat.evalAtomOf, Paragraph.Atom.weight]
      exact (congrArg₂ (· + ·) ihp ihp' :))
    (fun x ih => by simpa only [SymMonBicat.evalParagraphOf, Paragraph.weight] using ih)
    (fun x p ihx ihp => by
      simp only [SymMonBicat.evalParagraphOf, Paragraph.weight]
      exact ((congrArg₂ (· + ·) ihp ihx :)).trans (add_comm _ _)) p

/-- The value of a paragraph under a model of a presentation in the symmetric monoidal
bicategory of integers is its weight for the values of the generating 2-morphisms. -/
theorem val_model_paragraph {P : SymmetricMonoidalPresentation.{u}} (κ : P.Model intSym.{u})
    {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (p : Paragraph P.gen₂ f g) :
    val (κ.paragraph p) = p.weight (fun e => val (κ.hom₂ e)) :=
  val_evalParagraph κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) (fun _ => rfl) κ.hom κ.hom₂ p

end IntegerModel

/-- A unit `η` and a counit `ε` satisfy the first triangle identity when the pasting of
`η ∗ f` and `f ∗ ε`, between the unitors and across the associator, is the identity of `f`. -/
theorem leftZigzag_eq_of_pasting {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : ((((λ_ f).inv ≫ η ▷ f ≫ (f ≫ g) ◁ 𝟙 f) ≫ (α_ f g f).hom) ≫
      𝟙 f ▷ (g ≫ f) ≫ f ◁ ε) ≫ (ρ_ f).hom = 𝟙 f) :
    leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv := by
  have h' : η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε =
      (λ_ f).hom ≫ ((λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom) ≫ (ρ_ f).inv := by
    simp
  simp only [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
    Category.assoc] at h
  rw [h, Category.id_comp] at h'
  simpa [leftZigzag, bicategoricalComp] using h'

/-- A unit `η` and a counit `ε` satisfy the second triangle identity when the pasting of
`g ∗ η` and `ε ∗ g`, between the unitors and across the associator, is the identity of `g`. -/
theorem rightZigzag_eq_of_pasting {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : ((((ρ_ g).inv ≫ 𝟙 g ▷ 𝟙 a ≫ g ◁ η) ≫ (α_ g f g).inv) ≫
      ε ▷ g ≫ 𝟙 b ◁ 𝟙 g) ≫ (λ_ g).hom = 𝟙 g) :
    rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv := by
  have h' : g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g =
      (ρ_ g).hom ≫ ((ρ_ g).inv ≫ g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (λ_ g).hom) ≫ (λ_ g).inv := by
    simp
  simp only [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
    Category.assoc] at h
  rw [h, Category.id_comp] at h'
  simpa [rightZigzag, bicategoricalComp] using h'

end CategoryTheory.Bicategory
