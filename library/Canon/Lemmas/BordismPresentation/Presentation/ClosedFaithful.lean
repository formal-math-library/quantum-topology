/-
Closed paragraphs with one value in the bordism bicategory have one value in a given model.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Surfaces
import Canon.Lemmas.BordismPresentation.Generation.Translation.Surjective
import Canon.Lemmas.BordismPresentation.Generation.Translation.Laws

/-!
# Faithfulness on closed paragraphs from standard cells

Let `φ₀` be a model of the anomaly-free modular presentation in the bordism bicategory and `φ`
a model which identifies only what `φ₀` identifies.  Suppose that each closed sentence has a
normal form, paragraphs to and from a standard closed sentence which `φ` makes inverse, so that
every paragraph between normal forms has under `φ` the value of a composite of some standard
cells, and that an assignment `G` on classes of bordisms of closed surfaces, multiplicative, sends
the class which `φ₀` gives to each standard cell to the value which `φ` gives it.  Then two closed
paragraphs with the same value under `φ₀` have the same value under `φ`.

## Main definitions

* `BordismPresentation.IsStandardComposite S p`: a composite of cells of the set `S`.

## Main results

* `BordismPresentation.paragraph_eq_of_standardCells`: the reduction.
-/

open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation

open Generation

/-- A paragraph between standard closed sentences is a composite of the cells in `S`: an identity,
or a composite of one with a cell of `S`. -/
inductive IsStandardComposite
    (S : ∀ hs hs' : List ℕ, Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedStandard hs) (closedStandard hs') → Prop) :
    ∀ {hs hs' : List ℕ}, Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedStandard hs) (closedStandard hs') → Prop
  /-- The identity paragraph. -/
  | idCell (hs : List ℕ) : IsStandardComposite S (.idCell (closedStandard hs))
  /-- One more cell. -/
  | append {hs hs' hs'' : List ℕ}
      {p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard hs)
        (closedStandard hs')}
      {c : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard hs')
        (closedStandard hs'')} :
      IsStandardComposite S p → S hs' hs'' c → IsStandardComposite S (c.append p)

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}

/-- The identity paragraph has the identity as its value in every model. -/
theorem paragraph_idCell {M : SymMonBicat.{w, v, u₁}}
    (ψ : anomalyFreeModularPresentation.{0}.Model M)
    {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
    (k : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b) :
    ψ.paragraph (.idCell k) = 𝟙 (ψ.sentence k) := by
  simp [SymMonBicat.evalParagraphOf, SymMonBicat.evalAtomOf, SymMonBicat.evalSymbol₂With]

/-- The value of a paragraph conjugated by two others. -/
theorem paragraph_append_append {M : SymMonBicat.{w, v, u₁}}
    (ψ : anomalyFreeModularPresentation.{0}.Model M)
    {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
    {f g h i : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
    (r : Paragraph anomalyFreeModularPresentation.{0}.gen₂ h i)
    (p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ g h)
    (q : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g) :
    ψ.paragraph (r.append (p.append q)) = ψ.paragraph q ≫ ψ.paragraph p ≫ ψ.paragraph r :=
  (M.evalParagraph_append ψ.obj ψ.hom ψ.hom₂ r (p.append q)).trans
    ((congrArg (· ≫ _) (M.evalParagraph_append ψ.obj ψ.hom ψ.hom₂ p q)).trans
      (Category.assoc _ _ _))

/-- **The reduction to standard cells.** -/
theorem paragraph_eq_of_standardCells
    (hle : ∀ {f g : BinarySentence RibbonGen₁.{0} .unit .unit}
      (p q : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g),
      φ.paragraph p = φ.paragraph q → φ₀.paragraph p = φ₀.paragraph q)
    (S : ∀ hs hs' : List ℕ, Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedStandard hs) (closedStandard hs') → Prop)
    (hs : BinarySentence RibbonGen₁.{0} .unit .unit → List ℕ)
    (n : ∀ k, Paragraph anomalyFreeModularPresentation.{0}.gen₂ k (closedStandard (hs k)))
    (m : ∀ k, Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard (hs k)) k)
    (hnm : ∀ k, φ.paragraph ((m k).append (n k)) = φ.paragraph (.idCell k))
    (hpush : ∀ {k l : BinarySentence RibbonGen₁.{0} .unit .unit}
      (p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k l),
      ∃ s, IsStandardComposite S s ∧
        φ.paragraph ((n l).append (p.append (m k))) = φ.paragraph s)
    (G : ∀ hs hs' : List ℕ, (standardSurface φ₀ hs ⟶ standardSurface φ₀ hs') →
      (φ.sentence (closedStandard hs) ⟶ φ.sentence (closedStandard hs')))
    (hid : ∀ hs, G hs hs (𝟙 _) = 𝟙 _)
    (hcomp : ∀ {hs hs' hs'' : List ℕ} (x : standardSurface φ₀ hs ⟶ standardSurface φ₀ hs')
      (y : standardSurface φ₀ hs' ⟶ standardSurface φ₀ hs''),
      G hs hs'' (x ≫ y) = G hs hs' x ≫ G hs' hs'' y)
    (hcell : ∀ {hs hs' : List ℕ} (c), S hs hs' c →
      ∀ x, toClass x = φ₀.paragraph c → G hs hs' x = φ.paragraph c)
    {k l : BinarySentence RibbonGen₁.{0} .unit .unit}
    (p q : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k l)
    (h : φ₀.paragraph p = φ₀.paragraph q) : φ.paragraph p = φ.paragraph q := by
  have key : ∀ {hs hs' : List ℕ} {s}, IsStandardComposite S (hs := hs) (hs' := hs') s →
      ∀ x, toClass x = φ₀.paragraph s → G hs hs' x = φ.paragraph s := by
    intro a b s hS
    induction hS with
    | idCell =>
      intro x hx
      have h1 : x = BordismB.Hom.id _ :=
        toClass_injective (hx.trans ((paragraph_idCell φ₀ _).trans toClass_id.symm))
      subst h1
      exact (hid _).trans (paragraph_idCell φ _).symm
    | @append hs₂ hs₃ p c hp hc ih =>
      intro x hx
      obtain ⟨y, hy⟩ := toClass_surjective (φ₀.paragraph p)
      obtain ⟨z, hz⟩ := toClass_surjective (φ₀.paragraph c)
      have h1 : x = BordismB.Hom.comp y z := toClass_injective (hx.trans
        (((BordismBicat 1).evalParagraph_append φ₀.obj φ₀.hom φ₀.hom₂ c p).trans
          ((congrArg₂ TwoBordism.Class.vcomp hy hz).symm.trans (toClass_comp y z).symm)))
      obtain rfl : x = (show standardSurface φ₀ _ ⟶ standardSurface φ₀ _ from y) ≫ z := h1
      rw [hcomp, ih y hy, hcell _ hc z hz]
      exact (N.evalParagraph_append φ.obj φ.hom φ.hom₂ c p).symm
  obtain ⟨s, hs₁, hs₂⟩ := hpush p
  obtain ⟨t, ht₁, ht₂⟩ := hpush q
  have hst : φ.paragraph s = φ.paragraph t := by
    obtain ⟨x, hx⟩ := toClass_surjective (φ₀.paragraph s)
    refine (key hs₁ x hx).symm.trans (key ht₁ x (hx.trans ?_))
    rw [← hle _ _ hs₂, ← hle _ _ ht₂]
    exact (paragraph_append_append φ₀ _ _ _).trans
      ((congrArg (fun z => φ₀.paragraph (m k) ≫ z ≫ φ₀.paragraph (n l)) h).trans
        (paragraph_append_append φ₀ _ _ _).symm)
  have hk : φ.paragraph (n k) ≫ φ.paragraph (m k) = 𝟙 _ :=
    (N.evalParagraph_append φ.obj φ.hom φ.hom₂ (m k) (n k)).symm.trans
      ((hnm k).trans (paragraph_idCell φ k))
  have hl : φ.paragraph (n l) ≫ φ.paragraph (m l) = 𝟙 _ :=
    (N.evalParagraph_append φ.obj φ.hom φ.hom₂ (m l) (n l)).symm.trans
      ((hnm l).trans (paragraph_idCell φ l))
  have e := hs₂.trans (hst.trans ht₂.symm)
  replace e := ((paragraph_append_append φ (n l) p (m k)).symm.trans e).trans
    (paragraph_append_append φ (n l) q (m k))
  calc φ.paragraph p
      = φ.paragraph (n k) ≫ (φ.paragraph (m k) ≫ φ.paragraph p ≫ φ.paragraph (n l)) ≫
          φ.paragraph (m l) := by
        rw [Category.assoc, Category.assoc, hl, Category.comp_id, ← Category.assoc, hk,
          Category.id_comp]
    _ = φ.paragraph (n k) ≫ (φ.paragraph (m k) ≫ φ.paragraph q ≫ φ.paragraph (n l)) ≫
          φ.paragraph (m l) := by
        exact congrArg (fun z => φ.paragraph (n k) ≫ z ≫ φ.paragraph (m l)) e
    _ = φ.paragraph q := by
        rw [Category.assoc, Category.assoc, hl, Category.comp_id, ← Category.assoc, hk,
          Category.id_comp]

end BordismPresentation
