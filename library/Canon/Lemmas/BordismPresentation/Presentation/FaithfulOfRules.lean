/-
Faithfulness on closed paragraphs from rules of surgery.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ClosedFaithful
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Rules

/-!
# Faithfulness on closed paragraphs from rules of surgery

Values of closed surfaces, diffeomorphisms and pieces in the category of closed 1-cells of a
model `φ`, which identify the values of standard surfaces with standard closed sentences and
each standard cell with the value of its class, give the assignment asked for by
`BordismPresentation.paragraph_eq_of_standardCells`, once they extend to all bordism classes.

## Main definitions

* `BordismPresentation.Surgery.Rules.IsExtension R G`: `G` is multiplicative and extends the
  values of `R`.
* `BordismPresentation.Surgery.Rules.GivesCell R i c`: `R` gives the value of `φ` to the cell `c`.

## Main results

* `BordismPresentation.paragraph_eq_of_rules`: the reduction.
-/

open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation

open Generation

namespace Surgery.Rules

universe v' u'

variable {D : Type u'} [Category.{v'} D] (R : Surgery.Rules D)

/-- The assignment `G` on all bordism classes of closed surfaces is multiplicative and extends
the values of diffeomorphisms and of elementary pieces. -/
structure IsExtension
    (G : ∀ {L M : ClosedOrientedManifold 2}, (L ⟶ M) → (R.obj L ⟶ R.obj M)) : Prop where
  /-- Composites go to composites. -/
  comp : ∀ {L M N : ClosedOrientedManifold 2} (x : L ⟶ M) (y : M ⟶ N), G (x ≫ y) = G x ≫ G y
  /-- Diffeomorphisms have their values. -/
  diffeo : ∀ {L M : ClosedOrientedManifold 2} (x : L ⟶ M) (hx : diffeoClasses 2 x),
    G x = R.map x hx
  /-- Pieces have their values. -/
  piece : ∀ {L M : ClosedOrientedManifold 2} {x : L ⟶ M} (p : Piece x), G x = R.el p

end Surgery.Rules

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}

variable (R : Surgery.Rules (φ.word .unit ⟶ φ.word .unit))
  (i : ∀ hs, R.obj (standardSurface φ₀ hs) ≅ φ.sentence (closedStandard hs))

/-- The rules give to the cell `c` between standard sentences the value of the model: the class
which `φ₀` gives it is that of a diffeomorphism or of a piece whose value is that of `c`. -/
def Surgery.Rules.GivesCell {hs hs' : List ℕ}
    (c : Paragraph anomalyFreeModularPresentation.{0}.gen₂ (closedStandard hs)
      (closedStandard hs')) : Prop :=
  ∀ x : standardSurface φ₀ hs ⟶ standardSurface φ₀ hs', toClass x = φ₀.paragraph c →
    (∃ hx, (i hs).inv ≫ R.map x hx ≫ (i hs').hom = φ.paragraph c) ∨
      ∃ p : Surgery.Piece x, (i hs).inv ≫ R.el p ≫ (i hs').hom = φ.paragraph c

/-- **Faithfulness on closed paragraphs from rules of surgery.** -/
theorem paragraph_eq_of_rules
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
    (G : ∀ {L M : ClosedOrientedManifold 2}, (L ⟶ M) → (R.obj L ⟶ R.obj M))
    (hG : R.IsExtension G)
    (hcell : ∀ {hs hs' : List ℕ} (c), S hs hs' c → R.GivesCell i c)
    {k l : BinarySentence RibbonGen₁.{0} .unit .unit}
    (p q : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k l)
    (h : φ₀.paragraph p = φ₀.paragraph q) : φ.paragraph p = φ.paragraph q := by
  refine paragraph_eq_of_standardCells hle S hs n m hnm hpush
    (fun a b x => (i a).inv ≫ G x ≫ (i b).hom) (fun a => ?_) (fun {a b c} x y => ?_) ?_ p q h
  · exact (congrArg (fun z => (i a).inv ≫ z ≫ (i a).hom)
      ((hG.diffeo _ ((diffeoClasses 2).id_mem _)).trans (R.map_id _))).trans
      ((congrArg ((i a).inv ≫ ·) (Category.id_comp (i a).hom)).trans (i a).inv_hom_id)
  · refine (congrArg (fun z => (i a).inv ≫ z ≫ (i c).hom) (hG.comp x y)).trans ?_
    exact Eq.symm ((Category.assoc _ _ _).trans (congrArg ((i a).inv ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (G x ≫ ·) ((Iso.hom_inv_id_assoc (i b) _))).trans
        (Category.assoc _ _ _).symm))))
  · intro a b c hc x hx
    rcases hcell c hc x hx with ⟨hd, e⟩ | ⟨P, e⟩
    · exact (congrArg (fun z => (i a).inv ≫ z ≫ (i b).hom) (hG.diffeo x hd)).trans e
    · exact (congrArg (fun z => (i a).inv ≫ z ≫ (i b).hom) (hG.piece P)).trans e

end BordismPresentation
