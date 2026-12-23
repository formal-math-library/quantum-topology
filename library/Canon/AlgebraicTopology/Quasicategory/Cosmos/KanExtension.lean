import Canon.AlgebraicTopology.Quasicategory.Cosmos.Basic
import Mathlib.CategoryTheory.Bicategory.Kan.IsKan

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- `one` is 2-terminal: each hom-category `x ⟶ one` is trivial (nonempty, a unique 2-cell
between any two 1-cells), as for the terminal ∞-category in the homotopy 2-category.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 9.4.7.
See more: Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Observation
4.2.10.
Catalogue: ht-def-limit-of-a-diagram. -/
def IsTwoTerminal (one : B) : Prop :=
  ∀ x : B, Nonempty (x ⟶ one) ∧ ∀ u u' : x ⟶ one, Nonempty (Unique (u ⟶ u'))

/-- `φ : p ≫ f ⟶ q ≫ g` is a (weak) comma square over the cospan `f, g`: every square over the
cospan factors through it up to isomorphism, 2-cells between factorizations are induced, and
detection of invertibility is conservative.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Theorem 9.3.3.
See more: Riehl, Verity, Infinity category theory from scratch (Higher Structures 4(1), 2020),
Proposition 4.4.4(i); Observation 3.1.4 (weak comma); Riehl, Verity, Fibrations and Yoneda's lemma
in an ∞-cosmos, arXiv:1506.05500.
Catalogue: ht-def-pointwise-right-kan-extension. -/
structure IsWeakCommaSquare {d x y z : B} {p : d ⟶ x} {q : d ⟶ y} {f : x ⟶ z} {g : y ⟶ z}
    (φ : p ≫ f ⟶ q ≫ g) : Prop where
  /-- 1-cell induction -/
  lift (e : B) (s : e ⟶ x) (s' : e ⟶ y) (ψ : s ≫ f ⟶ s' ≫ g) :
    ∃ (u : e ⟶ d) (i : u ≫ p ≅ s) (i' : u ≫ q ≅ s'),
      i.inv ▷ f ≫ (α_ u p f).hom ≫ u ◁ φ ≫ (α_ u q g).inv ≫ i'.hom ▷ g = ψ
  /-- 2-cell induction -/
  lift₂ (e : B) (u u' : e ⟶ d) (τ : u ≫ p ⟶ u' ≫ p) (τ' : u ≫ q ⟶ u' ≫ q)
    (w : τ ▷ f ≫ (α_ u' p f).hom ≫ u' ◁ φ =
      (α_ u p f).hom ≫ u ◁ φ ≫ (α_ u q g).inv ≫ τ' ▷ g ≫ (α_ u' q g).hom) :
    ∃ θ : u ⟶ u', θ ▷ p = τ ∧ θ ▷ q = τ'
  /-- conservativity -/
  conservative (e : B) (u u' : e ⟶ d) (θ : u ⟶ u') : IsIso (θ ▷ p) → IsIso (θ ▷ q) → IsIso θ

namespace RightExtension

variable {a b c : B} {k : a ⟶ b} {f : a ⟶ c}

/-- The pasting of `ν : k ≫ r ⟶ f` with a square `α : h ≫ m ⟶ g ≫ k` placed above it: the
right extension of `g ≫ f` along `h` with extension `m ≫ r`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 9.3.1.
See more: Riehl, Verity, Infinity category theory from scratch (Higher Structures 4(1), 2020),
Definition 4.4.3.
Catalogue: ht-def-stability-of-a-right-extension-diagram-under-pasting-with-a. -/
def pasteSquare (t : RightExtension k f) {d e : B} {g : d ⟶ a} {h : d ⟶ e} {m : e ⟶ b}
    (α : h ≫ m ⟶ g ≫ k) : RightExtension h (g ≫ f) :=
  .mk (m ≫ t.extension) ((α_ h m t.extension).inv ≫ α ▷ t.extension ≫
    (α_ g k t.extension).hom ≫ g ◁ t.counit)

/-- `t` is stable under pasting with `α`: the pasted diagram is again a right extension.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 9.3.1.
See more: Riehl, Verity, Infinity category theory from scratch (Higher Structures 4(1), 2020),
Definition 4.4.3.
Catalogue: ht-def-stability-of-a-right-extension-diagram-under-pasting-with-a. -/
def IsStableUnderPasting (t : RightExtension k f) {d e : B} {g : d ⟶ a} {h : d ⟶ e}
    {m : e ⟶ b} (α : h ≫ m ⟶ g ≫ k) : Prop :=
  Nonempty (t.pasteSquare α).IsKan

/-- `t` is a pointwise right extension: a right extension stable under pasting with every comma
square `α : h ≫ m ⟶ g ≫ k` over the cospan `m, k`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Theorem 9.3.3.
See more: Riehl, Verity, Infinity category theory from scratch (Higher Structures 4(1), 2020),
Proposition 4.4.4(i); Observation 3.1.4 (weak comma); Riehl, Verity, Fibrations and Yoneda's lemma
in an ∞-cosmos, arXiv:1506.05500.
Catalogue: ht-def-pointwise-right-kan-extension. -/
def IsPointwise (t : RightExtension k f) : Prop :=
  Nonempty t.IsKan ∧ ∀ ⦃d e : B⦄ (g : d ⟶ a) (h : d ⟶ e) (m : e ⟶ b) (α : h ≫ m ⟶ g ≫ k),
    IsWeakCommaSquare α → t.IsStableUnderPasting α

/-- `t` is a limit of `f : J ⟶ A`: a pointwise right extension along `! : J ⟶ 1` into a
2-terminal `1`; `t.extension : 1 ⟶ A` is the limit and `t.counit` the limit cone.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 9.4.7.
See more: Riehl, Verity, Infinity category theory from scratch (Higher Structures 4(1), 2020),
Propositions 4.4.5 and 4.4.7; Riehl, Verity, Kan extensions and the calculus of modules for
∞-categories, arXiv:1507.01460.
Catalogue: ht-def-limit-of-a-diagram. -/
def IsDiagramLimit {one : B} {bang : a ⟶ one} (t : RightExtension bang f) : Prop :=
  IsTwoTerminal one ∧ t.IsPointwise

end RightExtension

namespace LeftExtension

variable {a b c : B} {k : a ⟶ b} {f : a ⟶ c}

/-- The pasting of `η : f ⟶ k ≫ l` with a square `α : g ≫ k ⟶ h ≫ m`: the left extension of
`g ≫ f` along `h` with extension `m ≫ l`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 9.4.7.
See more: Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Observation
4.2.10.
Catalogue: ht-def-colimit-of-a-diagram. -/
def pasteSquare (t : LeftExtension k f) {d e : B} {g : d ⟶ a} {h : d ⟶ e} {m : e ⟶ b}
    (α : g ≫ k ⟶ h ≫ m) : LeftExtension h (g ≫ f) :=
  .mk (m ≫ t.extension) (g ◁ t.unit ≫ (α_ g k t.extension).inv ≫ α ▷ t.extension ≫
    (α_ h m t.extension).hom)

/-- `t` is a pointwise left extension: a left extension stable under pasting with every comma
square `α : g ≫ k ⟶ h ≫ m` over the cospan `k, m` (the dual of Theorem 9.3.3(ii)).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 9.4.7.
See more: Riehl, Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Observation
4.2.10.
Catalogue: ht-def-colimit-of-a-diagram. -/
def IsPointwise (t : LeftExtension k f) : Prop :=
  Nonempty t.IsKan ∧ ∀ ⦃d e : B⦄ (g : d ⟶ a) (h : d ⟶ e) (m : e ⟶ b) (α : g ≫ k ⟶ h ≫ m),
    IsWeakCommaSquare α → Nonempty (t.pasteSquare α).IsKan

/-- `t` is a colimit of `f : J ⟶ A`: a pointwise left extension along `! : J ⟶ 1` into a
2-terminal `1`; `t.extension : 1 ⟶ A` is the colimit and `t.unit` the colimit cone.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 9.4.7.
See more: Riehl, Verity, Infinity category theory from scratch (Higher Structures 4(1), 2020),
Propositions 4.4.5 and 4.4.7; Riehl, Verity, Kan extensions and the calculus of modules for
∞-categories, arXiv:1507.01460.
Catalogue: ht-def-colimit-of-a-diagram. -/
def IsDiagramColimit {one : B} {bang : a ⟶ one} (t : LeftExtension bang f) : Prop :=
  IsTwoTerminal one ∧ t.IsPointwise

end LeftExtension

end CategoryTheory.Bicategory
