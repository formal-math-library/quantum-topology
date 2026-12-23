import Canon.AlgebraicTopology.Quasicategory.Cosmos.Representation
import Canon.AlgebraicTopology.Quasicategory.Cosmos.KanExtension

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The fibered adjoint triple `(−, id_dom(−)) ⊣ ∘ ⊣ (id_cod(−), −)` over `A × A` of
`CompositionFiberedAdjoints`, on the usual objects: `(arr, dom, cod, κ)` is the
arrow object `A^𝟚` (the comma of `𝟙 a` and `𝟙 a`), `(arr₂, π₂, π₁ ≫ cod)` with the 2-cell `π₁ ◁ κ`
is the comma `Hom_A(cod, A)`, that is the pullback `A^𝟚 ×_A A^𝟚` of composable pairs, and
`(c, pr₁, pr₂)` is the product `A × A` (the comma of `a ⟶ one ⟵ a` over a 2-terminal `one`), so
that `e = (p₁, p₀)` and `e₂ = (p₂, p₀)` are the endpoint evaluations. Only the weak 2-universal
properties in the homotopy 2-category are asked. Not claimed: the adjunctions lie in the homotopy
2-category of the sliced ∞-cosmos.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 3.6.13.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Example 4.5.8.
Catalogue: ht-con-the-fibered-adjoints-to-the-composition-functor. -/
structure CompositionFiberedAdjointsOfArrow {a arr arr₂ c : B} (dom cod : arr ⟶ a)
    (κ : dom ⟶ cod) (π₁ π₂ : arr₂ ⟶ arr) (pr₁ pr₂ : c ⟶ a) (e : arr ⟶ c) (e₂ : arr₂ ⟶ c)
    extends CompositionFiberedAdjoints dom cod κ π₁ π₂ pr₁ pr₂ e e₂ where
  /-- `(arr, dom, cod, κ)` is the arrow object `A^𝟚`: a comma square of `𝟙 a` and `𝟙 a`. -/
  isArrowObject : IsWeakCommaSquare (p := dom) (f := 𝟙 a) (q := cod) (g := 𝟙 a)
    ((ρ_ dom).hom ≫ κ ≫ (ρ_ cod).inv)
  /-- `(arr₂, π₂, π₁ ≫ cod)` with `π₁ ◁ κ` is the comma `Hom_A(cod, A) = A^𝟚 ×_A A^𝟚`. -/
  isComposablePairs : IsWeakCommaSquare (p := π₂) (f := cod) (q := π₁ ≫ cod) (g := 𝟙 a)
    (eqToHom composable.symm ≫ π₁ ◁ κ ≫ (ρ_ (π₁ ≫ cod)).inv)
  /-- `(c, pr₁, pr₂)` is the product `A × A`: a comma square over a 2-terminal object. -/
  isProduct : ∃ (one : B) (t : a ⟶ one) (τ : pr₁ ≫ t ⟶ pr₂ ≫ t),
    IsTwoTerminal one ∧ IsWeakCommaSquare τ

variable {a b : B} {f : b ⟶ a} {u : a ⟶ b}

/-- `t` is the transposing functor `⌜ε·f(−)⌝ : Hom_B(B, u) → Hom_A(f, A)` of an adjunction
`f ⊣ u`: `(e, q₁, q₀, φ)` is the right comma cone over `u` (a comma square of `𝟙 b` and `u`),
`(e', r₁, r₀, ψ)` is the left comma cone over `f` (a comma square of `f` and `𝟙 a`), and `t`
commutes with the legs with `ψ` whiskered by `t` the transpose `ε·f(φ)` of `φ`
(`Adjunction.IsTransposingFunctor`). Not claimed: that `t` is an equivalence (Proposition 4.1.1).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, 4.1.2.
See more: Riehl–Verity, Infinity category theory from scratch, Proposition 3.3.2, proof (the functor
w′).
Catalogue: ht-def-adjoint-transposition. -/
def Adjunction.IsCommaTransposingFunctor (adj : f ⊣ u) {e e' : B} {q₁ : e ⟶ a} {q₀ : e ⟶ b}
    (φ : q₀ ⟶ q₁ ≫ u) {r₁ : e' ⟶ a} {r₀ : e' ⟶ b} (ψ : r₀ ≫ f ⟶ r₁) (t : e ⟶ e') : Prop :=
  IsWeakCommaSquare (p := q₀) (f := 𝟙 b) (q := q₁) (g := u) ((ρ_ q₀).hom ≫ φ) ∧
    IsWeakCommaSquare (p := r₀) (f := f) (q := r₁) (g := 𝟙 a) (ψ ≫ (ρ_ r₁).inv) ∧
      adj.IsTransposingFunctor φ ψ t

end CategoryTheory.Bicategory
