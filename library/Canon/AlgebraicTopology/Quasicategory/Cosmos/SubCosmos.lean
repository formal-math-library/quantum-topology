import Canon.AlgebraicTopology.Quasicategory.Cosmos.Embedding

universe v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite HomotopicalAlgebra

namespace CategoryTheory.Subcategory

/-- The subcategory on the objects `P` whose morphisms are the composites of morphisms of `W`
(and identities) between objects of `P`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.14.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
def ofGenerators {D : Type*} [Category D] (P : Set D) (W : MorphismProperty D) :
    Subcategory D where
  obj := P
  hom X Y f := X ∈ P ∧ Y ∈ P ∧ W.multiplicativeClosure f
  src_mem _ _ _ hf := hf.1
  tgt_mem _ _ _ hf := hf.2.1
  id_mem X hX := ⟨hX, hX, .id X⟩
  comp_mem _ _ _ f g hf hg := ⟨hf.1, hg.2.1, W.multiplicativeClosure.comp_mem f g hf.2.2 hg.2.2⟩

end CategoryTheory.Subcategory

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

section Elements

variable {one : C} (hone : IsTerminal one)

/-- `t : 1 ⟶ A` is a terminal element: every generalized element `f : X ⟶ A` admits exactly one
2-cell `f ⇒ t!` in `h Fun(X, A)`, to the constant functor `t! : X ⟶ 1 ⟶ A`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.4.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.1.1; Riehl, Homotopical
categories: from model categories to (∞,1)-categories, arXiv:1904.00886, Definition 9.2.1;
Adámek–Herrlich–Strecker, Abstract and Concrete Categories, 7.4 Definition.
Catalogue: ht-con-sub-cosmos-of-categories-with-a-terminal-element. -/
def IsTerminalElement {A : C} (t : one ⟶ A) : Prop :=
  ∀ (X : C) (f : X ⟶ A), Nonempty (Unique (hoHom f ⟶ hoHom (hone.from X ≫ t)))

/-- `i : 1 ⟶ A` is an initial element: every generalized element `f : X ⟶ A` receives exactly one
2-cell `i! ⇒ f` in `h Fun(X, A)`, from the constant functor `i! : X ⟶ 1 ⟶ A`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 200.
See more: Lurie, Kerodon, Definition 4.6.7.1; Baker, Notes on Hopf algebras over fields, Definition
1.1.
Catalogue: ht-con-sub-cosmos-of-categories-with-an-initial-element. -/
def IsInitialElement {A : C} (i : one ⟶ A) : Prop :=
  ∀ (X : C) (f : X ⟶ A), Nonempty (Unique (hoHom (hone.from X ≫ i) ⟶ hoHom f))

/-- `z : 1 ⟶ A` is a zero element: it is both initial and terminal (Definition 4.4.1).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.7.
See more: Adámek–Herrlich–Strecker, Abstract and Concrete Categories, 7.7 Definition; Heunen–Vicary,
Categorical Quantum Mechanics, Definition 2.8; Halvorson–Müger, Algebraic Quantum Field Theory,
arXiv:math-ph/0602036, A.24 Definition.
Catalogue: ht-con-sub-cosmos-of-pointed-categories. -/
def IsZeroElement {A : C} (z : one ⟶ A) : Prop :=
  IsInitialElement hone z ∧ IsTerminalElement hone z

/-- The subcategory of the ∞-categories admitting an element with property `P`, and the functors
carrying every such element to one.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.4.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.1.1; Riehl, Homotopical
categories: from model categories to (∞,1)-categories, arXiv:1904.00886, Definition 9.2.1;
Adámek–Herrlich–Strecker, Abstract and Concrete Categories, 7.4 Definition.
Catalogue: ht-con-sub-cosmos-of-categories-with-a-terminal-element. -/
def elementPreserving (P : ∀ A : C, (one ⟶ A) → Prop) : Subcategory C where
  obj := {A | ∃ t, P A t}
  hom A B f := (∃ t, P A t) ∧ (∃ t, P B t) ∧ ∀ t, P A t → P B (t ≫ f)
  src_mem _ _ _ hf := hf.1
  tgt_mem _ _ _ hf := hf.2.1
  id_mem _ hA := ⟨hA, hA, fun t ht => by rwa [Category.comp_id]⟩
  comp_mem _ _ _ f g hf hg := ⟨hf.1, hg.2.1, fun t ht => by
    rw [← Category.assoc]
    exact hg.2.2 _ (hf.2.2 t ht)⟩

/-- `𝒦⊤`: the ∞-categories admitting a terminal element and the functors preserving terminal
elements; the sub-∞-cosmos is `(withTerminal hone).FullOnPos`, with functor spaces `Fun⊤(A, B)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.4.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.1.1; Riehl, Homotopical
categories: from model categories to (∞,1)-categories, arXiv:1904.00886, Definition 9.2.1;
Adámek–Herrlich–Strecker, Abstract and Concrete Categories, 7.4 Definition.
Catalogue: ht-con-sub-cosmos-of-categories-with-a-terminal-element. -/
def withTerminal : Subcategory C :=
  elementPreserving fun _ t => IsTerminalElement hone t

/-- `𝒦⊥`: the ∞-categories admitting an initial element and the functors preserving initial
elements; the sub-∞-cosmos is `(withInitial hone).FullOnPos`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 200.
See more: Lurie, Kerodon, Definition 4.6.7.1; Baker, Notes on Hopf algebras over fields, Definition
1.1.
Catalogue: ht-con-sub-cosmos-of-categories-with-an-initial-element. -/
def withInitial : Subcategory C :=
  elementPreserving fun _ i => IsInitialElement hone i

/-- `𝒦∗`: the pointed ∞-categories (admitting a zero element) and the functors preserving zero
elements; the sub-∞-cosmos is `(pointed hone).FullOnPos`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.7.
See more: Adámek–Herrlich–Strecker, Abstract and Concrete Categories, 7.7 Definition; Heunen–Vicary,
Categorical Quantum Mechanics, Definition 2.8; Halvorson–Müger, Algebraic Quantum Field Theory,
arXiv:math-ph/0602036, A.24 Definition.
Catalogue: ht-con-sub-cosmos-of-pointed-categories. -/
def pointed : Subcategory C :=
  elementPreserving fun _ z => IsZeroElement hone z

end Elements

variable [CategoryWithFibrations C]

/-- A commutative square `q ≫ k = h ≫ p` from a cocartesian fibration `q : F ↠ A` to a
cocartesian fibration `p : E ↠ B` is a cocartesian functor: for every choice of `h^𝟚`, `h`
carries `q`-cocartesian arrows to `p`-cocartesian arrows (the dual of Definition 5.3.2).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.14.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
def IsCocartesianFunctor {E B F A : C} (p : E ⟶ B) (q : F ⟶ A) (h : F ⟶ E) (k : A ⟶ B) :
    Prop :=
  IsCocartesianFibration p ∧ IsCocartesianFibration q ∧ q ≫ k = h ≫ p ∧
    ∀ (PF : ArrowObject F) (PE : ArrowObject E) (hArr : PF.obj ⟶ PE.obj),
      IsCotensorMap h PF PE hArr → ∀ (X : C) (ψ : X ⟶ PF.obj),
        IsCocartesianArrow q PF ψ → IsCocartesianArrow p PE (ψ ≫ hArr)

variable (C) in
/-- `Cart(𝒦) ⊂ 𝒦^𝟚`: the cartesian fibrations and, as 0-arrows, the cartesian functors.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.14.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
def cart : Subcategory (Arrow C) :=
  Subcategory.ofGenerators {p | IsCartesianFibration p.hom}
    fun ⦃q p⦄ sq => IsCartesianFunctor p.hom q.hom sq.left sq.right

variable (C) in
/-- `coCart(𝒦) ⊂ 𝒦^𝟚`: the cocartesian fibrations and, as 0-arrows, the cocartesian functors.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.14.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
def cocart : Subcategory (Arrow C) :=
  Subcategory.ofGenerators {p | IsCocartesianFibration p.hom}
    fun ⦃q p⦄ sq => IsCocartesianFunctor p.hom q.hom sq.left sq.right

/-- `Cart(𝒦)/B ⊂ 𝒦/B`: the cartesian fibrations over `B` and the cartesian functors over `B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.14.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
def cartOver (B : C) : Subcategory (Over B) :=
  Subcategory.ofGenerators {p | IsCartesianFibration p.hom}
    fun ⦃q p⦄ f => IsCartesianFunctor p.hom q.hom f.left (𝟙 B)

/-- `coCart(𝒦)/B ⊂ 𝒦/B`: the cocartesian fibrations over `B` and the cocartesian functors over `B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.14.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
def cocartOver (B : C) : Subcategory (Over B) :=
  Subcategory.ofGenerators {p | IsCocartesianFibration p.hom}
    fun ⦃q p⦄ f => IsCocartesianFunctor p.hom q.hom f.left (𝟙 B)

variable (C) in
/-- `DiscCart(𝒦) ⊂ Cart(𝒦)`: the full subcategory on the discrete cartesian fibrations.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.15.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, Theorem 7.5.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
def discCart : Subcategory (Arrow C) :=
  Subcategory.ofGenerators {p | IsDiscreteCartesianFibration p.hom}
    fun ⦃q p⦄ sq => IsCartesianFunctor p.hom q.hom sq.left sq.right

variable (C) in
/-- `DiscCoCart(𝒦) ⊂ coCart(𝒦)`: the full subcategory on the discrete cocartesian fibrations.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.15.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, Theorem 7.5.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
def discCocart : Subcategory (Arrow C) :=
  Subcategory.ofGenerators {p | IsDiscreteCocartesianFibration p.hom}
    fun ⦃q p⦄ sq => IsCocartesianFunctor p.hom q.hom sq.left sq.right

/-- `DiscCart(𝒦)/B ⊂ Cart(𝒦)/B`: the full subcategory on the discrete cartesian fibrations over `B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.15.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, Theorem 7.5.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
def discCartOver (B : C) : Subcategory (Over B) :=
  Subcategory.ofGenerators {p | IsDiscreteCartesianFibration p.hom}
    fun ⦃q p⦄ f => IsCartesianFunctor p.hom q.hom f.left (𝟙 B)

/-- `DiscCoCart(𝒦)/B ⊂ coCart(𝒦)/B`: the full subcategory on the discrete cocartesian fibrations
over `B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 6.3.15.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, Theorem 7.5.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
def discCocartOver (B : C) : Subcategory (Over B) :=
  Subcategory.ofGenerators {p | IsDiscreteCocartesianFibration p.hom}
    fun ⦃q p⦄ f => IsCocartesianFunctor p.hom q.hom f.left (𝟙 B)

end CategoryTheory.InfinityCosmos
