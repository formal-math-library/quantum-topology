import Canon.AlgebraicTopology.Quasicategory.Cosmos.SubCosmos

section

universe v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite HomotopicalAlgebra
  InfinityCosmos

namespace SubCosmosSanity

/-- Characterisation: the generators between objects of `P` are morphisms of `ofGenerators P W`.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem ofGenerators_hom_of {D : Type*} [Category D] (P : Set D) (W : MorphismProperty D)
    {X Y : D} (f : X ⟶ Y) (hX : X ∈ P) (hY : Y ∈ P) (hf : W f) :
    (Subcategory.ofGenerators P W).hom f :=
  ⟨hX, hY, .of f hf⟩

/-- Characterisation: when `W` is closed under identities and composition, the morphisms of
`ofGenerators P W` are exactly the morphisms of `W` between objects of `P`.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem ofGenerators_hom_iff {D : Type*} [Category D] (P : Set D) (W : MorphismProperty D)
    (hW : W.IsMultiplicative) {X Y : D} (f : X ⟶ Y) :
    (Subcategory.ofGenerators P W).hom f ↔ X ∈ P ∧ Y ∈ P ∧ W f := by
  have := hW
  show X ∈ P ∧ Y ∈ P ∧ W.multiplicativeClosure f ↔ _
  rw [MorphismProperty.multiplicativeClosure_eq_self]

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

section Elements

variable {one : C} (hone : IsTerminal one)

/-- Characterisation at `X = 1`: a terminal element `t` of `A` receives exactly one 2-cell
`a ⇒ t` in `hA` from every element `a`.
Catalogue: ht-con-sub-cosmos-of-categories-with-a-terminal-element. -/
theorem terminal_unique_at_point {A : C} {t : one ⟶ A} (ht : IsTerminalElement hone t)
    (a : one ⟶ A) : Nonempty (Unique (hoHom a ⟶ hoHom t)) := by
  have e : hone.from one ≫ t = t := by rw [hone.hom_ext (hone.from one) (𝟙 one), Category.id_comp]
  obtain ⟨h⟩ := ht one a
  rw [e] at h
  exact ⟨h⟩

/-- Characterisation at `X = 1`: an initial element `i` of `A` admits exactly one 2-cell `i ⇒ a`
in `hA` to every element `a`.
Catalogue: ht-con-sub-cosmos-of-categories-with-an-initial-element. -/
theorem initial_unique_at_point {A : C} {i : one ⟶ A} (hi : IsInitialElement hone i)
    (a : one ⟶ A) : Nonempty (Unique (hoHom i ⟶ hoHom a)) := by
  have e : hone.from one ≫ i = i := by rw [hone.hom_ext (hone.from one) (𝟙 one), Category.id_comp]
  obtain ⟨h⟩ := hi one a
  rw [e] at h
  exact ⟨h⟩

/-- Characterisation: two terminal elements of `A` are isomorphic in `hA`.
Catalogue: ht-con-sub-cosmos-of-categories-with-a-terminal-element. -/
theorem terminal_nonempty_iso {A : C} {t t' : one ⟶ A} (ht : IsTerminalElement hone t)
    (ht' : IsTerminalElement hone t') : Nonempty (hoHom t ≅ hoHom t') := by
  obtain ⟨u⟩ := terminal_unique_at_point hone ht' t
  obtain ⟨u'⟩ := terminal_unique_at_point hone ht t'
  obtain ⟨e⟩ := terminal_unique_at_point hone ht t
  obtain ⟨e'⟩ := terminal_unique_at_point hone ht' t'
  exact ⟨⟨u.default, u'.default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Characterisation: two initial elements of `A` are isomorphic in `hA`.
Catalogue: ht-con-sub-cosmos-of-categories-with-an-initial-element. -/
theorem initial_nonempty_iso {A : C} {i i' : one ⟶ A} (hi : IsInitialElement hone i)
    (hi' : IsInitialElement hone i') : Nonempty (hoHom i ≅ hoHom i') := by
  obtain ⟨u⟩ := initial_unique_at_point hone hi i'
  obtain ⟨u'⟩ := initial_unique_at_point hone hi' i
  obtain ⟨e⟩ := initial_unique_at_point hone hi i
  obtain ⟨e'⟩ := initial_unique_at_point hone hi' i'
  exact ⟨⟨u.default, u'.default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- Characterisation: a 0-arrow `f` of `𝒦⊤` carries a terminal element of `A` to one isomorphic
in `hB` to any terminal element of `B`.
Catalogue: ht-con-sub-cosmos-of-categories-with-a-terminal-element. -/
theorem withTerminal_hom_iso {A B : C} {f : A ⟶ B} (hf : (withTerminal hone).hom f)
    {t : one ⟶ A} (ht : IsTerminalElement hone t) {t' : one ⟶ B}
    (ht' : IsTerminalElement hone t') : Nonempty (hoHom (t ≫ f) ≅ hoHom t') := by
  obtain ⟨-, -, h⟩ := hf
  exact terminal_nonempty_iso hone (h t ht) ht'

/-- Characterisation: a 0-arrow `f` of `𝒦⊥` carries an initial element of `A` to one isomorphic
in `hB` to any initial element of `B`.
Catalogue: ht-con-sub-cosmos-of-categories-with-an-initial-element. -/
theorem withInitial_hom_iso {A B : C} {f : A ⟶ B} (hf : (withInitial hone).hom f)
    {i : one ⟶ A} (hi : IsInitialElement hone i) {i' : one ⟶ B}
    (hi' : IsInitialElement hone i') : Nonempty (hoHom (i ≫ f) ≅ hoHom i') := by
  obtain ⟨-, -, h⟩ := hf
  exact initial_nonempty_iso hone (h i hi) hi'

/-- Degenerate: an ∞-category with no elements (e.g. the empty one) is not an object of `𝒦⊤`.
Catalogue: ht-con-sub-cosmos-of-categories-with-a-terminal-element. -/
theorem withTerminal_not_mem_of_isEmpty {A : C} (h : IsEmpty (one ⟶ A)) :
    A ∉ (withTerminal hone).obj := by
  rintro ⟨t, -⟩
  exact h.false t

/-- Degenerate: an ∞-category with no elements (e.g. the empty one) is not an object of `𝒦⊥`.
Catalogue: ht-con-sub-cosmos-of-categories-with-an-initial-element. -/
theorem withInitial_not_mem_of_isEmpty {A : C} (h : IsEmpty (one ⟶ A)) :
    A ∉ (withInitial hone).obj := by
  rintro ⟨i, -⟩
  exact h.false i

/-- Characterisation: in a pointed ∞-category every initial element is isomorphic in `hA` to every
terminal element.
Catalogue: ht-con-sub-cosmos-of-pointed-categories. -/
theorem pointed_initial_iso_terminal {A : C} (hA : A ∈ (pointed hone).obj) {i t : one ⟶ A}
    (hi : IsInitialElement hone i) (ht : IsTerminalElement hone t) :
    Nonempty (hoHom i ≅ hoHom t) := by
  obtain ⟨z, hzi, hzt⟩ := hA
  obtain ⟨e⟩ := initial_nonempty_iso hone hi hzi
  obtain ⟨e'⟩ := terminal_nonempty_iso hone hzt ht
  exact ⟨e ≪≫ e'⟩

/-- Characterisation: a pointed ∞-category is an object of both `𝒦⊤` and `𝒦⊥`.
Catalogue: ht-con-sub-cosmos-of-pointed-categories. -/
theorem pointed_obj_subset {A : C} (hA : A ∈ (pointed hone).obj) :
    A ∈ (withTerminal hone).obj ∧ A ∈ (withInitial hone).obj := by
  obtain ⟨z, hzi, hzt⟩ := hA
  exact ⟨⟨z, hzt⟩, ⟨z, hzi⟩⟩

/-- Characterisation: a 0-arrow `f` of `𝒦∗` carries a zero element of `A` to one isomorphic in `hB`
to any zero element of `B`.
Catalogue: ht-con-sub-cosmos-of-pointed-categories. -/
theorem pointed_hom_iso {A B : C} {f : A ⟶ B} (hf : (pointed hone).hom f) {z : one ⟶ A}
    (hz : IsZeroElement hone z) {z' : one ⟶ B} (hz' : IsZeroElement hone z') :
    Nonempty (hoHom (z ≫ f) ≅ hoHom z') := by
  obtain ⟨-, -, h⟩ := hf
  exact terminal_nonempty_iso hone (h z hz).2 hz'.2

end Elements

variable [CategoryWithFibrations C]

/-- Characterisation: a cocartesian functor carries cocartesian arrows to cocartesian arrows.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem isCocartesianFunctor_isCocartesianArrow {E B F A : C} {p : E ⟶ B} {q : F ⟶ A}
    {h : F ⟶ E} {k : A ⟶ B} (hc : IsCocartesianFunctor p q h k) (PF : ArrowObject F)
    (PE : ArrowObject E) (hArr : PF.obj ⟶ PE.obj) (hh : IsCotensorMap h PF PE hArr) {X : C}
    (ψ : X ⟶ PF.obj) (hψ : IsCocartesianArrow q PF ψ) : IsCocartesianArrow p PE (ψ ≫ hArr) :=
  hc.2.2.2 PF PE hArr hh X ψ hψ

/-- Agreement: the objects of both `Cart(𝒦)` and `coCart(𝒦)` are exactly the bifibrations.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem cart_cocart_obj_iff_isBifibration (p : Arrow C) :
    p ∈ (cart C).obj ∧ p ∈ (cocart C).obj ↔ IsBifibration p.hom :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Degenerate: an arrow that is not an isofibration is an object of none of `Cart(𝒦)`,
`coCart(𝒦)`, `Cart(𝒦)/B`, `coCart(𝒦)/B`.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem cart_cocart_notMem_of_not_fibration :
    (∀ p : Arrow C, ¬ Fibration p.hom → p ∉ (cart C).obj ∧ p ∉ (cocart C).obj) ∧
      ∀ (B : C) (p : Over B), ¬ Fibration p.hom →
        p ∉ (cartOver B).obj ∧ p ∉ (cocartOver B).obj :=
  ⟨fun _ h => ⟨fun hp => h hp.1, fun hp => h hp.1⟩,
    fun _ _ h => ⟨fun hp => h hp.1, fun hp => h hp.1⟩⟩

/-- Characterisation: if cartesian functors are closed under identities and composition, the
0-arrows of `Cart(𝒦)` are exactly the cartesian functors.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem cart_hom_iff (hW : MorphismProperty.IsMultiplicative
      (fun ⦃q p : Arrow C⦄ (sq : q ⟶ p) => IsCartesianFunctor p.hom q.hom sq.left sq.right))
    {q p : Arrow C} (sq : q ⟶ p) :
    (cart C).hom sq ↔ IsCartesianFunctor p.hom q.hom sq.left sq.right :=
  (ofGenerators_hom_iff (D := Arrow C) {p | IsCartesianFibration p.hom} _ hW sq).trans
    ⟨fun h => h.2.2, fun h => ⟨h.2.1, h.1, h⟩⟩

/-- Characterisation: if cocartesian functors are closed under identities and composition, the
0-arrows of `coCart(𝒦)` are exactly the cocartesian functors.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem cocart_hom_iff (hW : MorphismProperty.IsMultiplicative
      (fun ⦃q p : Arrow C⦄ (sq : q ⟶ p) => IsCocartesianFunctor p.hom q.hom sq.left sq.right))
    {q p : Arrow C} (sq : q ⟶ p) :
    (cocart C).hom sq ↔ IsCocartesianFunctor p.hom q.hom sq.left sq.right :=
  (ofGenerators_hom_iff (D := Arrow C) {p | IsCocartesianFibration p.hom} _ hW sq).trans
    ⟨fun h => h.2.2, fun h => ⟨h.2.1, h.1, h⟩⟩

/-- Characterisation: if cartesian functors over `B` are closed under identities and composition,
the 0-arrows of `Cart(𝒦)/B` are exactly the cartesian functors over `B`.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem cartOver_hom_iff (B : C) (hW : MorphismProperty.IsMultiplicative
      (fun ⦃q p : Over B⦄ (f : q ⟶ p) => IsCartesianFunctor p.hom q.hom f.left (𝟙 B)))
    {q p : Over B} (f : q ⟶ p) :
    (cartOver B).hom f ↔ IsCartesianFunctor p.hom q.hom f.left (𝟙 B) :=
  (ofGenerators_hom_iff (D := Over B) {p | IsCartesianFibration p.hom} _ hW f).trans
    ⟨fun h => h.2.2, fun h => ⟨h.2.1, h.1, h⟩⟩

/-- Characterisation: if cocartesian functors over `B` are closed under identities and
composition, the 0-arrows of `coCart(𝒦)/B` are exactly the cocartesian functors over `B`.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem cocartOver_hom_iff (B : C) (hW : MorphismProperty.IsMultiplicative
      (fun ⦃q p : Over B⦄ (f : q ⟶ p) => IsCocartesianFunctor p.hom q.hom f.left (𝟙 B)))
    {q p : Over B} (f : q ⟶ p) :
    (cocartOver B).hom f ↔ IsCocartesianFunctor p.hom q.hom f.left (𝟙 B) :=
  (ofGenerators_hom_iff (D := Over B) {p | IsCocartesianFibration p.hom} _ hW f).trans
    ⟨fun h => h.2.2, fun h => ⟨h.2.1, h.1, h⟩⟩

/-- Agreement with `cartesianFunctorSpace`: a map over `B` named by a vertex of
`Fun_B^cart(F, E)` is a 0-arrow of `Cart(𝒦)/B`.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem cartOver_hom_of_mem_cartesianFunctorSpace {E F B : C} (p : E ⟶ B) (q : F ⟶ B)
    (f : F ⟶ E) (w : f ≫ p = q)
    (h : homEquiv' F E f ∈ (cartesianFunctorSpace p q).obj (op ⦋0⦌)) :
    (cartOver B).hom (Over.homMk (U := Over.mk q) (V := Over.mk p) f w) := by
  unfold cartesianFunctorSpace at h
  have hc : IsCartesianFunctor p q f (𝟙 B) := by simpa using h.2 (𝟙 _)
  exact ⟨hc.2.1, hc.1, .of _ hc⟩

/-- Agreement of fixed and varying base: a cartesian functor over `B` is a 0-arrow of both
`Cart(𝒦)/B` and `Cart(𝒦)`.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem cart_hom_of_over {E F B : C} {p : E ⟶ B} {q : F ⟶ B} (f : F ⟶ E) (w : f ≫ p = q)
    (hc : IsCartesianFunctor p q f (𝟙 B)) :
    (cartOver B).hom (Over.homMk (U := Over.mk q) (V := Over.mk p) f w) ∧
      (cart C).hom (Arrow.homMk' (f := q) (g := p) f (𝟙 B) (by rw [Category.comp_id, w])) :=
  ⟨⟨hc.2.1, hc.1, .of _ hc⟩, ⟨hc.2.1, hc.1, .of _ hc⟩⟩

/-- Agreement of fixed and varying base: a cocartesian functor over `B` is a 0-arrow of both
`coCart(𝒦)/B` and `coCart(𝒦)`.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem cocart_hom_of_over {E F B : C} {p : E ⟶ B} {q : F ⟶ B} (f : F ⟶ E) (w : f ≫ p = q)
    (hc : IsCocartesianFunctor p q f (𝟙 B)) :
    (cocartOver B).hom (Over.homMk (U := Over.mk q) (V := Over.mk p) f w) ∧
      (cocart C).hom (Arrow.homMk' (f := q) (g := p) f (𝟙 B) (by rw [Category.comp_id, w])) :=
  ⟨⟨hc.2.1, hc.1, .of _ hc⟩, ⟨hc.2.1, hc.1, .of _ hc⟩⟩

/-- Factoring through `Cart(𝒦)`: objects of `DiscCart(𝒦)` are discrete isofibrations in
`Cart(𝒦)`, and its 0-arrows are 0-arrows of `Cart(𝒦)`.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
theorem discCart_sub :
    (∀ p ∈ (discCart C).obj, p ∈ (cart C).obj ∧ IsDiscreteFibration p.hom) ∧
      ∀ {q p : Arrow C} (sq : q ⟶ p), (discCart C).hom sq → (cart C).hom sq := by
  refine ⟨fun p hp => ⟨hp.1, hp.2⟩, ?_⟩
  rintro q p sq ⟨hq, hp, hc⟩
  exact ⟨hq.1, hp.1, hc⟩

/-- Fullness in `Cart(𝒦)`: a 0-arrow of `Cart(𝒦)` between discrete cartesian fibrations is a
0-arrow of `DiscCart(𝒦)`.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
theorem discCart_full {q p : Arrow C} (sq : q ⟶ p) (h : (cart C).hom sq)
    (hq : q ∈ (discCart C).obj) (hp : p ∈ (discCart C).obj) : (discCart C).hom sq :=
  ⟨hq, hp, h.2.2⟩

/-- Factoring through `coCart(𝒦)`: objects of `DiscCoCart(𝒦)` are discrete isofibrations in
`coCart(𝒦)`, and its 0-arrows are 0-arrows of `coCart(𝒦)`.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
theorem discCocart_sub :
    (∀ p ∈ (discCocart C).obj, p ∈ (cocart C).obj ∧ IsDiscreteFibration p.hom) ∧
      ∀ {q p : Arrow C} (sq : q ⟶ p), (discCocart C).hom sq → (cocart C).hom sq := by
  refine ⟨fun p hp => ⟨hp.1, hp.2⟩, ?_⟩
  rintro q p sq ⟨hq, hp, hc⟩
  exact ⟨hq.1, hp.1, hc⟩

/-- Fullness in `coCart(𝒦)`: a 0-arrow of `coCart(𝒦)` between discrete cocartesian fibrations is
a 0-arrow of `DiscCoCart(𝒦)`.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
theorem discCocart_full {q p : Arrow C} (sq : q ⟶ p) (h : (cocart C).hom sq)
    (hq : q ∈ (discCocart C).obj) (hp : p ∈ (discCocart C).obj) : (discCocart C).hom sq :=
  ⟨hq, hp, h.2.2⟩

/-- Factoring through `Cart(𝒦)/B`: objects of `DiscCart(𝒦)/B` are discrete isofibrations over `B`
in `Cart(𝒦)/B`, and its 0-arrows are 0-arrows of `Cart(𝒦)/B`.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
theorem discCartOver_sub (B : C) :
    (∀ p ∈ (discCartOver B).obj, p ∈ (cartOver B).obj ∧ IsDiscreteFibration p.hom) ∧
      ∀ {q p : Over B} (f : q ⟶ p), (discCartOver B).hom f → (cartOver B).hom f := by
  refine ⟨fun p hp => ⟨hp.1, hp.2⟩, ?_⟩
  rintro q p f ⟨hq, hp, hc⟩
  exact ⟨hq.1, hp.1, hc⟩

/-- Fullness in `Cart(𝒦)/B`: a 0-arrow of `Cart(𝒦)/B` between discrete cartesian fibrations is a
0-arrow of `DiscCart(𝒦)/B`.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
theorem discCartOver_full (B : C) {q p : Over B} (f : q ⟶ p) (h : (cartOver B).hom f)
    (hq : q ∈ (discCartOver B).obj) (hp : p ∈ (discCartOver B).obj) :
    (discCartOver B).hom f :=
  ⟨hq, hp, h.2.2⟩

/-- Factoring through `coCart(𝒦)/B`: objects of `DiscCoCart(𝒦)/B` are discrete isofibrations over
`B` in `coCart(𝒦)/B`, and its 0-arrows are 0-arrows of `coCart(𝒦)/B`.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
theorem discCocartOver_sub (B : C) :
    (∀ p ∈ (discCocartOver B).obj, p ∈ (cocartOver B).obj ∧ IsDiscreteFibration p.hom) ∧
      ∀ {q p : Over B} (f : q ⟶ p), (discCocartOver B).hom f → (cocartOver B).hom f := by
  refine ⟨fun p hp => ⟨hp.1, hp.2⟩, ?_⟩
  rintro q p f ⟨hq, hp, hc⟩
  exact ⟨hq.1, hp.1, hc⟩

/-- Fullness in `coCart(𝒦)/B`: a 0-arrow of `coCart(𝒦)/B` between discrete cocartesian fibrations
is a 0-arrow of `DiscCoCart(𝒦)/B`.
Catalogue: ht-con-cosmoi-disccart-disccocart-of-discrete-co-cartesian-fibratio. -/
theorem discCocartOver_full (B : C) {q p : Over B} (f : q ⟶ p) (h : (cocartOver B).hom f)
    (hq : q ∈ (discCocartOver B).obj) (hp : p ∈ (discCocartOver B).obj) :
    (discCocartOver B).hom f :=
  ⟨hq, hp, h.2.2⟩

/-- Non-instance: in `Type`, the map `Bool ⟶ Unit` is not a composite of isomorphisms, so it is not
a morphism of `ofGenerators univ (isomorphisms Type)`. A definition ignoring the generators (the
full subcategory on `P`) would contain it.
Catalogue: ht-con-cosmoi-cart-cocart-of-cartesian-cocartesian-fibrations-and-t. -/
theorem ofGenerators_isomorphisms_not_hom :
    ¬ (Subcategory.ofGenerators (Set.univ : Set (Type)) (MorphismProperty.isomorphisms Type)).hom
      (TypeCat.ofHom (fun _ : Bool => ())) := by
  rintro ⟨-, -, h⟩
  rw [MorphismProperty.multiplicativeClosure_eq_self] at h
  have := ((isIso_iff_bijective _).mp h).1 (a₁ := true) (a₂ := false) rfl
  exact Bool.noConfusion this

/-- Non-instance: in `sSet`, with `P` singling out the vertex `0` of `Δ[1]`, the constant map
`Δ[1] ⟶ Δ[1]` at the vertex `1` carries that element to the vertex `1`, so it is not a morphism of
`elementPreserving P`. A definition dropping the preservation clause (the full subcategory on
the objects admitting an element with `P`) would contain it.
Catalogue: ht-con-sub-cosmos-of-categories-with-a-terminal-element. -/
theorem elementPreserving_const_not_hom :
    ¬ (elementPreserving (C := SSet.{0}) (one := Δ[0])
        (fun _ t => HEq t (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0) :
          Δ[0] ⟶ Δ[1]))).hom
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[1] ⟶ Δ[1]) := by
  rintro ⟨-, -, h⟩
  have e := congrArg SSet.yonedaEquiv (eq_of_heq (h _ HEq.rfl))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at e
  exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective e) (by decide)

end SubCosmosSanity

end

namespace SubCosmosSanity

open CategoryTheory Limits Simplicial InfinityCosmos

/-- Non-instance, on `Δ[1]` in `sSet`: were the vertex `1` an initial element, it would admit
exactly one 2-cell `1 ⇒ 0`. A definition of initial elements in the terminal direction makes
the vertex `1` initial, and there is no 2-cell `1 ⇒ 0`.
Catalogue: ht-con-sub-cosmos-of-categories-with-an-initial-element. -/
theorem stdSimplex_one_isInitialElement_unique :
    IsInitialElement (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀
        (SSet.stdSimplex.map (SimplexCategory.δ 0) : Δ[0] ⟶ Δ[1]) →
      Nonempty (Unique (hoHom (C := SSet.{0})
          (SSet.stdSimplex.map (SimplexCategory.δ 0) : Δ[0] ⟶ Δ[1]) ⟶
        hoHom (C := SSet.{0}) (SSet.stdSimplex.map (SimplexCategory.δ 1) : Δ[0] ⟶ Δ[1]))) :=
  fun h => initial_unique_at_point _ h _

/-- Characterisation, on `Δ[1]` in `sSet`: a zero element at the vertex `1` is initial. A
definition of zero elements as terminal elements only makes the vertex `1` a zero element, and
it is not initial.
Catalogue: ht-con-sub-cosmos-of-pointed-categories. -/
theorem stdSimplex_one_isZeroElement_isInitialElement :
    IsZeroElement (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀
        (SSet.stdSimplex.map (SimplexCategory.δ 0) : Δ[0] ⟶ Δ[1]) →
      IsInitialElement (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀
        (SSet.stdSimplex.map (SimplexCategory.δ 0) : Δ[0] ⟶ Δ[1]) :=
  And.left

/-- Characterisation, on `Δ[1]` in `sSet`: if `Δ[1]` is pointed, some element is both initial and
terminal. A definition of `𝒦∗` by terminal elements only admits `Δ[1]`, which has no such
element.
Catalogue: ht-con-sub-cosmos-of-pointed-categories. -/
theorem stdSimplex_pointed_exists_zero :
    (Δ[1] : SSet.{0}) ∈ (pointed (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀).obj →
      ∃ z : Δ[0] ⟶ Δ[1], IsInitialElement (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀ z ∧
        IsTerminalElement (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀ z :=
  fun ⟨z, hz⟩ => ⟨z, hz⟩

/-- Non-instance, on `Δ[1]` in `sSet`: were the vertex `0` a terminal element, it would receive
exactly one 2-cell `1 ⇒ 0`. A definition of terminal elements in the initial direction makes
the vertex `0` terminal, and there is no 2-cell `1 ⇒ 0`.
Catalogue: ht-con-sub-cosmos-of-categories-with-a-terminal-element. -/
theorem stdSimplex_zero_isTerminalElement_unique :
    IsTerminalElement (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀
        (SSet.stdSimplex.map (SimplexCategory.δ 1) : Δ[0] ⟶ Δ[1]) →
      Nonempty (Unique (hoHom (C := SSet.{0})
          (SSet.stdSimplex.map (SimplexCategory.δ 0) : Δ[0] ⟶ Δ[1]) ⟶
        hoHom (C := SSet.{0}) (SSet.stdSimplex.map (SimplexCategory.δ 1) : Δ[0] ⟶ Δ[1]))) :=
  fun h => terminal_unique_at_point _ h _

/-- Characterisation, on `Δ[1]` in `sSet`: a 0-arrow of `𝒦⊤` carries the vertex `1`, if terminal,
to a terminal element. A definition of `𝒦⊤` by initial elements admits the constant map at `0`,
which carries the terminal vertex `1` to the vertex `0`, not terminal.
Catalogue: ht-con-sub-cosmos-of-categories-with-a-terminal-element. -/
theorem stdSimplex_withTerminal_hom_const :
    (withTerminal (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀).hom
        (SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ SSet.stdSimplex.map (SimplexCategory.δ 1) :
          Δ[1] ⟶ Δ[1]) →
      IsTerminalElement (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀
          (SSet.stdSimplex.map (SimplexCategory.δ 0) : Δ[0] ⟶ Δ[1]) →
        IsTerminalElement (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀
          ((SSet.stdSimplex.map (SimplexCategory.δ 0) : Δ[0] ⟶ Δ[1]) ≫
            SSet.stdSimplex.map (SimplexCategory.σ 0) ≫
              SSet.stdSimplex.map (SimplexCategory.δ 1)) :=
  fun h ht => h.2.2 _ ht

/-- Characterisation, on `Δ[1]` in `sSet`: a 0-arrow of `𝒦⊥` carries the vertex `0`, if initial,
to an initial element. A definition of `𝒦⊥` by terminal elements admits the constant map at `1`,
which carries the initial vertex `0` to the vertex `1`, not initial.
Catalogue: ht-con-sub-cosmos-of-categories-with-an-initial-element. -/
theorem stdSimplex_withInitial_hom_const :
    (withInitial (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀).hom
        (SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ SSet.stdSimplex.map (SimplexCategory.δ 0) :
          Δ[1] ⟶ Δ[1]) →
      IsInitialElement (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀
          (SSet.stdSimplex.map (SimplexCategory.δ 1) : Δ[0] ⟶ Δ[1]) →
        IsInitialElement (C := SSet.{0}) SSet.stdSimplex.isTerminalObj₀
          ((SSet.stdSimplex.map (SimplexCategory.δ 1) : Δ[0] ⟶ Δ[1]) ≫
            SSet.stdSimplex.map (SimplexCategory.σ 0) ≫
              SSet.stdSimplex.map (SimplexCategory.δ 0)) :=
  fun h hi => h.2.2 _ hi

end SubCosmosSanity
