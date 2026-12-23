import Canon.AlgebraicTopology.Quasicategory.Presentable.Adjointable
import Canon.AlgebraicTopology.Quasicategory.Presentable
import Canon.AlgebraicTopology.Quasicategory.Presentable.Localization
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Quasicategory.ExactFunctor

universe w u v u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

set_option quotPrecheck false in
local notation:10 a₁ " ⟶ᵇ " a₂ =>
  @Quiver.Hom SSet.QCat (Bicategory.toCategoryStruct (B := SSet.QCat)).toQuiver a₁ a₂

namespace SSet

/-- A presentable ∞-category is `κ`-*compactly generated* (`κ` regular) if it has a small set of
`κ`-compact objects of which every object is the colimit of a small `κ`-filtered diagram.
See more: Lurie, Higher Algebra, Notation 5.3.2.8.
Catalogue: ht-not-kappa-good-functors-and-the-category-pr-l-kappa. -/
def IsCardinalCompactlyGenerated (κ : Cardinal.{w}) (X : SSet.{u}) : Prop :=
  κ.IsRegular ∧ IsPresentable.{w} X ∧
    ∃ S : Set (X _⦋0⦌), Small.{w} S ∧ (∀ s ∈ S, IsCardinalCompact.{w} κ s) ∧ ∀ x : X _⦋0⦌,
      ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌),
        IsCardinalFiltered.{w} κ K ∧ (∀ k, p.app _ k ∈ S) ∧ IsColimitCocone c ∧ coconeApex c = x

/-- A functor is `κ`-*good* if it preserves small colimits and carries `κ`-compact objects to
`κ`-compact objects.
See more: Lurie, Higher Algebra, Notation 5.3.2.8.
Catalogue: ht-not-kappa-good-functors-and-the-category-pr-l-kappa. -/
def IsCardinalGood (κ : Cardinal.{w}) {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  PreservesSmallColimits.{w} F ∧
    ∀ x, IsCardinalCompact.{w} κ x → IsCardinalCompact.{w} κ (F.app _ x)

/-- The morphisms of `Pr^L_κ`: the `κ`-good functors.
See more: Lurie, Higher Algebra, Notation 5.3.2.8.
Catalogue: ht-not-kappa-good-functors-and-the-category-pr-l-kappa. -/
def PrLCardinal.morphisms (κ : Cardinal.{w}) :
    MorphismProperty (ObjectProperty.FullSubcategory (IsCardinalCompactlyGenerated.{w, u} κ)) :=
  fun _ _ f => IsCardinalGood κ f.hom

section Plumbing

/-- Identities and composites of `κ`-good functors are `κ`-good.
See more: Lurie, Higher Algebra, Notation 5.3.2.8.
Catalogue: ht-not-kappa-good-functors-and-the-category-pr-l-kappa. -/
instance PrLCardinal.instIsMultiplicative (κ : Cardinal.{w}) :
    (PrLCardinal.morphisms.{w, u} κ).IsMultiplicative where
  id_mem X := ⟨PrL.morphisms.{w}.id_mem ⟨X.obj, X.property.2.1⟩, fun _ h => h⟩
  comp_mem {X Y Z} f g hf hg :=
    ⟨PrL.morphisms.{w}.comp_mem (X := ⟨X.obj, X.property.2.1⟩) (Y := ⟨Y.obj, Y.property.2.1⟩)
      (Z := ⟨Z.obj, Z.property.2.1⟩) (ObjectProperty.homMk f.hom) (ObjectProperty.homMk g.hom)
      hf.1 hg.1, fun x hx => hg.2 _ (hf.2 x hx)⟩

end Plumbing

/-- `Pr^L_κ`: `κ`-compactly generated presentable ∞-categories and `κ`-good functors.
See more: Lurie, Higher Algebra, Notation 5.3.2.8.
Catalogue: ht-not-kappa-good-functors-and-the-category-pr-l-kappa. -/
abbrev PrLCardinal (κ : Cardinal.{w}) : Type (u + 1) :=
  WideSubcategory (PrLCardinal.morphisms.{w, u} κ)

/-- `C_{i₀} ⟶ ∏ C_i`, the inclusion with the other coordinates fixed at `x`.
See more: Lurie, Higher Algebra, §5.3.2, unnumbered, prose before Lemma 5.3.2.11.
Catalogue: ht-con-the-subcategory-prl-of-compactly-generated-categories. -/
def piInsertAt {ι : Type} [DecidableEq ι] (C : ι → SSet.{u}) [HasProduct C] (i₀ : ι)
    (x : ∀ i, C i _⦋0⦌) : C i₀ ⟶ ∏ᶜ C :=
  Pi.lift fun i => if h : i₀ = i then eqToHom (congrArg C h) else const (x i)

/-- A functor `∏ C_i ⟶ D` is a `κ`-good multimorphism: it preserves small colimits separately in
each variable, and carries families of `κ`-compact objects to `κ`-compact objects.
See more: Lurie, Higher Algebra, p. 901, prose.
See more: Lurie, Higher Algebra, §5.3.2, unnumbered, prose before Lemma 5.3.2.11.
Catalogue: ht-con-the-subcategory-prl-of-compactly-generated-categories. -/
def IsCardinalGoodMultifunctor (κ : Cardinal.{w}) {ι : Type} [DecidableEq ι] {C : ι → SSet.{u}}
    [HasProduct C] {D : SSet.{u}} (F : ∏ᶜ C ⟶ D) : Prop :=
  (∀ i₀ x, PreservesSmallColimits.{w} (piInsertAt C i₀ x ≫ F)) ∧
    ∀ x : ∀ i, C i _⦋0⦌, (∀ i, IsCardinalCompact.{w} κ (x i)) →
      IsCardinalCompact.{w} κ (yonedaEquiv (Pi.lift (fun i => const (X := Δ[0]) (x i)) ≫ F))

/-- A morphism of `Pr^L_κ^⊗` from `(C₁, …, C_m)` to `(D₁, …, D_n)` covering `α : ⟨m⟩ → ⟨n⟩`:
`κ`-good multimorphisms `∏_{α(i) = j} C_i → D_j`.
See more: Lurie, Higher Algebra, p. 901, prose.
See more: Lurie, Higher Algebra, §5.3.2, unnumbered, prose before Lemma 5.3.2.11.
Catalogue: ht-con-the-subcategory-prl-of-compactly-generated-categories. -/
structure PrLCardinalTensor.Hom (κ : Cardinal.{w}) {m n : ℕ} (X : Fin m → PrLCardinal.{w, u} κ)
    (Y : Fin n → PrLCardinal.{w, u} κ) where
  /-- The map `α : ⟨m⟩ → ⟨n⟩` of `Fin∗` covered. -/
  cover : FinPointed.of m ⟶ FinPointed.of n
  /-- The components `∏_{α(i) = j} C_i → D_j`. -/
  functor (j : Fin n) :
    (∏ᶜ fun i : {i : Fin m // cover.hom.toFun (some i) = some j} => (X i).obj.obj) ⟶ (Y j).obj.obj
  isCardinalGood (j : Fin n) : IsCardinalGoodMultifunctor κ (functor j)

/-- `Fun_{N(Fin∗)}(C^⊗, D^⊗)`, the fibre of `q ∘ - : Fun(C^⊗, D^⊗) ⟶ Fun(C^⊗, N(Fin∗))`
over `p`.
See more: Groth, A short course on ∞-categories, p. 69, unnumbered (before Theorem 5.38).
Catalogue: ht-not-notation-funl-c-d. -/
abbrev funOverFinPointed {O C : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (q : C ⟶ finPointedNerve.{u}) : SSet.{u} :=
  pullback ((ihom O).map q) (const (X := Δ[0]) (diagramVertex p))

/-- `Fun^{L,⊗}(C, D)`: the full sub-∞-category of `Fun_{N(Fin∗)}(C^⊗, D^⊗)` on the symmetric
monoidal functors whose underlying functor preserves small colimits.
See more: Groth, A short course on ∞-categories, p. 69, unnumbered (before Theorem 5.38).
Catalogue: ht-not-notation-funl-c-d. -/
def funLTensor {O C : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) (q : C ⟶ finPointedNerve.{u}) :
    (funOverFinPointed p q).Subcomplex :=
  fullSubcomplex _ fun F =>
    ∃ h : homOfVertex
        ((pullback.fst _ _ : funOverFinPointed p q ⟶ (ihom O).obj C).app _ F) ≫ q = p,
    IsSymmetricMonoidalFunctor p q
      (homOfVertex ((pullback.fst _ _ : funOverFinPointed p q ⟶ _).app _ F)) ∧
      PreservesSmallColimits.{w} ((Over.pullback (const (X := (Δ[0] : SSet.{u}))
        (finStarVertex.{u} 1))).map (Over.homMk _ h : Over.mk p ⟶ Over.mk q)).left

/-- A symmetric monoidal ∞-category `p : C^⊗ ⟶ N(Fin∗)` is *presentable and closed*: its
underlying ∞-category is presentable and `- ⊗ y` is a left adjoint for every object `y`.
See more: Groth, A short course on ∞-categories, p. 68, unnumbered (before Proposition 5.32).
Catalogue: ht-def-the-category-prl-smon-of-presentable-symmetric-monoidal-clos. -/
def IsPresentableSymmetricMonoidalClosed {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) : Prop :=
  IsSymmetricMonoidalInfinityCategory p ∧ IsPresentable.{w} (underlyingCategory p) ∧
    ∃ T : TensorFunctor p, ∀ y, IsLeftAdjointMap (lift (𝟙 _) (const y) ≫ T.tensor)

/-- The morphisms of `Pr^{L,smon}`: symmetric monoidal functors with colimit-preserving
underlying functor.
See more: Groth, A short course on ∞-categories, p. 68, unnumbered (before Proposition 5.32).
Catalogue: ht-def-the-category-prl-smon-of-presentable-symmetric-monoidal-clos. -/
def PrLSmon.morphisms : MorphismProperty (ObjectProperty.FullSubcategory
    fun X : Over finPointedNerve.{u} => IsPresentableSymmetricMonoidalClosed.{w} X.hom) :=
  fun X Y F => IsSymmetricMonoidalFunctor X.obj.hom Y.obj.hom F.hom.left ∧
    PreservesSmallColimits.{w}
      ((Over.pullback (const (X := (Δ[0] : SSet.{u})) (finStarVertex.{u} 1))).map F.hom).left

section Plumbing

/-- Identities and composites of morphisms of `Pr^{L,smon}` are morphisms of `Pr^{L,smon}`.
See more: Groth, A short course on ∞-categories, p. 68, unnumbered (before Proposition 5.32).
Catalogue: ht-def-the-category-prl-smon-of-presentable-symmetric-monoidal-clos. -/
instance PrLSmon.instIsMultiplicative : PrLSmon.morphisms.{w, u}.IsMultiplicative where
  id_mem X := ⟨⟨Category.id_comp _, fun _ _ h => h⟩, by
    show PreservesSmallColimits.{w} ((Over.pullback _).map (𝟙 X.obj)).left
    rw [CategoryTheory.Functor.map_id]
    exact PrL.morphisms.{w}.id_mem ⟨_, X.property.2.1⟩⟩
  comp_mem {X Y Z} f g hf hg := ⟨⟨Over.w (f ≫ g).hom, fun e _ he => hg.1.2 _ trivial
    (hf.1.2 e trivial he)⟩, by
    show PreservesSmallColimits.{w} ((Over.pullback _).map (f.hom ≫ g.hom)).left
    rw [CategoryTheory.Functor.map_comp, Over.comp_left]
    exact PrL.morphisms.{w}.comp_mem (X := ⟨_, X.property.2.1⟩) (Y := ⟨_, Y.property.2.1⟩)
      (Z := ⟨_, Z.property.2.1⟩) (ObjectProperty.homMk ((Over.pullback _).map f.hom).left)
      (ObjectProperty.homMk ((Over.pullback _).map g.hom).left) hf.2 hg.2⟩

end Plumbing

/-- `Pr^{L,smon}`: the wide subcategory determined by `PrLSmon.morphisms`, whose morphisms are
functors preserving small colimits.
See more: Groth, A short course on ∞-categories, p. 68, unnumbered (before Proposition 5.32).
Catalogue: ht-def-the-category-prl-smon-of-presentable-symmetric-monoidal-clos. -/
abbrev PrLSmon : Type (u + 1) := WideSubcategory PrLSmon.morphisms.{w, u}

/-- `Pr^{L,smon}_St`: the full subcategory of `Pr^{L,smon}` on those with stable underlying
∞-category.
See more: Groth, A short course on ∞-categories, p. 69, unnumbered (before Proposition 5.35).
Catalogue: ht-def-the-category-prl-smonst-of-stable-presentable-symmetric-mono. -/
abbrev PrLSmonSt : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : PrLSmon.{w, u} =>
    IsStableCategory (underlyingCategory X.obj.obj.hom)

/-- The space of fillers `Δ³ ⟶ C` of the square `τ₁ ∪ τ₂` (faces `{0,1,3}`, `{0,2,3}`).
See more: Gepner–Meier, On equivariant topological modular forms, pp. 11–12, prose (recalled).
Catalogue: ht-def-factorization-system. -/
abbrev fillerSpace (C : SSet.{u}) (τ₁ τ₂ : C _⦋2⦌) : SSet.{u} :=
  pullback (lift ((pre (stdSimplex.δ 2)).app C) ((pre (stdSimplex.δ 1)).app C))
    (lift (const (X := Δ[0]) (diagramVertex (yonedaEquiv.symm τ₁)))
      (const (diagramVertex (yonedaEquiv.symm τ₂))))

/-- `f` is *left orthogonal* to `g`: every square with `f` on the left and `g` on the right has a
contractible space of diagonal fillers.
See more: Gepner–Meier, On equivariant topological modular forms, pp. 11–12, prose (recalled).
Catalogue: ht-def-factorization-system. -/
def IsOrthogonal (C : SSet.{u}) (f g : C _⦋1⦌) : Prop :=
  ∀ τ₁ τ₂ : C _⦋2⦌, C.δ 2 τ₁ = f → C.δ 0 τ₂ = g → C.δ 1 τ₁ = C.δ 1 τ₂ →
    trivialFibrations (toUnit (fillerSpace C τ₁ τ₂))

/-- The class of an edge `f : x ⟶ y` as an object of the arrow category of `hC`.
See more: Gepner–Meier, On equivariant topological modular forms, pp. 11–12, prose (recalled).
Catalogue: ht-def-factorization-system. -/
abbrev hoArrow {C : SSet.{u}} (f : C _⦋1⦌) : Arrow (hoFunctor.obj C) :=
  Arrow.mk (Truncated.HomotopyCategory.homMk (Edge.mk' f).toTruncated)

/-- A *factorization system* `(L, R)` on an ∞-category: `L` and `R` are classes of morphisms
(replete: closed under isomorphism in the arrow category of `hC`), `L ⊥ R`, and every morphism
factors as a morphism of `L` followed by one of `R`.
See more: Gepner–Meier, On equivariant topological modular forms, pp. 11–12, prose (recalled).
Catalogue: ht-def-factorization-system. -/
structure IsFactorizationSystem (C : SSet.{u}) (L R : C _⦋1⦌ → Prop) : Prop where
  quasicategory : C.Quasicategory
  replete_left ⦃f f' : C _⦋1⦌⦄ : Nonempty (hoArrow f ≅ hoArrow f') → L f → L f'
  replete_right ⦃f f' : C _⦋1⦌⦄ : Nonempty (hoArrow f ≅ hoArrow f') → R f → R f'
  orthogonal ⦃f g⦄ : L f → R g → IsOrthogonal C f g
  factor (h : C _⦋1⦌) : ∃ τ : C _⦋2⦌, C.δ 1 τ = h ∧ L (C.δ 2 τ) ∧ R (C.δ 0 τ)

/-- `e : P ⟶ X` is a product projection: `P ≃ X × S` with `e` the first projection.
See more: Gepner–Meier, On equivariant topological modular forms, p. 40, prose (end of App. A).
Catalogue: ht-def-x-indexed-slice-category-c-x. -/
def IsProductProjection {C : SSet.{u}} {P X : C _⦋0⦌} (e : Edge P X) : Prop :=
  ∃ (S t : C _⦋0⦌) (e' : Edge P S) (a : Edge X t) (b : Edge S t) (h : Edge P t)
    (τ₁ : Edge.CompStruct e' b h) (τ₂ : Edge.CompStruct e a h),
    IsHomTerminal C t ∧ IsPullbackSquare τ₁ τ₂

/-- `C[X]`: the full sub-∞-category of `C/X` on the projections `X × S ⟶ X`, the image of `μ_X`.
See more: Gepner–Meier, On equivariant topological modular forms, p. 40, prose (end of App. A).
Catalogue: ht-def-x-indexed-slice-category-c-x. -/
def indexedSlice (C : SSet.{u}) (X : C _⦋0⦌) : (fiber (evalArrow C 1) X).Subcomplex :=
  fullSubcomplex _ fun v => ∃ (P : C _⦋0⦌) (e : Edge P X),
    e.edge = yonedaEquiv (homOfVertex
      ((pullback.fst _ _ : fiber (evalArrow C 1) X ⟶ (ihom Δ[1]).obj C).app _ v)) ∧
    IsProductProjection e

namespace QCat

/-- A reflective localization `γ : C ⟶ D` is *monoidal* if the tensor product `f ⊗ g` of two
local equivalences is a local equivalence. The monoidal structure is an arbitrary
`MonoidalCategory` instance on the homotopy category `hC`. It is not required to be induced by a
monoidal ∞-structure on `C`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.21.
Catalogue: ht-def-monoidal-localization. -/
def IsMonoidalLocalization {C D : QCat.{u}} (γ : C ⟶ D) [MonoidalCategory (hoFunctor.obj C.obj)] :
    Prop :=
  IsReflectiveLocalization γ ∧ ∀ ⦃X₁ X₂ Y₁ Y₂⦄ (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂),
    localEquivalences γ f → localEquivalences γ g → localEquivalences γ (f ⊗ₘ g)

/-- An object of `Loc(Cat∞)`: a functor `g : B ⟶ C` with a right adjoint `j`, `g ∘ j ≃ id`.
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
§5.4, unnumbered, prose.
Catalogue: ht-def-loc-cat-categories-equipped-with-a-localization. -/
structure LocCat.Obj where
  /-- `B`. -/
  src : QCat.{u}
  /-- `C`. -/
  tgt : QCat.{u}
  /-- `g : B ⟶ C`. -/
  loc : src ⟶ᵇ tgt
  isReflectiveLocalization : IsReflectiveLocalization loc

/-- A morphism of `Loc(Cat∞)`: a square `g' ∘ b ≃ c ∘ g` commuting with the right adjoints (its
mate `b ∘ j ⟶ j' ∘ c` is invertible).
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
§5.4, unnumbered, prose.
Catalogue: ht-def-loc-cat-categories-equipped-with-a-localization. -/
structure LocCat.Hom (X Y : LocCat.Obj.{u}) where
  /-- `b : B ⟶ B'`. -/
  top : X.src ⟶ᵇ Y.src
  /-- `c : C ⟶ C'`. -/
  bot : X.tgt ⟶ᵇ Y.tgt
  /-- The square. -/
  comm : (X.loc ≫ bot : X.src ⟶ᵇ Y.tgt) ≅ (top ≫ Y.loc : X.src ⟶ᵇ Y.tgt)
  isRightAdjointable : Bicategory.IsRightAdjointableSquare comm

/-- An object of `Loc(Cat^ex∞)`: a localization `g : B ⟶ C` of stable ∞-categories (`g`, a left
adjoint between stable ∞-categories, is exact).
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
§5.4, unnumbered, prose.
Catalogue: ht-def-loc-cat-categories-equipped-with-a-localization. -/
structure LocCatEx.Obj extends LocCat.Obj.{u} where
  isStableCategory_src : IsStableCategory src.obj
  isStableCategory_tgt : IsStableCategory tgt.obj

/-- A morphism of `Loc(Cat^ex∞)`: a morphism of `Loc(Cat∞)` between the underlying
localizations whose components `b : B ⟶ B'` and `c : C ⟶ C'` are exact (a square of
`Fun(Δ¹, Cat^ex∞)`); between stable ∞-categories right exact is exact (HA 1.1.4.1).
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
§5.4, unnumbered, prose.
Catalogue: ht-def-loc-cat-categories-equipped-with-a-localization. -/
structure LocCatEx.Hom (X Y : LocCatEx.Obj.{u}) extends LocCat.Hom X.toObj Y.toObj where
  isRightExact_top : IsRightExact (top : X.src ⟶ Y.src).hom
  isRightExact_bot : IsRightExact (bot : X.tgt ⟶ Y.tgt).hom

/-- An object of `Loc(Cat^perf∞)`: a localization of stable idempotent complete ∞-categories.
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
§5.4, unnumbered, prose.
Catalogue: ht-def-loc-cat-categories-equipped-with-a-localization. -/
structure LocCatPerf.Obj extends toExObj : LocCatEx.Obj.{u} where
  isIdempotentComplete_src : IsIdempotentComplete src.obj
  isIdempotentComplete_tgt : IsIdempotentComplete tgt.obj

/-- A morphism of `Loc(Cat^perf∞)`: a morphism of `Loc(Cat^ex∞)` between the underlying
localizations, i.e. a morphism of `Loc(Cat∞)` with exact components `b` and `c`.
See more: Blumberg–Gepner–Tabuada, A universal characterization of higher algebraic K-theory,
§5.4, unnumbered, prose.
Catalogue: ht-def-loc-cat-categories-equipped-with-a-localization. -/
abbrev LocCatPerf.Hom (X Y : LocCatPerf.Obj.{u}) :=
  LocCatEx.Hom X.toExObj Y.toExObj

end QCat

end SSet

namespace CategoryTheory.Enriched

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] {C : Type u₁} [EnrichedCategory V C]
  {D : Type u₂} [EnrichedCategory V D]

/-- A `V`-functor between tensored `V`-cocomplete categories is *right exact* if its underlying
functor preserves colimits and it preserves tensors `v ⊙ m`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.1.
Catalogue: ht-def-right-exact-functor-3. -/
def IsRightExact (F : EnrichedFunctor V C D) : Prop :=
  PreservesColimits F.forget ∧ ∀ (v : V) (m t : C) (e : v ⟶ (m ⟶[V] t)),
    IsTensor v m t e → IsTensor v (F.obj m) (F.obj t) (e ≫ F.map m t)

end CategoryTheory.Enriched
