import Canon.AlgebraicTopology.Quasicategory.Localization
import Canon.CategoryTheory.InfinityOne.Cat
import Canon.AlgebraicTopology.Quasicategory.Fundamental
import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.AlgebraicTopology.KTheory.Waldhausen.Theory
import Canon.CategoryTheory.InfinityTwo.Functor
/-!
# Fibration categories

Classes of fibrations in an ∞-category, fibration categories with their fibrant objects, left and
right exact functors between them, and the structures that slices inherit.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {X Y : SSet.{u}}

/-- A vertex `x` is *fibrant* with respect to a set `F` of edges and a vertex `e`: some edge
`x ⟶ e` lies in `F`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.4.6.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.1.
Catalogue: ht-def-class-of-fibrations. -/
def IsFibrantVertex (F : Set (X _⦋1⦌)) (e x : X _⦋0⦌) : Prop :=
  ∃ t : Edge x e, t.edge ∈ F

/-- A *class of fibrations* `F` in an ∞-category `X` with final object `e`: `F` contains the
identities and is closed under composition; for `f : x ⟶ y` in `F` and `v : y' ⟶ y`, with `x`, `y`,
`y'` fibrant, a pull-back `y' ×_y x` exists, and in every Cartesian square over `f` and `v` the map
`f' : x' ⟶ y'` lies in `F`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.4.6.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.1.
Catalogue: ht-def-class-of-fibrations. -/
structure IsClassOfFibrations (e : X _⦋0⦌) (F : Set (X _⦋1⦌)) : Prop where
  /-- `X` is an ∞-category -/
  quasicategory : Quasicategory X
  /-- `e` is a final object -/
  isHomTerminal : IsHomTerminal X e
  /-- `F` contains the identities -/
  id_mem (x : X _⦋0⦌) : (Edge.id x).edge ∈ F
  /-- `F` is closed under composition -/
  comp_mem ⦃x y z : X _⦋0⦌⦄ ⦃f : Edge x y⦄ ⦃g : Edge y z⦄ ⦃h : Edge x z⦄ :
    Nonempty (Edge.CompStruct f g h) → f.edge ∈ F → g.edge ∈ F → h.edge ∈ F
  /-- pull-backs of fibrations between fibrant objects along maps of fibrant objects exist -/
  exists_isPullbackSquare ⦃x y y' : X _⦋0⦌⦄ (f : Edge x y) (v : Edge y' y) : f.edge ∈ F →
    IsFibrantVertex F e x → IsFibrantVertex F e y → IsFibrantVertex F e y' →
    ∃ (x' : X _⦋0⦌) (f' : Edge x' y') (u : Edge x' x) (h : Edge x' y)
      (τ₁ : Edge.CompStruct f' v h) (τ₂ : Edge.CompStruct u f h), IsPullbackSquare τ₁ τ₂
  /-- such pull-backs are fibrations -/
  mem_of_isPullbackSquare ⦃x' x y' y : X _⦋0⦌⦄ ⦃f' : Edge x' y'⦄ ⦃v : Edge y' y⦄
    ⦃u : Edge x' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x' y⦄ (τ₁ : Edge.CompStruct f' v h)
    (τ₂ : Edge.CompStruct u f h) : IsPullbackSquare τ₁ τ₂ → f.edge ∈ F →
    IsFibrantVertex F e x → IsFibrantVertex F e y → IsFibrantVertex F e y' → f'.edge ∈ F

/-- The data `(e, W, Fib)` of weak equivalences and fibrations on `X`: the final object `e`, and the
weak equivalences and the fibrations as sets of edges.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.4.12.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.2 (fibrant: after Definition A.1); Rădulescu-Banu, Cofibrations in
homotopy theory, arXiv:math/0610009.
Catalogue: ht-def-fibration-category. -/
structure FibrationData (X : SSet.{u}) where
  /-- the final object `e` -/
  final : X _⦋0⦌
  /-- the weak equivalences `W` -/
  weakEquivalences : Set (X _⦋1⦌)
  /-- the fibrations `Fib` -/
  fibrations : Set (X _⦋1⦌)

namespace FibrationData

/-- `x` is fibrant: some edge `x ⟶ e` is a fibration.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.4.12.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.2 (fibrant: after Definition A.1); Rădulescu-Banu, Cofibrations in
homotopy theory, arXiv:math/0610009.
Catalogue: ht-def-fibration-category. -/
abbrev IsFibrant (S : FibrationData X) (x : X _⦋0⦌) : Prop :=
  IsFibrantVertex S.fibrations S.final x

/-- `(X, W, Fib)` is an *∞-category with weak equivalences and fibrations*: `Fib` is a class of
fibrations for the final object `e`; `W` contains the identities and has the 2-out-of-3 property; a
pull-back of a trivial fibration `p : x ⟶ y` between fibrant objects along `v : y' ⟶ y`, `y'`
fibrant, is a weak equivalence; every `f : x ⟶ y` with `y` fibrant is `p ∘ w`, `w ∈ W`, `p ∈ Fib`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.4.12.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.2 (fibrant: after Definition A.1); Rădulescu-Banu, Cofibrations in
homotopy theory, arXiv:math/0610009.
Catalogue: ht-def-fibration-category. -/
structure IsFibrationCategory (S : FibrationData X) : Prop
    extends IsClassOfFibrations S.final S.fibrations where
  /-- `W` contains the identities -/
  id_mem_weakEquivalences (x : X _⦋0⦌) : (Edge.id x).edge ∈ S.weakEquivalences
  /-- `W` has the 2-out-of-3 property -/
  twoOutOfThree ⦃x y z : X _⦋0⦌⦄ ⦃f : Edge x y⦄ ⦃g : Edge y z⦄ ⦃h : Edge x z⦄ :
    Nonempty (Edge.CompStruct f g h) →
      (f.edge ∈ S.weakEquivalences → g.edge ∈ S.weakEquivalences → h.edge ∈ S.weakEquivalences) ∧
      (f.edge ∈ S.weakEquivalences → h.edge ∈ S.weakEquivalences → g.edge ∈ S.weakEquivalences) ∧
      (g.edge ∈ S.weakEquivalences → h.edge ∈ S.weakEquivalences → f.edge ∈ S.weakEquivalences)
  /-- pull-backs of trivial fibrations between fibrant objects are weak equivalences -/
  weakEquivalences_of_isPullbackSquare ⦃x' x y' y : X _⦋0⦌⦄ ⦃f' : Edge x' y'⦄ ⦃v : Edge y' y⦄
    ⦃u : Edge x' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x' y⦄ (τ₁ : Edge.CompStruct f' v h)
    (τ₂ : Edge.CompStruct u f h) : IsPullbackSquare τ₁ τ₂ → f.edge ∈ S.fibrations →
    f.edge ∈ S.weakEquivalences → S.IsFibrant x → S.IsFibrant y → S.IsFibrant y' →
    f'.edge ∈ S.weakEquivalences
  /-- a map with fibrant codomain is a weak equivalence followed by a fibration -/
  factorization ⦃x y : X _⦋0⦌⦄ (f : Edge x y) : S.IsFibrant y →
    ∃ (x' : X _⦋0⦌) (w : Edge x x') (p : Edge x' y), w.edge ∈ S.weakEquivalences ∧
      p.edge ∈ S.fibrations ∧ Nonempty (Edge.CompStruct w p f)

/-- `F : X ⟶ Y` is *left exact*: it sends the final object to a final object, fibrations and trivial
fibrations between fibrant objects to such maps, and Cartesian squares along a fibration `p : x ⟶ y`
with `y`, `y'` fibrant to Cartesian squares.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.5.2.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.7.
Catalogue: ht-def-left-exact-functor. -/
structure IsLeftExact (S : FibrationData X) (T : FibrationData Y) (F : X ⟶ Y) : Prop where
  /-- `F` preserves final objects -/
  isHomTerminal_map : IsHomTerminal Y (F.app _ S.final)
  /-- `F` preserves fibrations between fibrant objects -/
  map_mem_fibrations ⦃x y : X _⦋0⦌⦄ (p : Edge x y) : S.IsFibrant x → S.IsFibrant y →
    p.edge ∈ S.fibrations → F.app _ p.edge ∈ T.fibrations
  /-- `F` preserves trivial fibrations between fibrant objects -/
  map_mem_weakEquivalences ⦃x y : X _⦋0⦌⦄ (p : Edge x y) : S.IsFibrant x → S.IsFibrant y →
    p.edge ∈ S.fibrations → p.edge ∈ S.weakEquivalences → F.app _ p.edge ∈ T.weakEquivalences
  /-- `F` preserves pull-backs of fibrations along maps of fibrant objects -/
  isPullbackSquare_map ⦃x' x y' y : X _⦋0⦌⦄ ⦃f' : Edge x' y'⦄ ⦃v : Edge y' y⦄
    ⦃u : Edge x' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x' y⦄ (τ₁ : Edge.CompStruct f' v h)
    (τ₂ : Edge.CompStruct u f h) : IsPullbackSquare τ₁ τ₂ → f.edge ∈ S.fibrations →
    S.IsFibrant y → S.IsFibrant y' → IsPullbackSquare (τ₁.map F) (τ₂.map F)

/-- `F : X ⟶ Y` is *right exact* for weak equivalences and cofibrations on `X`, `Y`, given as
fibration data `S`, `T` on `X.op`, `Y.op`: `F^op` is left exact.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.5.2.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.7 (applied to the opposite functor); Nguyen–Uemura, ∞-type theories,
arXiv:2205.00798.
Catalogue: ht-def-right-exact-functor. -/
def IsRightExact (S : FibrationData X.op) (T : FibrationData Y.op) (F : X ⟶ Y) : Prop :=
  S.IsLeftExact T (opFunctor.map F)

/-- `C^f`: the full simplicial subset of `X` on the fibrant vertices.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.5.1.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Appendix A, paragraph before Definition A.8; Rădulescu-Banu, Cofibrations in
homotopy theory, arXiv:math/0610009.
Catalogue: ht-con-fibrant-objects-subcategory-and-its-comparison-with-the-loca. -/
def fibrantSubcomplex (S : FibrationData X) : X.Subcomplex :=
  fullSubcomplex X S.IsFibrant

/-- `C^f` with its induced structure: final object `e` (fibrant by `he`), and weak equivalences
and fibrations the edges of `C^f` that are weak equivalences, resp. fibrations, of `X`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.5.1.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Appendix A, paragraph before Definition A.8; Rădulescu-Banu, Cofibrations in
homotopy theory, arXiv:math/0610009.
Catalogue: ht-con-fibrant-objects-subcategory-and-its-comparison-with-the-loca. -/
def fibrantObjects (S : FibrationData X) (he : S.IsFibrant S.final) :
    FibrationData S.fibrantSubcomplex.toSSet where
  final := ⟨S.final, by
    intro i
    rw [Subsingleton.elim i (𝟙 _), op_id, ConcreteCategory.congr_hom (X.map_id _) S.final]
    exact he⟩
  weakEquivalences := {σ | S.fibrantSubcomplex.ι.app _ σ ∈ S.weakEquivalences}
  fibrations := {σ | S.fibrantSubcomplex.ι.app _ σ ∈ S.fibrations}

/-- `ī : L(C^f) ⟶ L(C)` is the comparison: `γ^f` and `γ` are localisations of `C^f` and `X` at
their weak equivalences, and `γ^f ≫ ī ≅ ι ≫ γ` in the homotopy 2-category.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.5.1.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Appendix A, paragraph before Definition A.8; Rădulescu-Banu, Cofibrations in
homotopy theory, arXiv:math/0610009.
Catalogue: ht-con-fibrant-objects-subcategory-and-its-comparison-with-the-loca. -/
def IsFibrantLocalizationComparison (S : FibrationData X) [hX : Quasicategory X]
    [hf : Quasicategory S.fibrantSubcomplex.toSSet] {Lf L : QCat.{u}}
    (γf : (⟨S.fibrantSubcomplex.toSSet, hf⟩ : QCat.{u}) ⟶ Lf) (γ : (⟨X, hX⟩ : QCat.{u}) ⟶ L)
    (ι : Lf ⟶ L) : Prop :=
  QCat.IsLocalization γf {σ | S.fibrantSubcomplex.ι.app _ σ ∈ S.weakEquivalences} ∧
    QCat.IsLocalization γ S.weakEquivalences ∧
    Nonempty (@Iso _ (Bicategory.homCategory _ L) (γf ≫ ι)
      (ObjectProperty.homMk S.fibrantSubcomplex.ι ≫ γ))

end FibrationData

/-- The class of edges of the slice `X/x` induced by a set `S` of edges of `X`: an edge
`g : Δ¹ ⋆ Δ⁰ ⟶ X` of `X/x` lies in it iff its image `Δ¹ ⟶ Δ¹ ⋆ Δ⁰ ⟶ X` under the projection
`X/x ⟶ X` lies in `S`; for `S = W`, `Fib` these are the weak equivalences and fibrations of `X/x`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.6.12.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, §1.7, Proposition
1.7.1.
Catalogue: ht-con-fibration-category-structure-on-a-slice-over-a-fibrant-objec. -/
def sliceEdges (x : X _⦋0⦌) (S : Set (X _⦋1⦌)) :
    Set ((slice (yonedaEquiv.symm x : Δ[0] ⟶ X)) _⦋1⦌) :=
  {g | yonedaEquiv ((joinInl Δ[1]).app Δ[0] ≫ (g.1 : join.obj (Δ[1], Δ[0]) ⟶ X)) ∈ S}

/-- The final object `1_x` of the slice `X/x`: the constant map `Δ⁰ ⋆ Δ⁰ ⟶ Δ⁰ ⟶ X` at `x` (the
identity of `x`), a cone over `x` since `Δ⁰` is terminal.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.6.12.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, §1.7, Proposition
1.7.1.
Catalogue: ht-con-fibration-category-structure-on-a-slice-over-a-fibrant-objec. -/
noncomputable def sliceFinal (x : X _⦋0⦌) : (slice (yonedaEquiv.symm x : Δ[0] ⟶ X)) _⦋0⦌ :=
  ⟨(stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm x : join.obj (Δ[0], Δ[0]) ⟶ X), by
    change _ ≫ _ = _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ yonedaEquiv.symm x)
      (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 Δ[0]))).trans (Category.id_comp _))⟩

/-- The structure induced on the slice `X/x` by `S`: final object `1_x`, and weak equivalences and
fibrations the edges of `X/x` whose projection to `X` is a weak equivalence, resp. a fibration.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.6.12.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, §1.7, Proposition
1.7.1.
Catalogue: ht-con-fibration-category-structure-on-a-slice-over-a-fibrant-objec. -/
noncomputable def sliceData (S : FibrationData X) (x : X _⦋0⦌) :
    FibrationData (slice (yonedaEquiv.symm x : Δ[0] ⟶ X)) where
  final := sliceFinal x
  weakEquivalences := sliceEdges x S.weakEquivalences
  fibrations := sliceEdges x S.fibrations

end SSet
