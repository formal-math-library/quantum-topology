import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.FibrantObjects
import Canon.AlgebraicTopology.Quasicategory.KanExtension
/-!
# Derived functors of infinity-categories

Derived functors along a localisation are Kan extensions along it. The file also localises weak
equivalences and fibrations further, at a simplicial subset, and collects the left exact functors
that invert the edges of that subset.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet

namespace FibrationData

variable {X Y : SSet.{u}}

/-- `C_S`: the localisation of `T` at the simplicial subset `S`. It has the same final object and
fibrations as `T`. Its weak equivalences `W_S` are the smallest set of edges that contains `W` and
the edges of `S`, contains the identities, has the property that two of three edges of a triangle
force the third, and is stable as in 7.4.12: for fibrations between fibrant objects it is stable
under pull-back along maps of fibrant objects.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.5.10.
See more: Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676; Balchin, Garner,
Bousfield localisation and colocalisation of one-dimensional model structures, arXiv:1801.02775;
Malkiewich, Spectra and stable homotopy theory, 5.7.
Catalogue: ht-con-localisation-of-a-category-of-fibrant-objects-at-an-auxiliar. -/
def localizeAt (T : FibrationData X) (S : X.Subcomplex) : FibrationData X where
  final := T.final
  weakEquivalences := ⋂₀ {V | T.weakEquivalences ⊆ V ∧ S.obj (Opposite.op ⦋1⦌) ⊆ V ∧
    (∀ x : X _⦋0⦌, (Edge.id x).edge ∈ V) ∧
    (∀ ⦃x y z : X _⦋0⦌⦄ ⦃f : Edge x y⦄ ⦃g : Edge y z⦄ ⦃h : Edge x z⦄,
      Nonempty (Edge.CompStruct f g h) →
        (f.edge ∈ V → g.edge ∈ V → h.edge ∈ V) ∧ (f.edge ∈ V → h.edge ∈ V → g.edge ∈ V) ∧
          (g.edge ∈ V → h.edge ∈ V → f.edge ∈ V)) ∧
    ∀ ⦃x' x y' y : X _⦋0⦌⦄ ⦃f' : Edge x' y'⦄ ⦃v : Edge y' y⦄ ⦃u : Edge x' x⦄ ⦃f : Edge x y⦄
      ⦃h : Edge x' y⦄ (τ₁ : Edge.CompStruct f' v h) (τ₂ : Edge.CompStruct u f h),
      IsPullbackSquare τ₁ τ₂ → f.edge ∈ T.fibrations → f.edge ∈ V → T.IsFibrant x →
        T.IsFibrant y → T.IsFibrant y' → f'.edge ∈ V}
  fibrations := T.fibrations

/-- `Hom^(lex,S)(C, D)`: the full simplicial subset of `Fun(C, D)` on the functors `G` that are
left exact from `T` to `T'` and send every edge of `S` to an isomorphism of `ho(D)`. For `D` with
finite limits, `T'` has the invertible edges as weak equivalences and all edges as fibrations
(7.5.9). `Hom^lex(L(C_S), D)` is the case `S = ⊥`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.5.10.
See more: Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676; Balchin, Garner,
Bousfield localisation and colocalisation of one-dimensional model structures, arXiv:1801.02775;
Malkiewich, Spectra and stable homotopy theory, 5.7.
Catalogue: ht-con-localisation-of-a-category-of-fibrant-objects-at-an-auxiliar. -/
def lexFunctors (T : FibrationData X) (T' : FibrationData Y) (S : X.Subcomplex) :
    ((ihom X).obj Y).Subcomplex :=
  fullSubcomplex _ fun v => ∃ G : X ⟶ Y, diagramVertex G = v ∧ T.IsLeftExact T' G ∧
    ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.edge ∈ S.obj (Opposite.op ⦋1⦌) →
      IsIso ((hoFunctor.map G).toFunctor.map (Truncated.HomotopyCategory.homMk e.toTruncated))

end FibrationData

variable {C L D : QCat.{u}}

/-- `RF : L ⟶ D`, with `α : F ⟶ RF ∘ γ`, is a *right derived functor* of `F : C ⟶ D`, where `γ`
is a localisation of `C` at `W`, if `(RF, α)` represents `G ↦ Hom(F, γ^* G)` on `Fun(L, D)`.
That is, the vertex of the comma `F ↓ γ^*`, for `γ^* : Fun(L, D) ⟶ Fun(C, D)`, with components
`RF` and `α` exists and is initial: `(RF, α)` is a left Kan extension of `F` along `γ`
(`SSet.IsLeftKanExtension`). The transformation `α` is a map `Δ¹ × C ⟶ D` with `F` at vertex `0`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.5.23.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 4.1.2; Rădulescu-Banu,
Cofibrations in homotopy theory, arXiv:math/0610009.
Catalogue: ht-def-derived-functor-3. -/
def IsRightDerivedFunctor (W : Set (C.obj _⦋1⦌)) (γ : C ⟶ L) (F : C ⟶ D) (RF : L ⟶ D)
    (α : Δ[1] ⊗ C.obj ⟶ D.obj) : Prop :=
  QCat.IsLocalization γ W ∧ IsLeftKanExtension γ.hom F.hom RF.hom α

/-- `LF : L ⟶ D`, with `α : LF ∘ γ ⟶ F`, is a *left derived functor* of `F : C ⟶ D`, where `γ` is
a localisation of `C` at `W`, if `(LF, α)` represents `G ↦ Hom(γ^* G, F)`. That is, the vertex of
the comma `γ^* ↓ F` with components `LF` and `α` exists and is terminal: `(LF, α)` is a right
Kan extension of `F` along `γ` (`SSet.IsRightKanExtension`). The transformation `α` is a map
`Δ¹ × C ⟶ D` with `F` at vertex `1`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §7.5.23.
See more: Riehl, Homotopical categories, arXiv:1904.00886, Definition 4.1.2; Rădulescu-Banu,
Cofibrations in homotopy theory, arXiv:math/0610009.
Catalogue: ht-def-derived-functor-2. -/
def IsLeftDerivedFunctor (W : Set (C.obj _⦋1⦌)) (γ : C ⟶ L) (F : C ⟶ D) (LF : L ⟶ D)
    (α : Δ[1] ⊗ C.obj ⟶ D.obj) : Prop :=
  QCat.IsLocalization γ W ∧ IsRightKanExtension γ.hom F.hom LF.hom α

namespace FibrationData

variable {LD : QCat.{u}}

/-- `RF : L(C) ⟶ L(D)`, with `α`, is *the right derived functor* of `F : C ⟶ D`. Here `C` carries
weak equivalences and fibrations `T`, and `D` carries weak equivalences `W_D`, with
localisations `γ` and `δ = γ_D`. The functor `F` must send weak equivalences between fibrant
objects of `C` into `W_D`, `δ` must be a localisation at `W_D`, and `(RF, α)` must be a right
derived functor of `δ ∘ F`, i.e. `RF = R(γ_D ∘ F)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.5.26.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.8 and the paragraph before it; Shulman, Homotopy limits and colimits
and enriched homotopy theory, arXiv:math/0610194, Definition 2.3; Rădulescu-Banu, Cofibrations in
homotopy theory, arXiv:math/0610009.
Catalogue: ht-def-derived-functor. -/
def IsRightDerivedFunctor (T : FibrationData C.obj) (WD : Set (D.obj _⦋1⦌)) (γ : C ⟶ L)
    (δ : D ⟶ LD) (F : C ⟶ D) (RF : L ⟶ LD) (α : Δ[1] ⊗ C.obj ⟶ LD.obj) : Prop :=
  (∀ ⦃x y : C.obj _⦋0⦌⦄ (w : Edge x y), T.IsFibrant x → T.IsFibrant y →
      w.edge ∈ T.weakEquivalences → F.hom.app _ w.edge ∈ WD) ∧
    QCat.IsLocalization δ WD ∧
    SSet.IsRightDerivedFunctor T.weakEquivalences γ (ObjectProperty.homMk (F.hom ≫ δ.hom)) RF α

end FibrationData

end SSet
