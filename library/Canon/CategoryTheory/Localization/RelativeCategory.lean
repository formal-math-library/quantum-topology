import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Localization.LocalizerMorphism

universe w v v' u u'

open CategoryTheory Limits

namespace CategoryTheory

variable {M : Type u} [Category.{v} M] {M' : Type u'} [Category.{v'} M']

/-- A *Segalic relative category* structure on a category `M` with a class of weak equivalences
`W` is the data of a relative functor `π₀ : (M, W) → (Set, Isom)`, that is a functor
`π₀ : M ⥤ Type w` inverting every morphism of `W`, such that `(M, W)` is a relative category
(`W` is multiplicative, i.e. a wide subcategory of `M`) and
1. `M` has all finite products (including the empty product, a terminal object);
2. `W` is closed under finite products: `f × id_z ∈ W` for `f ∈ W` and every object `z`;
3. `π₀` preserves finite products.
The triple `(M, W, π₀)` of the source is `(M, W, S)` for `S : SegalicRelativeCategory W`. The
empty category is never Segalic (it has no terminal object).

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.7.
Catalogue: qt-def-segalic-relative-category. -/
structure SegalicRelativeCategory (W : MorphismProperty M) where
  /-- `(M, W)` is a relative category: `W` is a wide subcategory of `M`. -/
  [isMultiplicative : W.IsMultiplicative]
  /-- Condition (1): `M` has all finite products. -/
  [hasFiniteProducts : HasFiniteProducts M]
  /-- Condition (2): `W` is closed under finite products, `f ∈ W ⟹ f × id_z ∈ W`. -/
  prod_map_id_mem : ∀ ⦃X Y : M⦄ (f : X ⟶ Y) (Z : M), W f → W (prod.map f (𝟙 Z))
  /-- The functor `π₀ : M → Set`. -/
  π₀ : M ⥤ Type w
  /-- `π₀ : (M, W) → (Set, Isom)` is a relative functor: it sends `W` to bijections. -/
  isInvertedBy : W.IsInvertedBy π₀
  /-- Condition (3): `π₀` preserves finite products. -/
  preservesFiniteProducts : PreservesFiniteProducts π₀

/-- A *Segalic functor* `(M, W, π₀) → (M', W', π₀')` between Segalic relative categories is a
functor `F : M ⥤ M'` together with a natural isomorphism `π₀' ∘ F ≅ π₀` (in diagrammatic order
`F ⋙ π₀' ≅ π₀`; it is data, not a property) such that
1. `F : (M, W) → (M', W')` is a relative functor (a `LocalizerMorphism W W'`);
2. `F` preserves terminal objects;
3. `F` is weakly product preserving: the comparison map `F(x × y) → F(x) × F(y)` lies in `W'`
   for all `x, y` (it need not be an isomorphism).

See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, Definition 5.7
(continued).
Catalogue: qt-def-segalic-functor. -/
structure SegalicFunctor {W : MorphismProperty M} {W' : MorphismProperty M'}
    (S : SegalicRelativeCategory.{w} W) (S' : SegalicRelativeCategory.{w} W')
    extends LocalizerMorphism W W' where
  /-- The natural isomorphism `π₀' ∘ F ≅ π₀`. -/
  π₀Iso : functor ⋙ S'.π₀ ≅ S.π₀
  /-- Condition (2): `F` preserves terminal objects. -/
  preservesTerminal : PreservesLimit (Functor.empty.{0} M) functor
  /-- Condition (3): `F` is weakly product preserving. -/
  prodComparison_mem (X Y : M) :
    letI := S.hasFiniteProducts
    letI := S'.hasFiniteProducts
    W' (prodComparison functor X Y)

end CategoryTheory
