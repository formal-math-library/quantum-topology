import Canon.DerivedGeometry.DGCategory
import Canon.HigherCat.HigherMorita.Sanity
import Canon.HigherCat.MoritaGamma.Sanity
import Canon.HigherCat.MoritaGamma.Witnesses.IteratedDelooping
import Canon.HigherCat.PointedMorita
import Canon.HigherCat.PointedMorita.Witnesses.Delooping
import Canon.HigherCat.PointedMorita.Witnesses.EndomorphismCells
import Canon.HigherCat.PointedMorita.Witnesses.LabelledBimodules
import Canon.HigherCat.PointedMorita.Witnesses.LabelledCells
import Canon.HigherCat.PointedMorita.Witnesses.Loops
import Canon.HigherCat.PointedMorita.Witnesses.Monoid
import Canon.HigherCat.PointedMorita.Witnesses.TruthValuesCells
import Canon.HigherCat.PointedMorita.Witnesses.TruthValuesValues
import Canon.HigherCat.Truncation.Sanity
import Canon.InfinityCat.ClassifyingDiagram.Sanity
import Canon.InfinityCat.CompositeAlgebra.Sanity
import Canon.InfinityCat.RelativeTensor.Sanity
import Canon.InfinityCat.TensorColimits.Sanity
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.FurtherTheory.GammaSectionsEvaluation
import Canon.Lemmas.FurtherTheory.SheafColimits.Modules
import Canon.Lemmas.HigherCat.AlgRowsObjects
import Canon.Lemmas.HigherCat.AlgRowsTruncation
import Canon.Lemmas.HigherCat.ClassifyingGamma
import Canon.Lemmas.HigherCat.DeltaPowerPullback
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.LabelledRowsColimits
import Canon.Lemmas.HigherCat.MoritaRows
import Canon.Lemmas.HigherCat.MoritaZeroPoint
import Canon.Lemmas.HigherCat.PointedMoritaTruthValues
import Canon.Lemmas.HigherCat.PointedMoritaVect
import Canon.Lemmas.HigherCat.RowPresentationInvariance
import Canon.Lemmas.HigherCat.TruthValuesEmptyColimit
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.DeltaPowerEvaluation
import Canon.Lemmas.InfinityCat.GoodOfCompatible
import Canon.Lemmas.InfinityCat.MeetFamiliesColimit
import Canon.Lemmas.InfinityCat.MeetFamiliesFrame
import Canon.Lemmas.InfinityCat.TypeFamiliesPointed
import Canon.Lemmas.SSet.NerveSmall

/-!
# Tests of the Morita categories of a symmetric monoidal higher category

## Pointed objects

The symmetric monoidal infinity-category of pointed objects is a left fibration over the
given one whose unit is initial.  The truth values with disjunction, whose unit is the false
proposition, are their own pointed objects, and every pointed-objects functor over them
reaches every truth value.  With conjunction instead, and for every partial order with finite
meets, the unit is the greatest element: the pointed objects form the trivial symmetric
monoidal infinity-category, every pointed-objects functor lands in the greatest element, and
the identity is not one.  The truth values are not pointed objects of the trivial symmetric
monoidal infinity-category (not a left fibration), and the unit objects alone are not the
pointed objects of the truth values (not a fibration).

## Rows

The algebras and bimodules are those of the row at `(0, …, 0)`: in that row, and in every row
of a constant family, the algebras with their maps in the row are the composite algebras of
the row, and in general every algebra is the image of a composite algebra of the row at
`(0, …, 0)` under the degeneracy.  For every family of rows, the levels of the `Γ`-object of
composite algebras whose last `m` entries are `0` form the `Γ`-object of composite algebras
of the row at `(0, …, 0)`; that row presents the levels of `S` whose last `m` entries are
`0`; and a Morita `Γ`-object completes a `Γ`-object whose levels with last `m` entries `0`
are the composite algebras of that row.  With no further direction, the `Γ`-object of
composite algebras in the rows constant at `q` is that of `q`; a Morita `Γ`-object of `q`,
in the sense of the algebraic model, is a Morita `Γ`-object of these rows, and the converse
holds exactly when the values of the `Γ`-object of composite algebras of `q` are uple Segal
spaces; its values are then Morita categories of the powers of `q`.  The `Γ`-object of
composite algebras in rows is unique, and two Morita `Γ`-objects of the same rows are joined
by a span of Dwyer–Kan equivalences.  A `Γ`-object presented by the trivial
rows has one connected component at every level, so these rows present neither the empty
`Γ`-object nor two points; their Morita `Γ`-objects are the completions of the point: the
point is one, two points and the empty space are not.  The objects of every row are the
objects of `S`: in a `Γ`-object presented by rows every cell between objects is joined by a
path to a degenerate one, so no rows present a double category with a cell between two
different objects.  Constant rows are compatible with
colimits exactly when the symmetric monoidal infinity-category is; the filters with
intersection are not compatible with the colimits of increasing sequences, and frames are
compatible with all colimits.

## The three notions

The truth values with disjunction, as a symmetric monoidal `(∞, 1 + m)`-category with only
identity cells above degree 1, are compatible with geometric realizations and with all
colimits of nonempty shape, and of no empty shape, although they have the empty colimit:
disjunction with the true proposition does not preserve it.  Every symmetric monoidal
infinity-category presents its own `Γ`-object, and so the derived category of a commutative ring
that contains the rational numbers, with its tensor product, is compatible with all small
colimits, geometric realizations among them.  For a symmetric monoidal category,
compatibility with geometric realizations gives the good relative tensor products that a
Morita category asks for.  The numbers with labelled 2-morphisms are compatible with geometric
realizations, but their rows are not compatible with coproducts of pairs, which exist among the
objects and 1-morphisms and do not stay coproducts among the higher cells.  They are compatible with
coequalizers, although not every pair of higher cells has one.  For every number
`n` of multiplications they have a Morita category that is also their pointed Morita category:
`0` is the only algebra, every number is a bimodule pointed by the inequality from `0`,
bimodules and their cells are composed by addition in each of the `n` directions, and the
identity of a positive bimodule carries a different 2-cell for every natural number.  With no
multiplication the Morita category and the pointed Morita category of the truth values are the
truth values themselves, with objects the families of truth values and disjunction as tensor
product.  The Morita category and the pointed Morita category of
the point are the point, for every number of multiplications and of further directions.  A
Morita `Γ`-object of `q` is a Morita category of every symmetric monoidal `(∞, 1)`-category
presented by `q`, and a Morita `Γ`-object of the pointed objects of `q` is a pointed Morita
category.  For a partial order with finite meets the pointed Morita `Γ`-object of the constant
rows is the point, not two points.  The values of Morita categories are complete, so the
constant `Γ`-object at the interval is never one.  A double category with a cell between two
different objects is not compatible with colimits of any shape and has neither a Morita
category nor a pointed one.

A commutative monoid `M`, a symmetric monoidal `(∞, 1)`-category whose objects at `⟨k⟩` are
the families of `k` elements and whose tensor product is the multiplication, separates the two
Morita categories: with no multiplication its Morita category is `M` itself, while its pointed
Morita category is the point for every number of multiplications, because the unit is the
only pointed object; and the point is not a Morita `Γ`-object of `M` when `M` has two
elements, nor is `M` a pointed Morita category of anything with no multiplication, since the unit
of such a category has an arrow to every object.

With one multiplication the relative tensor product enters.  For a commutative monoid `M`
whose only invertible element is the unit, such as the natural numbers with multiplication,
the unit is the only algebra, the bimodules over it are the elements of `M`, and their
relative tensor product is the product.  The Morita category of `M` with one multiplication
is the delooping of `M`: it has one object at every `⟨k⟩`, the families of `k` elements of `M`
as 1-morphisms and the product as composition.  With `n` multiplications it is the `n`-fold
delooping, with the product as composition in each of the `n` directions.

With one multiplication every truth value is an algebra, pointed by the implication from the
false proposition, and the pointed Morita category of the truth values with disjunction has
two objects at `⟨1⟩` up to equivalence: it is not the point.  Nor is a pointed Morita category
of the complexes over a nontrivial ring that contains the rational numbers.  A composite of two
truth values as bimodules is their disjunction and the equivalences of algebras are identities.  Since every truth value
has exactly one pointing, the same `Γ`-object is their Morita category: it has algebras other
than the unit.  Rows without an object have no Morita category, for want of relative tensor
products.

An example with a further direction whose rows depend on their index: the natural numbers with
their order and addition, with a 2-morphism for every natural number from the identity of a
positive number to itself.  The row `[k]` has more maps than those coming from the row at `0`,
and all of them are maps between its algebras; the unit `0` is initial in every row; and with no
multiplication this symmetric monoidal `(∞, 2)`-category is its own Morita category and its
own pointed Morita category, with the families of natural numbers as objects and, over one
identity, different 2-morphisms with the same boundary, composed by addition.  With one
multiplication and a further direction, the truth values with identity 2-cells have a Morita
category that is also their pointed one, with three directions and two objects at `⟨1⟩`.

Pointings also bind the further directions.  The 2-category with one object, one 1-morphism and
a 2-cell for every natural number is its own Morita category with no multiplication, while its
pointed Morita category is the point for every number of multiplications: a 2-cell is compatible
with the pointings only if it is an identity.  Its rows are not their own rows of pointed
objects, although the row at `0` is.

The types under disjoint union, which are neither discrete nor a poset, separate relative tensor
products from tensor products.  Their unit is the empty type, so they are their own pointed
objects.  In their rows with one multiplication the composite of two subsets over a third inside
both can only be their union, the third being their intersection, and it is so in a pointed
Morita category with an object: a pushout, and not the disjoint union, their tensor product.

A pointing is extra data, not a property of an object.  The symmetric monoidal category with
one object, whose endomorphisms are the natural numbers under addition, has a pointing of its
object for every natural number: its pointed objects are the numbers with their order and
addition, and with no multiplication these form its pointed Morita category.  So this category
with one object has a pointed Morita category with infinitely many objects.
-/

namespace HigherCat

namespace PointedMoritaSanity

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat NUpleSimplicialSpace

variable {n m : ℕ} {V V' : SSet.{u}}

/-! ### Pointed objects -/

/-- A symmetric monoidal infinity-category `q`, with the identity as forgetful functor, is its
own symmetric monoidal infinity-category of pointed objects exactly when some unit object of
`q`, the target of a coCartesian edge over the map from `{*}` to `{*, 1}`, is an initial
object of the underlying infinity-category: when every object has exactly one pointing. -/
theorem isPointedObjects_id_iff (q : V ⟶ NFin.{u}) [InfinityCat.IsSymmetricMonoidal q] :
    IsPointedObjects q q (𝟙 V) ↔
      ∃ (e : V _⦋1⦌) (x : (underlying q : SSet.{u}) _⦋0⦌),
        q.app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge q e ∧ V.δ 0 e = x.1 ∧
          IsStronglyInitial x :=
  InfinityCat.isPointedObjects_id_iff q

/-- A real example: the truth values with disjunction are their own symmetric monoidal
infinity-category of pointed objects.  The unit is the false proposition, which implies every
proposition, so that every truth value has exactly one pointing. -/
theorem isPointedObjects_truthValues : IsPointedObjects PropFam.proj.{u} PropFam.proj.{u} (𝟙 _) :=
  PropFam.isPointedObjects_id

/-- The example is forced: whatever symmetric monoidal infinity-category of pointed objects
the truth values with disjunction have, its forgetful functor reaches every truth value. -/
theorem exists_app_eq_of_isPointedObjects_truthValues {q' : V' ⟶ NFin.{u}}
    {U : V' ⟶ nerve PropFam.{u}} (h : IsPointedObjects PropFam.proj.{u} q' U)
    (v : (underlying PropFam.proj.{u} : SSet.{u}) _⦋0⦌) :
    ∃ y : (underlying q' : SSet.{u}) _⦋0⦌, U.app _ y.1 = v.1 :=
  PropFam.exists_app_eq_of_isPointedObjects h v

/-- A real example with few pointed objects: for a partial order `L` with finite meets, taken
with the meet as tensor product, the unit is the greatest element, the only object with a map
from the unit.  The symmetric monoidal infinity-category of pointed objects is the trivial
one, the identity of `N(Fin_*)`, and the forgetful functor sends `{*, 1, …, k}` to the family
of `k` greatest elements. -/
theorem isPointedObjects_meet (L : Type u) [SemilatticeInf L] [OrderTop L] :
    IsPointedObjects (MeetFam.proj L) (𝟙 NFin.{u}) (nerveMap (MeetFam.unitSection L)) :=
  MeetFam.isPointedObjects_unitSection L

/-- The example is forced: whatever symmetric monoidal infinity-category of pointed objects a
partial order `L` with finite meets has, taken with the meet as tensor product, its forgetful
functor sends every object over `{*, 1}` to the greatest element. -/
theorem app_eq_top_of_isPointedObjects_meet (L : Type u) [SemilatticeInf L] [OrderTop L]
    {q' : V' ⟶ NFin.{u}} {U : V' ⟶ nerve (MeetFam L)}
    (h : IsPointedObjects (MeetFam.proj L) q' U) (y : (underlying q' : SSet.{u}) _⦋0⦌) :
    U.app _ y.1 = ComposableArrows.mk₀ ⟨1, fun _ => ⊤⟩ :=
  MeetFam.app_eq_top_of_isPointedObjects L h y

/-- A partial order `L` with finite meets and an element other than the greatest one, taken
with the meet as tensor product, is not its own symmetric monoidal infinity-category of
pointed objects: the unit has no map to a smaller element. -/
theorem not_isPointedObjects_id_meet (L : Type u) [SemilatticeInf L] [OrderTop L] {y : L}
    (hy : y ≠ ⊤) : ¬ IsPointedObjects (MeetFam.proj L) (MeetFam.proj L) (𝟙 _) :=
  MeetFam.not_isPointedObjects_id L hy

/-- The truth values with conjunction, whose unit is the true proposition, are not their own
symmetric monoidal infinity-category of pointed objects, unlike the truth values with
disjunction: the false proposition has no pointing. -/
theorem not_isPointedObjects_id_conjunction :
    ¬ IsPointedObjects (MeetFam.proj Prop) (MeetFam.proj Prop) (𝟙 _) :=
  MeetFam.not_isPointedObjects_id Prop (y := False) fun h => h.mpr trivial

/-- The truth values with disjunction are not the symmetric monoidal infinity-category of
pointed objects of the trivial symmetric monoidal infinity-category, the identity of
`N(Fin_*)`, although their unit is initial and the projection is a symmetric monoidal
coCartesian fibration: the forgetful functor of pointed objects is a left fibration, and the
implication from the false proposition to the true one is not a coCartesian edge. -/
theorem not_isPointedObjects_truthValues_over_point :
    ¬ IsPointedObjects (𝟙 NFin.{u}) PropFam.proj.{u} PropFam.proj.{u} :=
  PropFam.not_isPointedObjects_proj

/-- The families of false propositions, the unit objects, with their inclusion are not the
symmetric monoidal infinity-category of pointed objects of the truth values with disjunction,
although the inclusion is a fully faithful symmetric monoidal functor from a symmetric
monoidal infinity-category with initial unit: it is not a fibration, since the implication
from the false proposition to the true one does not lift.  All pointed objects are asked
for. -/
theorem not_isPointedObjects_unitObjects_truthValues :
    ¬ IsPointedObjects PropFam.proj.{u} (𝟙 NFin.{u}) (nerveMap PropFam.unitSection.{u}) :=
  PropFam.not_isPointedObjects_unitSection

/-- The pointed objects form a symmetric monoidal infinity-category and the forgetful functor
is a symmetric monoidal functor: it takes the tensor product of two pointed objects to their
tensor product. -/
theorem isSymmetricMonoidal_of_isPointedObjects {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}}
    {U : V' ⟶ V} (h : IsPointedObjects q q' U) :
    InfinityCat.IsSymmetricMonoidal q' ∧ InfinityCat.IsSymMonFunctor q' q U :=
  ⟨h.1, h.2.1⟩

/-- In a symmetric monoidal infinity-category of pointed objects some unit object has an edge
of the underlying infinity-category to every object: every object is pointed. -/
theorem exists_edge_of_isPointedObjects {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}
    (h : IsPointedObjects q q' U) :
    ∃ (e : V' _⦋1⦌) (x : (underlying q' : SSet.{u}) _⦋0⦌),
      q'.app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge q' e ∧ V'.δ 0 e = x.1 ∧
        ∀ y : (underlying q' : SSet.{u}) _⦋0⦌, Nonempty (Edge x y) :=
  h.exists_edge

/-! ### Rows -/

/-- In the row at `(0, …, 0)` of any family of rows, the algebras that come from that row,
with their maps in it, form the simplicial set of composite algebras of the row: the iterated
bimodules in which every composite is a relative tensor product. -/
theorem rowAlg_zeroIndex {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) :
    rowAlg π n k I (zeroIndex m) =
      compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I :=
  HigherCat.rowAlg_zeroIndex π n k I

/-- In rows constant at `q`, where every cell in the further directions is an identity, the
algebras that come from the row at `(0, …, 0)`, with their maps in any row, form the
simplicial set of composite algebras of `q`. -/
theorem rowAlg_constRows (q : V ⟶ NFin.{u}) (n m : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    rowAlg (constRows m q) n k I l = compositeAlg (deltaPower.proj q n k) I :=
  HigherCat.rowAlg_constRows q n m k I l

/-- In every row the maps are maps of algebras of that row: the simplices lie in the
simplicial set of algebras of shape `I` in the `k`-th power of the row `π l`. -/
theorem rowAlg_le_deltaAlg {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    rowAlg π n k I l ≤ DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj (π.app (op l)) n k) :=
  inf_le_left

/-- In every row the algebras themselves come from the row at `(0, …, 0)`: a vertex is, as a
map into the simplicial set containing the power of the row `π l`, the image under the
degeneracy of a composite algebra of the row at `(0, …, 0)`.  So a row of cells contributes
maps between algebras and bimodules, and no new algebra or bimodule. -/
theorem exists_compositeAlg_of_mem_rowAlg {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory)
    (x : ((ihom (NDelta.over.{u} I)).obj (deltaPower (π.app (op l)) n k : SSet.{u})) _⦋0⦌)
    (hx : x ∈ (rowAlg π n k I l).obj (op ⦋0⦌)) :
    ∃ a ∈ (compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I).obj (op ⦋0⦌),
      ((ihom (NDelta.over.{u} I)).map ((deltaPower (π.app (op (zeroIndex m))) n k).ι ≫
        (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map (toZero l).op) ▷ NDelta.{u} n)).app _ a =
      ((ihom (NDelta.over.{u} I)).map (deltaPower (π.app (op l)) n k).ι).app _ x :=
  (vertex_mem_fullSubcomplex_iff x).1 hx.2

/-- In the row at `(0, …, 0)` of any family of rows, the space of chains of `j` composable maps
between the algebras that come from that row is the space of chains of `j` composable maps of
composite algebras of the row, the level of the uple space of composite algebras. -/
theorem rowAlgLevel_zeroIndex {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (j : SimplexCategory) :
    rowAlgLevel π n k I (zeroIndex m) j =
      algLevel (deltaPower.proj (π.app (op (zeroIndex m))) n k) I j :=
  HigherCat.rowAlgLevel_zeroIndex π n k I j

/-- In rows constant at `q` the space of chains of `j` composable maps, in any row, between
the algebras that come from the row at `(0, …, 0)` is the space of chains of `j` composable
maps of composite algebras of `q`. -/
theorem rowAlgLevel_constRows (q : V ⟶ NFin.{u}) (n m : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) (j : SimplexCategory) :
    rowAlgLevel (constRows m q) n k I l j = algLevel (deltaPower.proj q n k) I j :=
  HigherCat.rowAlgLevel_constRows q n m k I l j

/-- For every family of rows, the levels of the `Γ`-object of composite algebras in the rows
whose last `m` entries are `0` form the `Γ`-object of composite algebras of the row at
`(0, …, 0)`: there the algebras, the bimodules and their maps are all taken in that one
symmetric monoidal infinity-category. -/
theorem isAlgGamma_truncation_of_isAlgRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (h : IsAlgRows π n Y) :
    IsAlgGamma (π.app (op (zeroIndex m))) n
      (Y ⋙ NUpleSimplicialSpace.truncation (n + 1) m) :=
  HigherCat.isAlgGamma_truncation_of_isAlgRows h

/-- If the rows `π` present `S`, then the row at `(0, …, 0)` alone presents the levels of `S`
whose last `m` entries are `0`: that row is the symmetric monoidal `(∞, 1)`-category of
objects and 1-morphisms of `S`. -/
theorem isRowPresentation_truncation {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)} (h : IsRowPresentation π S) :
    IsRowPresentation (m := 0) (constRows 0 (π.app (op (zeroIndex m))))
      (S ⋙ NUpleSimplicialSpace.truncation (0 + 1) m) :=
  HigherCat.isRowPresentation_truncation h

/-- With no further direction, a functor is the `Γ`-object of composite algebras in the rows
constant at `q` exactly when it is the `Γ`-object of composite algebras of `q`. -/
theorem isAlgRows_constRows_zero_iff (q : V ⟶ NFin.{u}) (n : ℕ)
    (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    IsAlgRows (constRows 0 q) n Y ↔ IsAlgGamma q n Y :=
  HigherCat.isAlgRows_constRows_zero_iff q n Y

/-- With `m` further directions, the `Γ`-object of composite algebras in the rows constant at
`q` is that of `q`, extended by `m` directions in which it is constant: constant rows have only
identity cells in the further directions. -/
theorem isAlgRows_constRows {q : V ⟶ NFin.{u}} {n : ℕ}
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsAlgGamma q n Y) (m : ℕ) :
    IsAlgRows (constRows m q) n (Y ⋙ extendRows (n + 1) m) :=
  HigherCat.isAlgRows_constRows h m

/-- The `Γ`-object of composite algebras in rows is unique up to natural isomorphism. -/
theorem isAlgRows_nonempty_iso {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {Y Y' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (h : IsAlgRows π n Y) (h' : IsAlgRows π n Y') : Nonempty (Y ≅ Y') :=
  HigherCat.isAlgRows_nonempty_iso h h'

/-- Rows of symmetric monoidal infinity-categories present the `Γ`-object of their chains of
maps. -/
theorem isRowPresentation_of_isAlgRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)} (h : IsAlgRows π 0 S) :
    IsRowPresentation π S :=
  HigherCat.isRowPresentation_of_isAlgRows hπ h

/-- Only rows of symmetric monoidal infinity-categories present anything. -/
theorem isSymmetricMonoidal_of_isRowPresentation {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
    (h : IsRowPresentation π S) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    InfinityCat.IsSymmetricMonoidal (π.app l) :=
  h.1 l

/-- The rows constant at the inclusion of the empty simplicial subset of `N(Fin_*)`, which is
not a symmetric monoidal infinity-category, present nothing. -/
theorem not_isRowPresentation_bot (m : ℕ) (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)) :
    ¬ IsRowPresentation (constRows m (⊥ : NFin.{u}.Subcomplex).ι) S := fun h =>
  SymmetricMonoidalSanity.not_isSymmetricMonoidal_bot (h.1 (op (zeroIndex m)))

/-- The point has exactly one connected component. -/
theorem existsUnique_π₀_point : ∃ c : SSet.π₀ (Δ[0] : SSet.{u}), ∀ c', c' = c := by
  refine ⟨SSet.π₀.mk (stdSimplex.obj₀Equiv.symm 0), fun c' => ?_⟩
  induction c' using SSet.π₀.rec with | _ x =>
  exact congrArg SSet.π₀.mk
    (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))

/-- What rows present is determined up to weak equivalence: a `Γ`-object presented by the
trivial rows, constant at the identity of `N(Fin_*)`, has exactly one connected component at
every level. -/
theorem existsUnique_π₀_of_isRowPresentation_id
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
    (h : IsRowPresentation (constRows m (𝟙 NFin.{u})) S) (k : SegalGamma)
    (K : (Fin (1 + m) → SimplexCategory)ᵒᵖ) :
    ∃ c : SSet.π₀ ((S.obj k).obj K), ∀ c', c' = c := by
  obtain ⟨-, Y, B, i, j, hY, hw⟩ := h
  obtain ⟨e⟩ := HigherCat.isAlgRows_nonempty_iso (isAlgRows_id_const_point 0 m) hY
  obtain ⟨c₀, hc₀⟩ := existsUnique_π₀_point.{u}
  have hi := (hw k K).1.bijective_mapπ₀
  have hj := (hw k K).2.bijective_mapπ₀
  have he : Function.Bijective (SSet.mapπ₀ ((e.hom.app k).app K)) := by
    refine ⟨fun a b _ => (hc₀ a).trans (hc₀ b).symm, fun y => ?_⟩
    refine ⟨SSet.mapπ₀ ((e.inv.app k).app K) y, ?_⟩
    rw [← SSet.mapπ₀_comp_apply]
    have h1 : (e.inv.app k).app K ≫ (e.hom.app k).app K = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, e.inv_hom_id]
      rfl
    rw [h1, SSet.mapπ₀_id_apply]
  obtain ⟨c, hc⟩ := hi.2 (SSet.mapπ₀ ((j.app k).app K) (SSet.mapπ₀ ((e.hom.app k).app K) c₀))
  refine ⟨c, fun c' => hi.1 ?_⟩
  obtain ⟨d, hd⟩ := hj.2 (SSet.mapπ₀ ((i.app k).app K) c')
  obtain ⟨d₀, rfl⟩ := he.2 d
  rw [hc, ← hd, hc₀ d₀]

/-- The trivial rows do not present the constant `Γ`-object at the empty simplicial set: the
unit object gives a point of every level. -/
theorem not_isRowPresentation_id_const_bot (m : ℕ) :
    ¬ IsRowPresentation (constRows m (𝟙 NFin.{u})) ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (1 + m) ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}))) :=
  fun h => by
    obtain ⟨c, -⟩ := existsUnique_π₀_of_isRowPresentation_id h (0 : ℕ) (op (zeroIndex (1 + m)))
    induction c using SSet.π₀.rec with | _ x =>
    exact x.2.elim

/-- The trivial rows do not present the constant `Γ`-object at the discrete simplicial set
with two points: the trivial symmetric monoidal infinity-category has one object only. -/
theorem not_isRowPresentation_id_const_two (m : ℕ) :
    ¬ IsRowPresentation (constRows m (𝟙 NFin.{u})) ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (1 + m) (discrete.obj (ULift.{u} Bool)))) := fun h => by
  obtain ⟨c, hc⟩ := existsUnique_π₀_of_isRowPresentation_id h (0 : ℕ) (op (zeroIndex (1 + m)))
  have h1 := (hc ((π₀DiscreteEquiv _).symm (ULift.up false))).trans
    (hc ((π₀DiscreteEquiv _).symm (ULift.up true))).symm
  exact Bool.false_ne_true (congrArg ULift.down ((π₀DiscreteEquiv _).symm.injective h1))

/-- The objects of every row are the objects of `S`: if the rows `π` present `S`, then on
connected components the degeneracy map from the level `(0, …, 0)` of every value of `S` to a
level `K` whose first entry is `0` is surjective.  Every cell of `S` between objects is joined
by a path to a degenerate one. -/
theorem surjective_mapπ₀_map_toZero_of_isRowPresentation
    {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)} (h : IsRowPresentation π S)
    (k : SegalGamma) (K : Fin (1 + m) → SimplexCategory)
    (hK : (takeFunctor (0 + 1) m).obj K = zeroIndex (0 + 1)) :
    Function.Surjective (SSet.mapπ₀ ((S.obj k).map (toZero K).op)) :=
  HigherCat.surjective_mapπ₀_map_toZero_of_isRowPresentation h k K hK

/-- No rows present the 2-uple space `(k, l) ↦ N(Fin 2)_l`, constant in the first direction
and the nerve of the order `0 < 1` in the second, taken as a constant `Γ`-object: its arrow
from `0` to `1` is a cell between two different objects that is not degenerate, so this double
category is not a 2-category. -/
theorem not_isRowPresentation_const_secondDirection
    {𝒱 : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (π : 𝒱 ⟶ (Functor.const _).obj NFin.{0}) :
    ¬ IsRowPresentation (m := 1) π ((Functor.const SegalGamma).obj
      ((Pi.eval (fun _ : Fin (1 + 1) => SimplexCategory) 1).op ⋙ nerve (Fin 2) ⋙ discrete)) :=
  fun h => by
  have hs := surjective_mapπ₀_map_toZero_of_isRowPresentation h (0 : ℕ)
    (fun i : Fin (1 + 1) => if i = 0 then ⦋0⦌ else ⦋1⦌)
    (funext fun i => by fin_cases i; rfl)
  refine not_surjective_nerve_fin_two_degeneracy fun x => ?_
  obtain ⟨c, hc⟩ := hs ((π₀DiscreteEquiv _).symm x)
  refine ⟨π₀DiscreteEquiv _ c, ?_⟩
  have h1 := π₀DiscreteEquiv_mapπ₀
    ((nerve (Fin 2)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) c
  rw [← h1]
  exact (Equiv.symm_apply_eq _).1 hc.symm |>.symm

/-- With no further direction, a Morita `Γ`-object of a symmetric monoidal infinity-category
`q`, in the sense of the algebraic model, is a Morita `Γ`-object of the rows constant at
`q`. -/
theorem isMoritaRows_constRows_zero_of_isMoritaGamma {q : V ⟶ NFin.{u}}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsMoritaGamma q n B) :
    IsMoritaRows (constRows 0 q) n B :=
  HigherCat.isMoritaRows_constRows_zero_of_isMoritaGamma h

/-- With no further direction, a functor is a Morita `Γ`-object of a symmetric monoidal
infinity-category `q`, in the sense of the algebraic model, exactly when it is a Morita
`Γ`-object of the rows constant at `q`. -/
theorem isMoritaGamma_iff_isMoritaRows_constRows_zero (q : V ⟶ NFin.{u})
    [InfinityCat.IsSymmetricMonoidal q] (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    IsMoritaGamma q n B ↔ IsMoritaRows (constRows 0 q) n B :=
  HigherCat.isMoritaGamma_iff_isMoritaRows_constRows_zero q n B

/-- A Morita `Γ`-object of rows is a value-by-value completion of a `Γ`-object whose levels
with last `m` entries `0` form the `Γ`-object of composite algebras of the row at
`(0, …, 0)`: the algebras and bimodules are those of that row, where bimodules compose by
relative tensor products.  Nothing of the kind is asked of the rows of cells. -/
theorem exists_isAlgGamma_of_isMoritaRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (h : IsMoritaRows π n B) :
    ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m))
      (i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B),
      IsAlgGamma (π.app (op (zeroIndex m))) n
          (Y ⋙ NUpleSimplicialSpace.truncation (n + 1) m) ∧
        ∀ k, IsCompletion (i.app k) :=
  HigherCat.exists_isAlgGamma_of_isMoritaRows h

/-- The value at `⟨k⟩` of a Morita `Γ`-object of the rows constant at a symmetric monoidal
infinity-category `q` is a Morita category, in the sense of the algebraic model, of the
`k`-th power of `q`, as soon as that power is a `Δⁿ`-monoidal infinity-category each of whose
underlying monoidal infinity-categories has good relative tensor products: its objects are the
algebras with `n` compatible multiplications and its morphisms the iterated bimodules. -/
theorem isHigherMoritaCategory_obj_of_isMoritaRows (q : V ⟶ NFin.{u})
    [InfinityCat.IsSymmetricMonoidal q] {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaRows (constRows 0 q) n B) (k : SegalGamma)
    (hp : IsDeltaMonoidal n (deltaPower.proj q n k))
    (hg : ∀ (j : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (deltaPower.proj q n k) j r → HasGoodRelativeTensorProducts r) :
    IsHigherMoritaCategory (deltaPower.proj q n k) (B.obj k) :=
  MoritaGammaSanity.isHigherMoritaCategory_obj_of_isMoritaGamma q
    ((HigherCat.isMoritaGamma_iff_isMoritaRows_constRows_zero q n B).2 h) k hp hg

/-- For a functor `G` from pointed finite sets to sets whose nerve of the category of elements
is a symmetric monoidal infinity-category, such as a commutative monoid, the value at `⟨1⟩` of
a Morita `Γ`-object of the rows constant at it is a Morita category of every infinity-category
with `n` compatible tensor products that comes from it, with nothing assumed of the powers. -/
theorem isHigherMoritaCategory_obj_one_of_isMoritaRows_elements (G : FinPtd.{u} ⥤ Type u)
    (hG : InfinityCat.IsSymmetricMonoidal (C := nerve G.Elements)
      (nerveMap (CategoryOfElements.π G)))
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaRows (constRows 0 (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)))
      n B)
    {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    (hp : IsDeltaOfSymmetric (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) p) :
    IsHigherMoritaCategory p (B.obj (1 : ℕ)) :=
  MoritaGammaSanity.isHigherMoritaCategory_obj_one_of_isMoritaGamma_elements G
    ((@HigherCat.isMoritaGamma_iff_isMoritaRows_constRows_zero _ _ hG n B).2 h) hp

/-- Any two Morita `Γ`-objects of the same rows are joined by a span of natural maps that are
Dwyer–Kan equivalences at every `⟨k⟩`: both are value-by-value completions of the same
`Γ`-object, which the rows determine up to natural isomorphism. -/
theorem exists_span_of_isMoritaRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (h : IsMoritaRows π n B) (h' : IsMoritaRows π n B') :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) (f : W ⟶ B) (g : W ⟶ B'),
      ∀ k, IsDwyerKanEquivalence (f.app k) ∧ IsDwyerKanEquivalence (g.app k) := by
  obtain ⟨-, Y, i, hY, hi⟩ := h
  obtain ⟨-, Y', i', hY', hi'⟩ := h'
  obtain ⟨e⟩ := HigherCat.isAlgRows_nonempty_iso hY hY'
  exact ⟨_, i, Functor.whiskerRight e.hom (underlyingSegal (n + 1 + m)) ≫ i', fun k =>
    ⟨(hi k).2.2, (hi' k).2.2.isIso_comp ((underlyingSegal (n + 1 + m)).map (e.hom.app k))⟩⟩

/-- The Morita `Γ`-objects of the trivial rows, constant at the identity of `N(Fin_*)`, are
the value-by-value completions of the constant `Γ`-object at the point: a `Γ`-object is one
exactly when it receives a natural map from the constant `Γ`-object at the point that is a
completion at every `⟨k⟩`. -/
theorem isMoritaRows_id_iff (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) :
    IsMoritaRows (constRows m (𝟙 NFin.{u})) n B ↔
      ∃ i : (Functor.const SegalGamma).obj
          (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u})) ⟶ B,
        ∀ k, IsCompletion (i.app k) := by
  constructor
  · rintro ⟨-, Y, i, hY, hi⟩
    obtain ⟨e⟩ := HigherCat.isAlgRows_nonempty_iso (isAlgRows_id_const_point n m) hY
    have hterm : ∀ k K, Nonempty (Limits.IsTerminal ((Y.obj k).obj K)) := fun k K =>
      ⟨Limits.IsTerminal.ofIso stdSimplex.isTerminalObj₀ ((e.app k).app K)⟩
    have hiso := fun k =>
      isIso_underlyingSegalCounit_of_isTerminal (n + 1 + m) (Y.obj k) (hterm k)
    refine ⟨{ app := fun k => e.hom.app k ≫
                inv ((underlyingSegalCounit (n + 1 + m)).app (Y.obj k)) ≫ i.app k
              naturality := fun k k' f => ?_ }, fun k => ?_⟩
    · have h1 := e.hom.naturality f
      have h2 : (underlyingSegal (n + 1 + m)).map (Y.map f) ≫
          (underlyingSegalCounit (n + 1 + m)).app (Y.obj k') =
          (underlyingSegalCounit (n + 1 + m)).app (Y.obj k) ≫ Y.map f :=
        (underlyingSegalCounit (n + 1 + m)).naturality (Y.map f)
      have h3 : (underlyingSegal (n + 1 + m)).map (Y.map f) ≫ i.app k' = i.app k ≫ B.map f :=
        i.naturality f
      have key : Y.map f ≫ inv ((underlyingSegalCounit (n + 1 + m)).app (Y.obj k')) =
          inv ((underlyingSegalCounit (n + 1 + m)).app (Y.obj k)) ≫
            (underlyingSegal (n + 1 + m)).map (Y.map f) := by
        rw [IsIso.comp_inv_eq, Category.assoc, h2, IsIso.inv_hom_id_assoc]
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (Y.map f), key]
      simp only [Category.assoc, h3]
    · exact ((hi k).isIso_comp _ (isNFoldSegal_of_forall_isTerminal (Y.obj k) (hterm k))).isIso_comp
        _ (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨stdSimplex.isTerminalObj₀⟩)
  · rintro ⟨i, hi⟩
    have hiso := isIso_underlyingSegalCounit_of_isTerminal (n + 1 + m)
      (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))
      (fun _ => ⟨stdSimplex.isTerminalObj₀⟩)
    refine ⟨fun _ r h => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric_id r h,
      (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u})),
      { app := fun k => (underlyingSegalCounit (n + 1 + m)).app
          (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u})) ≫ i.app k
        naturality := fun k k' f => ?_ },
      isAlgRows_id_const_point n m,
      fun k => (hi k).isIso_comp _ (isNFoldSegal_underlyingSegal_of_isTerminal (n + 1 + m) _
        fun _ => ⟨stdSimplex.isTerminalObj₀⟩)⟩
    have h1 : i.app k' = i.app k ≫ B.map f := (Category.id_comp _).symm.trans (i.naturality f)
    change (underlyingSegal (n + 1 + m)).map (𝟙 _) ≫ _ ≫ i.app k' = (_ ≫ i.app k) ≫ B.map f
    rw [(underlyingSegal (n + 1 + m)).map_id, Category.id_comp, Category.assoc, ← h1]

/-- A real example: the constant `Γ`-object at the point is a Morita `Γ`-object of the
trivial rows, for every number of multiplications and of further directions: there is one
algebra, whose only bimodules, maps and cells are identities. -/
theorem isMoritaRows_id_const_point (n m : ℕ) :
    IsMoritaRows (constRows m (𝟙 NFin.{u})) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) :=
  (isMoritaRows_id_iff _).2
    ⟨𝟙 _, fun _ => (isCompletion_id_iff _).2 (isCompleteNFoldSegal_const_point (n + 1 + m))⟩

/-- Every object of the target of a completion is equivalent to the image of an object of the
source, for every number of directions. -/
theorem exists_isEquivalentObj_of_isCompletion {d : ℕ} {X Y : NUpleSimplicialSpace.{u} d}
    {i : X ⟶ Y} (h : IsCompletion i) (y : Y.Obj) :
    ∃ x : X.Obj, IsEquivalentObj Y (objMap i x) y := by
  cases d with
  | zero =>
    obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ h.2.2).2 (SSet.π₀.mk y)
    induction c using SSet.π₀.rec with | _ x =>
    exact ⟨x, hc⟩
  | succ d => exact h.2.2.1 y

/-- Every value of a Morita `Γ`-object of the trivial rows has an object to which all its
objects are equivalent: there is only one algebra. -/
theorem exists_obj_forall_isEquivalentObj_of_isMoritaRows_id
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (h : IsMoritaRows (constRows m (𝟙 NFin.{u})) n B) (k : SegalGamma) :
    ∃ a : (B.obj k).Obj, ∀ x : (B.obj k).Obj, IsEquivalentObj (B.obj k) a x := by
  obtain ⟨i, hi⟩ := (isMoritaRows_id_iff B).1 h
  refine ⟨objMap (i.app k) (stdSimplex.obj₀Equiv.symm 0), fun x => ?_⟩
  obtain ⟨b, hb⟩ := exists_isEquivalentObj_of_isCompletion (hi k) x
  have hb0 : b = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  rwa [hb0] at hb

/-- The constant `Γ`-object at the discrete simplicial set with two points is not a Morita
`Γ`-object of the trivial rows, although its values are complete: its two objects are not
equivalent, and there is only one algebra. -/
theorem not_isMoritaRows_id_const_two (n m : ℕ) :
    ¬ IsMoritaRows (constRows m (𝟙 NFin.{u})) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + m) (discrete.obj (ULift.{u} Bool)))) := fun h => by
  obtain ⟨a, ha⟩ := exists_obj_forall_isEquivalentObj_of_isMoritaRows_id h (0 : ℕ)
  have h1 : a = ULift.up false := eq_of_isEquivalentObj_const_discrete (ha (ULift.up false))
  have h2 : a = ULift.up true := eq_of_isEquivalentObj_const_discrete (ha (ULift.up true))
  exact Bool.false_ne_true (congrArg ULift.down (h1.symm.trans h2))

/-- The constant `Γ`-object at the empty simplicial set is not a Morita `Γ`-object of the
trivial rows: the algebra gives an object. -/
theorem not_isMoritaRows_id_const_bot (n m : ℕ) :
    ¬ IsMoritaRows (constRows m (𝟙 NFin.{u})) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + m)
        ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}))) := fun h => by
  obtain ⟨a, -⟩ := exists_obj_forall_isEquivalentObj_of_isMoritaRows_id h (0 : ℕ)
  exact a.2.elim

/-- The values of a Morita `Γ`-object of rows are complete fold Segal spaces. -/
theorem isCompleteNFoldSegal_obj_of_isMoritaRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (h : IsMoritaRows π n B)
    (k : SegalGamma) : IsCompleteNFoldSegal (B.obj k) :=
  h.isCompleteNFoldSegal_obj k

/-- The constant `Γ`-object at the interval is not a Morita `Γ`-object of any rows: its values
are not complete. -/
theorem not_isMoritaRows_const_interval {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) :
    ¬ IsMoritaRows π n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + m) (Δ[1] : SSet.{u}))) := fun h =>
  not_isCompleteNFoldSegal_const_interval (n + 1 + m) (h.isCompleteNFoldSegal_obj (0 : ℕ))

/-- Only rows whose row at `(0, …, 0)` has good relative tensor products have a Morita
`Γ`-object. -/
theorem hasGoodRelativeTensorProducts_of_isMoritaRows
    {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (h : IsMoritaRows π n B)
    {D : SSet.{u}} (r : D ⟶ NDelta.{u} 1) (hr : IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r) :
    HasGoodRelativeTensorProducts r :=
  h.1 D r hr

/-- Without good relative tensor products there is no Morita category.  The rows constant at
the inclusion of the empty simplicial subset of `N(Fin_*)` have no Morita `Γ`-object, although
their `Γ`-object of composite algebras, empty at every level, is complete. -/
theorem not_isMoritaRows_bot (n : ℕ) (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + 0)) :
    ¬ IsMoritaRows (constRows 0 (⊥ : NFin.{u}.Subcomplex).ι) n B := fun h => by
  have hm := (hasGoodRelativeTensorProducts_of_isMoritaRows h
    (Limits.pullback.snd (⊥ : NFin.{u}.Subcomplex).ι (NDelta.cut.{u} 1))
    ⟨_, IsPullback.of_hasPullback _ _⟩).1
  obtain ⟨x, -⟩ := DeltaMonoidalSanity.exists_vertex_over_pt Nat.one_pos
    (Limits.pullback.snd (⊥ : NFin.{u}.Subcomplex).ι (NDelta.cut.{u} 1)) (h := hm)
    (fun _ : Fin 1 => ⦋0⦌)
  exact ((Limits.pullback.fst (⊥ : NFin.{u}.Subcomplex).ι (NDelta.cut.{u} 1)).app _ x).2.elim

/-- Rows constant at a symmetric monoidal infinity-category `q` are compatible with
`K`-indexed colimits exactly when `q` is: the maps between the rows are identities. -/
theorem isCompatibleRows_constRows_iff (K : SSet.{u}) (m : ℕ) (q : V ⟶ NFin.{u}) :
    IsCompatibleRows K (constRows m q) ↔ IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) q :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ => ⟨𝟙 _, (Category.id_comp _).trans (Category.comp_id _).symm,
    fun _ _ hx => hx⟩⟩⟩

/-- The rows constant at the filters on the natural numbers, with intersection as tensor
product, are not compatible with the colimits of increasing sequences: the meet with the
filter of cofinite sets does not preserve the least upper bound of the principal filters of
the initial segments. -/
theorem not_isCompatibleRows_filter (m : ℕ) :
    ¬ IsCompatibleRows (nerve (ULift.{u} ℕ))
      (constRows m (MeetFam.proj (Filter (ULift.{u} ℕ)))) := fun h =>
  MeetFam.not_isCompatibleWithColimitsOfShape_nerve_nat_filter h.1

/-- Rows constant at a frame, with the meet as tensor product, are compatible with the
colimits of every shape. -/
theorem isCompatibleRows_frame (K : SSet.{u}) (m : ℕ) (L : Type u) [Order.Frame L] :
    IsCompatibleRows K (constRows m (MeetFam.proj L)) :=
  (isCompatibleRows_constRows_iff K m _).2 (MeetFam.isCompatibleWithColimitsOfShape_of_frame K)

/-- The standing hypothesis of the source, geometric realizations preserved by the tensor
product, gives the good relative tensor products that a Morita category asks for: for rows
constant at a symmetric monoidal category, compatibility with the colimits indexed by the nerve
of the opposite of the simplex category implies them. -/
theorem hasGoodRelativeTensorProducts_of_isCompatibleRows {E : Type u} [Category.{0} E]
    {P : E ⥤ FinPtd.{u}} [InfinityCat.IsSymmetricMonoidal (nerveMap P)]
    (h : IsCompatibleRows (NDelta.{u} 1) (constRows m (nerveMap P))) (D : SSet.{u})
    (r : D ⟶ NDelta.{u} 1)
    (hr : IsDeltaOfSymmetric ((constRows m (nerveMap P)).app (op (zeroIndex m))) r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨t, sq⟩ := hr
  exact hasGoodRelativeTensorProducts_of_isCompatible_nerveMap sq inferInstance h.1

/-- So in a symmetric monoidal category that is compatible with geometric realizations the
Morita category is any completion of its composite algebras, nothing more being asked. -/
theorem isMoritaRows_of_isCompatibleRows {E : Type u} [Category.{0} E]
    {P : E ⥤ FinPtd.{u}} [InfinityCat.IsSymmetricMonoidal (nerveMap P)]
    (h : IsCompatibleRows (NDelta.{u} 1) (constRows m (nerveMap P)))
    {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hY : IsAlgRows (constRows m (nerveMap P)) n Y) (i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B)
    (hi : ∀ k, IsCompletion (i.app k)) : IsMoritaRows (constRows m (nerveMap P)) n B :=
  ⟨hasGoodRelativeTensorProducts_of_isCompatibleRows h, Y, i, hY, hi⟩

/-- In particular a frame, with the meet as tensor product, has good relative tensor
products. -/
theorem hasGoodRelativeTensorProducts_frame (m : ℕ) (L : Type u) [Order.Frame L] (D : SSet.{u})
    (r : D ⟶ NDelta.{u} 1)
    (hr : IsDeltaOfSymmetric ((constRows m (MeetFam.proj L)).app (op (zeroIndex m))) r) :
    HasGoodRelativeTensorProducts r :=
  have : InfinityCat.IsSymmetricMonoidal (nerveMap (MeetFam.index L)) :=
    MeetFam.isSymmetricMonoidal_proj L
  hasGoodRelativeTensorProducts_of_isCompatibleRows (isCompatibleRows_frame _ m L) D r hr

/-! ### The three notions -/

/-- A symmetric monoidal higher category presented by the rows constant at a symmetric
monoidal infinity-category `q` that is compatible with `K`-indexed colimits, in the sense
of the source, is compatible with `K`-indexed colimits. -/
theorem isCompatibleWithColimitsGamma_of_constRows {K : SSet.{u}} {q : V ⟶ NFin.{u}}
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
    (hS : IsRowPresentation (constRows m q) S)
    (hq : IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) q) :
    IsCompatibleWithColimitsGamma K S :=
  ⟨_, constRows m q, hS, (isCompatibleRows_constRows_iff K m q).2 hq⟩

/-- The powers of the truth values with discrete levels, extended by `m` directions in which
they are constant, are presented by the rows constant at the truth values with disjunction:
the symmetric monoidal `(∞, 1 + m)`-category of truth values, whose cells of degree above 1
are identities. -/
theorem isRowPresentation_truthValues (m : ℕ) :
    IsRowPresentation (constRows m PropFam.proj.{u})
      ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) ⋙ extendRows (0 + 1) m) :=
  HigherCat.isRowPresentation_of_isAlgRows (fun _ => PropFam.isSymmetricMonoidal_proj)
    (HigherCat.isAlgRows_constRows (isAlgGamma_discreteSpace_deltaPower PropFam.proj.{u}
      PropFam.exists_partialOrder_iso_deltaPower_proj) m)

/-- A real example: the truth values with disjunction, as a symmetric monoidal
`(∞, 1 + m)`-category, are compatible with `K`-indexed colimits for every `K` with a vertex:
the colimit of a diagram is the disjunction of its members, and the disjunction with a fixed
truth value preserves nonempty disjunctions. -/
theorem isCompatibleWithColimitsGamma_truthValues (K : SSet.{u}) (hK : Nonempty (K _⦋0⦌))
    (m : ℕ) :
    IsCompatibleWithColimitsGamma K
      ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) ⋙ extendRows (0 + 1) m) :=
  isCompatibleWithColimitsGamma_of_constRows (isRowPresentation_truthValues m)
    ((TensorColimitsSanity.isCompatibleWithColimitsOfShape_proj_iff K).2 hK)

/-- The truth values with disjunction have geometric realizations, preserved by the tensor
product: they are compatible with the colimits indexed by the nerve of the opposite of the
simplex category, the hypothesis of the dualizability theorem. -/
theorem isCompatibleWithColimitsGamma_truthValues_geometricRealizations (m : ℕ) :
    IsCompatibleWithColimitsGamma (nerve (DeltaCat.{u} 1)ᵒᵖ)
      ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) ⋙ extendRows (0 + 1) m) :=
  isCompatibleWithColimitsGamma_truthValues _
    ⟨nerveEquiv.symm (op (DeltaN.of fun _ => ⦋0⦌))⟩ m

/-- Something with all colimits whose tensor product fails to preserve them: the truth values
with disjunction have the empty colimit, the false proposition, but the disjunction with the
true proposition does not preserve it.  So they are compatible with the colimits of a shape
without vertices in no presentation by rows. -/
theorem hasColimitsOfShape_and_not_isCompatibleWithColimitsGamma_truthValues (K : SSet.{u})
    [IsEmpty (K _⦋0⦌)] (m : ℕ) :
    HasColimitsOfShape K (underlying PropFam.proj.{u} : SSet.{u}) ∧
      ¬ IsCompatibleWithColimitsGamma K
        ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) ⋙ extendRows (0 + 1) m) := by
  refine ⟨fun D => ?_, HigherCat.not_isCompatibleWithColimitsGamma_truthValues_of_isEmpty K m⟩
  obtain ⟨x, hx⟩ := TensorColimitsSanity.exists_val_iff.{u} (∃ k, PropFam.val (D.app _ k))
  obtain ⟨h, h0, hcol⟩ := (PropFam.exists_isColimitCocone_iff D x).2 hx
  exact ⟨h, x, h0, hcol⟩

/-- The truth values with disjunction are compatible with the colimits of a shape exactly when
it has a vertex, whatever rows present them. -/
theorem isCompatibleWithColimitsGamma_truthValues_iff (K : SSet.{u}) (m : ℕ) :
    IsCompatibleWithColimitsGamma K
        ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) ⋙ extendRows (0 + 1) m) ↔
      Nonempty (K _⦋0⦌) :=
  ⟨fun h => by
    by_contra hK
    have : IsEmpty (K _⦋0⦌) := not_nonempty_iff.1 hK
    exact HigherCat.not_isCompatibleWithColimitsGamma_truthValues_of_isEmpty K m h,
    fun hK => isCompatibleWithColimitsGamma_truthValues K hK m⟩

/-- A real example with higher cells: the natural numbers with their order and addition and with
a 2-morphism for every natural number on the identity of a positive number are compatible with
geometric realizations.  A simplicial object of numbers is constant, and its value stays a
colimit among the cells of every shape. -/
theorem isCompatibleWithColimitsGamma_labelledCells_geometricRealizations :
    IsCompatibleWithColimitsGamma (m := 1) (NDelta.{0} 1) labelledCells :=
  HigherCat.isCompatibleWithColimitsGamma_labelledCells

/-- The colimits have to stay colimits among the higher cells.  The numbers have the coproducts
of pairs and addition preserves them, so the row at `0` is compatible with them; but the
coproduct of two copies of `1` is not one among the cells of shape `[1]`, as different
2-morphisms out of the two copies do not factor: the rows are not compatible with them. -/
theorem isCompatibleWithColimitsOfShape_and_not_isCompatibleRows_labelledRows_pair :
    IsCompatibleWithColimitsOfShape (nerve (Discrete (Fin 2))) (𝟙 NFin.{0})
        (labelledRows.app (op (zeroIndex 1))) ∧
      ¬ IsCompatibleRows (nerve (Discrete (Fin 2))) labelledRows :=
  ⟨HigherCat.isCompatibleWithColimitsOfShape_labelledRows_pair,
    HigherCat.not_isCompatibleRows_labelledRows_pair⟩

open LabFam Limits in
/-- Without labels in the source, a map of labels keeps the coequalizers: that of a pair of maps
from `x` to `y` is `y`. -/
theorem preservesColimitsOfShape_mapFibre_parallelPair {A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    [Subsingleton A] (φ : A →+ B) :
    Limits.PreservesColimitsOfShape WalkingParallelPair (mapFibre φ 1) := by
  have hle : ∀ {x y : Fibre A 1} (f g : x ⟶ y), f = g := fun f g =>
    Subtype.ext (hom_ext (f.2.trans g.2.symm) (Subsingleton.elim _ _))
  refine ⟨fun {F} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
  let s : Cocone F := ⟨F.obj .one,
    { app := fun j => match j with
        | .zero => F.map .left
        | .one => 𝟙 _
      naturality := fun _ _ _ => hle _ _ }⟩
  let e : F.obj .one ≅ c.pt := ⟨c.ι.app .one, hc.desc s, hle _ _, hle _ _⟩
  let e' := (mapFibre φ 1).mapIso e
  refine ⟨fun t => e'.inv ≫ t.ι.app .one, fun t j => ?_, fun t m hm => ?_⟩
  · have h1 : (mapFibre φ 1).map (c.ι.app .one) ≫ e'.inv ≫ t.ι.app .one = t.ι.app .one :=
      e'.hom_inv_id_assoc _
    cases j
    · rw [← t.w .left, ← ((mapFibre φ 1).mapCocone c).w .left, Category.assoc]
      exact congrArg (_ ≫ ·) h1
    · exact h1
  · exact (e'.eq_inv_comp).2 (hm .one)

open LabFam Limits in
/-- The coequalizers of numbers stay coequalizers in every row with labels: the row at `0` has that
of two maps from `x` to `y`, which is `y`, and addition preserves it. -/
theorem isCompatibleRows_labelledRows_parallelPair :
    IsCompatibleRows (nerve WalkingParallelPair) labelledRows := by
  have : Subsingleton (Differences ((zeroIndex 1) 0)) := Differences.subsingleton_zero
  have : Finite ((nerve WalkingParallelPair) _⦋0⦌) := Finite.of_equiv _ nerveEquiv.symm
  have : Nonempty ((nerve WalkingParallelPair) _⦋0⦌) := ⟨nerveEquiv.symm .zero⟩
  refine ⟨⟨fun Y hY => ?_, fun n Xs Y X e f he hf i V G _ => ?_⟩, fun l =>
    ⟨underlyingLabelMap l, underlyingLabelMap_ι l, ?_⟩⟩
  · obtain rfl : Y = NFin.pt 1 := hY
    exact ((hasColimitsOfShape_nerve_nerve_iff (J := WalkingParallelPair) (D := ℕ)).2
      inferInstance).of_iso fibreNatIso
  · exact preservesColimitsOfShape_fibre_of_finite
      ((e i).tgt_eq.symm.trans ((congrArg (NFin.{0}.δ 0) (he i).1).trans (NFin.rho n i).tgt_eq))
      (f.tgt_eq.symm.trans ((congrArg (NFin.{0}.δ 0) hf).trans (NFin.fold n).tgt_eq)) G
  · have h := ((preservesColimitsOfShape_nerve_nerveMap_iff _).2
      (preservesColimitsOfShape_mapFibre_parallelPair
        (Differences.restrict (toZero l 0)))).iso_comp_iso (fibreIso 1).symm (fibreIso 1)
    have h' : InfinityCat.PreservesColimitsOfShape (nerve WalkingParallelPair)
        (fibreLabelMap (Differences.restrict (toZero l 0))) := by
      simpa only [fibreLabelMap, Iso.symm_hom, Category.assoc] using h
    exact h'

/-- The point, the trivial symmetric monoidal higher category, is compatible with the
colimits of every shape. -/
theorem isCompatibleWithColimitsGamma_const_point (K : SSet.{u}) (m : ℕ) :
    IsCompatibleWithColimitsGamma K ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{u}))) :=
  isCompatibleWithColimitsGamma_of_constRows (isRowPresentation_id_const_point m)
    (TensorColimitsSanity.isCompatibleWithColimitsOfShape_id_of_base K (𝟙 NFin.{u}))

/-- With no further direction every symmetric monoidal infinity-category `q` presents its own
`Γ`-object, whose value at `⟨k⟩` is the complete Segal space of the coCartesian sections of `q`
over the pointed maps out of `⟨k⟩`. -/
theorem isRowPresentation_gammaClassifyingDiagram (q : V ⟶ NFin.{u})
    [hq : InfinityCat.IsSymmetricMonoidal q] :
    IsRowPresentation (constRows 0 q) (gammaClassifyingDiagram q) :=
  HigherCat.isRowPresentation_of_isAlgRows (fun _ => hq)
    ((HigherCat.isAlgRows_constRows_zero_iff q 0 _).2 (isAlgGamma_gammaClassifyingDiagram hq.1))

/-- So a symmetric monoidal infinity-category that is compatible with `K`-indexed colimits in the
sense of the source is compatible with them as a symmetric monoidal `(∞, 1)`-category. -/
theorem isCompatibleWithColimitsGamma_gammaClassifyingDiagram {K : SSet.{u}} (q : V ⟶ NFin.{u})
    [InfinityCat.IsSymmetricMonoidal q] (h : IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) q) :
    IsCompatibleWithColimitsGamma (m := 0) K (gammaClassifyingDiagram q) :=
  isCompatibleWithColimitsGamma_of_constRows (isRowPresentation_gammaClassifyingDiagram q) h

/-- A real example of the source's kind, which is no partial order: for a commutative ring `k` that
contains the rational numbers, the derived category of `k` with its tensor product is compatible
with all small colimits. -/
theorem isCompatibleWithColimitsGamma_vect (k : Type u) [CommRing k] [Algebra ℚ k]
    (K : SSet.{u + 1}) (hK : ∀ d, Small.{u} (K.obj d)) :
    IsCompatibleWithColimitsGamma (m := 0) K
      (gammaClassifyingDiagram (DerivedGeometry.vectProj k)) :=
  have := DerivedGeometry.isSymmetricMonoidal_modProj (DerivedGeometry.groundSemifree k)
  isCompatibleWithColimitsGamma_gammaClassifyingDiagram _
    (FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_modProj _ K hK)

/-- In particular the derived category of `k` is compatible with geometric realizations, the
colimits indexed by the nerve of the opposite of the simplex category. -/
theorem isCompatibleWithColimitsGamma_vect_geometricRealizations (k : Type u) [CommRing k]
    [Algebra ℚ k] :
    IsCompatibleWithColimitsGamma (m := 0) (nerve (DeltaCat.{u + 1} 1)ᵒᵖ)
      (gammaClassifyingDiagram (DerivedGeometry.vectProj k)) :=
  isCompatibleWithColimitsGamma_vect k _ fun _ =>
    have : Small.{u} (DeltaCat.{u + 1} 1)ᵒᵖ :=
      small_map (β := Fin 1 → SimplexCategory) (equivToOpposite.symm.trans Equiv.ulift)
    small_nerve_obj_of_locallySmall _ _

/-- Being compatible with colimits does not depend on how `S` is modelled: if `S` maps to `S'` by
a levelwise monomorphism that is a weak homotopy equivalence, such as a levelwise fibrant
replacement, then the rows that present one are those that present the other, and one is compatible exactly
when the other is. -/
theorem isRowPresentation_and_isCompatibleWithColimitsGamma_invariant (K : SSet.{u})
    {S S' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)} (e : S ⟶ S')
    (hm : ∀ k L, Mono ((e.app k).app L)) (he : ∀ k L, IsWeakEquivalence ((e.app k).app L)) :
    (∀ {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
        (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}),
      IsRowPresentation π S ↔ IsRowPresentation π S') ∧
    (IsCompatibleWithColimitsGamma K S ↔ IsCompatibleWithColimitsGamma K S') :=
  ⟨fun _ => isRowPresentation_iff_of_mono_isWeakEquivalence e hm he,
    isCompatibleWithColimitsGamma_iff_of_mono_isWeakEquivalence K e hm he⟩

/-- A symmetric monoidal higher category that is compatible with colimits is presented by
rows of symmetric monoidal infinity-categories, the row at `(0, …, 0)` being compatible with
these colimits in the sense of the source. -/
theorem exists_isRowPresentation_of_isCompatibleWithColimitsGamma {K : SSet.{u}}
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)} (h : IsCompatibleWithColimitsGamma K S) :
    ∃ (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}),
      IsRowPresentation π S ∧
        IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) (π.app (op (zeroIndex m))) := by
  obtain ⟨𝒱, π, hπ, hc⟩ := h
  exact ⟨𝒱, π, hπ, hc.1⟩

/-- Something that is not compatible with colimits of any shape: the 2-uple space
`(k, l) ↦ N(Fin 2)_l`, taken as a constant `Γ`-object.  It is a double category with a cell
between two different objects, not a symmetric monoidal `(∞, 2)`-category, and no rows
present it. -/
theorem not_isCompatibleWithColimitsGamma_const_secondDirection (K : SSet.{0}) :
    ¬ IsCompatibleWithColimitsGamma (m := 1) K ((Functor.const SegalGamma).obj
      ((Pi.eval (fun _ : Fin (1 + 1) => SimplexCategory) 1).op ⋙ nerve (Fin 2) ⋙ discrete)) :=
  fun h => by
  obtain ⟨𝒱, π, hπ, -⟩ := h
  exact not_isRowPresentation_const_secondDirection π hπ

/-- With no further direction, a Morita `Γ`-object of a symmetric monoidal infinity-category
`q` is a Morita category of every symmetric monoidal `(∞, 1)`-category presented by `q`. -/
theorem isEvenHigherMoritaGamma_of_isMoritaGamma {q : V ⟶ NFin.{u}}
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 0)}
    (hS : IsRowPresentation (constRows 0 q) S)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hB : IsMoritaGamma q n B) :
    IsEvenHigherMoritaGamma S n B :=
  ⟨_, constRows 0 q, hS,
    HigherCat.isMoritaRows_constRows_zero_of_isMoritaGamma hB⟩

/-- With no further direction, a Morita `Γ`-object of a symmetric monoidal infinity-category
of pointed objects of `q` is a pointed Morita category of every symmetric monoidal
`(∞, 1)`-category presented by `q`. -/
theorem isPointedMoritaGamma_of_isMoritaGamma {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}}
    {U : V' ⟶ V} (hU : IsPointedObjects q q' U)
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 0)}
    (hS : IsRowPresentation (constRows 0 q) S)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hB : IsMoritaGamma q' n B) :
    IsPointedMoritaGamma S n B :=
  ⟨_, _, constRows 0 q, constRows 0 q', (Functor.const _).map U, hS, fun _ => hU,
    HigherCat.isMoritaRows_constRows_zero_of_isMoritaGamma hB⟩

/-- A real example with a tensor product: with no multiplication, the Morita category of the
truth values with disjunction is the truth values themselves, the powers with discrete
levels. -/
theorem isEvenHigherMoritaGamma_truthValues_zero :
    IsEvenHigherMoritaGamma (m := 0) (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) 0
      (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) :=
  isEvenHigherMoritaGamma_of_isMoritaGamma (isRowPresentation_truthValues 0)
    MoritaGammaSanity.isMoritaGamma_truthValues_zero

/-- A real example with a tensor product: with no multiplication, the pointed Morita category
of the truth values with disjunction is again the truth values themselves, since every truth
value has exactly one pointing, the implication from the false proposition. -/
theorem isPointedMoritaGamma_truthValues_zero :
    IsPointedMoritaGamma (m := 0) (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) 0
      (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) :=
  isPointedMoritaGamma_of_isMoritaGamma isPointedObjects_truthValues
    (isRowPresentation_truthValues 0) MoritaGammaSanity.isMoritaGamma_truthValues_zero

/-- The values and the tensor product of the example: the objects at `⟨k⟩` of the Morita
category and of the pointed Morita category of the truth values, with no multiplication, are
the families of `k` truth values; the map induced by a map `f` of `Γ` takes the disjunctions
over the fibres of `f`, and the map induced by the map `⟨2⟩ ⟶ ⟨1⟩` sending `1` and `2` to `1`
is the disjunction. -/
theorem exists_objEquiv_truthValues :
    ∃ e : ∀ k : ℕ, ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace).obj k).Obj ≃
        (Fin k → Prop),
      (∀ (k k' : ℕ) (f : @Quiver.Hom SegalGamma _ k k')
        (x : ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace).obj k).Obj) (j : Fin k'),
        e k' (objMap ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace).map f) x) j ↔
          ∃ i, FinPtd.ofGamma.{u}.map f i = some j ∧ e k x i) ∧
        ∀ x : ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace).obj (2 : ℕ)).Obj,
          e 1 (objMap ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace).map
            MoritaGammaSanity.foldGamma) x) 0 ↔ e 2 x 0 ∨ e 2 x 1 := by
  obtain ⟨e, he⟩ := PropFam.exists_vertexEquiv_deltaPower_proj.{u}
  refine ⟨fun k => e k, fun k k' f x j => he k k' f x j, fun x => ?_⟩
  refine (he 2 1 MoritaGammaSanity.foldGamma x 0).trans ?_
  rw [MoritaGammaSanity.ofGamma_map_foldGamma.{u, u}]
  constructor
  · rintro ⟨i, -, hi⟩
    exact Fin.exists_fin_two.1 ⟨i, hi⟩
  · intro h
    obtain ⟨i, hi⟩ := Fin.exists_fin_two.2 h
    exact ⟨i, rfl, hi⟩

/-! ### The truth values with one multiplication -/

/-- With one multiplication, the value at `⟨1⟩` of a Morita `Γ`-object of the rows constant at
the truth values with disjunction is a Morita category, in the sense of the algebraic model, of
the truth values with one tensor product. -/
theorem isHigherMoritaCategory_obj_one_of_isMoritaRows_truthValues
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}
    (h : IsMoritaRows (constRows 0 PropFam.proj.{u}) 1 B) :
    IsHigherMoritaCategory (PropFam.deltaProj.{u} 1) (B.obj (1 : ℕ)) := by
  obtain ⟨-, Y, i, hY, hi⟩ := h
  obtain ⟨t, sq⟩ := PropFam.exists_isPullback_deltaPower_one.{u} 1
  have hU := MoritaGammaSanity.isAlgUple_obj_of_isAlgGamma _
    ((isAlgRows_constRows_zero_iff _ 1 Y).1 hY) (1 : ℕ)
  obtain ⟨e⟩ := AlgUpleSanity.isAlgUple_nonempty_iso _ hU (isAlgUple_chainSpace sq)
  have hD : IsAlgUple (PropFam.deltaProj.{u} 1) (Y.obj (1 : ℕ)) :=
    (isAlgUple_chainSpace (PropFam.isPullback_deltaProj.{u} 1)).of_iso e.symm
  have hg := (HigherMoritaSanity.isHigherMoritaCategory_underlyingSegal_of_isAlgUple_truthValues
    hD).1
  exact ⟨hg.1, hg.2.1, Y.obj (1 : ℕ), i.app (1 : ℕ), hD, hi (1 : ℕ)⟩

/-- A pointed Morita category that is not the point, with one multiplication: every pointed
Morita `Γ`-object of the rows constant at the truth values with disjunction, which are their
own pointed objects, has exactly two objects at `⟨1⟩` up to equivalence, the two truth values,
each an algebra pointed by the implication from the false proposition. -/
theorem exists_surjective_isEquivalentObj_iff_of_isPointedMoritaRows_truthValues
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}
    (h : IsPointedMoritaRows (constRows 0 PropFam.proj.{u}) (constRows 0 PropFam.proj.{u})
      (𝟙 _) 1 B) :
    ∃ t : (B.obj (1 : ℕ)).Obj → Prop, Function.Surjective t ∧
      ∀ x y, IsEquivalentObj (B.obj (1 : ℕ)) x y ↔ (t x ↔ t y) :=
  HigherMoritaSanity.exists_surjective_isEquivalentObj_iff_of_isHigherMoritaCategory_truthValues
    (isHigherMoritaCategory_obj_one_of_isMoritaRows_truthValues h.2)

/-- The point is not a pointed Morita `Γ`-object, with one multiplication, of the rows constant
at the truth values with disjunction: their false and their true proposition are two algebras
that are not equivalent, although it is one of those of the truth values with conjunction,
whose only pointed object is the true proposition. -/
theorem not_isPointedMoritaRows_truthValues_one_const_point :
    ¬ IsPointedMoritaRows (m := 0) (constRows 0 PropFam.proj.{u})
      (constRows 0 PropFam.proj.{u}) (𝟙 _) 1
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 1 + 0) (Δ[0] : SSet.{u}))) := fun h => by
  obtain ⟨t, ht, hiff⟩ :=
    exists_surjective_isEquivalentObj_iff_of_isPointedMoritaRows_truthValues h
  obtain ⟨x, hx⟩ := ht True
  obtain ⟨y, hy⟩ := ht False
  have e : x = y := (stdSimplex.obj₀Equiv (n := 0)).injective (Subsingleton.elim (α := Fin 1) _ _)
  exact cast (hx.symm.trans ((congrArg t e).trans hy)) trivial

/-- An example of the source's kind: for a nontrivial commutative ring `k` that contains the
rational numbers, every pointed Morita category of the complexes over `k`, with one
multiplication, has two objects that are not equivalent. -/
theorem exists_not_isEquivalentObj_of_isPointedMoritaRows_vect (k : Type u) [CommRing k]
    [Algebra ℚ k] [Nontrivial k] {𝒱' : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ SSet.{u + 1}}
    {π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u + 1}} {U : 𝒱' ⟶ (Functor.const _).obj _}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + 1)}
    (h : IsPointedMoritaRows (constRows 0 (DerivedGeometry.vectProj k)) π' U 1 B) :
    ∃ x y : (B.obj (1 : ℕ)).Obj, ¬ IsEquivalentObj (B.obj (1 : ℕ)) x y :=
  HigherCat.exists_not_isEquivalentObj_of_isPointedMoritaRows_vect k h

/-- At `⟨1⟩` such a Morita category exists, without any hypothesis: the first power of the
truth values has an uple space of composite algebras, and the 2-fold Segal space underlying it
is a Morita category of it with two objects up to equivalence.  So the value at `⟨1⟩` computed
for every pointed Morita category of the truth values is attained. -/
theorem exists_isHigherMoritaCategory_deltaPower_truthValues_one :
    ∃ X : NUpleSimplicialSpace.{u} 2,
      IsHigherMoritaCategory (deltaPower.proj PropFam.proj.{u} 1 (1 : ℕ)) X ∧
        ∃ t : X.Obj → Prop, Function.Surjective t ∧
          ∀ x y, IsEquivalentObj X x y ↔ (t x ↔ t y) := by
  obtain ⟨t, sq⟩ := PropFam.exists_isPullback_deltaPower_one.{u} 1
  have hD : IsAlgUple (PropFam.deltaProj.{u} 1) (PropFam.chainSpace.{u} 1) :=
    isAlgUple_chainSpace (PropFam.isPullback_deltaProj.{u} 1)
  have hX := (HigherMoritaSanity.isHigherMoritaCategory_underlyingSegal_of_isAlgUple_truthValues
    hD).1
  refine ⟨(underlyingSegal 2).obj (PropFam.chainSpace.{u} 1), ?_,
    HigherMoritaSanity.exists_surjective_isEquivalentObj_iff_of_isHigherMoritaCategory_truthValues
      hX⟩
  refine ⟨PropFam.isDeltaMonoidal_of_isPullback (Φ := DeltaN.cut 1) sq
    (DeltaN.numCells_corolla.{u} 1)
    fun I => ⟨DeltaN.cellEquiv I, fun c a => DeltaN.cut_map_cellHom_isSome_iff I c a⟩,
    fun k D r hr => hr.2.elim fun _ sq' =>
      PropFam.hasGoodRelativeTensorProducts_of_isPullback_incl sq sq',
    PropFam.chainSpace.{u} 1, 𝟙 _, isAlgUple_chainSpace sq,
    (isCompletion_id_iff _).2 PropFam.isCompleteNFoldSegal_underlyingSegal_chainSpace_one⟩

/-- A pointed example with one multiplication in which the pointed bimodules are not trivial.
The truth values with disjunction are their own pointed objects, and a pointed Morita `Γ`-object
`B` of their rows is a pointed Morita category of them with exactly two objects at `⟨1⟩` up to
equivalence.  The value at `⟨1⟩` can be computed: the
first power has an uple space `Y` of composite algebras whose underlying 2-fold Segal space is a
Morita category of it, and the slice of `Y` in the direction of bimodules is the nerve, with
discrete levels, of the following category: its objects are the truth values, an arrow from `a`
to `b` is a truth value implied by `a` and by `b`, and the composite of two arrows, the relative
tensor product, is their disjunction.  So false and true are two pointed algebras, and true is
a pointed bimodule from false to false that is not the identity. -/
theorem isPointedMoritaGamma_truthValues_one :
    IsPointedObjects PropFam.proj.{u} PropFam.proj.{u} (𝟙 _) ∧
    (∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1),
      IsPointedMoritaRows (constRows 0 PropFam.proj.{u}) (constRows 0 PropFam.proj.{u}) (𝟙 _)
          1 B →
        IsPointedMoritaGamma (m := 0) (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) 1 B ∧
          ∃ t : (B.obj (1 : ℕ)).Obj → Prop, Function.Surjective t ∧
            ∀ x y, IsEquivalentObj (B.obj (1 : ℕ)) x y ↔ (t x ↔ t y)) ∧
    ∃ Y : NUpleSimplicialSpace.{u} (1 + 1),
      IsAlgUple (deltaPower.proj PropFam.proj.{u} 1 (1 : ℕ)) Y ∧
      IsHigherMoritaCategory (deltaPower.proj PropFam.proj.{u} 1 (1 : ℕ))
        ((underlyingSegal 2).obj Y) ∧
      Nonempty (Y.slice (0 : Fin 1).castSucc (zeroIndex 2) ≅
        nerve (Bim (ULift.{u} (Fin 1 →o Prop))) ⋙ discrete) ∧
      ∀ (a b c : Bim (ULift.{u} (Fin 1 →o Prop))) (f : a ⟶ b) (g : b ⟶ c) (x : Fin 1),
        ((f ≫ g).1.down x ↔ f.1.down x ∨ g.1.down x) := by
  obtain ⟨t, sq⟩ := PropFam.exists_isPullback_deltaPower_one.{u} 1
  refine ⟨isPointedObjects_truthValues,
    fun B hB => ⟨⟨_, _, constRows 0 PropFam.proj, constRows 0 PropFam.proj, 𝟙 _,
      isRowPresentation_truthValues 0, hB⟩,
      exists_surjective_isEquivalentObj_iff_of_isPointedMoritaRows_truthValues hB⟩,
    PropFam.chainSpace.{u} 1, isAlgUple_chainSpace sq,
    ⟨PropFam.isDeltaMonoidal_of_isPullback (Φ := DeltaN.cut 1) sq
      (DeltaN.numCells_corolla.{u} 1)
      fun I => ⟨DeltaN.cellEquiv I, fun c a => DeltaN.cut_map_cellHom_isSome_iff I c a⟩,
      fun k D r hr => hr.2.elim fun _ sq' =>
        PropFam.hasGoodRelativeTensorProducts_of_isPullback_incl sq sq',
      PropFam.chainSpace.{u} 1, 𝟙 _, isAlgUple_chainSpace sq,
      (isCompletion_id_iff _).2 PropFam.isCompleteNFoldSegal_underlyingSegal_chainSpace_one⟩,
    ⟨eqToIso (PropFam.chainSpace_slice_castSucc 0 (zeroIndex 2)) ≪≫
      Functor.isoWhiskerRight (PropFam.chainSliceIso _ _) discrete⟩,
    fun a b c f g x => Iff.rfl⟩

/-- A pointed Morita category that is not the point, built with nothing assumed: with one
multiplication the symmetric monoidal category of truth values under disjunction has a pointed
Morita category, a functor on all of `Γ`, whose objects at `⟨1⟩` are sent onto the truth values
so that two are equivalent exactly when their truth values agree. -/
theorem exists_isPointedMoritaGamma_truthValues_one :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1),
      IsPointedMoritaGamma (m := 0) (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) 1 B ∧
        ∃ t : (B.obj (1 : ℕ)).Obj → Prop, Function.Surjective t ∧
          ∀ x y, IsEquivalentObj (B.obj (1 : ℕ)) x y ↔ (t x ↔ t y) := by
  obtain ⟨B, hB, hG⟩ := exists_isPointedMoritaRows_truthValues_one.{u}
  exact ⟨B, hG, exists_surjective_isEquivalentObj_iff_of_isPointedMoritaRows_truthValues hB⟩

/-- Composition is the relative tensor product.  In the rows constant at the truth values with
disjunction, with one multiplication, the algebra of shape `[2]` of a monotone predicate `P` on
boxes, two bimodules and the value over their composite, is an algebra of the rows exactly when
the value over the composite is the disjunction of the two: a composite of two false bimodules
is false. -/
theorem homVertexEquiv_mem_rowAlg_truthValues_iff
    {t : (deltaPower PropFam.proj.{u} 1 (1 : ℕ) : SSet.{u}) ⟶ nerve PropFam.{u}}
    (sq : IsPullback t (deltaPower.proj PropFam.proj.{u} 1 (1 : ℕ)) PropFam.proj.{u}
      (NDelta.cut.{u} 1))
    (P : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋2⦌) → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ → P ξ') (l : Fin 0 → SimplexCategory) :
    homVertexEquiv _ _ (PropFam.boxAlg sq (fun _ : Fin 1 => ⦋2⦌) P hmono) ∈
        (rowAlg (constRows 0 PropFam.proj.{u}) 1 (1 : ℕ) (fun _ => ⦋2⦌) l).obj (op ⦋0⦌) ↔
      (P (DeltaN.box (0 : Fin 3) (2 : Fin 3) (by decide)) →
        P (DeltaN.box (0 : Fin 3) (1 : Fin 3) (by decide)) ∨
          P (DeltaN.box (1 : Fin 3) (2 : Fin 3) (by decide))) := by
  rw [rowAlg_constRows]
  refine (HigherCat.homVertexEquiv_mem_compositeAlg_iff (deltaPower.proj PropFam.proj.{u} 1 (1 : ℕ))
    _ _).trans ((PropFam.isComposite_boxAlg_iff sq hmono).trans ?_)
  constructor
  · intro h
    exact (PropFam.CompPred.box_iff ⟨P, hmono, h⟩ (i := (0 : Fin 3)) (j := (1 : Fin 3))
      (l := (2 : Fin 3)) (by decide) (by decide)).1
  · intro h ξ hξ
    by_cases hs : (DeltaN.hi ξ : ℕ) ≤ (DeltaN.lo ξ : ℕ) + 1
    · obtain ⟨a, c, hc⟩ := DeltaN.ActCell.exists_cell_eq_self ξ hs
      exact ⟨a, c, by rwa [hc]⟩
    · have h0 : (DeltaN.lo ξ : ℕ) = 0 := by
        have h2 : (DeltaN.hi ξ : ℕ) < 3 := (DeltaN.hi ξ).2
        omega
      have h2 : (DeltaN.hi ξ : ℕ) = 2 := by
        have h2 : (DeltaN.hi ξ : ℕ) < 3 := (DeltaN.hi ξ).2
        omega
      have e : ξ = DeltaN.box (0 : Fin 3) (2 : Fin 3) (by decide) :=
        DeltaN.hom_ext_lo_hi (Fin.ext h0) (Fin.ext h2)
      rcases h (e ▸ hξ) with hl | hr
      · obtain ⟨a, c, hc⟩ := DeltaN.ActCell.exists_cell_eq_box.{u} ξ (0 : Fin 2)
          (Fin.le_def.2 h0.le) (Fin.le_def.2 (h2.symm ▸ (by decide : 1 ≤ 2)))
        exact ⟨a, c, by rw [hc]; exact hl⟩
      · obtain ⟨a, c, hc⟩ := DeltaN.ActCell.exists_cell_eq_box.{u} ξ (1 : Fin 2)
          (Fin.le_def.2 (h0.symm ▸ Nat.zero_le _)) (Fin.le_def.2 h2.ge)
        exact ⟨a, c, by rw [hc]; exact hr⟩

/-- Equivalences, not maps: in the rows constant at the truth values with disjunction an
equivalence between two chains of maps of algebras is an identity.  The implication from the
false proposition to the true one is a map of algebras and not an edge of a space of algebras,
so the two stay different objects. -/
theorem eq_of_edge_rowAlgLevel_truthValues (n : ℕ) (I : Fin n → SimplexCategory)
    (l : Fin 0 → SimplexCategory) (j : SimplexCategory)
    (e : ((ihom (stdSimplex.{u}.obj j)).obj ((ihom (NDelta.over.{u} I)).obj
      (deltaPower PropFam.proj.{u} n (1 : ℕ) : SSet.{u}))) _⦋1⦌)
    (he : e ∈ (rowAlgLevel (constRows 0 PropFam.proj.{u}) n (1 : ℕ) I l j).obj (op ⦋1⦌)) :
    ((ihom (stdSimplex.{u}.obj j)).obj ((ihom (NDelta.over.{u} I)).obj
      (deltaPower PropFam.proj.{u} n (1 : ℕ) : SSet.{u}))).δ 1 e =
    ((ihom (stdSimplex.{u}.obj j)).obj ((ihom (NDelta.over.{u} I)).obj
      (deltaPower PropFam.proj.{u} n (1 : ℕ) : SSet.{u}))).δ 0 e := by
  obtain ⟨t, sq⟩ := PropFam.exists_isPullback_deltaPower_one.{u} n
  rw [rowAlgLevel_constRows] at he
  obtain ⟨s, rfl⟩ := he
  have hS : ∀ (Y : SSet.{u})
      (f g : Y ⟶ (compositeAlg (deltaPower.proj PropFam.proj.{u} n (1 : ℕ)) I : SSet.{u})),
      (∀ y : Y _⦋0⦌, f.app _ y = g.app _ y) → f = g :=
    fun Y f g h => compositeAlg_hom_ext I sq f g h
  have hx := eq_map_const_of_mem_core
    (fun Y f g h => ihom_hom_ext_of_forall_app_eq hS f g h)
    (fun x y e he => eq_of_isInvertibleEdge_ihom hS
      (fun _ _ => eq_of_isInvertibleEdge_compositeAlg I sq) e he) s.1 s.2
  rw [← δ_naturality_apply, ← δ_naturality_apply]
  refine congrArg _ (Subtype.ext ?_)
  change ((ihom (stdSimplex.{u}.obj j)).obj
      (compositeAlg (deltaPower.proj PropFam.proj.{u} n (1 : ℕ)) I : SSet.{u})).δ 1 s.1 =
    ((ihom (stdSimplex.{u}.obj j)).obj
      (compositeAlg (deltaPower.proj PropFam.proj.{u} n (1 : ℕ)) I : SSet.{u})).δ 0 s.1
  refine (congrArg _ hx).trans (Eq.trans ?_ (congrArg _ hx.symm))
  have key : ∀ (W : SSet.{u}) (v : W _⦋0⦌), W.δ 1 (W.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) =
      W.δ 0 (W.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) := by
    intro W v
    rw [SimplicialObject.δ_def, SimplicialObject.δ_def, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      Subsingleton.elim (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.const _ ⦋0⦌ 0)
        (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.const _ ⦋0⦌ 0)]
  exact key _ _

/-- A real example for every number of multiplications and of further directions: the Morita
category of the point, the trivial symmetric monoidal higher category, is the point. -/
theorem isEvenHigherMoritaGamma_const_point (n m : ℕ) :
    IsEvenHigherMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{u}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) :=
  HigherCat.isEvenHigherMoritaGamma_const_point n m

/-- A real example for every number of multiplications and of further directions: the pointed
Morita category of the point, the trivial symmetric monoidal higher category, is the point. -/
theorem isPointedMoritaGamma_const_point (n m : ℕ) :
    IsPointedMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{u}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) :=
  HigherCat.isPointedMoritaGamma_const_point n m

/-- A pointed example that differs from the unpointed one: for a partial order `L` with
finite meets, taken with the meet as tensor product, the point is a pointed Morita
`Γ`-object of the rows constant at `L`, for every number of multiplications: the greatest
element is the only pointed object, and it has only one algebra structure. -/
theorem isPointedMoritaRows_meet_const_point (L : Type u) [SemilatticeInf L] [OrderTop L]
    (n m : ℕ) :
    IsPointedMoritaRows (constRows m (MeetFam.proj L)) (constRows m (𝟙 NFin.{u}))
      ((Functor.const _).map (nerveMap (MeetFam.unitSection L))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) :=
  HigherCat.isPointedMoritaRows_meet_const_point L n m

/-- The pointed Morita `Γ`-objects of the rows constant at a partial order `L` with finite
meets, with the rows of pointed objects given by the greatest element, are the value-by-value
completions of the point: two points are not one. -/
theorem not_isPointedMoritaRows_meet_const_two (L : Type u) [SemilatticeInf L] [OrderTop L]
    (n m : ℕ) :
    ¬ IsPointedMoritaRows (constRows m (MeetFam.proj L)) (constRows m (𝟙 NFin.{u}))
      ((Functor.const _).map (nerveMap (MeetFam.unitSection L))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (discrete.obj (ULift.{u} Bool)))) := fun h =>
  not_isMoritaRows_id_const_two n m h.2

/-- The values of a Morita category are complete fold Segal spaces. -/
theorem isCompleteNFoldSegal_obj_of_isEvenHigherMoritaGamma
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (h : IsEvenHigherMoritaGamma S n B) (k : SegalGamma) : IsCompleteNFoldSegal (B.obj k) := by
  obtain ⟨𝒱, π, -, hB⟩ := h
  exact hB.isCompleteNFoldSegal_obj k

/-- The values of a pointed Morita category are complete fold Segal spaces. -/
theorem isCompleteNFoldSegal_obj_of_isPointedMoritaGamma
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (h : IsPointedMoritaGamma S n B) (k : SegalGamma) : IsCompleteNFoldSegal (B.obj k) := by
  obtain ⟨𝒱, 𝒱', π, π', U, -, -, hB⟩ := h
  exact hB.isCompleteNFoldSegal_obj k

/-- The constant `Γ`-object at the interval is not a Morita category of any symmetric
monoidal higher category: its values are not complete. -/
theorem not_isEvenHigherMoritaGamma_const_interval
    (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)) (n : ℕ) :
    ¬ IsEvenHigherMoritaGamma S n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + m) (Δ[1] : SSet.{u}))) := fun h =>
  not_isCompleteNFoldSegal_const_interval (n + 1 + m)
    (isCompleteNFoldSegal_obj_of_isEvenHigherMoritaGamma h (0 : ℕ))

/-- The constant `Γ`-object at the interval is not a pointed Morita category of any symmetric
monoidal higher category: its values are not complete. -/
theorem not_isPointedMoritaGamma_const_interval
    (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)) (n : ℕ) :
    ¬ IsPointedMoritaGamma S n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + m) (Δ[1] : SSet.{u}))) := fun h =>
  not_isCompleteNFoldSegal_const_interval (n + 1 + m)
    (isCompleteNFoldSegal_obj_of_isPointedMoritaGamma h (0 : ℕ))

/-- Something that has no Morita category: the 2-uple space `(k, l) ↦ N(Fin 2)_l`, taken as
a constant `Γ`-object, is not a symmetric monoidal `(∞, 2)`-category, since it has a cell
between two different objects, and nothing is its Morita category. -/
theorem not_isEvenHigherMoritaGamma_const_secondDirection (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 1)) :
    ¬ IsEvenHigherMoritaGamma (m := 1) ((Functor.const SegalGamma).obj
      ((Pi.eval (fun _ : Fin (1 + 1) => SimplexCategory) 1).op ⋙ nerve (Fin 2) ⋙ discrete))
      n B := fun h => by
  obtain ⟨𝒱, π, hπ, -⟩ := h
  exact not_isRowPresentation_const_secondDirection π hπ

/-- Something that has no pointed Morita category: the 2-uple space `(k, l) ↦ N(Fin 2)_l`,
taken as a constant `Γ`-object, is not a symmetric monoidal `(∞, 2)`-category, and nothing
is its pointed Morita category. -/
theorem not_isPointedMoritaGamma_const_secondDirection (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 1)) :
    ¬ IsPointedMoritaGamma (m := 1) ((Functor.const SegalGamma).obj
      ((Pi.eval (fun _ : Fin (1 + 1) => SimplexCategory) 1).op ⋙ nerve (Fin 2) ⋙ discrete))
      n B := fun h => by
  obtain ⟨𝒱, 𝒱', π, π', U, hπ, -⟩ := h
  exact not_isRowPresentation_const_secondDirection π hπ

/-! ### A nontrivial algebra -/

/-- The Morita category of the truth values with disjunction, with one multiplication, has
algebras other than the unit: its objects at `⟨k⟩` up to equivalence are the families of `k`
truth values, all of which occur, and the map induced by a map of `Γ` takes the disjunctions
over its fibres. -/
theorem exists_isEvenHigherMoritaGamma_truthValues_one_values :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1))
      (t : ∀ k : ℕ, (B.obj k).Obj → Fin k → Prop),
      IsEvenHigherMoritaGamma (m := 0) (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace)
          1 B ∧
        (∀ k, Function.Surjective (t k)) ∧
        (∀ k x y, IsEquivalentObj (B.obj k) x y ↔ t k x = t k y) ∧
        ∀ (k k' : ℕ) (f : @Quiver.Hom SegalGamma _ k k') (x : (B.obj k).Obj) (j : Fin k'),
          t k' (objMap (B.map f) x) j ↔
            ∃ i, FinPtd.ofGamma.{u}.map f i = some j ∧ t k x i :=
  ⟨PropFam.chainGamma.{u} 1 ⋙ underlyingSegal 2,
    fun k => PropFam.familyValue (FinPtd.ofGamma.{u}.obj k),
    ⟨_, _, isRowPresentation_truthValues 0, isPointedMoritaRows_chainGamma_one.2⟩,
    fun k => (PropFam.surjective_familyValue_and_isEquivalentObj_iff k).1,
    fun k => (PropFam.surjective_familyValue_and_isEquivalentObj_iff k).2,
    fun _ _ f x j => PropFam.familyValue_map_iff f x j⟩

/-- The Morita category of the truth values with one multiplication has two objects at `⟨1⟩`
that are not equivalent. -/
theorem exists_not_isEquivalentObj_isEvenHigherMoritaGamma_truthValues_one :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)) (x y : (B.obj (1 : ℕ)).Obj),
      IsEvenHigherMoritaGamma (m := 0) (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace)
          1 B ∧ ¬ IsEquivalentObj (B.obj (1 : ℕ)) x y := by
  obtain ⟨B, t, hB, hs, he, -⟩ := exists_isEvenHigherMoritaGamma_truthValues_one_values.{u}
  obtain ⟨x, hx⟩ := hs 1 fun _ => True
  obtain ⟨y, hy⟩ := hs 1 fun _ => False
  refine ⟨B, x, y, hB, fun h => ?_⟩
  have := ((he (1 : ℕ) x y).1 h).symm.trans hx
  rw [hy] at this
  exact cast (congrFun this 0).symm trivial

/-- Pointed bimodules with a further direction: the truth values with disjunction, with identity
2-cells, have with one multiplication a Morita category that is also their pointed Morita
category, whose objects at `⟨1⟩` up to equivalence are the truth values. -/
theorem exists_isPointedMoritaGamma_truthValues_cells :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1 + 1))
      (t : (B.obj (1 : ℕ)).Obj → Prop),
      IsPointedMoritaGamma (m := 1)
          ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) ⋙ extendRows (0 + 1) 1) 1 B ∧
        IsEvenHigherMoritaGamma (m := 1)
          ((deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) ⋙ extendRows (0 + 1) 1) 1 B ∧
        Function.Surjective t ∧ ∀ x y, IsEquivalentObj (B.obj (1 : ℕ)) x y ↔ t x = t y :=
  HigherCat.exists_isPointedMoritaGamma_truthValues_cells

/-! ### Rows that depend on their index -/

/-- A real example with a further direction: the rows of natural numbers, labelled at `[k]` by
the differences along `[k]`, present their powers with discrete levels, the symmetric monoidal
`(∞, 2)`-category of natural numbers with a 2-morphism for every natural number on each
positive identity. -/
theorem isRowPresentation_labelledCells :
    IsRowPresentation (m := 1) labelledRows labelledCells :=
  HigherCat.isRowPresentation_labelledCells

/-- The maps between the algebras of the row `[k]` are all the maps of that row, not only those
coming from the row at `0`. -/
theorem rowAlg_labelledRows_eq_top (k : SegalGamma) (I : Fin 0 → SimplexCategory)
    (l : Fin 1 → SimplexCategory) : rowAlg labelledRows 0 k I l = ⊤ :=
  HigherCat.rowAlg_labelledRows_eq_top k I l

/-- The rows of labelled natural numbers are their own rows of pointed objects, so their
`Γ`-object of cells is their pointed Morita `Γ`-object with no multiplication. -/
theorem isPointedMoritaRows_labelledCells :
    IsPointedMoritaRows labelledRows labelledRows (𝟙 _) 0 labelledCells :=
  HigherCat.isPointedMoritaRows_labelledCells

/-- A pointed Morita category with a further direction that is not constant in it: with no
multiplication the natural numbers with labelled identities are their own. -/
theorem isPointedMoritaGamma_labelledCells :
    IsPointedMoritaGamma (m := 1) labelledCells 0 labelledCells :=
  HigherCat.isPointedMoritaGamma_labelledCells

/-- With no multiplication the natural numbers with labelled identities are their own Morita
category. -/
theorem isEvenHigherMoritaGamma_labelledCells :
    IsEvenHigherMoritaGamma (m := 1) labelledCells 0 labelledCells :=
  HigherCat.isEvenHigherMoritaGamma_labelledCells

/-- The objects of that pointed Morita category at `⟨k⟩` are the families of `k` natural
numbers. -/
theorem nonempty_objEquiv_labelledCells (k : ℕ) :
    Nonempty ((labelledCells.obj k).Obj ≃ (Fin k → ℕ)) :=
  HigherCat.nonempty_objEquiv_labelledCells k

/-- Its higher cells depend on the last index: over one identity it has a different cell for
every natural number, all with the same boundary, composed by addition. -/
theorem exists_cells_labelledCells :
    ∃ c : ℕ → (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌) _⦋1⦌) _⦋0⦌,
      Function.Injective c ∧
      (∀ (a b : ℕ) (i : Fin 2),
        (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ i).app (op ⦋0⦌) (c a) =
          (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ i).app (op ⦋0⦌) (c b)) ∧
      ∀ a b : ℕ, ∃ t : (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌) _⦋2⦌) _⦋0⦌,
        (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ 2).app (op ⦋0⦌) t = c a ∧
        (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ 0).app (op ⦋0⦌) t = c b ∧
        (((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ 1).app (op ⦋0⦌) t = c (a + b) :=
  HigherCat.exists_cells_labelledCells

/-- A real example with a further direction and any number of multiplications: the bimodules
over `0` of natural numbers with labelled equalities are the pointed Morita category of the
labelled cells. -/
theorem isPointedMoritaGamma_labelledBimodules (n : ℕ) :
    IsPointedMoritaGamma (m := 1) labelledCells n (labelledBimodules n) :=
  HigherCat.isPointedMoritaGamma_labelledBimodules n

/-- The same bimodules are the Morita category of the labelled cells. -/
theorem isEvenHigherMoritaGamma_labelledBimodules (n : ℕ) :
    IsEvenHigherMoritaGamma (m := 1) labelledCells n (labelledBimodules n) :=
  HigherCat.isEvenHigherMoritaGamma_labelledBimodules n

/-- With a multiplication `0` is the only algebra of the labelled cells. -/
theorem subsingleton_obj_labelledBimodules {n : ℕ} (hn : 1 ≤ n) (k : SegalGamma) :
    Subsingleton ((labelledBimodules n).obj k).Obj :=
  HigherCat.subsingleton_obj_labelledBimodules n hn k

/-- The pointings of these bimodules are the inequalities from `0`: each number has one, and it
has no inverse unless the number is `0`. -/
theorem pointing_labelledBimodules (x : LabFam.Fibre (Differences ⦋0⦌) 1) :
    Nonempty (Unique (⟨fun _ => 0⟩ ⟶ x)) ∧ (x.mem 0 ≠ 0 → IsEmpty (x ⟶ ⟨fun _ => 0⟩)) := by
  refine ⟨⟨@uniqueOfSubsingleton _ ⟨fun f g => Subtype.ext (LabFam.hom_ext (f.2.trans g.2.symm)
    (Subsingleton.elim _ _))⟩ ⟨⟨some, fun b => (congrFun (SumFam.push_some _) b).le.trans
      (Nat.zero_le _), 0, fun _ _ => rfl⟩, rfl⟩⟩, fun hx => ⟨fun f => hx ?_⟩⟩
  exact Nat.le_zero.1 (LabFam.mem_le f 0)

/-- Between the bimodules there are higher cells that are not identities: over one boundary a
different one for every natural number, composed by addition. -/
theorem exists_cells_labelledBimodules (n : ℕ) :
    ∃ c : ℕ → (((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n) _⦋1⦌)
        _⦋0⦌,
      Function.Injective c ∧
      (∀ (a b : ℕ) (i : Fin 2),
        ((((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n)).δ i).app
            (op ⦋0⦌) (c a) =
          ((((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n)).δ i).app
            (op ⦋0⦌) (c b)) ∧
      ∀ a b : ℕ,
        ∃ t : (((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n) _⦋2⦌)
          _⦋0⦌,
        ((((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n)).δ 2).app
            (op ⦋0⦌) t = c a ∧
        ((((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n)).δ 0).app
            (op ⦋0⦌) t = c b ∧
        ((((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n)).δ 1).app
            (op ⦋0⦌) t = c (a + b) :=
  HigherCat.exists_cells_labelledBimodules n

/-- In each of the `n` directions these cells compose as the relative tensor products over `0`:
positive bimodules and the numbers of their cells add up. -/
theorem exists_composition_labelledBimodules (n : ℕ) (i : Fin n) :
    ∃ c : ℕ × ℕ →
        (((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n) _⦋1⦌) _⦋0⦌,
      Function.Injective c ∧ ∀ a b d e : ℕ,
        ∃ t : (((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n) _⦋2⦌)
          _⦋0⦌,
        ((((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n)).δ 2).app
            (op ⦋0⦌) t = c (a, d) ∧
        ((((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n)).δ 0).app
            (op ⦋0⦌) t = c (b, e) ∧
        ((((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n)).δ 1).app
            (op ⦋0⦌) t = c (a + b + 1, d + e) :=
  HigherCat.exists_composition_labelledBimodules n i

/-- The simplicial space `X` has, for every element of `M`, a different edge from one vertex to
itself, and the edges of `a` and `b` have that of `mul a b` as a composite. -/
def ComposesBy (X : SimplicialObject SSet.{u}) {M : Type v} (mul : M → M → M) : Prop :=
  ∃ c : M → (X _⦋1⦌) _⦋0⦌, Function.Injective c ∧ ∀ a b : M, ∃ t : (X _⦋2⦌) _⦋0⦌,
    (X.δ 2).app (op ⦋0⦌) t = c a ∧ (X.δ 0).app (op ⦋0⦌) t = c b ∧
      (X.δ 1).app (op ⦋0⦌) t = c (mul a b)

/-- A pointed Morita category with pointed bimodules and higher cells, for every number `n` of
multiplications.  The labelled cells have a 2-morphism for every natural number on the identity
of `1`, composed by addition.  Their pointed Morita category has them again, as cells between
bimodules; in each of the `n` directions the bimodules and these cells are composed by relative
tensor products, which add both the bimodules and the cells. -/
theorem isPointedMoritaGamma_labelledBimodules_composesBy (n : ℕ) :
    IsPointedMoritaGamma (m := 1) labelledCells n (labelledBimodules n) ∧
      ComposesBy ((labelledCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌) (fun a b : ℕ => a + b) ∧
      ComposesBy (((labelledBimodules n).obj (1 : ℕ)).slice (Fin.last (n + 1)) (cubeIndex n))
        (fun a b : ℕ => a + b) ∧
      ∀ i : Fin n, ComposesBy
        (((labelledBimodules n).obj (1 : ℕ)).slice i.castSucc.castSucc (cubeIndex n))
        (fun a b : ℕ × ℕ => (a.1 + b.1 + 1, a.2 + b.2)) := by
  refine ⟨isPointedMoritaGamma_labelledBimodules n, ?_, ?_, fun i => ?_⟩
  · obtain ⟨c, h, -, hc⟩ := exists_cells_labelledCells
    exact ⟨c, h, hc⟩
  · obtain ⟨c, h, -, hc⟩ := exists_cells_labelledBimodules n
    exact ⟨c, h, hc⟩
  · obtain ⟨c, h, hc⟩ := exists_composition_labelledBimodules n i
    exact ⟨c, h, fun a b => hc a.1 b.1 a.2 b.2⟩

/-! ### One object: pointings forget the 2-cells -/

/-- With no multiplication the 2-category with one object, one 1-morphism and the natural
numbers as 2-cells is its own Morita category. -/
theorem isEvenHigherMoritaGamma_endomorphismCells :
    IsEvenHigherMoritaGamma (m := 1) endomorphismCells 0 endomorphismCells :=
  HigherCat.isEvenHigherMoritaGamma_endomorphismCells

/-- It has infinitely many 2-cells with one boundary. -/
theorem exists_cells_endomorphismCells :
    ∃ c : ℕ → (((endomorphismCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌) _⦋1⦌) _⦋0⦌,
      Function.Injective c ∧ ∀ (a b : ℕ) (i : Fin 2),
        (((endomorphismCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ i).app (op ⦋0⦌) (c a) =
          (((endomorphismCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ i).app (op ⦋0⦌) (c b) :=
  HigherCat.exists_cells_endomorphismCells

/-- An example in which the pointings act on the higher cells: the only algebra of pointed
objects is the unit and only the identity 2-cell respects its pointing, so for every number of
multiplications the pointed Morita category is the point. -/
theorem isPointedMoritaGamma_endomorphismCells (n : ℕ) :
    IsPointedMoritaGamma (m := 1) endomorphismCells n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + 1) (Δ[0] : SSet.{0}))) :=
  HigherCat.isPointedMoritaGamma_endomorphismCells n

/-- So the two Morita categories differ in their higher cells: with no multiplication the
2-category is its own Morita category, with a different 2-cell for every natural number over one
boundary, and its pointed Morita category has none of them but the identity. -/
theorem isEvenHigherMoritaGamma_and_isPointedMoritaGamma_endomorphismCells :
    IsEvenHigherMoritaGamma (m := 1) endomorphismCells 0 endomorphismCells ∧
      (∃ c : ℕ → (((endomorphismCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌) _⦋1⦌) _⦋0⦌,
        Function.Injective c ∧ ∀ (a b : ℕ) (i : Fin 2),
          (((endomorphismCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ i).app (op ⦋0⦌) (c a) =
            (((endomorphismCells.obj (1 : ℕ)).slice 1 fun _ => ⦋1⦌).δ i).app (op ⦋0⦌) (c b)) ∧
      IsPointedMoritaGamma (m := 1) endomorphismCells 0 ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (0 + 1 + 1) (Δ[0] : SSet.{0}))) :=
  ⟨isEvenHigherMoritaGamma_endomorphismCells, exists_cells_endomorphismCells,
    isPointedMoritaGamma_endomorphismCells 0⟩

/-- The rows of this 2-category are not their own rows of pointed objects, although the row at
`0`, a point over every pointed finite set, is. -/
theorem not_isPointedMoritaRows_id_endomorphismRows (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 1)) :
    ¬ IsPointedMoritaRows endomorphismRows endomorphismRows (𝟙 _) n B :=
  HigherCat.not_isPointedMoritaRows_id_endomorphismRows n B

/-- The trivial rows, the pointed objects of the row at `0`, are not pointed objects of these
rows: every row must consist of pointed objects. -/
theorem not_isPointedMoritaRows_zero_endomorphismRows (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 1)) :
    ¬ IsPointedMoritaRows endomorphismRows (constRows 1 (𝟙 NFin.{0})) zeroEndomorphisms n B :=
  HigherCat.not_isPointedMoritaRows_zero_endomorphismRows n B

/-! ### Several pointings of one object -/

/-- An object can have many pointings: the pointed objects of the category with one object and
the natural numbers as endomorphisms are the natural numbers with their order and addition, a
pointing `a` having a map to a pointing `b` when some loop `d` has `d + a = b`. -/
theorem isPointedObjects_loops :
    IsPointedObjects (EndFam.proj ℕ) (LabFam.proj (Differences ⦋0⦌)) forgetLoopPointings :=
  HigherCat.isPointedObjects_loops

/-- With no multiplication the numbers with their order are a pointed Morita category of the
category with one object and the numbers as loops. -/
theorem isPointedMoritaGamma_loops :
    IsPointedMoritaGamma (m := 0) loops 0 loopPointings :=
  HigherCat.isPointedMoritaGamma_loops

/-- The loops have one object, and the pointed Morita category has at `⟨k⟩` an object for
every family of `k` natural numbers: the pointing is part of the object. -/
theorem obj_loops_and_loopPointings (k : ℕ) :
    Subsingleton (loops.obj k).Obj ∧ Nonempty ((loopPointings.obj k).Obj ≃ (Fin k → ℕ)) :=
  ⟨subsingleton_obj_loops _, nonempty_objEquiv_loopPointings k⟩

/-- A pointed Morita category with more objects than there are in the category itself: at `⟨k⟩`
the category of loops has one object, and the pointed Morita category has one for every family
of `k` natural numbers. -/
theorem isPointedMoritaGamma_loops_and_obj :
    IsPointedMoritaGamma (m := 0) loops 0 loopPointings ∧
      ∀ k : ℕ, Subsingleton (loops.obj k).Obj ∧
        Nonempty ((loopPointings.obj k).Obj ≃ (Fin k → ℕ)) :=
  ⟨isPointedMoritaGamma_loops, obj_loops_and_loopPointings⟩

/-- Forgetting the pointings is not injective on objects. -/
theorem not_mono_forgetLoopPointings : ¬ Mono forgetLoopPointings := fun _ => by
  let x : LabFam (Differences ⦋0⦌) := ⟨1, fun _ => 0⟩
  let y : LabFam (Differences ⦋0⦌) := ⟨1, fun _ => 1⟩
  have h : (nerveEquiv.symm x : (nerve (LabFam (Differences ⦋0⦌))) _⦋0⦌) = nerveEquiv.symm y :=
    (mono_iff_injective (forgetLoopPointings.app (op ⦋0⦌))).1 inferInstance
      (ComposableArrows.ext₀ rfl)
  obtain ⟨-, h'⟩ := LabFam.mk.injEq .. ▸ congrArg (fun z : ComposableArrows _ 0 => z.obj 0) h
  exact Nat.zero_ne_one (congrFun (eq_of_heq h') 0)

/-! ### With no multiplication the unit has an arrow to every object -/

/-- A strongly initial vertex lifts along a trivial fibration. -/
theorem exists_isStronglyInitial_of_rlp {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) {y : Y _⦋0⦌}
    (hy : IsStronglyInitial y) : ∃ x : X _⦋0⦌, IsStronglyInitial x := by
  obtain ⟨l, -, hl⟩ := exists_lift_of_rlp_mono hp (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (Subcomplex.isInitialBot.to X) (SSet.yonedaEquiv.symm y) (Subcomplex.isInitialBot.hom_ext _ _)
  have hx : p.app _ (SSet.yonedaEquiv l) = y := (SSet.yonedaEquiv_comp l p).symm.trans
    ((congrArg SSet.yonedaEquiv hl).trans (Equiv.apply_symm_apply _ _))
  refine ⟨SSet.yonedaEquiv l, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := hy n (σ ≫ p) ((congrArg (p.app _) hσ).trans hx)
  obtain ⟨t, ht, -⟩ := exists_lift_of_rlp_mono hp ∂Δ[n + 1].ι σ τ hτ.symm
  exact ⟨t, ht⟩

/-- If a simplicial set has a vertex with an edge to every vertex, so has its classifying
diagram. -/
theorem exists_forall_arrow_classifyingDiagram {X : SSet.{u}} {s : X _⦋0⦌}
    (hs : ∀ t : X _⦋0⦌, Nonempty (Edge s t)) :
    ∃ a : (classifyingDiagram X _⦋0⦌) _⦋0⦌, ∀ b : (classifyingDiagram X _⦋0⦌) _⦋0⦌,
      ∃ w : (classifyingDiagram X _⦋1⦌) _⦋0⦌,
        ((classifyingDiagram X).δ 1).app _ w = a ∧ ((classifyingDiagram X).δ 0).app _ w = b := by
  let E := ClassifyingDiagramSanity.vertexEquiv X
  refine ⟨(E 0).symm s, fun b => ?_⟩
  obtain ⟨e⟩ := hs (E 0 b)
  refine ⟨(E 1).symm e.edge, (E 0).injective ?_, (E 0).injective ?_⟩
  · exact (ClassifyingDiagramSanity.vertexEquiv_δ X e.edge 1).trans
      (e.src_eq.trans ((E 0).apply_symm_apply s).symm)
  · exact (ClassifyingDiagramSanity.vertexEquiv_δ X e.edge 0).trans e.tgt_eq

/-- Equivalent objects of a category with discrete levels are joined by an edge. -/
theorem nonempty_edge_of_isEquivalentObj {N : SSet.{u}} {x y : (discreteSpace.obj N).Obj}
    (h : IsEquivalentObj (discreteSpace.obj N) x y) : Nonempty (N.Edge x y) := by
  obtain ⟨u, -⟩ := h
  induction u using Quot.ind with | _ u =>
  exact ⟨discreteSpace.homObjEquiv N x y u⟩

/-- With no multiplication and no further direction the pointed Morita category is the category of
pointed objects, in which the unit has a morphism to every object.  So in a pointed Morita category
with discrete levels `N` some object has an edge to an object over every object, up to an
equivalence. -/
theorem exists_forall_edge_of_isPointedMoritaGamma_zero
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 0)} {N : SegalGamma ⥤ SSet.{u}}
    (h : IsPointedMoritaGamma (m := 0) S 0 (N ⋙ discreteSpace)) :
    ∃ a : (N.obj (1 : ℕ)) _⦋0⦌, ∀ b, ∃ c, Nonempty (Edge a c) ∧ Nonempty (Edge c b) := by
  obtain ⟨𝒱, 𝒱', π, π', U, -, hU, -, Y, i, hY, hi⟩ := h
  obtain ⟨hq', -, -, -, -, x, -, -, -, hx⟩ := hU (op (zeroIndex 0))
  have hA := HigherCat.isAlgGamma_truncation_of_isAlgRows hY
  rw [HigherCat.truncation_zero] at hA
  obtain ⟨e⟩ := MoritaGammaSanity.isAlgGamma_nonempty_iso _
    (isAlgGamma_gammaClassifyingDiagram hq'.isCoCartesianFibration) hA
  obtain ⟨s, hs⟩ := exists_isStronglyInitial_of_rlp
    (FurtherTheory.rlp_gammaSectionsEval hq'.isCoCartesianFibration (1 : ℕ)) hx
  obtain ⟨a, ha⟩ := exists_forall_arrow_classifyingDiagram hs.nonempty_edge
  let φ : (gammaClassifyingDiagram (π'.app (op (zeroIndex 0)))).obj (1 : ℕ) ⟶
      discreteSpace.obj (N.obj (1 : ℕ)) := e.hom.app (1 : ℕ) ≫ i.app (1 : ℕ)
  refine ⟨(φ.app (op (zeroIndex 1))).app _ a, fun b => ?_⟩
  obtain ⟨c, hc⟩ := (hi (1 : ℕ)).2.2.1 b
  refine ⟨_, ?_, nonempty_edge_of_isEquivalentObj hc⟩
  obtain ⟨w, hw₁, hw₀⟩ := ha (((e.inv.app (1 : ℕ)).app (op (zeroIndex 1))).app _ c)
  have hφ (j : Fin 2) : (N.obj (1 : ℕ)).δ j ((φ.app (op fun _ => ⦋1⦌)).app (op ⦋0⦌) w) =
      (φ.app (op (zeroIndex 1))).app (op ⦋0⦌) (((classifyingDiagram _).δ j).app (op ⦋0⦌) w) :=
    (congrArg (fun g => g.app (op ⦋0⦌) w) (φ.naturality (Quiver.Hom.op
      (fun _ => SimplexCategory.δ j : zeroIndex 1 ⟶ (fun _ => ⦋1⦌ : Fin 1 → _))))).symm
  exact ⟨Edge.mk _ ((hφ 1).trans (congrArg _ hw₁)) ((hφ 0).trans ((congrArg _ hw₀).trans
    (congrArg (fun g => (g.app (op (zeroIndex 1))).app (op ⦋0⦌) c)
      (e.inv_hom_id_app_assoc (1 : ℕ) (i.app (1 : ℕ))))))⟩

/-! ### A commutative monoid: the pointed Morita category differs from the Morita category -/

section Monoid

open SymmetricMonoidalSanity

/-- A real example with few pointed objects and a tensor product that is not idempotent: a
commutative monoid `M`, the symmetric monoidal infinity-category without morphisms other than
identities whose objects are the elements of `M`.  Its unit is the only object with a map
from the unit, so the pointed objects form the trivial symmetric monoidal infinity-category,
with the families of units as forgetful functor. -/
theorem isPointedObjects_monoid (M : Type u) [CommMonoid M] :
    IsPointedObjects (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) (𝟙 NFin.{u})
      (nerveMap (monoidUnitSection M)) :=
  isPointedObjects_monoidUnitSection M

/-- A commutative monoid with two different elements is not its own symmetric monoidal
infinity-category of pointed objects: an element other than the unit has no pointing. -/
theorem not_isPointedObjects_id_monoid (M : Type u) [CommMonoid M] {x y : M} (hxy : x ≠ y) :
    ¬ IsPointedObjects (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M)))
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) (𝟙 _) :=
  HigherCat.not_isPointedObjects_id_monoid M hxy

/-- The values and the tensor product of the symmetric monoidal `(∞, 1)`-category of a
commutative monoid `M`, the powers with discrete levels: its objects at `⟨k⟩` are the
families of `k` elements of `M`, the map induced by a map `f` of `Γ` multiplies the entries
over the fibres of `f`, and the map induced by the map `⟨2⟩ ⟶ ⟨1⟩` sending `1` and `2` to `1`
is the multiplication of `M`. -/
theorem exists_objEquiv_monoid (M : Type u) [CommMonoid M] :
    ∃ e : ∀ k : ℕ, ((deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace).obj k).Obj ≃
        (Fin k → M),
      (∀ (k k' : ℕ) (f : @Quiver.Hom SegalGamma _ k k')
        (x : ((deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
          (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace).obj k).Obj),
        e k' (objMap ((deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
          (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace).map f) x) =
          (monoidFunctor M).map (FinPtd.ofGamma.{u}.map f) (e k x)) ∧
        ∀ x : ((deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
          (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace).obj (2 : ℕ)).Obj,
          e 1 (objMap ((deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
            (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace).map
              MoritaGammaSanity.foldGamma) x) 0 = e 2 x 0 * e 2 x 1 := by
  obtain ⟨e, he⟩ := exists_vertexEquiv_deltaPower (monoidFunctor M)
  refine ⟨fun k => e k, fun k k' f x => he k k' f x, fun x => ?_⟩
  refine (congrFun (he (2 : ℕ) (1 : ℕ) MoritaGammaSanity.foldGamma x) (0 : Fin 1)).trans ?_
  rw [MoritaGammaSanity.ofGamma_map_foldGamma]
  exact monoidFunctor_map_fold_two M _ 0

/-- With no multiplication, the Morita category of a commutative monoid `M` is `M` itself,
the powers with discrete levels. -/
theorem isEvenHigherMoritaGamma_monoid_zero (M : Type u) [CommMonoid M] :
    IsEvenHigherMoritaGamma (m := 0)
      (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) 0
      (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) :=
  isEvenHigherMoritaGamma_of_isMoritaGamma (isRowPresentation_monoid M)
    (MoritaGammaSanity.isMoritaGamma_monoid_zero M)

/-- The pointed Morita category of a commutative monoid `M` is the point, for every number
of multiplications: the unit of `M` is the only pointed object, and it has exactly one
algebra structure. -/
theorem isPointedMoritaGamma_monoid_const_point (M : Type u) [CommMonoid M] (n : ℕ) :
    IsPointedMoritaGamma (m := 0)
      (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + 0) (Δ[0] : SSet.{u}))) :=
  HigherCat.isPointedMoritaGamma_monoid_const_point M n

/-- The pointed Morita `Γ`-object is formed from the rows of pointed objects, not from the
rows themselves.  For a functor `G` from pointed finite sets to sets with a family of
elements that the maps of `G` carry to one another, such as the units of a commutative
monoid, the rows of pointed objects of the rows constant at the category of elements of `G`
are the trivial rows, and the point is a pointed Morita `Γ`-object, for every number of
multiplications. -/
theorem isPointedMoritaRows_elements_const_point (G : FinPtd.{u} ⥤ Type u)
    (a : ∀ k : FinPtd.{u}, G.obj k)
    (ha : ∀ {k k' : FinPtd.{u}} (f : k ⟶ k'), G.map f (a k) = a k') (n : ℕ) :
    IsPointedMoritaRows (m := 0)
      (constRows 0 (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)))
      (constRows 0 (𝟙 NFin.{u})) ((Functor.const _).map (nerveMap (elementsSection G a ha))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + 0) (Δ[0] : SSet.{u}))) :=
  ⟨fun _ => isPointedObjects_nerveMap_elementsSection G a ha,
    HigherCat.isMoritaRows_id_const_point n 0⟩

/-- The point is a pointed Morita `Γ`-object of the rows constant at a commutative monoid
`M`, with the trivial rows as rows of pointed objects, for every number of multiplications. -/
theorem isPointedMoritaRows_monoid_const_point (M : Type u) [CommMonoid M] (n : ℕ) :
    IsPointedMoritaRows (m := 0)
      (constRows 0 (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))))
      (constRows 0 (𝟙 NFin.{u})) ((Functor.const _).map (nerveMap (monoidUnitSection M))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + 0) (Δ[0] : SSet.{u}))) :=
  ⟨fun _ => isPointedObjects_monoidUnitSection M, HigherCat.isMoritaRows_id_const_point n 0⟩

/-- The pointings matter: for a commutative monoid `M` with two different elements the point
is not a Morita `Γ`-object, with no multiplication, of the rows constant at `M`, although it
is a pointed Morita `Γ`-object of them.  The unpointed Morita category is `M` itself, in
which different elements are not equivalent. -/
theorem not_isMoritaRows_monoid_const_point (M : Type u) [CommMonoid M] {x y : M}
    (hxy : x ≠ y) :
    ¬ IsMoritaRows (m := 0) (constRows 0 (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M)))) 0
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (0 + 1 + 0) (Δ[0] : SSet.{u}))) :=
  HigherCat.not_isMoritaRows_monoid_const_point M hxy

/-- Something that is not a Morita category although its values are complete: for a commutative
monoid `M` with two different elements the point is not the Morita category of `M` with no
multiplication, whatever rows present `M`, although it is the pointed one.  In the Morita
category different elements of `M` are objects with no arrow between them. -/
theorem not_isEvenHigherMoritaGamma_monoid_const_point (M : Type u) [CommMonoid M] {x y : M}
    (hxy : x ≠ y) :
    ¬ IsEvenHigherMoritaGamma (m := 0)
      (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) 0
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (0 + 1 + 0) (Δ[0] : SSet.{u}))) := by
  obtain ⟨ev, -⟩ := exists_vertexEquiv_deltaPower (monoidFunctor M)
  obtain ⟨P, _, ⟨e⟩⟩ := exists_partialOrder_iso_deltaPower_elements (monoidFunctor M) (1 : ℕ)
  exact not_isEvenHigherMoritaGamma_zero_of_ne (1 : ℕ) e.symm
    (c := (ev (1 : ℕ)).symm fun _ => x) (c' := (ev (1 : ℕ)).symm fun _ => y)
    fun h => hxy (congrFun ((ev (1 : ℕ)).symm.injective h) ⟨0, Nat.one_pos⟩)

/-- In the symmetric monoidal `(∞, 1)`-category of a commutative monoid every edge joins an object
to itself. -/
theorem eq_of_edge_deltaPower_monoid (M : Type u) [CommMonoid M]
    {x y : (deltaPower (V := nerve (monoidFunctor M).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 (1 : ℕ) : SSet.{u}) _⦋0⦌}
    (e : Edge x y) : x = y := by
  have : Subsingleton (DeltaN.{u} 0)ᵒᵖ :=
    ⟨fun X Y => Opposite.unop_injective (ULift.ext _ _ (funext fun k => k.elim0))⟩
  have : Quiver.IsThin (DeltaN.{u} 0)ᵒᵖ := fun X Y =>
    ⟨fun f g => Quiver.Hom.unop_inj (funext fun k => k.elim0)⟩
  let I := deltaPowerElementsIso (monoidFunctor M) 0 (1 : ℕ)
  have h := nerveEquiv.injective (elements_eq_of_hom _ (nerve.homEquiv (e.map I.hom)))
  exact (mono_iff_injective (I.hom.app (op ⦋0⦌))).1 inferInstance h

/-- Something that is not a pointed Morita category although it is a Morita category: a commutative
monoid `M` with two different elements is its own Morita category with no multiplication, and the
pointed Morita category of nothing, since no object of `M` has an arrow to both elements. -/
theorem not_isPointedMoritaGamma_monoid (M : Type u) [CommMonoid M] {x y : M} (hxy : x ≠ y)
    (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 0)) :
    ¬ IsPointedMoritaGamma (m := 0) S 0
      (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) := fun h => by
  obtain ⟨a, ha⟩ := exists_forall_edge_of_isPointedMoritaGamma_zero h
  obtain ⟨ev, -⟩ := exists_vertexEquiv_deltaPower (monoidFunctor M)
  have key : ∀ b, a = b := fun b => by
    obtain ⟨c, ⟨f⟩, ⟨g⟩⟩ := ha b
    exact (eq_of_edge_deltaPower_monoid M f).trans (eq_of_edge_deltaPower_monoid M g)
  exact hxy (congrFun ((ev (1 : ℕ)).symm.injective
    ((key _).symm.trans (key ((ev (1 : ℕ)).symm fun _ => y))) : (fun _ => x) = _)
      ⟨0, Nat.one_pos⟩)

end Monoid

/-! ### A commutative monoid with one multiplication: the delooping -/

section Delooping

open SymmetricMonoidalSanity

/-- A real example with one multiplication, in which bimodules are composed by a relative
tensor product that is not trivial.  Let `M` be a commutative monoid whose only invertible
element is the unit.  The unit is the only algebra of `M`, every element of `M` is a bimodule
over it, and the relative tensor product over the unit is the product.  Accordingly there is
a Morita category `B` of `M` with one multiplication in which `B⟨k⟩` has exactly one object;
its 1-morphisms, the vertices of the level `(1, 0)`, are the families of `k` elements of `M`;
its composable pairs of 1-morphisms, the vertices of the level `(2, 0)`, are the pairs of
families; and the composite of a pair, its middle face, is the product of its two entries:
`B⟨k⟩` is the delooping of `M^k`. -/
theorem exists_isEvenHigherMoritaGamma_monoid_one (M : Type u) [CommMonoid M]
    (hM : ∀ x : M, IsUnit x → x = 1) :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1 + 0),
      IsEvenHigherMoritaGamma (m := 0)
        (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
          (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) 1 B ∧
      ∀ k : ℕ, Nonempty (Unique (B.obj k).Obj) ∧
        ∃ (e₁ : (((B.obj k).slice 0 (zeroIndex 2)) _⦋1⦌) _⦋0⦌ ≃ (Fin k → M))
          (e₂ : (((B.obj k).slice 0 (zeroIndex 2)) _⦋2⦌) _⦋0⦌ ≃ (Fin k → M) × (Fin k → M)),
          ∀ t : (((B.obj k).slice 0 (zeroIndex 2)) _⦋2⦌) _⦋0⦌,
            e₁ ((((B.obj k).slice 0 (zeroIndex 2)).δ 2).app (op ⦋0⦌) t) = (e₂ t).1 ∧
            e₁ ((((B.obj k).slice 0 (zeroIndex 2)).δ 0).app (op ⦋0⦌) t) = (e₂ t).2 ∧
            e₁ ((((B.obj k).slice 0 (zeroIndex 2)).δ 1).app (op ⦋0⦌) t) =
              (e₂ t).1 * (e₂ t).2 :=
  ⟨elementsGamma (monoidFunctor M) 1, isEvenHigherMoritaGamma_elementsGamma_monoid_one M hM,
    fun k => ⟨nonempty_unique_obj_elementsGamma_monoid M k,
      exists_equiv_slice_elementsGamma_monoid M k⟩⟩

/-- A real example for every number of multiplications, so also with bimodules between
bimodules, as for algebras with two compatible multiplications: a commutative monoid `M` whose
only invertible element is the unit has as Morita category the iterated delooping of `M`.  With
at least one multiplication it has one object; in each of the `n` directions, with every other
index before the last equal to `[1]`, its edges are the families of `k` elements of `M` and
composites, the relative tensor products, are products. -/
theorem exists_isEvenHigherMoritaGamma_monoid (M : Type u) [CommMonoid M]
    (hM : ∀ x : M, IsUnit x → x = 1) (n : ℕ) :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + 0),
      IsEvenHigherMoritaGamma (m := 0)
        (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
          (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) n B ∧
      (0 < n → ∀ k : ℕ, Nonempty (Unique (B.obj k).Obj)) ∧
      ∀ (k : ℕ) (i : Fin n) (K : Fin (n + 1) → SimplexCategory),
        (∀ j : Fin n, j ≠ i → (K j.castSucc).len = 1) →
        ∃ (e₁ : (((B.obj k).slice i.castSucc K) _⦋1⦌) _⦋0⦌ ≃ (Fin k → M))
          (e₂ : (((B.obj k).slice i.castSucc K) _⦋2⦌) _⦋0⦌ ≃ (Fin k → M) × (Fin k → M)),
          ∀ t : (((B.obj k).slice i.castSucc K) _⦋2⦌) _⦋0⦌,
            e₁ ((((B.obj k).slice i.castSucc K).δ 2).app (op ⦋0⦌) t) = (e₂ t).1 ∧
            e₁ ((((B.obj k).slice i.castSucc K).δ 0).app (op ⦋0⦌) t) = (e₂ t).2 ∧
            e₁ ((((B.obj k).slice i.castSucc K).δ 1).app (op ⦋0⦌) t) =
              (e₂ t).1 * (e₂ t).2 :=
  ⟨elementsGamma (monoidFunctor M) n,
    isEvenHigherMoritaGamma_of_isMoritaGamma (isRowPresentation_monoid M)
      (isMoritaGamma_elementsGamma_monoid M n hM),
    fun hn k => nonempty_unique_obj_elementsGamma_monoid_pos M hn k,
    exists_equiv_slice_elementsGamma_monoid_castSucc M⟩

/-- So in each of the `n` directions of this Morita category the bimodules, one for every family of
`k` elements of `M`, are composed by multiplication. -/
theorem exists_isEvenHigherMoritaGamma_monoid_composesBy (M : Type u) [CommMonoid M]
    (hM : ∀ x : M, IsUnit x → x = 1) (n : ℕ) :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + 0),
      IsEvenHigherMoritaGamma (m := 0)
        (deltaPowerFunctor (V := nerve (monoidFunctor M).Elements)
          (nerveMap (CategoryOfElements.π (monoidFunctor M))) 0 ⋙ discreteSpace) n B ∧
      ∀ (k : ℕ) (i : Fin n), ComposesBy ((B.obj k).slice i.castSucc fun _ => ⦋1⦌)
        fun a b : Fin k → M => a * b := by
  obtain ⟨B, hB, -, h⟩ := exists_isEvenHigherMoritaGamma_monoid M hM n
  refine ⟨B, hB, fun k i => ?_⟩
  obtain ⟨e₁, e₂, he⟩ := h k i (fun _ => ⦋1⦌) fun _ _ => rfl
  refine ⟨e₁.symm, e₁.symm.injective, fun a b => ⟨e₂.symm (a, b), ?_⟩⟩
  simpa only [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply] using he (e₂.symm (a, b))

/-- The natural numbers with multiplication, whose only invertible element is `1`, have a
Morita category with one multiplication: their delooping. -/
theorem exists_isEvenHigherMoritaGamma_nat_one :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1 + 0),
      IsEvenHigherMoritaGamma (m := 0)
        (deltaPowerFunctor (V := nerve (monoidFunctor ℕ).Elements)
          (nerveMap (CategoryOfElements.π (monoidFunctor ℕ))) 0 ⋙ discreteSpace) 1 B :=
  ⟨_, (exists_isEvenHigherMoritaGamma_monoid_one ℕ fun _ hx => Nat.isUnit_iff.1 hx).choose_spec.1⟩

end Delooping


/-! ### The rows and the pointed objects beneath the three notions -/

/-- The pointed Morita category of the point is the point, and pointings are asked for: the truth
values with conjunction, where the false proposition has none, are not their own pointed objects. -/
theorem isPointedMoritaGamma_const_point_and_not_isPointedObjects_id_conjunction (n m : ℕ) :
    IsPointedMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{0}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{0}))) ∧
    ¬ IsPointedObjects (MeetFam.proj Prop) (MeetFam.proj Prop) (𝟙 _) :=
  ⟨isPointedMoritaGamma_const_point n m, not_isPointedObjects_id_conjunction⟩

/-- The pointed Morita category of the point is the point and not larger: the truth values with
disjunction are not pointed objects of the point, as the forgetful functor is a left fibration. -/
theorem isPointedMoritaGamma_const_point_and_not_isPointedObjects_truthValues_over_point (n m : ℕ) :
    IsPointedMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{u}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) ∧
    ¬ IsPointedObjects (𝟙 NFin.{u}) PropFam.proj.{u} PropFam.proj.{u} :=
  ⟨isPointedMoritaGamma_const_point n m, not_isPointedObjects_truthValues_over_point⟩

/-- The pointed Morita category of the point is the point; for the truth values it is larger, since
the unit objects alone are not their pointed objects. -/
theorem isPointedMoritaGamma_const_point_and_not_isPointedObjects_unitObjects (n m : ℕ) :
    IsPointedMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{u}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) ∧
    ¬ IsPointedObjects PropFam.proj.{u} (𝟙 NFin.{u}) (nerveMap PropFam.unitSection.{u}) :=
  ⟨isPointedMoritaGamma_const_point n m, not_isPointedObjects_unitObjects_truthValues⟩

/-- The Morita category of the point is the point, and two points are not a Morita `Γ`-object of
its trivial rows. -/
theorem isEvenHigherMoritaGamma_const_point_and_not_const_two (n m : ℕ) :
    IsEvenHigherMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{u}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) ∧
    ¬ IsMoritaRows (constRows m (𝟙 NFin.{u})) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + m) (discrete.obj (ULift.{u} Bool)))) :=
  ⟨isEvenHigherMoritaGamma_const_point n m, not_isMoritaRows_id_const_two n m⟩

/-- The point has the point as Morita category, through the trivial rows, which present the point
and not the empty `Γ`-object. -/
theorem isEvenHigherMoritaGamma_const_point_and_not_isRowPresentation_bot (n m : ℕ) :
    IsEvenHigherMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{u}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) ∧
    ¬ IsRowPresentation (constRows m (𝟙 NFin.{u})) ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (1 + m) ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}))) :=
  ⟨isEvenHigherMoritaGamma_const_point n m, not_isRowPresentation_id_const_bot m⟩

/-- The point is compatible with the colimits of increasing sequences; the filters with intersection
have them and are not, since the tensor product does not preserve them. -/
theorem isCompatibleWithColimitsGamma_const_point_and_not_filter (m : ℕ) :
    IsCompatibleWithColimitsGamma (nerve (ULift.{u} ℕ)) ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{u}))) ∧
    ¬ IsCompatibleRows (nerve (ULift.{u} ℕ))
      (constRows m (MeetFam.proj (Filter (ULift.{u} ℕ)))) :=
  ⟨isCompatibleWithColimitsGamma_const_point _ m, not_isCompatibleRows_filter m⟩

/-- The pointed Morita category of the point is the point, and so is the pointed Morita `Γ`-object of
the elements of a set-valued functor with a compatible family: only that family is pointed. -/
theorem isPointedMoritaGamma_const_point_and_elements (G : FinPtd.{u} ⥤ Type u) (a : ∀ k : FinPtd.{u}, G.obj k)
    (ha : ∀ {k k' : FinPtd.{u}} (f : k ⟶ k'), G.map f (a k) = a k') (n : ℕ) :
    IsPointedMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 0) (Δ[0] : SSet.{u}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + 0) (Δ[0] : SSet.{u}))) ∧
    IsPointedMoritaRows (m := 0)
      (constRows 0 (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)))
      (constRows 0 (𝟙 NFin.{u})) ((Functor.const _).map (nerveMap (elementsSection G a ha))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + 0) (Δ[0] : SSet.{u}))) :=
  ⟨isPointedMoritaGamma_const_point n 0, isPointedMoritaRows_elements_const_point G a ha n⟩

/-- The point has a Morita category and empty rows have none: relative tensor products are asked for. -/
theorem isEvenHigherMoritaGamma_const_point_and_not_bot (n : ℕ) (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + 0)) :
    IsEvenHigherMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 0) (Δ[0] : SSet.{u}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + 0) (Δ[0] : SSet.{u}))) ∧
    ¬ IsMoritaRows (constRows 0 (⊥ : NFin.{u}.Subcomplex).ι) n B :=
  ⟨isEvenHigherMoritaGamma_const_point n 0, not_isMoritaRows_bot n B⟩

/-- Composition in a Morita category is the relative tensor product: trivial for the point, and the
disjunction of the two bimodules for the truth values. -/
theorem isEvenHigherMoritaGamma_const_point_and_composition_truthValues 
    {t : (deltaPower PropFam.proj.{u} 1 (1 : ℕ) : SSet.{u}) ⟶ nerve PropFam.{u}}
    (sq : IsPullback t (deltaPower.proj PropFam.proj.{u} 1 (1 : ℕ)) PropFam.proj.{u}
      (NDelta.cut.{u} 1))
    (P : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋2⦌) → Prop)
    (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ → P ξ') (l : Fin 0 → SimplexCategory) :
    IsEvenHigherMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 0) (Δ[0] : SSet.{u}))) 1
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 1 + 0) (Δ[0] : SSet.{u}))) ∧
    (homVertexEquiv _ _ (PropFam.boxAlg sq (fun _ : Fin 1 => ⦋2⦌) P hmono) ∈
        (rowAlg (constRows 0 PropFam.proj.{u}) 1 (1 : ℕ) (fun _ => ⦋2⦌) l).obj (op ⦋0⦌) ↔
      (P (DeltaN.box (0 : Fin 3) (2 : Fin 3) (by decide)) →
        P (DeltaN.box (0 : Fin 3) (1 : Fin 3) (by decide)) ∨
          P (DeltaN.box (1 : Fin 3) (2 : Fin 3) (by decide)))) :=
  ⟨isEvenHigherMoritaGamma_const_point 1 0, homVertexEquiv_mem_rowAlg_truthValues_iff sq P hmono l⟩

/-- The edges of the spaces of a Morita category are equivalences: the point is one, and for the
truth values an equivalence between two chains of maps of algebras is an identity. -/
theorem isEvenHigherMoritaGamma_const_point_and_equivalences_truthValues (n : ℕ) (I : Fin n → SimplexCategory)
    (l : Fin 0 → SimplexCategory) (j : SimplexCategory)
    (e : ((ihom (stdSimplex.{u}.obj j)).obj ((ihom (NDelta.over.{u} I)).obj
      (deltaPower PropFam.proj.{u} n (1 : ℕ) : SSet.{u}))) _⦋1⦌)
    (he : e ∈ (rowAlgLevel (constRows 0 PropFam.proj.{u}) n (1 : ℕ) I l j).obj (op ⦋1⦌)) :
    IsEvenHigherMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 0) (Δ[0] : SSet.{u}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + 0) (Δ[0] : SSet.{u}))) ∧
    ((ihom (stdSimplex.{u}.obj j)).obj ((ihom (NDelta.over.{u} I)).obj
      (deltaPower PropFam.proj.{u} n (1 : ℕ) : SSet.{u}))).δ 1 e =
    ((ihom (stdSimplex.{u}.obj j)).obj ((ihom (NDelta.over.{u} I)).obj
      (deltaPower PropFam.proj.{u} n (1 : ℕ) : SSet.{u}))).δ 0 e :=
  ⟨isEvenHigherMoritaGamma_const_point n 0, eq_of_edge_rowAlgLevel_truthValues n I l j e he⟩

/-- A further direction of a Morita category holds all cells of the rows between algebras: one cell
for the point, and every map of the row for the numbers with labelled 2-morphisms. -/
theorem isEvenHigherMoritaGamma_const_point_and_rowAlg_labelledRows (k : SegalGamma) (I : Fin 0 → SimplexCategory)
    (l : Fin 1 → SimplexCategory) :
    IsEvenHigherMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 1) (Δ[0] : SSet.{0}))) 0
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (0 + 1 + 1) (Δ[0] : SSet.{0}))) ∧
    rowAlg labelledRows 0 k I l = ⊤ :=
  ⟨isEvenHigherMoritaGamma_const_point 0 1, rowAlg_labelledRows_eq_top k I l⟩

/-- The point is compatible with coproducts of pairs; the labelled numbers have them among objects
and 1-morphisms and are not, as they do not stay coproducts among the higher cells. -/
theorem isCompatibleWithColimitsGamma_const_point_and_not_labelledRows_pair (m : ℕ) :
    IsCompatibleWithColimitsGamma (nerve (Discrete (Fin 2))) ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{0}))) ∧
    (IsCompatibleWithColimitsOfShape (nerve (Discrete (Fin 2))) (𝟙 NFin.{0})
        (labelledRows.app (op (zeroIndex 1))) ∧
      ¬ IsCompatibleRows (nerve (Discrete (Fin 2))) labelledRows) :=
  ⟨isCompatibleWithColimitsGamma_const_point _ m, isCompatibleWithColimitsOfShape_and_not_isCompatibleRows_labelledRows_pair⟩

/-- Every row of a pointed Morita category consists of pointed objects: the trivial rows do for the
point, and not for the endomorphisms of a unit, where only the row at `0` is trivial. -/
theorem isPointedMoritaGamma_const_point_and_not_zero_endomorphismRows (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1 + 1)) :
    IsPointedMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + 1) (Δ[0] : SSet.{0}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + 1) (Δ[0] : SSet.{0}))) ∧
    ¬ IsPointedMoritaRows endomorphismRows (constRows 1 (𝟙 NFin.{0})) zeroEndomorphisms n B :=
  ⟨isPointedMoritaGamma_const_point n 1, not_isPointedMoritaRows_zero_endomorphismRows n B⟩

/-! ### The types under disjoint union: relative tensor products that are not tensor products -/

/-- A real example that is neither discrete nor a poset: the types with disjoint union are
their own symmetric monoidal infinity-category of pointed objects.  The unit is the empty
type, so that every type has exactly one pointing, though types have many maps between them. -/
theorem isPointedObjects_typeFam : IsPointedObjects TypeFam.proj TypeFam.proj (𝟙 _) :=
  TypeFam.isPointedObjects_id

/-- The algebras of the rows of pointed types compose by relative tensor products that differ
from tensor products.  The first power of the types maps over the base by a trivial fibration
`e` to the types with one tensor product.  Every family of subsets `A` at `(0, 1)`, `B` at
`(1, 2)`, `W` at `(1, 1)` and `Z` at `(0, 2)` lifts to the power.  A lift that is an algebra of
the rows has `Z` the pushout of `A` and `B` along `W`, their relative tensor product over `W`,
and conversely such a lift is an algebra as soon as the rows have an algebra of any shape.  The
tensor product of `A` and `B` is their disjoint union. -/
theorem exists_homVertexEquiv_mem_rowAlg_typeFam_iff :
    ∃ e : (deltaPower TypeFam.proj 1 (1 : ℕ) : SSet.{1}) ⟶
        Limits.pullback TypeFam.proj (NDelta.cut.{1} 1),
      e ≫ TypeFam.deltaProj 1 = deltaPower.proj TypeFam.proj 1 (1 : ℕ) ∧
        ∀ {S : Type} (A B W Z : Set S), W ⊆ A ∩ B → A ∪ B ⊆ Z →
          (∃ M : NDelta.over.{1} DeltaN.two ⟶ deltaPower TypeFam.proj 1 (1 : ℕ), M ≫ e =
            TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
              (TypeFam.twoSets A B W Z) (TypeFam.twoSets_mono A B W Z)) ∧
          ∀ M : NDelta.over.{1} DeltaN.two ⟶ deltaPower TypeFam.proj 1 (1 : ℕ), M ≫ e =
            TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
              (TypeFam.twoSets A B W Z) (TypeFam.twoSets_mono A B W Z) →
          ∀ (m : ℕ) (l : Fin m → SimplexCategory),
            (homVertexEquiv _ _ M ∈ (rowAlg (constRows m TypeFam.proj) 1 (1 : ℕ) DeltaN.two
                l).obj (op ⦋0⦌) → Z = A ∪ B ∧ A ∩ B = W) ∧
            ((∃ I, ((rowAlg (constRows m TypeFam.proj) 1 (1 : ℕ) I l).obj (op ⦋0⦌)).Nonempty) →
              Z = A ∪ B ∧ A ∩ B = W →
                homVertexEquiv _ _ M ∈ (rowAlg (constRows m TypeFam.proj) 1 (1 : ℕ) DeltaN.two
                  l).obj (op ⦋0⦌)) := by
  obtain ⟨e, he, hrlp⟩ := exists_trivialFibration_deltaPower_one TypeFam.proj
    TypeFam.isSymmetricMonoidal_proj.isCoCartesianFibration
    ⟨_, TypeFam.isPullback_deltaProj 1⟩
  have hp : IsDeltaMonoidal 1 (TypeFam.deltaProj 1) ∧ ∀ (k : Fin 1) (D : SSet.{1})
      (r : D ⟶ NDelta.{1} 1), IsUnderlyingMonoidal (TypeFam.deltaProj 1) k r →
        HasGoodRelativeTensorProducts r :=
    ⟨TypeFam.isDeltaMonoidal_deltaProj 1, fun _ _ _ hr =>
      RelativeTensorSanity.hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_typeFam hr⟩
  refine ⟨e, he, fun {S} A B W Z hW hZ => ⟨?_, fun M hM m l => ?_⟩⟩
  · obtain ⟨M, -, hM⟩ := exists_lift_of_rlp_mono hrlp
      (⊥ : (NDelta.over.{1} DeltaN.two).Subcomplex).ι (SSet.Subcomplex.isInitialBot.to _)
      (TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two (TypeFam.twoSets A B W Z)
        (TypeFam.twoSets_mono A B W Z)) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
    exact ⟨M, hM⟩
  · simp only [rowAlg_constRows]
    rw [← he]
    refine ⟨fun h' => ?_, fun ⟨I, x, hx⟩ hc => (HigherCat.homVertexEquiv_mem_compositeAlg_iff
      _ _ M).2 ?_⟩
    · have h := (HigherCat.homVertexEquiv_mem_compositeAlg_iff _ _ M).1 h'
      have h1 := (DeltaAlg.isComposite_comp_iff_of_rlp_of_structure hrlp _ ⟨h.1, h.2.1⟩ hp
        _ M).1 h
      rw [hM] at h1
      exact (CompositeAlgebraSanity.isComposite_setAlg_twoSets_iff A B W Z hW hZ).1 h1
    · obtain ⟨M₀, rfl⟩ := (homVertexEquiv _ _).surjective x
      have h0 := (HigherCat.homVertexEquiv_mem_compositeAlg_iff _ _ M₀).1 hx
      refine (DeltaAlg.isComposite_comp_iff_of_rlp_of_structure hrlp _ ⟨h0.1, h0.2.1⟩ hp
        _ M).2 ?_
      rw [hM]
      exact (CompositeAlgebraSanity.isComposite_setAlg_twoSets_iff A B W Z hW hZ).2 hc

/-- A pointed Morita category of the types with an object has algebras in its rows: it is the
completion of the composite algebras of the rows, so each of its objects is joined to one. -/
theorem exists_nonempty_rowAlg_of_isPointedMoritaRows_typeFam
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{1} (1 + 1)}
    (h : IsPointedMoritaRows (constRows 0 TypeFam.proj) (constRows 0 TypeFam.proj) (𝟙 _) 1 B)
    (b : (B.obj (1 : ℕ)).Obj) (l : Fin 0 → SimplexCategory) :
    ∃ I, ((rowAlg (constRows 0 TypeFam.proj) 1 (1 : ℕ) I l).obj (op ⦋0⦌)).Nonempty := by
  obtain ⟨-, -, Y, i, hY, hi⟩ := h
  obtain ⟨w, -⟩ := (hi (1 : ℕ)).2.2.1 b
  obtain ⟨ι, hι⟩ := hY
  let K : Fin (1 + 1 + 0) → SimplexCategory := zeroIndex (1 + 1 + 0)
  let y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌ :=
    objMap ((underlyingSegalCounit (1 + 1 + 0)).app (Y.obj (1 : ℕ))) w
  obtain ⟨a, ⟨z, rfl⟩, -⟩ := (hι (1 : ℕ) K).2.le (op ⦋0⦌) ⟨y, rfl⟩
  refine ⟨_, _, ((((homVertexEquiv _ _).symm z.1).app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm 0))).2⟩

/-- A value: in a pointed Morita category of the types with an object, the whole of `{0, 1, 2}`
is the composite of the pointed bimodules `{0, 1}` and `{1, 2}` over the algebra `{1}`.  It has
3 elements, where their tensor product, the disjoint union, has 4, and with a set of 4 elements
in the place of the composite the family is no algebra of the rows. -/
theorem exists_algebra_ne_tensor_typeFam :
    ∃ e : (deltaPower TypeFam.proj 1 (1 : ℕ) : SSet.{1}) ⟶
        Limits.pullback TypeFam.proj (NDelta.cut.{1} 1),
      (∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{1} (1 + 1),
        IsPointedMoritaRows (constRows 0 TypeFam.proj) (constRows 0 TypeFam.proj) (𝟙 _) 1 B →
        (B.obj (1 : ℕ)).Obj →
        ∃ M : NDelta.over.{1} DeltaN.two ⟶ deltaPower TypeFam.proj 1 (1 : ℕ), M ≫ e =
          TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
            (TypeFam.twoSets ({0, 1} : Set (Fin 3)) {1, 2} {1} Set.univ)
            (TypeFam.twoSets_mono _ _ _ _) ∧
          homVertexEquiv _ _ M ∈ (rowAlg (constRows 0 TypeFam.proj) 1 (1 : ℕ) DeltaN.two
            (zeroIndex 0)).obj (op ⦋0⦌)) ∧
      (∀ M : NDelta.over.{1} DeltaN.two ⟶ deltaPower TypeFam.proj 1 (1 : ℕ), M ≫ e =
        TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
          (TypeFam.twoSets ({0, 1} : Set (Fin 4)) {1, 2} {1} Set.univ)
          (TypeFam.twoSets_mono _ _ _ _) →
        homVertexEquiv _ _ M ∉ (rowAlg (constRows 0 TypeFam.proj) 1 (1 : ℕ) DeltaN.two
          (zeroIndex 0)).obj (op ⦋0⦌)) ∧
      Nonempty ((({0, 1} : Set (Fin 3)) ⊕ ({1, 2} : Set (Fin 3))) ≃ Fin 4) := by
  obtain ⟨e, -, h⟩ := exists_homVertexEquiv_mem_rowAlg_typeFam_iff
  refine ⟨e, fun B hB b => ?_, fun M hM hmem => ?_, ⟨Fintype.equivFinOfCardEq (by decide)⟩⟩
  · obtain ⟨⟨M, hM⟩, hiff⟩ :=
      h ({0, 1} : Set (Fin 3)) {1, 2} {1} Set.univ (by simp) (Set.subset_univ _)
    refine ⟨M, hM, (hiff M hM 0 _).2
      (exists_nonempty_rowAlg_of_isPointedMoritaRows_typeFam hB b _) ⟨?_, ?_⟩⟩
    · ext x
      fin_cases x <;> simp
    · ext x
      fin_cases x <;> simp
  · have h3 := (((h ({0, 1} : Set (Fin 4)) {1, 2} {1} Set.univ (by simp)
      (Set.subset_univ _)).2 M hM 0 _).1 hmem).1
    have h4 : (3 : Fin 4) ∈ (Set.univ : Set (Fin 4)) := Set.mem_univ _
    rw [h3] at h4
    simp at h4

/-- So, for the symmetric monoidal `(∞, 1)`-category `S` of types under disjoint union, the
Morita category and the pointed Morita category with one multiplication do not compose by the
tensor product: an `S` presented by the types and a completion `B` with an object of the
composite algebras of their rows are one of each, and the composite of `{0, 1}` and `{1, 2}` over
`{1}` in them has 3 elements, where the tensor product has 4. -/
theorem isPointedMoritaGamma_typeFam_algebra_ne_tensor
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{1} (1 + 0)}
    (hS : IsRowPresentation (constRows 0 TypeFam.proj) S)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{1} (1 + 1)}
    (hB : IsPointedMoritaRows (constRows 0 TypeFam.proj) (constRows 0 TypeFam.proj) (𝟙 _) 1 B)
    (b : (B.obj (1 : ℕ)).Obj) :
    IsPointedMoritaGamma (m := 0) S 1 B ∧ IsEvenHigherMoritaGamma (m := 0) S 1 B ∧
      ∃ (e : (deltaPower TypeFam.proj 1 (1 : ℕ) : SSet.{1}) ⟶
          Limits.pullback TypeFam.proj (NDelta.cut.{1} 1))
        (M : NDelta.over.{1} DeltaN.two ⟶ deltaPower TypeFam.proj 1 (1 : ℕ)),
        M ≫ e = TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
          (TypeFam.twoSets ({0, 1} : Set (Fin 3)) {1, 2} {1} Set.univ)
          (TypeFam.twoSets_mono _ _ _ _) ∧
        homVertexEquiv _ _ M ∈ (rowAlg (constRows 0 TypeFam.proj) 1 (1 : ℕ) DeltaN.two
          (zeroIndex 0)).obj (op ⦋0⦌) ∧
        Nonempty ((({0, 1} : Set (Fin 3)) ⊕ ({1, 2} : Set (Fin 3))) ≃ Fin 4) := by
  obtain ⟨e, h, -, h4⟩ := exists_algebra_ne_tensor_typeFam
  obtain ⟨M, hM, hmem⟩ := h B hB b
  exact ⟨⟨_, _, _, _, _, hS, hB⟩, ⟨_, _, hS, hB.2⟩, e, M, hM, hmem, h4⟩

end PointedMoritaSanity

end HigherCat

/-! ### Composition in short form -/

namespace Supplements.PointedMorita

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat HigherCat HigherCat.PointedMoritaSanity

/-- The monotone predicate `P` on the boxes in `[2]`, two bimodules of truth values with a value
over their composite, is an algebra of the rows constant at the truth values with disjunction. -/
def IsTruthAlgebra (P : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋2⦌) → Prop) : Prop :=
  ∃ (t : (deltaPower PropFam.proj.{u} 1 (1 : ℕ) : SSet.{u}) ⟶ nerve PropFam.{u})
    (sq : IsPullback t (deltaPower.proj PropFam.proj.{u} 1 (1 : ℕ)) PropFam.proj.{u}
      (NDelta.cut.{u} 1)) (h : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ → P ξ'),
    homVertexEquiv _ _ (PropFam.boxAlg sq (fun _ : Fin 1 => ⦋2⦌) P h) ∈
      (rowAlg (constRows 0 PropFam.proj.{u}) 1 (1 : ℕ) (fun _ => ⦋2⦌) (zeroIndex 0)).obj (op ⦋0⦌)

/-- The truth values with disjunction have a pointed Morita category with one multiplication, and
composition in it is disjunction: a value over the composite of two bimodules makes an algebra of
its rows exactly when it is false for two false bimodules. -/
theorem exists_isPointedMoritaGamma_isTruthAlgebra_iff :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1),
      IsPointedMoritaGamma (m := 0) (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) 1 B ∧
        ∀ P : (DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ : Fin 1 => ⦋2⦌) → Prop,
          (∀ ξ ξ', DeltaN.BoxLE ξ ξ' → P ξ → P ξ') →
          (IsTruthAlgebra.{u} P ↔ (P (DeltaN.box (0 : Fin 3) (2 : Fin 3) (by decide)) →
            P (DeltaN.box (0 : Fin 3) (1 : Fin 3) (by decide)) ∨
              P (DeltaN.box (1 : Fin 3) (2 : Fin 3) (by decide)))) := by
  obtain ⟨B, hB, -⟩ := exists_isPointedMoritaGamma_truthValues_one.{u}
  obtain ⟨t, sq⟩ := PropFam.exists_isPullback_deltaPower_one.{u} 1
  refine ⟨B, hB, fun P h => ⟨fun ⟨_, sq', h', hP⟩ => ?_, fun hP => ⟨t, sq, h, ?_⟩⟩⟩
  · exact (homVertexEquiv_mem_rowAlg_truthValues_iff sq' P h' _).1 hP
  · exact (homVertexEquiv_mem_rowAlg_truthValues_iff sq P h _).2 hP

/-- The subsets `A`, `B`, `W` and `Z` of a type `S`, at `(0, 1)`, `(1, 2)`, `(1, 1)` and `(0, 2)`,
make an algebra of the rows constant at the types with disjoint union: `Z` is a composite of the
bimodules `A` and `B` over `W`. -/
def IsTypeComposite (S : Type) (A B W Z : Set S) : Prop :=
  ∃ (e : (deltaPower TypeFam.proj 1 (1 : ℕ) : SSet.{1}) ⟶
      Limits.pullback TypeFam.proj (NDelta.cut.{1} 1))
    (M : NDelta.over.{1} DeltaN.two ⟶ deltaPower TypeFam.proj 1 (1 : ℕ)),
    e ≫ TypeFam.deltaProj 1 = deltaPower.proj TypeFam.proj 1 (1 : ℕ) ∧
    (MorphismProperty.monomorphisms SSet.{1}).rlp e ∧
    M ≫ e = TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
      (TypeFam.twoSets A B W Z) (TypeFam.twoSets_mono A B W Z) ∧
    homVertexEquiv _ _ M ∈ (rowAlg (constRows 0 TypeFam.proj) 1 (1 : ℕ) DeltaN.two
      (zeroIndex 0)).obj (op ⦋0⦌)

/-- Once the rows have an algebra of some shape, a composite is the union over the intersection, the
pushout of the two bimodules. -/
theorem isTypeComposite_iff {S : Type} {A B W Z : Set S} (hW : W ⊆ A ∩ B) (hZ : A ∪ B ⊆ Z)
    {I : Fin 1 → SimplexCategory} (hI : ((rowAlg (constRows 0 TypeFam.proj) 1 (1 : ℕ) I
      (zeroIndex 0)).obj (op ⦋0⦌)).Nonempty) :
    IsTypeComposite S A B W Z ↔ Z = A ∪ B ∧ A ∩ B = W := by
  have hp : IsDeltaMonoidal 1 (TypeFam.deltaProj 1) ∧ ∀ (k : Fin 1) (D : SSet.{1})
      (r : D ⟶ NDelta.{1} 1), IsUnderlyingMonoidal (TypeFam.deltaProj 1) k r →
        HasGoodRelativeTensorProducts r :=
    ⟨TypeFam.isDeltaMonoidal_deltaProj 1, fun _ _ _ hr =>
      RelativeTensorSanity.hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_typeFam hr⟩
  obtain ⟨x, hx⟩ := hI
  obtain ⟨M₀, rfl⟩ := (homVertexEquiv _ _).surjective x
  rw [HigherCat.rowAlg_constRows] at hx
  have h0 := (HigherCat.homVertexEquiv_mem_compositeAlg_iff _ _ M₀).1 hx
  have key : ∀ (e : (deltaPower TypeFam.proj 1 (1 : ℕ) : SSet.{1}) ⟶
      Limits.pullback TypeFam.proj (NDelta.cut.{1} 1))
      (M : NDelta.over.{1} DeltaN.two ⟶ deltaPower TypeFam.proj 1 (1 : ℕ)),
      e ≫ TypeFam.deltaProj 1 = deltaPower.proj TypeFam.proj 1 (1 : ℕ) →
      (MorphismProperty.monomorphisms SSet.{1}).rlp e →
      M ≫ e = TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two
        (TypeFam.twoSets A B W Z) (TypeFam.twoSets_mono A B W Z) →
      (homVertexEquiv _ _ M ∈ (rowAlg (constRows 0 TypeFam.proj) 1 (1 : ℕ) DeltaN.two
        (zeroIndex 0)).obj (op ⦋0⦌) ↔ Z = A ∪ B ∧ A ∩ B = W) := by
    intro e M he hrlp hM
    rw [HigherCat.rowAlg_constRows]
    refine (HigherCat.homVertexEquiv_mem_compositeAlg_iff (deltaPower.proj TypeFam.proj 1 (1 : ℕ))
      _ M).trans ?_
    rw [← he] at h0 ⊢
    rw [DeltaAlg.isComposite_comp_iff_of_rlp_of_structure hrlp _ ⟨h0.1, h0.2.1⟩ hp _ M, hM]
    exact CompositeAlgebraSanity.isComposite_setAlg_twoSets_iff A B W Z hW hZ
  refine ⟨fun ⟨e, M, he, hrlp, hM, h⟩ => (key e M he hrlp hM).1 h, fun h => ?_⟩
  obtain ⟨e, he, hrlp⟩ := exists_trivialFibration_deltaPower_one TypeFam.proj
    TypeFam.isSymmetricMonoidal_proj.isCoCartesianFibration ⟨_, TypeFam.isPullback_deltaProj 1⟩
  obtain ⟨M, -, hM⟩ := exists_lift_of_rlp_mono hrlp
    (⊥ : (NDelta.over.{1} DeltaN.two).Subcomplex).ι (SSet.Subcomplex.isInitialBot.to _)
    (TypeFam.setAlg (TypeFam.isPullback_deltaProj 1) DeltaN.two (TypeFam.twoSets A B W Z)
      (TypeFam.twoSets_mono A B W Z)) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨e, M, he, hrlp, hM, (key e M he hrlp hM).2 h⟩

/-- For the symmetric monoidal `(∞, 1)`-category `S` of types under disjoint union the Morita category
and the pointed one, with one multiplication, compose bimodules by relative tensor products:
`{0, 1}` and `{1, 2}` over `{1}` have as composite a set of 3 elements, and not one of 4, as their
disjoint union is. -/
theorem isPointedMoritaGamma_typeFam_isTypeComposite
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{1} (1 + 0)}
    (hS : IsRowPresentation (constRows 0 TypeFam.proj) S)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{1} (1 + 1)}
    (hB : IsPointedMoritaRows (constRows 0 TypeFam.proj) (constRows 0 TypeFam.proj) (𝟙 _) 1 B)
    (b : (B.obj (1 : ℕ)).Obj) :
    IsPointedMoritaGamma (m := 0) S 1 B ∧ IsEvenHigherMoritaGamma (m := 0) S 1 B ∧
      IsTypeComposite (Fin 3) {0, 1} {1, 2} {1} Set.univ ∧
      ¬ IsTypeComposite (Fin 4) {0, 1} {1, 2} {1} Set.univ := by
  obtain ⟨I, hI⟩ := exists_nonempty_rowAlg_of_isPointedMoritaRows_typeFam hB b (zeroIndex 0)
  refine ⟨⟨_, _, _, _, _, hS, hB⟩, ⟨_, _, hS, hB.2⟩,
    (isTypeComposite_iff (by simp) (Set.subset_univ _) hI).2 ⟨?_, ?_⟩, fun h => ?_⟩
  · ext x
    fin_cases x <;> simp
  · ext x
    fin_cases x <;> simp
  · have h3 := ((isTypeComposite_iff (by simp) (Set.subset_univ _) hI).1 h).1
    have h4 : (3 : Fin 4) ∈ (Set.univ : Set (Fin 4)) := Set.mem_univ _
    rw [h3] at h4
    simp at h4

end Supplements.PointedMorita
