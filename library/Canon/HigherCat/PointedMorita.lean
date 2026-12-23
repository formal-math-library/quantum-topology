/-
The Morita categories of a symmetric monoidal higher category, with and without pointings.
-/
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.RowsAmbient
import Canon.HigherCat.UnderlyingSegal
import Canon.HigherCat.WeakEquivalence
import Canon.InfinityCat.DeltaOfSymmetric
import Canon.InfinityCat.RelativeTensor
import Canon.InfinityCat.TensorColimits

/-!
# Morita categories of a symmetric monoidal `(∞, 1 + m)`-category, pointed or not

A symmetric monoidal `(∞, 1 + m)`-category `S` is a functor from Segal's category `Γ` to
`(1 + m)`-uple simplicial spaces.  Its first direction holds the 1-morphisms and the last `m`
directions hold the higher cells.  For every multi-index `l` of length `m` the levels
`(•, l)` of `S` form a symmetric monoidal `(∞, 1)`-category, the *row* `l` of `S`: its objects
are those of `S` and its morphisms are the cells of shape `l` between 1-morphisms of `S`.  The
rows are presented here by symmetric monoidal infinity-categories in the sense of Lurie, maps
to the nerve of pointed finite sets, depending functorially on `l`.  The row at `(0, …, 0)` is
the `(∞, 1)`-category of objects and 1-morphisms of `S`, and its degeneracies send it into
every other row.

The algebras with `n` compatible multiplications and their iterated bimodules are formed in
the row at `(0, …, 0)`, where relative tensor products are taken; the maps between them are
taken in every row.  Together they form a `Γ`-object in `(n + 1 + m)`-uple simplicial spaces,
and the value-by-value completion of the fold Segal spaces underlying it is the Morita
category of `S`, a symmetric monoidal `(∞, n + 1 + m)`-category.  Taking the rows of pointed
objects, objects with a map from the unit, instead of the rows themselves gives the pointed
Morita category, in which every algebra, every bimodule and every higher cell carries a
pointing.

## Main definitions

* `InfinityCat.IsPointedObjects q q' U`: `q'` is the symmetric monoidal infinity-category of
  pointed objects of `q`, with forgetful functor `U`.
* `HigherCat.rowAlg π n k I l`: the composite algebras of shape `I` of the row at `(0, …, 0)`
  with their maps in the row `π l`.
* `HigherCat.IsAlgRows π n Y`: `Y` is the `Γ`-object of composite algebras in the rows `π`.
* `HigherCat.IsRowPresentation π S`: the rows `π` present `S`.
* `HigherCat.IsCompatibleRows K π`, `HigherCat.IsCompatibleWithColimitsGamma K S`: the rows
  `π`, or `S`, have colimits of shape `K`, preserved by the tensor product in each variable.
* `HigherCat.IsMoritaRows π n B`: `B` is the Morita `Γ`-object of the rows `π`.
* `HigherCat.IsEvenHigherMoritaGamma S n B`: `B` is the Morita category of `S`.
* `HigherCat.IsPointedMoritaRows π π' U n B`, `HigherCat.IsPointedMoritaGamma S n B`: `B` is
  the pointed Morita category of the rows `π`, or of `S`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V V' : SSet.{u}}

/-- The map `q' : V' ⟶ N(Fin_*)` *is the symmetric monoidal infinity-category of pointed
objects* of `q : V ⟶ N(Fin_*)`, a symmetric monoidal infinity-category, with forgetful functor
`U : V' ⟶ V`, if `q'` is a symmetric monoidal infinity-category, `U` is a symmetric monoidal
functor and a left fibration, that is a coCartesian fibration all of whose edges are
coCartesian, and some unit object of `q'` is an initial object of the infinity-category
underlying `q'`.  A unit object is the target of a `q'`-coCartesian edge over the map from
`{*}` to `{*, 1}`.  So an object of `q'` over an object `x` of `q` is a map from the unit
object to `x`, a pointing of `x`; a morphism of `q'` is a morphism of `q` that carries the
pointing of its source to the pointing of its target; and the tensor product of two pointed
objects is pointed by the tensor product of the pointings. -/
def IsPointedObjects (q : V ⟶ NFin.{u}) (q' : V' ⟶ NFin.{u}) (U : V' ⟶ V) : Prop :=
  IsSymmetricMonoidal q' ∧ IsSymMonFunctor q' q U ∧
    IsCoCartesianFibration U ∧ (∀ e : V' _⦋1⦌, IsCoCartesianEdge U e) ∧
    ∃ (e : V' _⦋1⦌) (x : (underlying q' : SSet.{u}) _⦋0⦌),
      q'.app _ e = (NFin.fold 0).edge ∧ IsCoCartesianEdge q' e ∧ V'.δ 0 e = x.1 ∧
        IsStronglyInitial x

end InfinityCat

namespace HigherCat

open InfinityCat

variable {n m : ℕ}

/-- Let `π` be a natural family of maps `π l : 𝒱 l ⟶ N(Fin_*)`, indexed by the multi-indices
`l` of length `m`: a diagram of symmetric monoidal infinity-categories, the rows.  This is the
simplicial set of *composite algebras of shape `I` of the row at `(0, …, 0)`, with their maps
in the row `π l`*, in the `k`-th powers of the rows: inside the simplicial set of maps from
the nerve of the opposite of `Δⁿ_{/I}` to the `k`-th power of `π l`, the simplices of the
simplicial set of algebras each of whose vertices is the image, under the degeneracy of `𝒱`
from the row at `(0, …, 0)` to the row `π l`, of a composite algebra of shape `I` in the
`k`-th power of the row at `(0, …, 0)`.  So the algebras and bimodules, with their relative
tensor products, are those of the row at `(0, …, 0)`, and only the maps between them, the
edges, are taken in the row `π l`. -/
noncomputable def rowAlg {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) :
    ((ihom (NDelta.over.{u} I)).obj (deltaPower (π.app (op l)) n k : SSet.{u})).Subcomplex :=
  DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj (π.app (op l)) n k) ⊓
    fullSubcomplex _
      ((((compositeAlg (deltaPower.proj (π.app (op (zeroIndex m))) n k) I).image
        ((ihom (NDelta.over.{u} I)).map ((deltaPower (π.app (op (zeroIndex m))) n k).ι ≫
          (ihom (gammaUnder.{u}.obj (op k))).map (𝒱.map (toZero l).op) ▷ NDelta.{u} n))).preimage
        ((ihom (NDelta.over.{u} I)).map (deltaPower (π.app (op l)) n k).ι)).obj (op ⦋0⦌))

/-- The space of chains of `j` composable maps, in the `k`-th power of the row `π l`, between
composite algebras of shape `I` of the row at `(0, …, 0)`: the image of the level `j` of the
classifying diagram of the simplicial set `rowAlg π n k I l`.  Its vertices are the chains of
`j` composable maps and its edges are the equivalences between chains. -/
noncomputable def rowAlgLevel {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (l : Fin m → SimplexCategory) (j : SimplexCategory) :
    ((ihom (stdSimplex.{u}.obj j)).obj ((ihom (NDelta.over.{u} I)).obj
      (deltaPower (π.app (op l)) n k : SSet.{u}))).Subcomplex :=
  Subcomplex.range
    ((core ((ihom (stdSimplex.{u}.obj j)).obj (rowAlg π n k I l : SSet.{u}))).ι ≫
      (ihom (stdSimplex.{u}.obj j)).map (rowAlg π n k I l).ι)

/-- Let `π` be a natural family of maps `π l : 𝒱 l ⟶ N(Fin_*)`, indexed by the multi-indices
`l` of length `m`: a diagram of symmetric monoidal infinity-categories, the rows.  A functor
`Y` from Segal's category `Γ` to `(n + 1 + m)`-uple simplicial spaces *is the `Γ`-object of
composite algebras in the rows* `π` if there is a natural, levelwise injective map from `Y` to
the `Γ`-object of all maps into the simplicial sets containing the powers of the rows, whose
image at `⟨k⟩` and at a multi-index `(I, [j], l)` is the space of chains of `j` composable
maps, in the `k`-th power of the row `π l`, between composite algebras of shape `I` of the row
at `(0, …, 0)`.  So the levels `(•, (0, …, 0))` of `Y` form the `Γ`-object of composite
algebras of the row at `(0, …, 0)`, the levels `(•, l)` hold the same algebras with their
maps in the row `π l`, and the maps of `Y` in the last `m` entries are induced by the maps
between the rows. -/
def IsAlgRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ)
    (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) : Prop :=
  ∃ ι : Y ⟶ rowsAmbient 𝒱 n, ∀ (k : SegalGamma) (K : Fin (n + 1 + m) → SimplexCategory),
    Mono ((ι.app k).app (op K)) ∧
      Subcomplex.range ((ι.app k).app (op K)) =
        (rowAlgLevel π n k ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
          ((dropFunctor (n + 1) m).obj K) ((takeFunctor (n + 1) m).obj K (Fin.last n))).image
          (((algAmbient n).map
            (deltaPower (π.app (op ((dropFunctor (n + 1) m).obj K))) n k).ι).app
              (op ((takeFunctor (n + 1) m).obj K)))

/-- The natural family `π` of maps `π l : 𝒱 l ⟶ N(Fin_*)`, indexed by the multi-indices `l` of
length `m`, *presents* the functor `S` from Segal's category `Γ` to `(1 + m)`-uple simplicial
spaces *by rows* if every `π l` is a symmetric monoidal infinity-category and `S` is joined
by two natural maps that are weak homotopy equivalences at every level, `S ⟶ B` and `Y ⟶ B`,
to the `Γ`-object `Y` of chains of maps in the rows between objects of the row at
`(0, …, 0)`, the composite algebras with no multiplication.  So the space of `S⟨k⟩` at the
level `([j], l)` is, up to weak equivalence, the space of chains of `j` composable maps in the
`k`-th power of the row `π l` between objects that come from the row at `(0, …, 0)`: the
objects of every row are the objects of `S`, and the morphisms of the row `π l` are the cells
of `S` of shape `l` between 1-morphisms. -/
def IsRowPresentation {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u})
    (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)) : Prop :=
  (∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) ∧
    ∃ (Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)) (i : S ⟶ B) (j : Y ⟶ B),
      IsAlgRows π 0 Y ∧ ∀ (k : SegalGamma) (K : (Fin (0 + 1 + m) → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence ((i.app k).app K) ∧ IsWeakEquivalence ((j.app k).app K)

/-- The rows `π`, a natural family of maps `π l : 𝒱 l ⟶ N(Fin_*)` indexed by the multi-indices
`l` of length `m`, *are compatible with `K`-indexed colimits* if the row at `(0, …, 0)` is
compatible with `K`-indexed colimits, as a map over the nerve of pointed finite sets, and for
every multi-index `l` the map from the infinity-category underlying the row at `(0, …, 0)` to
the one underlying the row `π l`, induced by the degeneracy of `𝒱`, preserves `K`-indexed
colimits. -/
def IsCompatibleRows (K : SSet.{u}) {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) : Prop :=
  IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) (π.app (op (zeroIndex m))) ∧
    ∀ l : Fin m → SimplexCategory,
      ∃ G : (underlying (π.app (op (zeroIndex m))) : SSet.{u}) ⟶
          (underlying (π.app (op l)) : SSet.{u}),
        G ≫ (underlying (π.app (op l))).ι =
          (underlying (π.app (op (zeroIndex m)))).ι ≫ 𝒱.map (toZero l).op ∧
        PreservesColimitsOfShape K G

/-- A functor `S` from Segal's category `Γ` to `(1 + m)`-uple simplicial spaces, a symmetric
monoidal `(∞, 1 + m)`-category, *is compatible with `K`-indexed colimits* if it is presented
by rows that are compatible with `K`-indexed colimits.  For a symmetric monoidal infinity-category
`q`, seen as such a functor, this is the property that the source defines for `q`, whatever rows
present it: `HigherCat.isCompatibleWithColimitsGamma_iff_of_constRows`.  So the underlying
`(∞, 1)`-category of `S`, its row of objects and 1-morphisms, has colimits of all diagrams indexed
by `K`, the tensor products preserve them separately in each variable, and they remain colimits in
the row of cells of every shape.  For `K` the nerve of the opposite of the simplex category these
are the geometric realizations of simplicial objects.  Spaces with their products are compatible
with small colimits: `InfinityCat.SpacesTimes.isCompatibleWithColimitsOfShape_proj`.  For every `m`
all rows that present `S`, and whose objects come from the row at `(0, …, 0)`, agree about this:
`HigherCat.isCompatibleWithColimitsGamma_iff`.

See more: lurie-ha p.328
Convention: the source's property of a coCartesian fibration of infinity-operads, asked over the commutative operad of the symmetric monoidal infinity-category of objects and 1-morphisms of S; if m > 0, outside its domain, colimits must also stay colimits among the cells of every shape (empty if m = 0). -/
def IsCompatibleWithColimitsGamma (K : SSet.{u})
    (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)) : Prop :=
  ∃ (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}),
    IsRowPresentation π S ∧ IsCompatibleRows K π

/-- A functor `B` from Segal's category `Γ` to `(n + 1 + m)`-uple simplicial spaces *is a
Morita `Γ`-object of the rows* `π`, a natural family of maps `π l : 𝒱 l ⟶ N(Fin_*)` indexed
by the multi-indices `l` of length `m`, if the monoidal infinity-category underlying the row
at `(0, …, 0)` has good relative tensor products and `B` is a value-by-value completion of
the `(n + 1 + m)`-fold Segal spaces underlying the `Γ`-object `Y` of composite algebras in
the rows.  The first `n` directions of `B` hold the iterated bimodules, composed by relative
tensor products, the next direction holds the maps of algebras and bimodules, and the last
`m` directions hold the cells between these maps that come from the rows. -/
def IsMoritaRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) : Prop :=
  (∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r) ∧
    ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m))
      (i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B),
      IsAlgRows π n Y ∧ ∀ k, IsCompletion (i.app k)

/-- A functor `B` from Segal's category `Γ` to `(n + 1 + m)`-uple simplicial spaces *is a
Morita category of algebras with `n` compatible multiplications* in the symmetric monoidal
`(∞, 1 + m)`-category `S`, a functor from `Γ` to `(1 + m)`-uple simplicial spaces, if `S` is
presented by rows `π` and `B` is a Morita `Γ`-object of these rows.  The objects of `B⟨1⟩`
are the algebras with `n` compatible multiplications in `S`; for `1 ≤ k ≤ n` its
`k`-morphisms are bimodules between `(k - 1)`-morphisms, carrying `n - k` compatible
multiplications, and they are composed by relative tensor products; its `(n + 1)`-morphisms
are the 1-morphisms of `S` compatible with all actions; and for `k ≥ n + 2` its `k`-morphisms
are the `(k - n)`-morphisms of `S` compatible with all actions.  The values of `B` at the
other objects of `Γ` carry the tensor product, induced by that of `S`.

See more: brochier-jordan-snyder-dualizability p.32
See more: brochier-jordan-snyder-dualizability p.31
See more: brochier-jordan-snyder-dualizability p.3
Convention: n = 0 is allowed and gives back S; the source's (∞, m)-category is here a functor to (1 + m)-uple simplicial spaces: for m ≥ 1 its m is our 1 + m, its m = 0 is our m = 0 with all 1-morphisms of S invertible; Haugseng's model, with higher maps compatible with the actions up to equivalence. -/
def IsEvenHigherMoritaGamma (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)) (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) : Prop :=
  ∃ (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}),
    IsRowPresentation π S ∧ IsMoritaRows π n B

/-- A functor `B` from Segal's category `Γ` to `(n + 1 + m)`-uple simplicial spaces *is a
pointed Morita `Γ`-object of the rows* `π` if the natural map `U` from rows `π'` to the rows
`π` exhibits every `π' l` as the symmetric monoidal infinity-category of pointed objects of
`π l`, and `B` is a Morita `Γ`-object of the rows `π'` of pointed objects. -/
def IsPointedMoritaRows {𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u})
    (U : 𝒱' ⟶ 𝒱) (n : ℕ) (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) : Prop :=
  (∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l)) ∧ IsMoritaRows π' n B

/-- A functor `B` from Segal's category `Γ` to `(n + 1 + m)`-uple simplicial spaces *is a pointed
Morita category of algebras with `n` compatible multiplications* in the symmetric monoidal
`(∞, 1 + m)`-category `S` if `B` is built as the Morita category of `S` is, from objects of `S` with
a map from the unit object.  The second model of p. 30, by factorization algebras on stratified
spaces, is the same for `n ≥ 1` and `S` complete with small sifted colimits that its tensor product
preserves: `HigherCat.IsPointedMoritaGamma.isMovingFactorizationMorita`.  There the hyperplanes move
and nothing is completed; they may be fixed: `HigherCat.IsPointedMoritaGamma.isFactorizationMorita`.

Convention: the pointed higher Morita category in Haugseng's model: Morita category of pointed objects of S, row by row. Generalised: instead of geometric realizations preserved by ⊗, S has good relative tensor products of pointed objects; n = 0 allowed, giving pointed objects; the source's m is our 1 + m. 

So for `k ≤ n` the `k`-morphisms of `B` are the factorization algebras on `ℝⁿ` constructible for a
flag of `k` subspaces, composed by push-forward, and the `(n + 1)`-morphisms are their maps:
`HigherCat.IsPointedMoritaGamma.exists_constructibleCategories`.  A pointing of an `n`-morphism is a
map from the unit to its underlying object:
`HigherCat.IsPointedMoritaGamma.exists_isComposite_of_pointing`.  For `n = 0` the category `B` is
the completion of that of the pointed objects of `S`:
`HigherCat.IsPointedMoritaGamma.exists_pointedObjects`.  Its objects are `n`-dualizable but, as p.
30 says, in general no more: for `n = 1` some are not `2`-dualizable,
`Checks.PointedMorita.exists_isPointedMoritaGamma_not_isKDualizableObject`.

See more: brochier-jordan-snyder-dualizability p.30 ; brochier-jordan-snyder-dualizability p.32 -/
def IsPointedMoritaGamma (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)) (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)) : Prop :=
  ∃ (𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
    (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u})
    (U : 𝒱' ⟶ 𝒱), IsRowPresentation π S ∧ IsPointedMoritaRows π π' U n B

end HigherCat
