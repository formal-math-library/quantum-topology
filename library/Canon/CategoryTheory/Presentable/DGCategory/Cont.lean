import Canon.CategoryTheory.Presentable.DGCategory.Compact
import Canon.CategoryTheory.Presentable.DGCategory.LinearFunctor
import Canon.CategoryTheory.Presentable.DGCategory.Objects

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

section

universe u

/-- A *`k`-linear DG category* over coefficients `(V, μ)` (in the sources `V = Vect_k^{f.d.}`), not
necessarily cocomplete, to first order: a stable ∞-category with a left `V`-action exact in each
variable. The action is coherent only as far as `SSet.MonoidalData.LeftAction` asks, with no higher
coherence, so it is not claimed to be a `V`-module in `1-Cat^St`. No field
`k` of characteristic zero is bound; `V` is a parameter. These stand for the objects of
`DGCat^{non-cocmpl}`; ⸢category⸣ in the standing convention of BZSV means such an object, up to
equivalence.
Not claimed: the printed equivalence of pre-triangulated dg categories with stable `k`-linear
∞-categories; quasi-equivalence and the ∞-category of such objects are not formed here.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §2.11, unnumbered.
See more: Gaitsgory, Recent progress in geometric Langlands theory (Bourbaki), §4.1.2.
Catalogue: rt-def-standing-convention-category-means-stable-dg-category-field-. -/
structure StableLinearCat (V : SSet.{u}) (μ : MonoidalData V) where
  /-- The underlying ∞-category. -/
  carrier : SSet.{u}
  isStable : IsStable carrier
  /-- The left `V`-action, to first order. -/
  action : μ.LeftAction carrier
  exact_left (c : carrier _⦋0⦌) : IsExact (lift (𝟙 V) (const c) ≫ action.act)
  exact_right (v : V _⦋0⦌) : IsExact (lift (const v) (𝟙 carrier) ≫ action.act)

end

/-- `Funct_k(D, C)`, the ∞-category of exact `k`-linear functors `D ⟶ C`, rendered as the pairs
`(F, η)` of an exact functor `F` and an invertible `η : F(v · d) ≃ v · F(d)`, coherent only as far
as `SSet.linearFunctors` asks. Its vertices are
not claimed to be morphisms of `V`-modules, nor the 1-morphisms `D ⟶ C` of `DGCat^{non-cocmpl}`.
Not claimed: the `V`-module structure `(v · F)(d) = v · F(d)` on the result (making `v · F`
linear, `(v · F)(w · d) ≃ w · (v · F)(d)`, needs a braiding on `(V, μ)`, which the parameter
`(V, μ)` does not carry; a first-order braiding is `SSet.MonoidalData.SymmetricData`), its
stability, or that its core is the mapping space `Maps_{DGCat^{non-cocmpl}}(D, C)`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §10.3.5, unnumbered.
Catalogue: rt-def-funct-k-dg-category-exact-k-linear-functors. -/
noncomputable def StableLinearCat.funct.{u} {V : SSet.{u}} {μ : MonoidalData V}
    (D C : StableLinearCat V μ) : (oplaxLinearFunctors D.action.act C.action.act).Subcomplex :=
  linearFunctors IsExact D.action.act C.action.act

/-- A functor `F : X ⟶ Y` is *continuous exact*: it is exact and preserves small colimits
(equivalently, for exact functors of stable ∞-categories, arbitrary direct sums). The standing
convention: every DG category is pretriangulated and cocomplete (`DGCatCont`), every functor
between DG categories is exact and continuous.
See more: Gaitsgory, Outline of the proof of the geometric Langlands conjecture for GL(2),
§0.5.2(iii), unnumbered.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §1.5.2(iii).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac-Moody localization
and the FLE, §0.4.3.
Catalogue: rt-def-standing-convention-dg-categories-functors-between-them. -/
def IsContinuousExact.{w, u} {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  IsExact F ∧ PreservesSmallColimits.{w} F

section

universe w u

/-- A *cocomplete DG category* over coefficients `(V, μ)` (in the source `V = Vect_k`),
to first order: a stable
cocomplete ∞-category with a left `V`-action continuous in each variable. Not required
presentable. The action is coherent only as far as `SSet.MonoidalData.LeftAction` asks, with no
higher coherence, so it is not claimed to be a `V`-module.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §10.3.3, unnumbered.
Catalogue: rt-def-dg-category-7. -/
structure DGCatCont (V : SSet.{u}) (μ : MonoidalData V) where
  /-- The underlying ∞-category. -/
  carrier : SSet.{u}
  isStable : IsStable carrier
  isCocomplete : IsCocomplete.{w} carrier
  /-- The left `V`-action, to first order. -/
  action : μ.LeftAction carrier
  continuous_left (c : carrier _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (𝟙 V) (const c) ≫ action.act)
  continuous_right (v : V _⦋0⦌) :
    PreservesSmallColimits.{w} (lift (const v) (𝟙 carrier) ≫ action.act)

end

/-- `Funct_{k,cont}(D, C)`, the ∞-category of continuous exact `k`-linear functors `D ⟶ C`,
rendered as the pairs `(F, η)` of a continuous exact functor `F` and an invertible
`η : F(v · d) ≃ v · F(d)`, coherent only as far as `SSet.linearFunctors` asks. Its vertices are not
claimed to be morphisms of `V`-modules, nor the
1-morphisms `D ⟶ C`, nor is this claimed to be the underlying ∞-category of
`Funct_{k,cont}(D, C)`. Not claimed: its `V`-module structure (making `v · F` linear needs a
braiding on `(V, μ)`, which the parameter `(V, μ)` does not carry; a first-order braiding is
`SSet.MonoidalData.SymmetricData`), or that its core is the mapping
space `Maps(D, C)`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §10.3.6, unnumbered.
Catalogue: rt-def-funct-k-cont-dg-category-continuous-exact-k-linear-functors. -/
noncomputable def DGCatCont.functCont.{w, u} {V : SSet.{u}} {μ : MonoidalData V}
    (D C : DGCatCont.{w, u} V μ) : (oplaxLinearFunctors D.action.act C.action.act).Subcomplex :=
  linearFunctors IsContinuousExact.{w} D.action.act C.action.act

/-- A functor `F : X ⟶ Y` is *accessible*: for some small regular cardinal `κ` it preserves
colimits of small `κ`-filtered diagrams.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.5.3, unnumbered.
Catalogue: rt-def-dg-categories-dgcat-dgcat-cont-vect. -/
def IsAccessibleMap.{w, u} {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X)
    (c : (coconeSpace p) _⦋0⦌), IsCardinalFiltered.{w} κ K → IsColimitCocone c →
      MapsToColimit F c

/-- The mapping ∞-category of `DGCat` (objects the presentable DG categories `SSet.DGCat`): the
accessible exact functors `F` with an invertible `η : F(v · d) ≃ v · F(d)` for the compact objects
`v` of `V`. A functor with such an `η` for all `v` preserves the direct sums of copies of an object,
which is not asked here. As for the actions, `η` is coherent only as far as
`ComplementaryLemmas.IsOplaxLinear` asks.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.5.3, unnumbered.
Catalogue: rt-def-dg-categories-dgcat-dgcat-cont-vect. -/
noncomputable def DGCat.maps.{w, u} {V : SSet.{u}} {μ : MonoidalData V}
    (D C : DGCat.{w, u} V μ) :
    (ComplementaryLemmas.comparedFunctors ((compactObjects.{w} V).ι ▷ _ ≫ D.action.act)
      ((compactObjects.{w} V).ι ▷ _ ≫ C.action.act)).Subcomplex :=
  ComplementaryLemmas.linearFunctorsOver (compactObjects.{w} V).ι
    (fun F => IsExact F ∧ IsAccessibleMap.{w} F) D.action C.action

/-- The mapping ∞-category of `DGCat^cont`: same objects as `DGCat` (the presentable DG
categories), the 1-morphisms restricted to the continuous exact `k`-linear functors: pairs
`(F, η)`, with `η` coherent only as far as `SSet.linearFunctors` asks.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.5.3, unnumbered.
Catalogue: rt-def-dg-categories-dgcat-dgcat-cont-vect. -/
noncomputable def DGCat.mapsCont.{w, u} {V : SSet.{u}} {μ : MonoidalData V}
    (D C : DGCat.{w, u} V μ) : (oplaxLinearFunctors D.action.act C.action.act).Subcomplex :=
  linearFunctors IsContinuousExact.{w} D.action.act C.action.act

end SSet
