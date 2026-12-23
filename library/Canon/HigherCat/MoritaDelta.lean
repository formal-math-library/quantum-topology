/-
The tensor products of the Morita category of an infinity-category with n + m tensor products.
-/
import Canon.HigherCat.DeltaMonoid
import Canon.HigherCat.MoritaGamma
import Canon.InfinityCat.DeltaRestriction
import Canon.InfinityCat.RelativeTensor

/-!
# The tensor products of the Morita category

When an infinity-category has `n + m` compatible tensor products, the Morita category formed
with the first `n` of them inherits the remaining `m`: it underlies the `Δᵐ`-monoid whose
value at `J` is the Morita category of the `J`-th power of the infinity-category, regarded
with its first `n` tensor products.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C' : SSet.{u}}

/-- The map from the product of the nerve of the opposite of `Δᵐ_{/J}` and the nerve of the
opposite of `Δⁿ` to the nerve of the opposite of `Δⁿ⁺ᵐ`, which sends a map `J' ⟶ J` and an
object `I` to the family with the coordinates of `I` followed by the coordinates of `J'`. -/
def sliceBase (n : ℕ) {m : ℕ} (J : Fin m → SimplexCategory) :
    NDelta.over.{u} J ⊗ NDelta.{u} n ⟶ NDelta.{u} (n + m) :=
  nerveProd (Over (DeltaN.of.{u} J))ᵒᵖ (DeltaN.{u} n)ᵒᵖ ≫
    nerveMap (((Over.forget (DeltaN.of.{u} J)).op.prod (𝟭 (DeltaN.{u} n)ᵒᵖ)) ⋙
      CategoryTheory.Prod.swap _ _ ⋙ (prodOpEquiv (DeltaN.{u} n)).inverse ⋙
      (DeltaN.append.{u} n m).op)

/-- The *`J`-th power* of an infinity-category with `n + m` compatible tensor products
`p' : C' ⟶ N((Δⁿ⁺ᵐ)ᵒᵖ)`, for an object `J` of `Δᵐ`, as an infinity-category with `n`
compatible tensor products, in a form that is strictly functorial in `J`: a simplex is a
simplex `t` of the nerve of the opposite of `Δⁿ` together with a simplex of the simplicial set
of maps from the nerve of the opposite of `Δᵐ_{/J}` to `C'` that lies over the map sending
`J' ⟶ J` to the coordinates of `t` followed by those of `J'`, and all of whose vertices send
every edge to a `p'`-coCartesian edge.  So an object over `I` is a family of objects of `C'`,
one over `(I, J')` for each `J' ⟶ J`, related by coCartesian edges; it is determined up to
equivalence by its member at the identity of `J`, an object over `(I, J)`, that is a family of
objects of the underlying infinity-category indexed by the cells of `I` and of `J`. -/
noncomputable def slicePower (n : ℕ) {m : ℕ} (p' : C' ⟶ NDelta.{u} (n + m))
    (J : Fin m → SimplexCategory) :
    ((ihom (NDelta.over.{u} J)).obj C' ⊗ NDelta.{u} n).Subcomplex :=
  eqLocus (fst _ _ ≫ (ihom (NDelta.over.{u} J)).map p')
      (snd _ _ ≫ MonoidalClosed.curry (sliceBase.{u} n J)) ⊓
    (fullSubcomplex ((ihom (NDelta.over.{u} J)).obj C')
      {x | ∀ e : (NDelta.over.{u} J) _⦋1⦌,
        IsCoCartesianEdge p' (((homVertexEquiv _ C').symm x).app _ e)}).preimage (fst _ _)

/-- The projection from the `J`-th power of an infinity-category with `n + m` compatible
tensor products to the nerve of the opposite of `Δⁿ`. -/
noncomputable def slicePower.proj (n : ℕ) {m : ℕ} (p' : C' ⟶ NDelta.{u} (n + m))
    (J : Fin m → SimplexCategory) : (slicePower n p' J : SSet.{u}) ⟶ NDelta.{u} n :=
  (slicePower n p' J).ι ≫ snd _ _

end InfinityCat

namespace HigherCat

open InfinityCat

variable {C' : SSet.{u}}

/-- The functor sending an object `J` of `Δᵐ` to the `(n + 1)`-uple simplicial space of all
maps from the nerves of the opposites of the categories `Δⁿ_{/I}` to the simplicial set that
contains the `J`-th power of an infinity-category with `n + m` compatible tensor products and
total space `C'`; it is contravariant in `J`. -/
noncomputable def deltaAmbient (C' : SSet.{u}) (n m : ℕ) :
    (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  (NDelta.overFunctor.{u} m).op ⋙ MonoidalClosed.internalHom.flip.obj C' ⋙
    tensorRight (NDelta.{u} n) ⋙ algAmbient n

/-- A functor `Y` from the opposite of `Δᵐ` to `(n + 1)`-uple simplicial spaces *is the
`Δᵐ`-object of composite algebras* of `p' : C' ⟶ N((Δⁿ⁺ᵐ)ᵒᵖ)` if there is a natural, levelwise
injective map from `Y` to the `Δᵐ`-object of all maps into the simplicial sets containing the
powers of `p'`, whose image at `J` and at the level `(I, [j])` is the space of chains of `j`
composable maps of composite algebras of shape `I` in the `J`-th power of `p'`.  So `Y J` is
the uple space of composite algebras of the `J`-th power of `p'`, formed with the first `n`
tensor products, and the maps of `Y` are induced by the maps between the powers of `p'`. -/
def IsAlgDelta (n m : ℕ) (p' : C' ⟶ NDelta.{u} (n + m))
    (Y : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)) : Prop :=
  ∃ ι : Y ⟶ deltaAmbient C' n m,
    ∀ (J : Fin m → SimplexCategory) (K : Fin (n + 1) → SimplexCategory),
      Mono ((ι.app (op J)).app (op K)) ∧
        Subcomplex.range ((ι.app (op J)).app (op K)) =
          (algLevel (slicePower.proj n p' J) ((initFunctor n).obj K) (K (Fin.last n))).image
            (((algAmbient n).map (slicePower n p' J).ι).app (op K))

/-- A functor `B` from the opposite of `Δᵐ` to `(n + 1)`-uple simplicial spaces *is a Morita
`Δᵐ`-object* of `p' : C' ⟶ N((Δⁿ⁺ᵐ)ᵒᵖ)` if `p'` is a `Δⁿ⁺ᵐ`-monoidal infinity-category, an
infinity-category with `n + m` compatible tensor products, each of whose underlying monoidal
infinity-categories has good relative tensor products, and `B` is a value-by-value completion
of the `(n + 1)`-fold Segal spaces underlying the `Δᵐ`-object `Y` of composite algebras of
`p'`.  Its value at `J` is a completion of the space of composite algebras of the `J`-th power
of `p'`, formed with the first `n` tensor products; its value at the corolla `([1], …, [1])` is
that of the infinity-category itself, and its maps are induced by the maps between the powers,
that is by the last `m` tensor products of `p'`.  That restriction preserves composite algebras,
so that such a `Y` exists, that its values are uple Segal spaces and that a `B` exists are
theorems of the source, and no part of this notion; `HigherCat.exists_isMoritaCategory` states
them.

Convention: good relative tensor products are asked of every underlying monoidal infinity-category; the m inherited tensor products are a functor on the opposite of the m-fold product of the simplex category; the completion is taken value by value along a natural map, the powers functorially.

See more: haugseng-higher-morita p.70 ; haugseng-higher-morita p.100 -/
def IsMoritaDelta (n m : ℕ) (p' : C' ⟶ NDelta.{u} (n + m))
    (B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1)) : Prop :=
  IsDeltaMonoidal (n + m) p' ∧
    (∀ (k : Fin (n + m)) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p' k r → HasGoodRelativeTensorProducts r) ∧
    ∃ (Y : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1))
      (i : Y ⋙ underlyingSegal (n + 1) ⟶ B),
      IsAlgDelta n m p' Y ∧ ∀ J, IsCompletion (i.app J)

end HigherCat
