/-
The symmetric monoidal structure of the Morita category.
-/
import Canon.HigherCat.AlgGamma
import Canon.HigherCat.HigherMorita
import Canon.InfinityCat.DeltaOfSymmetric

/-!
# The symmetric monoidal structure of the Morita category

When an infinity-category with `n` compatible tensor products comes from a symmetric monoidal
infinity-category `q : V ⟶ N(Fin_*)` with good relative tensor products, its Morita category
underlies a symmetric monoidal `(n + 1)`-fold Segal space: the `Γ`-object whose value at `⟨m⟩`
is the Morita category of the `m`-th power of `q`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat

open InfinityCat

variable {n : ℕ} {V : SSet.{u}}

/-- A functor `B` from Segal's category `Γ` to `(n + 1)`-uple simplicial spaces *is a Morita
`Γ`-object* of `q : V ⟶ N(Fin_*)` if `q` is a symmetric monoidal infinity-category whose
underlying monoidal infinity-category has good relative tensor products, and `B` is a
value-by-value completion of the `(n + 1)`-fold Segal spaces underlying the `Γ`-object `Y` of
composite algebras of `q`.  Its value at `⟨m⟩` is a completion of the space of composite
algebras of the `m`-th power of `q`, and its maps are induced by the maps between these powers,
that is by the tensor product of `q`.  As only fold Segal spaces have completions, the fold
spaces underlying the values of `Y` are Segal spaces.
That restriction preserves composite algebras, so that such a `Y` exists, that its values are
uple Segal spaces and that a `B` exists are theorems of the source, and no part of this notion;
`HigherCat.exists_isMoritaCategory` states them.

Convention: good relative tensor products are asked of every pullback of q to the nerve of the opposite of the simplex category along the cut functor; the symmetric monoidal structure is a functor on pointed finite sets; the completion is taken value by value along a natural map.

See more: haugseng-higher-morita p.70 ; haugseng-higher-morita p.69 -/
def IsMoritaGamma (q : V ⟶ NFin.{u}) (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) : Prop :=
  InfinityCat.IsSymmetricMonoidal q ∧
    (∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r) ∧
    ∃ (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
      (i : Y ⋙ underlyingSegal (n + 1) ⟶ B),
      IsAlgGamma q n Y ∧ ∀ m, IsCompletion (i.app m)

end HigherCat
