import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Canon.Topology.Sheaves.Constructible
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors

universe w u

open CategoryTheory Limits Topology

namespace TopCat.Sheaf

variable {U X : TopCat.{u}} (R : Type u) [Ring R]

/-- The `!`-extension (extension by zero) `j_! : Sh(U) ⥤ Sh(X)` along an open embedding
`j : U ⟶ X`, for sheaves of `R`-modules: the left adjoint of the restriction
`j^* = hj.sheafPullback` (`F ↦ F ∘ j(-)`). Concretely it is the sheafification of the presheaf
`V ↦ F(j⁻¹V)` if `V ⊆ j(U)`, `0` otherwise: `j_!F` restricts to `F` on `U` and has zero stalk at
every point outside `j(U)` (for `j : ℂ^× ↪ ℂ` and a local system `L_λ`, zero stalk at `0`).
See more: Frenkel, *Lectures on the Langlands program and conformal field theory*, §3.5,
unnumbered (p. 42).
Catalogue: rt-def-shriek-extension. -/
noncomputable def extendByZero {j : U ⟶ X} (hj : IsOpenEmbedding j) :
    U.Sheaf (ModuleCat.{u} R) ⥤ X.Sheaf (ModuleCat.{u} R) :=
  haveI := hj.functor_isContinuous
  hj.functor.sheafPullback (ModuleCat.{u} R) (Opens.grothendieckTopology U)
    (Opens.grothendieckTopology X)

variable [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  (t : Triangulated.TStructure (DerivedCategory (X.Sheaf (ModuleCat.{u} R))))

/-- The perverse extension by zero `ᵖj_!(M[d]) := ᵖH⁰(j_!(M[d]))`: the `0`-th cohomology object,
in the heart of `t` (perverse sheaves, for `t` the perverse t-structure), of the extension by
zero of the sheaf `M` placed in degree `-d`, along the locally closed embedding `j = i ∘ j'`,
where `j' : U ⟶ Z` is an open embedding and `i : Z ⟶ X` a closed embedding (for a stratum `S`,
`Z = S̄`): `j_!(M[d]) := (i_*(j'_!M))[d]`. An open embedding `j` is the case `Z = X`, `i = 𝟙`.
Mirković–Vilonen's standard sheaf `ᵖj_!(M_S[dim S])` is
`(perverseExtendByZero R t hj' hi (dim S)).obj M_S`; `d = 0` gives `ᵖj_!M = ᵖH⁰(j_!M)`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §2, p. 6, prose.
Catalogue: rt-not-perverse-pushforward-extension-zero-notation. -/
noncomputable def perverseExtendByZero {Z : TopCat.{u}} {j' : U ⟶ Z} {i : Z ⟶ X}
    (hj' : IsOpenEmbedding j') (_hi : IsClosedEmbedding i) (d : ℤ) :
    U.Sheaf (ModuleCat.{u} R) ⥤ t.heart.FullSubcategory :=
  extendByZero R hj' ⋙ pushforward (ModuleCat.{u} R) i ⋙ DerivedCategory.singleFunctor _ (-d) ⋙
    t.homology 0

variable [HasDerivedCategory.{w} (U.Sheaf (ModuleCat.{u} R))]

/-- The perverse pushforward `ᵖj_*(M[d]) := ᵖH⁰(Rj_*(M[d]))`: the `0`-th cohomology object, in
the heart of `t` (perverse sheaves, for `t` the perverse t-structure), of the derived pushforward
of the sheaf `M` placed in degree `-d`, with `Rj_* = TopCat.Sheaf.derivedPushforward j`.
Mirković–Vilonen's standard sheaf `ᵖj_*(M_S[dim S])` is
`(perversePushforward R t j (dim S)).obj M_S`; `d = 0` gives `ᵖj_*M = ᵖH⁰(Rj_*M)`.
See more: Mirković–Vilonen, *Geometric Langlands duality and representations of algebraic groups
over commutative rings*, §2, p. 6, prose.
Catalogue: rt-not-perverse-pushforward-extension-zero-notation. -/
noncomputable def perversePushforward (f : U ⟶ X) (d : ℤ) :
    U.Sheaf (ModuleCat.{u} R) ⥤ t.heart.FullSubcategory :=
  DerivedCategory.Plus.singleFunctor _ (-d) ⋙ derivedPushforward f ⋙
    DerivedCategory.Plus.ι ⋙ t.homology 0

end TopCat.Sheaf
