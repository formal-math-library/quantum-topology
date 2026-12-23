import Canon.Topology.Sheaves.ProperPushforward
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

universe w u

open CategoryTheory Limits TopologicalSpace Opposite

namespace SheafOfModules
variable {X : TopCat.{u}} (𝒪 : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- Notation plumbing for `rightDerivedFunctorPlus` in `derivedGlobalSections`. -/
instance (U : (Opens X)ᵒᵖ) : (SheafOfModules.evaluation.{u} 𝒪 U).Additive :=
  inferInstanceAs (SheafOfModules.forget 𝒪 ⋙ PresheafOfModules.evaluation 𝒪.obj U).Additive

/-- The derived functor of global sections (hypercohomology) `RΓ(X, -) : D⁺(X, 𝒪) ⥤ D⁺(Γ(X, 𝒪))`:
the right derived functor on `D⁺` of `Γ(X, -)`, which is Mathlib's evaluation at the open set `X`
(`SheafOfModules.evaluation 𝒪 (op ⊤)`), computed by injective resolutions (enough injectives is
assumed).
Miličić's `RΓ` on the unbounded `D(M(D_λ))` is not claimed, only its restriction to `D⁺`.
Sibling carriers: `TopCat.Sheaf.hypercohomology` (`RΓ(U, -)` on sheaves of `R`-modules, in
`Canon.Topology.Sheaves.Constructible`, nt-def-fine-resolution) and
`SheafOfModules.derivedGlobalSectionsAlong` (`RΓ` along `U →+* Γ(X, 𝒪)`, after BMR, in
`Canon.RepresentationTheory.Modular.Localization.BMR`).
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.5, unnumbered (p. 11).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, §4, unnumbered
(p. 26).
Catalogue: rt-def-derived-functor-global-sections. -/
noncomputable def derivedGlobalSections [HasDerivedCategory.{w} (SheafOfModules.{u} 𝒪)]
    [HasDerivedCategory.{w} (ModuleCat.{u} (𝒪.obj.obj (op ⊤)))]
    [EnoughInjectives (SheafOfModules.{u} 𝒪)] :
    DerivedCategory.Plus (SheafOfModules.{u} 𝒪) ⥤
      DerivedCategory.Plus (ModuleCat.{u} (𝒪.obj.obj (op ⊤))) :=
  (SheafOfModules.evaluation 𝒪 (op ⊤)).rightDerivedFunctorPlus
end SheafOfModules

namespace TopCat.Sheaf
variable {M N : TopCat.{u}} (f : M ⟶ N)

/-- A proved fact about Mathlib's `f_*`, kept here so that `Rf_*` can be written. -/
instance : (pushforward AddCommGrpCat.{u} f).Additive where
  map_add {F G φ ψ} := (sheafToPresheaf _ _).map_injective (by ext; rfl)

/-- The derived direct image with compact supports: the right derived
functor of `f_!` on bounded-below derived categories of sheaves of abelian groups.
The binders are `[HasDerivedCategory (TopCat.Sheaf AddCommGrpCat M)]` (and likewise for `N`).
`TopCat.Sheaf` is a def, so a user holding
`[HasDerivedCategory (Sheaf (Opens.grothendieckTopology M) AddCommGrpCat)]` gets
`failed to synthesize HasDerivedCategory (TopCat.Sheaf AddCommGrpCat M)`. The two definitions
do not meet without an `inferInstanceAs`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.5, unnumbered (p. 11).
Catalogue: rt-def-derived-direct-image-compact-supports-rf. -/
noncomputable def derivedProperPushforward
    [HasDerivedCategory.{w} (TopCat.Sheaf AddCommGrpCat.{u} M)]
    [HasDerivedCategory.{w} (TopCat.Sheaf AddCommGrpCat.{u} N)] :
    DerivedCategory.Plus (TopCat.Sheaf AddCommGrpCat.{u} M) ⥤
      DerivedCategory.Plus (TopCat.Sheaf AddCommGrpCat.{u} N) :=
  (properPushforward f).rightDerivedFunctorPlus
end TopCat.Sheaf
