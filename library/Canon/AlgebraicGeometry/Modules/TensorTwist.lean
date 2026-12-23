import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.Modules.Sheaf

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A sheaf of `O_Y`-modules is locally free of rank `n`: on the members of an open cover it has
`n` sections forming a basis (`O^n ≅ M|_{U_i}`). Rank `0` is the zero sheaf. Equivalently, near each
point it has `n` sections that are a basis of the sections over every smaller open set:
`AlgebraicGeometry.Scheme.Modules.isLocallyFreeOfRank_iff_exists_basis`.

Original citation: Hartshorne, Algebraic Geometry.
See more: standard notion (Stacks Project, Tag 01C6, locally free sheaf of rank n; Brenner, Vector bundles and
ideal closure operations, Definition 2.2; Ribet, Stein, Modular Forms, Hecke Operators, and Modular
Abelian Varieties)
See more: fgv-whittaker-patterns, §0.3, unnumbered.
See more: frenkel-lectures-langlands-cft, §3.3, p. 39, prose.
See more: gaitsgory-seminar-notes-2009, §1.2, unnumbered.
See more: gaitsgory-vanishing-conjecture, §1.1, prose.
See more: zhu-intro-affine-grassmannians, §0.1, prose.
See more: decataldo-migliorini-decomposition, §4.8, unnumbered, p. 80, prose.
See more: fgkv-geometric-whittaker, §3.1, prose.
Catalogue: rt-not-moduli-stack-vector-bundles. -/
def Scheme.Modules.IsLocallyFreeOfRank
    {Y : Scheme.{u}} (r : ℕ)
    (F : Y.Modules) : Prop :=
  ∃ σ : SheafOfModules.LocalGeneratorsData.{u} F,
    σ.IsLocallyFreeData ∧ ∀ k, Nonempty ((σ.generators k).I ≃ Fin r)

namespace Scheme

variable {Z : Scheme.{u}} (N : Z.Modules)

/-- Tensoring on the right with a fixed `𝒪_Z`-module `N`, as a functor `E ↦ E ⊗ N` on
`𝒪_Z`-modules. One forgets to presheaves of modules, takes the tensor product there, and then
sheafifies along the identity map of `𝒪_Z`.
See more: simpson-1992-higgs-local-systems, p. 37, prose.
Catalogue: rt-def-sheaves-w-valued-operators-their-stability. -/
noncomputable def Modules.tensorRight :
    Z.Modules ⥤ Z.Modules :=
  SheafOfModules.forget.{u}
      Z.ringCatSheaf ⋙ MonoidalCategory.tensorRight
      (C := _root_.PresheafOfModules.{u} (Z.presheaf ⋙ forget₂ _ _))
      ((SheafOfModules.forget.{u}
        Z.ringCatSheaf).obj N) ⋙ @_root_.PresheafOfModules.sheafification.{u} _ _ _ _ _
      (𝟙 Z.ringCatSheaf.obj)
      (Presheaf.isLocallyInjective_of_injective _ _ fun _ ↦ Function.injective_id)
      (Presheaf.isLocallySurjective_of_surjective _ _ fun _ ↦ Function.surjective_id)
      _ _

end Scheme

end AlgebraicGeometry
