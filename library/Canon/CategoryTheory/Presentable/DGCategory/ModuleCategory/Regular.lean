import Canon.CategoryTheory.Presentable.DGCategory.Monoidal.Reverse
import Canon.CategoryTheory.Presentable.DGCategory.Duality
import Canon.CategoryTheory.Presentable.DGCategory.Dualizable
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Internal.Module

universe w v v' u u'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace SSet

variable {C : SSet.{u}} {V : SSet.{u}} {μ : MonoidalData V}

/-- The *regular module*: a monoidal ∞-category `A⊗` acting on its underlying ∞-category `A` by
`a · m = a ⊗ m` (restriction along `Δ₊ → Δ`), associativity and unit constraints the associator
and the left unitor. For an algebra `A`, `A-mod := A-mod(A)` is `MonoidalData.LeftModule A`.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §3.5.6, unnumbered.
Catalogue: rt-con-regular-module-category. -/
def MonoidalData.regularAction (μ : MonoidalData C) : μ.LeftAction C :=
  ⟨μ.tensor, μ.associator, μ.leftUnitor, ⟨μ.invertible.1, μ.invertible.2.1⟩⟩

/-- The regular module category: a monoidal DG category `O` as a left `O`-module category.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §3.5.6, unnumbered.
Catalogue: rt-con-regular-module-category. -/
def MonoidalDGCat.regular (O : MonoidalDGCat.{w} V μ) : O.ModuleCategory :=
  ⟨O.cat, O.monoidal.regularAction, O.bilinear⟩

/-- The right regular module: a monoidal ∞-category `A⊗` acting on its underlying ∞-category `A`
on the right by `m · a = m ⊗ a`, associativity and unit constraints the associator and the right
unitor.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §3.5.6, unnumbered.
Catalogue: rt-con-regular-module-category. -/
def MonoidalData.rightRegularAction (μ : MonoidalData C) : μ.RightAction C :=
  ⟨μ.tensor, μ.associator, μ.rightUnitor, ⟨μ.invertible.1, μ.invertible.2.2⟩, μ.coherent.pentagon,
    μ.coherent.triangle⟩

end SSet

namespace CategoryTheory

/-- Mathlib's `Bimod.monBicategory` on the monoids in `(Ab, ⊗_ℤ)` (`ModuleCat ℤ`), with
`- ⊗ X` and `X ⊗ -` preserving colimits as left adjoints.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Remark 3.7.
Catalogue: rt-def-2-category-rings-bimodules-bimodule-homomorphisms. -/
@[instance_reducible]
noncomputable def RingBimod.monBicategory : Bicategory (Mon (ModuleCat.{0} ℤ)) :=
  letI (X : ModuleCat.{0} ℤ) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    (ihom.adjunction X).leftAdjoint_preservesColimits
  letI (X : ModuleCat.{0} ℤ) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
  Bimod.monBicategory

attribute [local instance] RingBimod.monBicategory

/-- `Bimod`, the 2-category of rings, bimodules and bimodule homomorphisms: Mathlib's
`Bimod.monBicategory` on monoids in `(Ab, ⊗_ℤ)`, induced on rings (`ℤ`-algebras) in `Type`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Remark 3.7.
Catalogue: rt-def-2-category-rings-bimodules-bimodule-homomorphisms. -/
abbrev RingBimod : Type 1 :=
  Bicategory.InducedBicategory (Mon (ModuleCat.{0} ℤ))
    ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj

/-- The bicategory structure of `Bimod`: `M ≫ N = M ⊗_S N`, `𝟙 R` the regular bimodule.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Remark 3.7.
Catalogue: rt-def-2-category-rings-bimodules-bimodule-homomorphisms. -/
noncomputable instance RingBimod.bicategory : Bicategory RingBimod :=
  Bicategory.InducedBicategory.bicategory

variable {R : Type w} [CommRing R] {cfiber : ℕ → Type u} [∀ n, Category.{v} (cfiber n)]
  [∀ n, Preadditive (cfiber n)] [∀ n, Linear R (cfiber n)] [∀ n, ChainDGCategory R (cfiber n)]
  {mfiber : ℕ → Type u'} [∀ n, Category.{v'} (mfiber n)] [∀ n, Abelian (mfiber n)]

end CategoryTheory
