import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.CategoryTheory.Bicategory.FullyDualizable
import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Bicategory.Adjunction.Adj
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.RingTheory.SimpleModule.Basic

universe w v u

open CategoryTheory MonoidalCategory Limits Bicategory MonObj ComonObj

namespace CategoryTheory

attribute [local instance] Bimod.monBicategory

section Morita

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

structure MoritaContext (A B : Mon C) where
  M : B ⟶ A
  N : A ⟶ B
  adj : M ⊣ N
  [isIso_unit : IsIso adj.unit]
  [isIso_counit : IsIso adj.counit]

attribute [instance] MoritaContext.isIso_unit MoritaContext.isIso_counit

namespace MoritaContext

variable {A B : Mon C}

structure Hom (e e' : MoritaContext A B) where
  f : e.M ⟶ e'.M
  g : e.N ⟶ e'.N
  unit_comp : e.adj.unit ≫ (f ▷ e.N ≫ e'.M ◁ g) = e'.adj.unit
  comp_counit : (g ▷ e.M ≫ e'.N ◁ f) ≫ e'.adj.counit = e.adj.counit

end MoritaContext

end Morita

section Plumbing

variable (K : Type u) [CommRing K]

instance _root_.ModuleCat.preservesColimitsOfSize_tensorRight (X : ModuleCat.{u} K) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

end Plumbing

namespace Bicategory.GrayMonoid

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B)

abbrev FullyDualizableCore : Type u :=
  UnderlyingTwoGroupoid (InducedBicategory B (Subtype.val : {x : B // M.IsFullyDualizable x} → B))

end Bicategory.GrayMonoid

end CategoryTheory
