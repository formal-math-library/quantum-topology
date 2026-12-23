import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.IsConnected
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.Order.Directed

namespace CategoryTheory

namespace Limits

universe w' w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A functor `F` preserves connected colimits (at size `w, w'`): for every connected (nonempty
and connected) category `J : Type w` with morphisms in `Type w'`, `F` preserves all colimits of
shape `J`.

Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Stacks Project, Tag 04AQ.
Catalogue: ht-def-connected-colimit. -/
@[univ_out_params, pp_with_univ]
class PreservesConnectedColimitsOfSize (F : C ⥤ D) : Prop where
  /-- `F` preserves colimits of every connected shape `J`. -/
  preserves_connected_colimits :
    ∀ (J : Type w) [Category.{w'} J] [IsConnected J], PreservesColimitsOfShape J F

attribute [instance 100] PreservesConnectedColimitsOfSize.preserves_connected_colimits

/-- A functor `F : C ⥤ D` preserves connected colimits: it preserves the colimits of all
diagrams indexed by connected (nonempty and connected) categories that are small relative to
the universe `v₁` of the morphisms of `C`.

Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §2.
See more: Stacks Project, Tag 04AQ.
Catalogue: ht-def-connected-colimit. -/
abbrev PreservesConnectedColimits (F : C ⥤ D) : Prop :=
  PreservesConnectedColimitsOfSize.{v₁, v₁} F

end Limits

end CategoryTheory
