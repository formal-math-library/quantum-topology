import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Order.Fin.Basic

/-!
# Correspondences between categories

A correspondence from a category `C` to a category `D` is a category over the category `[1]`
(two objects `0`, `1` and one arrow `0 ⟶ 1` besides the identities) whose fibre over `0` is `C`
and whose fibre over `1` is `D`.  Its objects are those of `C` and those of `D`, its arrows
between objects of `C` or between objects of `D` are those of `C` or of `D`, and besides these
it has arrows from objects of `C` to objects of `D` only.

## Main definitions

* `CategoryTheory.CatCorrespondence C D`: the correspondences from `C` to `D`.
-/

universe v₃ u₃ v₁ v₂ u₁ u₂

namespace CategoryTheory

set_option linter.checkUnivs false in
/-- A correspondence from a category `C` to a category `D`: a category `M` with a functor
`p : M ⥤ [1]` such that `C` and `D` are full subcategories of `M`, the fibre of `p` over `0`
is `C` and the fibre of `p` over `1` is `D`.

The category `[1]` is `Fin 2` with the arrows of its order.  That `C` is the fibre over `0` is
given by a full and faithful functor `inl : C ⥤ M` whose map on objects is a bijection from
the objects of `C` onto the objects of `M` over `0`; likewise `inr : D ⥤ M` for the fibre over
`1`.  (An arrow of `M` between two objects over `0` lies over the identity of `0`, so the fibre
is the full subcategory on these objects.)

See more: lurie-ha p.1493
Convention: the inclusions of `C` and `D` into `M` are functors that are part of the structure, so `C` and `D` are identified with the fibres and need not be subsets of `M`. -/
structure CatCorrespondence (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] where
  /-- The category `M`. -/
  Total : Type u₃
  /-- The category structure of `M`. -/
  [category : Category.{v₃} Total]
  /-- The functor `p` to the category `[1]`. -/
  proj : Total ⥤ Fin 2
  /-- The inclusion of `C`. -/
  inl : C ⥤ Total
  /-- The inclusion of `D`. -/
  inr : D ⥤ Total
  /-- `C` is a full subcategory: every arrow of `M` between objects of `C` is an arrow of `C`. -/
  inl_full : inl.Full
  /-- Distinct arrows of `C` are distinct in `M`. -/
  inl_faithful : inl.Faithful
  /-- `D` is a full subcategory: every arrow of `M` between objects of `D` is an arrow of `D`. -/
  inr_full : inr.Full
  /-- Distinct arrows of `D` are distinct in `M`. -/
  inr_faithful : inr.Faithful
  /-- Distinct objects of `C` are distinct in `M`. -/
  inl_injective : Function.Injective inl.obj
  /-- Distinct objects of `D` are distinct in `M`. -/
  inr_injective : Function.Injective inr.obj
  /-- The objects of `C` lie over `0`. -/
  proj_inl : ∀ c : C, proj.obj (inl.obj c) = 0
  /-- The objects of `D` lie over `1`. -/
  proj_inr : ∀ d : D, proj.obj (inr.obj d) = 1
  /-- Every object of `M` over `0` is an object of `C`. -/
  exists_inl : ∀ m : Total, proj.obj m = 0 → ∃ c : C, inl.obj c = m
  /-- Every object of `M` over `1` is an object of `D`. -/
  exists_inr : ∀ m : Total, proj.obj m = 1 → ∃ d : D, inr.obj d = m

/-- The category structure of the category `M` of a correspondence. -/
instance CatCorrespondence.instCategoryTotal {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (M : CatCorrespondence.{v₃, u₃} C D) : Category.{v₃} M.Total :=
  M.category

end CategoryTheory
