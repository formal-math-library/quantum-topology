import Canon.CategoryTheory.Monoidal.Closed.DoldPuppe
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Adjunction.Basic

universe v u

namespace CategoryTheory.CartesianClosedAgreement

open Limits MonoidalCategory

/-- Bullet one of the passage: a category carries a cartesian monoidal structure exactly when it
has finite products. Forward: the chosen unit and binary fans of a `CartesianMonoidalCategory`
are limits (the base library's instance `HasFiniteProducts C`). Backward:
`CartesianMonoidalCategory.ofHasFiniteProducts`.
Catalogue: ht-def-cartesian-closed-category. -/
theorem cartesianMonoidal_nonempty_iff (C : Type u) [Category.{v} C] :
    Nonempty (CartesianMonoidalCategory C) ↔ HasFiniteProducts C :=
  ⟨fun ⟨h⟩ => by let _i := h; infer_instance,
    fun _ => ⟨CartesianMonoidalCategory.ofHasFiniteProducts⟩⟩

/-- Bullet two of the passage: over a cartesian monoidal structure, `V` is monoidal closed
exactly when every functor `v × −` (`prod.functor.obj v`) has a right adjoint. The comparison
is `CartesianMonoidalCategory.tensorLeftIsoProd v : tensorLeft v ≅ prod.functor.obj v`.
Catalogue: ht-def-cartesian-closed-category. -/
theorem monoidalClosed_nonempty_iff_prod_isLeftAdjoint (V : Type u) [Category.{v} V]
    [CartesianMonoidalCategory V] :
    Nonempty (MonoidalClosed V) ↔ ∀ v : V, (prod.functor.obj v).IsLeftAdjoint := by
  constructor
  · rintro ⟨h⟩ v
    have : (tensorLeft v).IsLeftAdjoint := ⟨_, ⟨(h.closed v).adj⟩⟩
    exact Functor.isLeftAdjoint_of_iso (CartesianMonoidalCategory.tensorLeftIsoProd v)
  · intro h
    exact ⟨{ closed := fun v =>
      { rightAdj := (prod.functor.obj v).rightAdjoint
        adj := (Adjunction.ofIsLeftAdjoint (prod.functor.obj v)).ofNatIsoLeft
          (CartesianMonoidalCategory.tensorLeftIsoProd v).symm } }⟩

end CategoryTheory.CartesianClosedAgreement
