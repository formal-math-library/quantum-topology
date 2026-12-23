import Canon.Lemmas.DefectTQFT.StateResolution
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# State resolutions in modules

For modules the image object of a state resolution is the range of the idempotent of any state.

## Main results

* `DefectTQFT.StateResolution.rangeIso`: the isomorphism with the range.
* `DefectTQFT.StateResolution.rangeIso_map`: the functor is the restriction of the maps between
  states to the ranges.
-/

open CategoryTheory

universe v u w v'

noncomputable section

namespace DefectTQFT.StateResolution

variable {C : Type u} [Category.{v} C] {k : Type*} [Ring k]
  [IsIdempotentComplete (ModuleCat.{v'} k)]
  (R : StateResolution.{v, u, _, _, w} C (ModuleCat.{v'} k)) {X Y : C}

/-- The range of the inclusion into a state is the range of the idempotent of the state. -/
theorem range_inclusion (t : R.State X) :
    LinearMap.range (R.inclusion t).hom = LinearMap.range (R.proj t).hom := by
  apply le_antisymm
  · rintro x ⟨a, rfl⟩
    exact ⟨(R.inclusion t).hom a, congr($(R.inclusion_proj t).hom a)⟩
  · rintro x ⟨a, rfl⟩
    exact ⟨(R.retraction t).hom a, congr($(R.retraction_inclusion t).hom a)⟩

/-- The inclusion into a state is injective. -/
theorem inclusion_injective (t : R.State X) : Function.Injective (R.inclusion t).hom :=
  Function.LeftInverse.injective (g := (R.retraction t).hom) fun a =>
    congr($(R.inclusion_retraction t).hom a)

/-- The image is the range of the idempotent of any state. -/
def rangeIso (t : R.State X) :
    R.toFunctor.obj X ≅ ModuleCat.of k (LinearMap.range (R.proj t).hom) :=
  ((LinearEquiv.ofInjective _ (R.inclusion_injective t)).trans
    (LinearEquiv.ofEq _ _ (R.range_inclusion t))).toModuleIso

/-- The identification with the range is the inclusion into the state. -/
@[simp]
theorem rangeIso_hom_val (t : R.State X) (a : R.toFunctor.obj X) :
    ((R.rangeIso t).hom.hom a).1 = (R.inclusion t).hom a :=
  rfl

/-- The functor is the restriction of the map between two states to the ranges. -/
theorem rangeIso_map (f : X ⟶ Y) (t : R.State X) (u : R.State Y) (a : R.toFunctor.obj X) :
    ((R.rangeIso u).hom.hom ((R.toFunctor.map f).hom a)).1 =
      (R.map f t u).hom ((R.rangeIso t).hom.hom a).1 :=
  congr($(R.map_inclusion f t u).hom a)

/-- The identifications with two ranges differ by the map over the identity. -/
theorem rangeIso_compat (t t' : R.State X) (a : R.toFunctor.obj X) :
    ((R.rangeIso t').hom.hom a).1 = (R.map (𝟙 X) t t').hom ((R.rangeIso t).hom.hom a).1 :=
  congr($((R.inclusion_map_id t t').symm).hom a)

end DefectTQFT.StateResolution
