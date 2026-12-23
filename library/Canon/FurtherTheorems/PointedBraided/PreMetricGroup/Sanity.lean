import Canon.CategoryTheory.Monoidal.Fusion.PointedBraided.MetricGroup
import Canon.FurtherTheorems.PointedBraided.PreMetricGroup
import Mathlib.Algebra.Group.Int.Units
import Mathlib.CategoryTheory.Iso
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Tests for the category of pre-metric groups

* Morphisms are exactly the homomorphisms of groups that carry one form to the other, composed as
  maps; the isomorphic objects are the isometric pre-metric groups.
* On the group with two elements there are two forms with values in `ℤˣ`.  No morphism goes from
  the form with value `-1` to the trivial one and exactly one goes back; the trivial form has an
  endomorphism that is not the identity, and the other one has none.
* The library has this category a second time, as an unnamed instance.
-/

namespace FurtherTheorems.PointedBraided.PreMetricGroupSanity

open CategoryTheory

universe v u

attribute [local instance 2000] preMetricGroupCategory

/-- The library has this category a second time, as an unnamed instance. -/
theorem preMetricGroupCategory_eq (M : Type v) [CommGroup M] :
    preMetricGroupCategory = instCategoryPreMetricGroup.{v, u} (M := M) :=
  rfl

variable {M : Type v} [CommGroup M] {P Q R : PreMetricGroup.{u} M}

/-- A morphism carries the form of its source to the form of its target. -/
theorem form_hom (f : P ⟶ Q) (a : P.carrier) : Q.form (f.toLinearMap a) = P.form a :=
  f.map_app' a

/-- Each homomorphism of groups that carries one form to the other is a morphism, and a morphism is
determined by its homomorphism. -/
theorem existsUnique_hom (f : P.carrier →+ Q.carrier) (hf : ∀ a, Q.form (f a) = P.form a) :
    ∃! g : P ⟶ Q, ∀ a, g.toLinearMap a = f a :=
  ⟨{ f.toIntLinearMap with map_app' := hf }, fun _ => rfl,
    fun _ hg => QuadraticMap.Isometry.ext hg⟩

/-- Composition of morphisms is composition of maps. -/
theorem comp_apply (f : P ⟶ Q) (g : Q ⟶ R) (a : P.carrier) :
    (f ≫ g).toLinearMap a = g.toLinearMap (f.toLinearMap a) :=
  rfl

/-- The identity morphism is the identity map. -/
theorem id_apply (a : P.carrier) : (𝟙 P : P ⟶ P).toLinearMap a = a :=
  rfl

/-- Two pre-metric groups are isomorphic exactly when they are isometric. -/
theorem nonempty_iso_iff : Nonempty (P ≅ Q) ↔ Nonempty (P.form.IsometryEquiv Q.form) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨LinearEquiv.ofLinearMap e.hom.toLinearMap e.inv.toLinearMap
      (congrArg (·.toLinearMap) e.inv_hom_id) (congrArg (·.toLinearMap) e.hom_inv_id),
      e.hom.map_app'⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨e.toIsometry, e.symm.toIsometry, QuadraticMap.Isometry.ext e.symm_apply_apply,
      QuadraticMap.Isometry.ext e.apply_symm_apply⟩⟩

/-- The group with two elements with the form whose value at the element other than `0` is `s`. -/
def two (s : ℤˣ) : PreMetricGroup ℤˣ where
  carrier := ZMod 2
  form := .ofMul (fun a => if a = 0 then 1 else s) (by revert s; decide) (by revert s; decide)

/-- The value of the form of `two s`. -/
theorem form_two (s : ℤˣ) (a : ZMod 2) :
    (two s).form a = Additive.ofMul (if a = 0 then 1 else s) :=
  rfl

/-- No orthogonal homomorphism goes from the form with value `-1` to the trivial form. -/
theorem isEmpty_hom_two : IsEmpty (two (-1) ⟶ two 1) := by
  have key : ∀ b : ZMod 2, Additive.ofMul (if b = 0 then 1 else 1) ≠ Additive.ofMul (-1 : ℤˣ) := by
    decide
  exact ⟨fun f => key _ (form_hom f (1 : ZMod 2))⟩

/-- A morphism out of the group with two elements is determined by its value at `1`. -/
theorem hom_two_ext {s t : ℤˣ} {f g : two s ⟶ two t}
    (h : f.toLinearMap (1 : ZMod 2) = g.toLinearMap (1 : ZMod 2)) : f = g := by
  refine QuadraticMap.Isometry.ext fun a => ?_
  obtain rfl | rfl : a = (0 : ZMod 2) ∨ a = (1 : ZMod 2) := by
    revert a
    change ∀ a : ZMod 2, a = 0 ∨ a = 1
    decide
  · exact f.toLinearMap.map_zero.trans g.toLinearMap.map_zero.symm
  · exact h

/-- Exactly one orthogonal homomorphism goes from the trivial form to the form with value `-1`, the
zero homomorphism. -/
theorem nonempty_unique_hom_two : Nonempty (Unique (two 1 ⟶ two (-1))) := by
  have h1 : ∀ a : ZMod 2, (1 : ℤˣ) = if a = 0 then 1 else 1 := by decide
  have h2 : ∀ b : ZMod 2, Additive.ofMul (if b = 0 then 1 else -1) = Additive.ofMul (1 : ℤˣ) →
    b = 0 := by decide
  exact ⟨⟨{ toLinearMap := 0, map_app' := fun a => congrArg Additive.ofMul (h1 a) }⟩,
    fun f => hom_two_ext (h2 _ (form_hom f (1 : ZMod 2)))⟩

/-- The only endomorphism of the form with value `-1` is the identity. -/
theorem hom_two_neg_one_eq_id (f : two (-1) ⟶ two (-1)) : f = 𝟙 _ := by
  have key : ∀ b : ZMod 2, Additive.ofMul (if b = 0 then 1 else -1) = Additive.ofMul (-1 : ℤˣ) →
    b = 1 := by decide
  exact hom_two_ext (key _ (form_hom f (1 : ZMod 2)))

/-- The trivial form has an endomorphism other than the identity, the zero homomorphism. -/
theorem exists_hom_two_one_ne_id : ∃ f : two 1 ⟶ two 1, f ≠ 𝟙 _ := by
  have key (a : ZMod 2) : (two 1).form a = 0 := congrArg Additive.ofMul (ite_self 1)
  obtain ⟨f, hf, -⟩ := existsUnique_hom (P := two 1) (Q := two 1) 0
    fun a => (key _).trans (key a).symm
  exact ⟨f, fun h => one_ne_zero (α := ZMod 2)
    ((congrArg (·.toLinearMap (1 : ZMod 2)) h).symm.trans (hf _))⟩

end FurtherTheorems.PointedBraided.PreMetricGroupSanity
