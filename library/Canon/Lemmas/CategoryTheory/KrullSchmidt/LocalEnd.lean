import Canon.Lemmas.CategoryTheory.KrullSchmidt.Local
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Objects with local endomorphism rings: idempotents, functors, uniqueness for biproducts

Additions to `Canon.Lemmas.CategoryTheory.KrullSchmidt.Local`, which proves the uniqueness
half of the Krull–Schmidt theorem (Azumaya) for bilimit bicones.

## Main results

* `CategoryTheory.Functor.isLocalRing_end_obj_iff`: a fully faithful additive functor preserves
  and reflects locality of endomorphism rings.

* `CategoryTheory.eq_zero_or_eq_id_of_isLocalRing`: the idempotent endomorphisms of an object
  with local endomorphism ring are `0` and `𝟙`.
* `CategoryTheory.exists_equiv_of_iso_biproduct_of_isLocalRing`: the uniqueness statement for
  biproducts: if `⨁ S ≅ ⨁ T` for two finite families of objects with local endomorphism rings,
  the families agree up to a bijection of the indices and isomorphism of the members.
-/

universe v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The idempotent endomorphisms of an object with local endomorphism ring are `0` and the
identity. -/
theorem eq_zero_or_eq_id_of_isLocalRing {X : C} [IsLocalRing (End X)] (p : X ⟶ X)
    (hp : p ≫ p = p) : p = 0 ∨ p = 𝟙 X := by
  have hpp : (show End X from p) * (show End X from p) = p := hp
  have hq : (1 - (show End X from p)) * (1 - (show End X from p)) = 1 - (show End X from p) := by
    rw [mul_sub, sub_mul, sub_mul, hpp]
    simp
  have key : ∀ e : End X, e * e = e → IsUnit e → e = 1 := fun e he hu => by
    obtain ⟨u, rfl⟩ := hu
    have h1 : (↑u⁻¹ : End X) * ((u : End X) * (u : End X)) = ↑u⁻¹ * (u : End X) := by rw [he]
    rwa [← mul_assoc, Units.inv_mul, one_mul] at h1
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel (show End X from p) 1) with
    h | h
  · exact Or.inr (key _ hpp h)
  · left
    have h1 := key _ hq h
    have h2 : (show End X from p) = 0 := by
      have h3 : (1 : End X) - (1 - (show End X from p)) = 1 - 1 := by rw [h1]
      simpa using h3
    exact h2

/-- **Uniqueness in the Krull–Schmidt theorem**, for biproducts: if `⨁ S ≅ ⨁ T` for two finite
families of objects with local endomorphism rings, the families agree up to a bijection of the
indices and isomorphism of the members. -/
theorem exists_equiv_of_iso_biproduct_of_isLocalRing [HasFiniteBiproducts C] {m n : ℕ}
    (S : Fin m → C) (T : Fin n → C) (hS : ∀ i, IsLocalRing (End (S i)))
    (hT : ∀ j, IsLocalRing (End (T j))) (φ : (⨁ S) ≅ ⨁ T) :
    ∃ e : Fin m ≃ Fin n, ∀ i, Nonempty (S i ≅ T (e i)) :=
  exists_equiv_of_bicone_of_isLocalRing (biproduct.bicone S) (biproduct.bicone T)
    (biproduct.isBilimit S) (biproduct.isBilimit T) φ hS hT

end CategoryTheory

namespace CategoryTheory.Functor

variable {C : Type*} [Category C] [Preadditive C] {D : Type*} [Category D] [Preadditive D]

/-- A fully faithful additive functor preserves and reflects locality of endomorphism
rings. -/
theorem isLocalRing_end_obj_iff (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful] (X : C) :
    IsLocalRing (End (F.obj X)) ↔ IsLocalRing (End X) := by
  constructor
  · intro hF
    have hnt : Nontrivial (End X) := by
      refine ⟨⟨0, 1, fun h => zero_ne_one (α := End (F.obj X)) ?_⟩⟩
      have h1 : F.map (0 : X ⟶ X) = F.map (𝟙 X) := congrArg F.map h
      rwa [F.map_zero, F.map_id] at h1
    refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun a b hab => ?_
    have h1 : IsIso ((show X ⟶ X from a) + (show X ⟶ X from b)) :=
      (isUnit_iff_isIso (X := X) _).1 hab
    have h2 : IsUnit ((show End (F.obj X) from F.map a) +
        (show End (F.obj X) from F.map b)) := by
      refine (isUnit_iff_isIso (X := F.obj X) _).2 ?_
      have h3 : F.map ((show X ⟶ X from a) + (show X ⟶ X from b)) = F.map a + F.map b :=
        F.map_add
      rw [← h3]
      infer_instance
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h2 with h | h
    · have : IsIso (F.map a) := (isUnit_iff_isIso (X := F.obj X) _).1 h
      exact Or.inl ((isUnit_iff_isIso (X := X) _).2 (isIso_of_fully_faithful F a))
    · have : IsIso (F.map b) := (isUnit_iff_isIso (X := F.obj X) _).1 h
      exact Or.inr ((isUnit_iff_isIso (X := X) _).2 (isIso_of_fully_faithful F b))
  · intro hX
    have hnt : Nontrivial (End (F.obj X)) := by
      refine ⟨⟨0, 1, fun h => zero_ne_one (α := End X) ?_⟩⟩
      refine F.map_injective ?_
      rw [F.map_zero]
      exact h.trans (F.map_id X).symm
    refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun a b hab => ?_
    obtain ⟨a', rfl⟩ := F.map_surjective a
    obtain ⟨b', rfl⟩ := F.map_surjective b
    have h1 : IsIso (F.map (a' + b')) := by
      rw [F.map_add]
      exact (isUnit_iff_isIso (X := F.obj X) _).1 hab
    have h2 : IsIso (a' + b') := isIso_of_fully_faithful F _
    have h3 : IsUnit ((show End X from a') + (show End X from b')) :=
      (isUnit_iff_isIso (X := X) _).2 h2
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h3 with h | h
    · have : IsIso a' := (isUnit_iff_isIso (X := X) _).1 h
      exact Or.inl ((isUnit_iff_isIso (X := F.obj X) _).2 inferInstance)
    · have : IsIso b' := (isUnit_iff_isIso (X := X) _).1 h
      exact Or.inr ((isUnit_iff_isIso (X := F.obj X) _).2 inferInstance)

end CategoryTheory.Functor
