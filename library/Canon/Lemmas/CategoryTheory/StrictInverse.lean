import Mathlib.CategoryTheory.EqToHom

/-!
# Isomorphisms of categories

A fully faithful functor that is bijective on objects has a strict inverse.

## Main results

* `CategoryTheory.Functor.exists_strictInverse`
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] {ℬ : Type u₂} [Category.{v₂} ℬ]

/-- **A fully faithful functor that is bijective on objects** has a strict inverse. -/
theorem exists_strictInverse (L : 𝒜 ⥤ ℬ) [L.Full] [L.Faithful] (h : Function.Bijective L.obj) :
    ∃ I : ℬ ⥤ 𝒜, L ⋙ I = 𝟭 𝒜 ∧ I ⋙ L = 𝟭 ℬ := by
  have hb (b : ℬ) : L.obj (h.2 b).choose = b := (h.2 b).choose_spec
  refine ⟨{ obj b := (h.2 b).choose
            map {b b'} f := L.preimage (eqToHom (hb b) ≫ f ≫ eqToHom (hb b').symm)
            map_id b := L.map_injective (by simp)
            map_comp f g := L.map_injective (by simp) },
    CategoryTheory.Functor.ext (fun a => h.1 (hb _)) fun a a' f => L.map_injective ?_,
    CategoryTheory.Functor.ext hb fun b b' f => ?_⟩
  · simp [eqToHom_map]
  · simp

end CategoryTheory.Functor
