import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Equivalence

/-!
# Retractions onto a subcategory

Let `ι : 𝒮 ⥤ 𝒳` be injective on objects, and let `K : 𝒳 ⥤ 𝒟` restrict to an equivalence on `𝒮`.
Then `K` has a strict retraction `𝒳 ⥤ 𝒮` of `ι` that agrees with `K` up to isomorphism.

## Main results

* `ComplementaryLemmas.exists_functor_comp_eq_id`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory

namespace ComplementaryLemmas

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {𝒟 : Type u₃} [Category.{v₃} 𝒟]

/-- A functor that restricts to an equivalence on a subcategory gives a strict retraction onto the
subcategory. -/
theorem exists_functor_comp_eq_id (ι : 𝒮 ⥤ 𝒳) (hι : Function.Injective ι.obj) (K : 𝒳 ⥤ 𝒟)
    [(ι ⋙ K).IsEquivalence] :
    ∃ T : 𝒳 ⥤ 𝒮, ι ⋙ T = 𝟭 𝒮 ∧ Nonempty (T ⋙ ι ⋙ K ≅ K) := by
  classical
  have key : ∀ A : 𝒳, ∃ (D : 𝒮) (e : (ι ⋙ K).obj D ≅ K.obj A),
      ∀ (D' : 𝒮) (h : ι.obj D' = A), ∃ h' : D = D',
        e.hom = (ι ⋙ K).map (eqToHom h') ≫ eqToHom (congrArg K.obj h) := by
    intro A
    by_cases hA : ∃ D, ι.obj D = A
    · obtain ⟨D, rfl⟩ := hA
      refine ⟨D, Iso.refl _, fun D' h => ?_⟩
      obtain rfl := hι h
      exact ⟨rfl, by rw [eqToHom_refl, eqToHom_refl, Functor.map_id]; exact (Category.comp_id _).symm⟩
    · exact ⟨(ι ⋙ K).objPreimage (K.obj A), (ι ⋙ K).objObjPreimageIso (K.obj A),
        fun D' h => (hA ⟨D', h⟩).elim⟩
  choose T₀ θ hθ using key
  have hp {A B : 𝒮} (f : (ι ⋙ K).obj A ⟶ (ι ⋙ K).obj B) :
      (ι ⋙ K).map ((ι ⋙ K).preimage f) = f := (ι ⋙ K).map_preimage f
  let T : 𝒳 ⥤ 𝒮 :=
    { obj := T₀
      map := fun {A B} f => (ι ⋙ K).preimage ((θ A).hom ≫ K.map f ≫ (θ B).inv)
      map_id := fun A => (ι ⋙ K).map_injective (by
        rw [hp, Functor.map_id, Functor.map_id, Category.id_comp, Iso.hom_inv_id])
      map_comp := fun {A B C} f g => (ι ⋙ K).map_injective (by
        rw [hp, Functor.map_comp, Functor.map_comp, hp, hp]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]) }
  refine ⟨T, Functor.ext (fun D => (hθ _ D rfl).1) fun D D' f => (ι ⋙ K).map_injective ?_,
    ⟨NatIso.ofComponents θ fun {A B} f => ?_⟩⟩
  · have e (D : 𝒮) : (θ (ι.obj D)).hom = (ι ⋙ K).map (eqToHom (hθ _ D rfl).1) := by
      rw [(hθ _ D rfl).2, eqToHom_refl]
      exact Category.comp_id _
    have e' : (θ (ι.obj D')).inv = (ι ⋙ K).map (eqToHom (hθ _ D' rfl).1.symm) := by
      rw [← cancel_epi (θ (ι.obj D')).hom, Iso.hom_inv_id, e, ← Functor.map_comp, eqToHom_trans,
        eqToHom_refl, Functor.map_id]
    refine (hp _).trans ?_
    rw [Functor.map_comp, Functor.map_comp, ← e, ← e']
    rfl
  · refine (congrArg (· ≫ (θ B).hom) (hp _)).trans ?_
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ComplementaryLemmas
