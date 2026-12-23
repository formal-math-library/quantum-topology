/-
Conjugate cells and their readings by pseudofunctors.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Triangles

/-!
# Conjugate cells

Endomorphisms of two 1-morphisms which an isomorphism beside invertible 1-morphisms carries to one
another are distinct together, and are read alike by a pseudofunctor between invertible
1-morphisms.

## Main results

* `FusionFieldTheory.injective_of_conj`: cells conjugate to distinct ones are distinct.
* `FusionFieldTheory.exists_reading_of_conj`: **readings of conjugate cells.**
-/

open CategoryTheory CobordismLow
open CobordismLow.DimensionTwo.DualPart (IsInvertible)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

universe w v u w' v' u'

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' : B} {f : a ⟶ b} {f' : a' ⟶ b'}
  {D₀ : a ⟶ a'} {D₁ : b ⟶ b'} {κ : f ≫ D₁ ≅ D₀ ≫ f'} {ι : Type*} {α : ι → (f ⟶ f)}
  {β : ι → (f' ⟶ f')}

/-- Cells conjugate to distinct ones are distinct. -/
theorem injective_of_conj (hD₀ : IsInvertible D₀)
    (h : ∀ i, α i ▷ D₁ ≫ κ.hom = κ.hom ≫ D₀ ◁ β i) (hβ : Function.Injective β) :
    Function.Injective α := fun i j e ↦ by
  obtain ⟨Di, ⟨iη⟩, ⟨iε⟩⟩ := hD₀
  have := (Bicategory.precompEquivalenceOfIso iη iε b').isEquivalence_functor
  refine hβ ((Bicategory.precompEquivalenceOfIso iη iε b').functor.map_injective ?_)
  have h' := (h i).symm.trans (e ▸ h j)
  exact (cancel_epi κ.hom).1 h'

/-- Conjugate cells are read alike by a pseudofunctor between invertible 1-morphisms. -/
theorem exists_reading_of_conj {C : Type u'} [Bicategory.{w', v'} C] (Φ : B ⥤ᵖ C)
    (hD₀ : IsInvertible D₀) (hD₁ : IsInvertible D₁) {x y : C} {U : x ⟶ Φ.obj a'}
    {V : Φ.obj b' ⟶ y} (hU : IsInvertible U) (hV : IsInvertible V) {r : x ⟶ y}
    (m : U ≫ Φ.map f' ≫ V ≅ r) :
    ∃ (U' : x ⟶ Φ.obj a) (V' : Φ.obj b ⟶ y) (m' : U' ≫ Φ.map f ≫ V' ≅ r),
      IsInvertible U' ∧ IsInvertible V' ∧
        ∀ (α : f ⟶ f) (β : f' ⟶ f') (ρ : r ⟶ r), α ▷ D₁ ≫ κ.hom = κ.hom ≫ D₀ ◁ β →
          U ◁ Φ.map₂ β ▷ V ≫ m.hom = m.hom ≫ ρ → U' ◁ Φ.map₂ α ▷ V' ≫ m'.hom = m'.hom ≫ ρ := by
  obtain ⟨Di, ⟨iη⟩, ⟨iε⟩⟩ := hD₀
  let j : Di ≫ f ≫ D₁ ≅ f' := Bicategory.whiskerLeftIso Di κ ≪≫ (α_ Di D₀ f').symm ≪≫
    Bicategory.whiskerRightIso iε f' ≪≫ λ_ f'
  have hj : ∀ (α : f ⟶ f) (β : f' ⟶ f'), α ▷ D₁ ≫ κ.hom = κ.hom ≫ D₀ ◁ β →
      Di ◁ (α ▷ D₁) ≫ j.hom = j.hom ≫ β := fun α β h ↦ by
    simp only [j, Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Iso.symm_hom, Category.assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, h, Bicategory.whiskerLeft_comp_assoc,
      Bicategory.associator_inv_naturality_right_assoc, Bicategory.whisker_exchange_assoc,
      Bicategory.leftUnitor_naturality]
  let k : Φ.map Di ≫ Φ.map f ≫ Φ.map D₁ ≅ Φ.map f' :=
    Bicategory.whiskerLeftIso _ (Φ.mapComp f D₁).symm ≪≫ (Φ.mapComp Di (f ≫ D₁)).symm ≪≫
      Φ.map₂Iso j
  have hk : ∀ (α : f ⟶ f) (β : f' ⟶ f'), α ▷ D₁ ≫ κ.hom = κ.hom ≫ D₀ ◁ β →
      Φ.map Di ◁ (Φ.map₂ α ▷ Φ.map D₁) ≫ k.hom = k.hom ≫ Φ.map₂ β := fun α β h ↦ by
    simp only [k, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom, Category.assoc, ← PrelaxFunctor.map₂_comp, ← hj α β h]
    simp
  have hΦ : IsInvertible (Φ.map D₁) := BicatCoslice.isInvertible_map Φ hD₁
  have hΦi : IsInvertible (Φ.map Di) :=
    BicatCoslice.isInvertible_map Φ ⟨D₀, ⟨iε.symm⟩, ⟨iη.symm⟩⟩
  let c := Bicategory.whiskerLeftIso (U ≫ Φ.map Di) (α_ (Φ.map f) (Φ.map D₁) V).symm ≪≫
    α_ U (Φ.map Di) ((Φ.map f ≫ Φ.map D₁) ≫ V) ≪≫
    Bicategory.whiskerLeftIso U ((α_ (Φ.map Di) (Φ.map f ≫ Φ.map D₁) V).symm ≪≫
      Bicategory.whiskerRightIso k V)
  refine ⟨U ≫ Φ.map Di, Φ.map D₁ ≫ V, c ≪≫ m, hU.comp hΦi, hΦ.comp hV,
    fun α β ρ h hρ ↦ ?_⟩
  have hc : (U ≫ Φ.map Di) ◁ (Φ.map₂ α ▷ (Φ.map D₁ ≫ V)) ≫ c.hom =
      c.hom ≫ U ◁ (Φ.map₂ β ▷ V) := by
    simp only [c, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Category.assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, Bicategory.associator_inv_naturality_left,
      Bicategory.whiskerLeft_comp_assoc, Bicategory.associator_naturality_right_assoc,
      ← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp,
      Bicategory.associator_inv_naturality_middle_assoc, ← Bicategory.comp_whiskerRight, hk α β h,
      Bicategory.comp_whiskerRight]
    simp only [Bicategory.whiskerLeft_comp, Category.assoc]
  rw [Iso.trans_hom, ← Category.assoc, hc, Category.assoc, hρ, Category.assoc]

end FusionFieldTheory
