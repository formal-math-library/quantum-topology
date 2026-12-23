import Canon.CategoryTheory.Monoidal.TensorCategory.Component
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

universe v u

namespace CategoryTheory.MonoidalCategory.ComponentWidth

open _root_.CategoryTheory.Limits

section RecoversSource

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- For a primitive idempotent `p` of `End(𝟙)`, the component
`1_p` is the direct summand of `𝟙` cut out by `p`: the inclusion followed by the projection is the
identity of `1_p`, and the projection followed by the inclusion is `p`.
Catalogue: qt-con-1-i-the-components-of-the-unit-object-from-primitive-idempot. -/
theorem unitComponent_isSummand {p : End (𝟙_ C)} (hp : IsPrimitiveIdempotentElem p) :
    image.ι (p : 𝟙_ C ⟶ 𝟙_ C) ≫ factorThruImage (p : 𝟙_ C ⟶ 𝟙_ C) =
        𝟙 (unitComponent (p : 𝟙_ C ⟶ 𝟙_ C)) ∧
      factorThruImage (p : 𝟙_ C ⟶ 𝟙_ C) ≫ image.ι (p : 𝟙_ C ⟶ 𝟙_ C) = p := by
  have hpp : (p : 𝟙_ C ⟶ 𝟙_ C) ≫ p = p := hp.isIdempotentElem.eq
  refine ⟨?_, image.fac _⟩
  rw [← cancel_mono (image.ι (p : 𝟙_ C ⟶ 𝟙_ C)), Category.assoc, image.fac, Category.id_comp,
    ← cancel_epi (factorThruImage (p : 𝟙_ C ⟶ 𝟙_ C)), image.fac_assoc, image.fac, hpp]

end RecoversSource

section Probe

/-- Probe outside the printed clause and regime: in `ℚ`-vector spaces the endomorphism `2` of the
unit is not idempotent, and its component `1_2` is isomorphic to the unit.
Catalogue: qt-con-1-i-the-components-of-the-unit-object-from-primitive-idempot. -/
theorem unitComponent_two_smul_rat :
    ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ≫ ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ≠
        (2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ∧
      Nonempty (unitComponent ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) ≅ 𝟙_ (ModuleCat.{0} ℚ)) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrArg (fun f => f.hom (1 : ℚ)) h
    simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply] at h1
    norm_num at h1
  · have : Mono ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) :=
      (ModuleCat.mono_iff_injective _).2 fun x y h => by
        simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply,
          LinearMap.id_apply] at h
        exact smul_right_injective _ (two_ne_zero : (2 : ℚ) ≠ 0) h
    exact ⟨imageMonoIsoSource _⟩

/-- Probe outside the printed clause and regime: in `ℚ`-vector spaces, for the non-idempotent
endomorphism `2` of the unit, every object lies in the component subcategory `C_{2,2}`.
Catalogue: qt-def-component-subcategories-of-a-multiring-category. -/
theorem componentSubcategory_two_smul_rat (X : ModuleCat.{0} ℚ) :
    componentSubcategory ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)))
      ((2 : ℚ) • 𝟙 (𝟙_ (ModuleCat.{0} ℚ))) X := by
  obtain ⟨i⟩ := unitComponent_two_smul_rat.2
  exact ⟨X, ⟨whiskerRightIso (whiskerRightIso i X ≪≫ λ_ X) _ ≪≫ whiskerLeftIso X i ≪≫ ρ_ X⟩⟩

end Probe

end CategoryTheory.MonoidalCategory.ComponentWidth
