import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.ClassicalLanglands.Connection.LiftedField
import Canon.Lemmas.ClassicalLanglands.Picard.Descent.ZariskiFunctions

/-!
# Functions on a product with an abelian variety

Let `A` be proper over a field with only constant functions and with a rational point. For every
scheme `T` the functions on the preimage of an open `V` of `T` in `A × T` are those on `V`. So the
lift of a vector field of `A` kills them.

## Main results

* `ClassicalLanglands.bijective_app_snd_of_point`: functions on the preimage of an open.
* `ClassicalLanglands.IsLiftedField.apply_preimage_snd`: the lifts kill them.
* `AlgebraicGeometry.IsAbelianVariety.bijective_app_snd`: the case of an abelian variety.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry Limits

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A T : Over (Spec (CommRingCat.of k))} [IsProper A.hom]

/-- Functions on the preimage of an open `V` of `T` in `A × T` are those on `V`, when `A` is
proper with only constant functions and a rational point. -/
theorem bijective_app_snd_of_point (hA : Function.Bijective A.hom.appTop)
    (e : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) (V : T.left.Opens) :
    Function.Bijective ((CartesianMonoidalCategory.snd A T).left.app V) := by
  let σ : T ⟶ A ⊗ T := CartesianMonoidalCategory.lift (toUnit T ≫ e) (𝟙 T)
  have hσ : σ.left ≫ (CartesianMonoidalCategory.snd A T).left = 𝟙 T.left := by
    rw [← Over.comp_left]
    exact congrArg CommaMorphism.left (lift_snd (toUnit T ≫ e) (𝟙 T))
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  refine ⟨fun a b hab => ?_, surjective_app_snd
    (show IsPullback (CartesianMonoidalCategory.fst A T).left
      (CartesianMonoidalCategory.snd A T).left A.hom T.hom from IsPullback.of_hasPullback _ _)
    hA σ.left hσ V⟩
  have hV : V ≤ σ.left ⁻¹ᵁ ((CartesianMonoidalCategory.snd A T).left ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, hσ]
    exact le_rfl
  have h1 : (CartesianMonoidalCategory.snd A T).left.app V ≫
      σ.left.appLE ((CartesianMonoidalCategory.snd A T).left ⁻¹ᵁ V) V hV = 𝟙 _ := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [hσ]
    exact (Category.id_comp _).trans (T.left.presheaf.map_id _)
  have h2 := congr(σ.left.appLE ((CartesianMonoidalCategory.snd A T).left ⁻¹ᵁ V) V hV $hab)
  rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h1] at h2

/-- A lifted vector field kills the functions on the preimage of an open of `T`. -/
theorem IsLiftedField.apply_preimage_snd (hA : Function.Bijective A.hom.appTop)
    (e : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) {P : vectorFields A ⊤}
    {Q : vectorFields (A ⊗ T) ⊤} (hQ : IsLiftedField P Q) (V : T.left.Opens)
    (r : Γ((A ⊗ T).left, (CartesianMonoidalCategory.snd A T).left ⁻¹ᵁ V)) :
    globalDerivation Q _ r = 0 := by
  obtain ⟨c, rfl⟩ := (bijective_app_snd_of_point hA e V).2 r
  rw [Scheme.Hom.app_eq_appLE]
  exact hQ.snd (W := V) le_rfl c

end ClassicalLanglands

namespace AlgebraicGeometry.IsAbelianVariety

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (CommRingCat.of k))) [GrpObj A]
  [IsAbelianVariety A]

/-- Functions on the preimage of an open `V` of `T` in `A × T` are those on `V`, for an abelian
variety `A`. -/
theorem bijective_app_snd (T : Over (Spec (CommRingCat.of k))) (V : T.left.Opens) :
    Function.Bijective ((CartesianMonoidalCategory.snd A T).left.app V) :=
  ClassicalLanglands.bijective_app_snd_of_point (bijective_appTop A) η[A] V

end AlgebraicGeometry.IsAbelianVariety

end
