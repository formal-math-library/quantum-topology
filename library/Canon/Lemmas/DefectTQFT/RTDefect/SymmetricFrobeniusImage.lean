import Canon.Lemmas.Frobenius.OpenClosed.FunctorImage
import Canon.Lemmas.TensorCat.FRS.PairingCurry
import Canon.TensorCat.SymmetricFrobenius
import Canon.TensorCat.TwistPivotal

/-!
# Images of Δ-separable symmetric Frobenius algebras

For the pivotal structure of a twist a form is symmetric when its pairing is unchanged by the
twist on the first factor followed by the braiding.  So a braided functor that carries one twist
to another carries Δ-separable symmetric Frobenius algebras to such algebras.

## Main results

* `TensorCat.isDeltaSeparableSymmetric_iff_pairing`: symmetry as an equation between pairings.
* `TensorCat.IsDeltaSeparableSymmetric.image`: the image under a functor that keeps twists.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped CategoryTheory.Obj

universe v v' u u'

namespace TensorCat

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- For the pivotal structure of a twist, the second map of a form to the dual is the map of its
pairing preceded by the inverse braiding and the inverse twist. -/
theorem pairingMapPivotal_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) (A : C) [MonObj A]
    (f : A ⟶ 𝟙_ C) :
    letI := twistPivotal θ h
    pairingMapPivotal A f =
      pairingCurry A ((β_ A A).inv ≫ θ.inv.app A ▷ A ≫ μ[A] ≫ f) := by
  let _ := twistPivotal θ h
  have hc : coevaluationPivotal A =
      η_ A (Aᘁ : C) ≫ (β_ (Aᘁ : C) A).inv ≫ (Aᘁ : C) ◁ θ.inv.app A := by
    refine (coevaluation_comp_whiskerLeft_inv_of_hom_eq θ
      (PivotalCategoryB.pivotalIso A) rfl).trans ?_
    exact (@Pivotal.twistedSwap_coevaluation _ _ _ _ _ _
      (RightRigidCategory.rightDual A).exact (θ.app A)).trans (Category.assoc _ _ _)
  rw [pairingMapPivotal, hc]
  exact (@pairingCurry_braiding C _ _ _ (reverseBraiding C) A (θ.inv.app A) (μ[A] ≫ f)).symm

/-- A Frobenius object is Δ-separable symmetric for the pivotal structure of a twist exactly when
`Δ ≫ μ` is the identity and its pairing is unchanged by the twist on the first factor followed by
the braiding. -/
theorem isDeltaSeparableSymmetric_iff_pairing {θ : 𝟭 C ≅ 𝟭 C} (h : IsTwist θ) (A : C)
    [FrobeniusObj A] :
    (letI := twistPivotal θ h; IsDeltaSeparableSymmetric A) ↔
      Δ[A] ≫ μ[A] = 𝟙 A ∧
        θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A] := by
  let _ := twistPivotal θ h
  have key : pairingMapRight A ε[A] = pairingMapPivotal A ε[A] ↔
      θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A] := by
    rw [pairingMapPivotal_twistPivotal h]
    change pairingCurry A (μ[A] ≫ ε[A]) = _ ↔ _
    rw [(pairingCurry_injective A).eq_iff, ← cancel_epi (θ.hom.app A ▷ A ≫ (β_ A A).hom)]
    simp [← comp_whiskerRight_assoc]
  exact ⟨fun H => ⟨H.comul_mul, key.1 H.symmetric⟩, fun H => ⟨H.1, key.2 H.2⟩⟩

end Pairing

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj

open Functor.LaxMonoidal in
/-- A braided functor that carries a twist to a twist carries Δ-separable symmetric Frobenius
algebras to such algebras. -/
theorem IsDeltaSeparableSymmetric.image {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 C ≅ 𝟭 C}
    {θ' : 𝟭 D ≅ 𝟭 D} (h : IsTwist θ) (h' : IsTwist θ') (F : C ⥤ D) [F.Braided]
    (hF : ∀ X, F.map (θ.hom.app X) = θ'.hom.app (F.obj X)) {A : C} [FrobeniusObj A]
    (hA : letI := twistPivotal θ h; IsDeltaSeparableSymmetric A) :
    letI := twistPivotal θ' h'
    IsDeltaSeparableSymmetric (F.obj A) := by
  obtain ⟨h₁, h₂⟩ := (isDeltaSeparableSymmetric_iff_pairing h A).1 hA
  refine (isDeltaSeparableSymmetric_iff_pairing h' (F.obj A)).2 ⟨?_, ?_⟩
  · simp only [Functor.obj.Δ_def, Functor.obj.μ_def, Category.assoc,
      Functor.Monoidal.δ_μ_assoc, ← F.map_comp, h₁, F.map_id]
  · simp only [Functor.obj.μ_def, Functor.obj.ε_def, Category.assoc, ← hF A]
    have e : F.map (θ.hom.app A) ▷ F.obj A ≫ Functor.LaxMonoidal.μ F A A =
        Functor.LaxMonoidal.μ F A A ≫ F.map (θ.hom.app A ▷ A) := μ_natural_left F _ A
    rw [← Functor.LaxBraided.braided_assoc, reassoc_of% e, ← F.map_comp_assoc,
      ← F.map_comp_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc]
    simp only [Category.assoc, h₂]

end TensorCat
