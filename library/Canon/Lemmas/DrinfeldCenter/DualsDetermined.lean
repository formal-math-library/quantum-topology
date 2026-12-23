import Canon.Lemmas.Center.InductionCoend
import Canon.TensorCat.DrinfeldCenter.InducedPivotal

/-!
# The duals and the pivotal structure of the Drinfeld centre are determined

## Main results

* `TensorCat.DrinfeldCenter.mk_eq_rightDual_iff`, `TensorCat.DrinfeldCenter.mk_eq_leftDual_iff`:
  the duals of the centre are the duals of `C` with the only half-braidings that the evaluations
  respect.
* `TensorCat.DrinfeldCenter.halfBraiding_rightDual_rightDual`: the half-braiding of a dual as the
  dual of a half-braiding.
* `TensorCat.DrinfeldCenter.eq_inducedPivotal_iff`: the pivotal structure of the centre.
-/

open CategoryTheory MonoidalCategory ExactPairing

universe v u

namespace TensorCat

namespace DrinfeldCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- **The right dual in the centre.**  The right dual of an object of the centre is the right dual
of the underlying object with the only half-braiding for which the evaluation is a morphism of the
centre. -/
theorem mk_eq_rightDual_iff (X : DrinfeldCenter C) (b : HalfBraiding ((forget C).obj X)ᘁ) :
    mk _ b = (Xᘁ : DrinfeldCenter C) ↔
      ∃ f : mk _ b ⊗ X ⟶ 𝟙_ (DrinfeldCenter C),
        (forget C).map f = ε_ ((forget C).obj X) ((forget C).obj X)ᘁ := by
  refine ⟨fun h => ?_, fun ⟨f, hf⟩ => ?_⟩
  · obtain rfl : b = Sigma.snd (Xᘁ : DrinfeldCenter C) := eq_of_heq (Sigma.ext_iff.1 h).2
    exact ⟨ε_ X Xᘁ, rfl⟩
  · let g : mk _ b ⟶ (Xᘁ : DrinfeldCenter C) := (ρ_ _).inv ≫ mk _ b ◁ η_ X Xᘁ ≫
      (α_ (mk _ b) X Xᘁ).inv ≫ f ▷ Xᘁ ≫ (λ_ _).hom
    have hg : (forget C).map g = 𝟙 ((forget C).obj X)ᘁ := by
      simp only [g, Functor.map_comp, forget_map_rightUnitor_inv, forget_map_whiskerLeft,
        forget_map_associator_inv, forget_map_whiskerRight, hf, forget_map_leftUnitor_hom]
      have h := congrArg ((ρ_ (((forget C).obj X)ᘁ : C)).inv ≫ · ≫
        (λ_ (((forget C).obj X)ᘁ : C)).hom)
        (coevaluation_evaluation ((forget C).obj X) ((forget C).obj X)ᘁ)
      simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc] at h
      exact h
    refine congrArg (mk _) (CenterInduction.halfBraiding_ext
      (b' := Sigma.snd (Xᘁ : DrinfeldCenter C)) fun U => ?_)
    have h := halfBraiding_comm g U
    rw [hg] at h
    exact ((Category.comp_id _).symm.trans (congrArg ((b.β U).hom ≫ ·)
      (whiskerLeft_id U (((forget C).obj X)ᘁ : C)).symm)).trans (h.symm.trans
        ((congrArg (· ≫ (halfBraiding (Xᘁ : DrinfeldCenter C) U).hom)
          (id_whiskerRight (((forget C).obj X)ᘁ : C) U)).trans (Category.id_comp _)))

/-- **The left dual in the centre.**  The left dual of an object of the centre is the left dual of
the underlying object with the only half-braiding for which the evaluation is a morphism of the
centre. -/
theorem mk_eq_leftDual_iff (X : DrinfeldCenter C) (b : HalfBraiding (ᘁ((forget C).obj X) : C)) :
    mk _ b = (ᘁX : DrinfeldCenter C) ↔
      ∃ f : X ⊗ mk _ b ⟶ 𝟙_ (DrinfeldCenter C),
        (forget C).map f = ε_ (ᘁ((forget C).obj X) : C) ((forget C).obj X) := by
  refine ⟨fun h => ?_, fun ⟨f, hf⟩ => ?_⟩
  · obtain rfl : b = Sigma.snd (ᘁX : DrinfeldCenter C) := eq_of_heq (Sigma.ext_iff.1 h).2
    exact ⟨ε_ (ᘁX) X, rfl⟩
  · let g : mk _ b ⟶ (ᘁX : DrinfeldCenter C) := (λ_ _).inv ≫ η_ (ᘁX) X ▷ mk _ b ≫
      (α_ (ᘁX) X (mk _ b)).hom ≫ (ᘁX : DrinfeldCenter C) ◁ f ≫ (ρ_ _).hom
    have hg : (forget C).map g = 𝟙 (ᘁ((forget C).obj X) : C) := by
      simp only [g, Functor.map_comp, forget_map_leftUnitor_inv, forget_map_whiskerRight,
        forget_map_associator_hom, forget_map_whiskerLeft, hf, forget_map_rightUnitor_hom]
      have h := congrArg ((λ_ (ᘁ((forget C).obj X) : C)).inv ≫ · ≫
        (ρ_ (ᘁ((forget C).obj X) : C)).hom)
        (evaluation_coevaluation (ᘁ((forget C).obj X) : C) ((forget C).obj X))
      simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc] at h
      exact h
    refine congrArg (mk _) (CenterInduction.halfBraiding_ext
      (b' := Sigma.snd (ᘁX : DrinfeldCenter C)) fun U => ?_)
    have h := halfBraiding_comm g U
    rw [hg] at h
    exact ((Category.comp_id _).symm.trans (congrArg ((b.β U).hom ≫ ·)
      (whiskerLeft_id U (ᘁ((forget C).obj X) : C)).symm)).trans (h.symm.trans
        ((congrArg (· ≫ (halfBraiding (ᘁX : DrinfeldCenter C) U).hom)
          (id_whiskerRight (ᘁ((forget C).obj X) : C) U)).trans (Category.id_comp _)))

/-- **The half-braiding of a dual is the dual of a half-braiding**: that of the dual of `X` at the
dual of `U` is the dual of the half-braiding of `X` at `U`. -/
theorem halfBraiding_rightDual_rightDual (X : DrinfeldCenter C) (U : C) :
    (halfBraiding (Xᘁ : DrinfeldCenter C) (Uᘁ : C)).hom =
      (rightDualTensorIso U ((forget C).obj X)).inv ≫ (halfBraiding X U).homᘁ ≫
        (rightDualTensorIso ((forget C).obj X) U).hom := by
  rw [rightAdjointMate_comp_rightDualTensorIso_hom, Iso.inv_hom_id_assoc]
  exact (HalfBraiding.rightMate_tensor (X := (forget C).obj X) (Sigma.snd X)
    (((forget C).obj X)ᘁ : C) U (Uᘁ : C)).symm

/-- **The pivotal structure of the centre** is the only one whose isomorphisms are those of `C`. -/
theorem eq_inducedPivotal_iff [PivotalCategoryB C] (P : PivotalCategoryB (DrinfeldCenter C)) :
    P = inducedPivotal C ↔ ∀ X : DrinfeldCenter C, (forget C).map (P.pivotalIso X).hom =
      (PivotalCategoryB.pivotalIso ((forget C).obj X)).hom := by
  refine ⟨fun h X => by rw [h]; rfl, fun h => ?_⟩
  obtain ⟨p, _, _⟩ := P
  obtain rfl : p = (inducedPivotal C).pivotalIso := funext fun X => Iso.ext (hom_ext (h X))
  rfl

end DrinfeldCenter

end TensorCat
