/-
The canonical structure of `C_A`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Twist

/-!
# The structure of `C_A` is the one of the bubble diagrams

The product over `A`, the bubble braiding, the duals with their caps and cups and the twist of
`C_A` form, through the forgetful functor, the canonical structure of a simple special orbifold
datum.

## Main results

* `FieldTheoryResults.Orbifold.unitComparison_laxForget`: the comparison of units is the identity.
* `FieldTheoryResults.Orbifold.pairProj_evaluationTwisted`: the second evaluation is the right cap.
* `FieldTheoryResults.Orbifold.coevaluationTwisted_fst`: the second coevaluation is the right cup.
* `FieldTheoryResults.Orbifold.isCanonicalStructure_orbifoldTwist`: the canonical structure.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Pivotal DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory laxForget

variable (D) in
/-- The comparison of `A` with the unit of `C_A` is the identity. -/
theorem unitComparison_laxForget : D.unitComparison laxForget = 𝟙 D.A := by
  change (ρ_ D.A).inv ≫ D.A ◁ η[D.A] ≫ μ[D.A] = 𝟙 D.A
  rw [MonObj.mul_one, Iso.inv_hom_id]

/-- The second evaluation of `C_A` is the right cap. -/
theorem pairProj_evaluationTwisted (X : D.CrossingObject) :
    pairProj X X.dualObject ≫ Subtype.val (evaluationTwisted (orbifoldTwist D) X) =
      X.capRight := by
  have h := (doubleDual_evaluation (orbifoldTwist D) X).symm
  rw [orbifoldTwist_comp_drinfeldMorphism] at h
  refine (congrArg (fun g => pairProj X X.dualObject ≫ Subtype.val g) h).trans ?_
  rw [comp_fst]
  erw [pairProj_whiskerRight_assoc, map_evaluation X.dualObject]
  exact doubleDual_capLeft X

/-- The second coevaluation of `C_A` of a simple datum is the right cup. -/
theorem coevaluationTwisted_fst [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)
    (X : D.CrossingObject) :
    Subtype.val (TensorCat.coevaluationTwisted (orbifoldTwist D) X) =
      X.cupRight ≫ pairProj X.dualObject X := by
  have h := twistedPairing_coevaluation (isRibbon_orbifoldTwist D hD) X
  rw [← TensorCat.coevaluation_comp_whiskerLeft_inv_of_hom_eq (orbifoldTwist D) (doubleDualIso X)
    (orbifoldTwist_comp_drinfeldMorphism X).symm] at h
  refine (congrArg Subtype.val h.symm).trans ?_
  change (X.dualObject.cupLeft ≫ pairProj X.dualObject X.dualObject.dualObject) ≫ _ = _
  rw [← cupLeft_doubleDual_inv X]
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (X.dualObject.cupLeft ≫ ·)
    (pairProj_whiskerLeft X.dualObject (doubleDualIso X).inv)

variable (D) in
/-- **The structure of `C_A` of a simple datum is canonical.** -/
theorem isCanonicalStructure_orbifoldTwist [IsAlgClosed k] [TensorCat.IsFusion k C]
    (hD : D.IsSimple) : D.IsCanonicalStructure (orbifoldTwist D) laxForget where
  isTensorOver X Y := pairObject_isTensorOver X Y
  tau_tensor X Y i := pairProj_tau X Y i
  tauBar_tensor X Y i := pairProj_tauBar X Y i
  unit := ⟨Iso.refl _, Category.comp_id _,
    (by simp only [Iso.refl_hom]; erw [MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id]; rfl),
    (by simp only [Iso.refl_hom]; erw [id_whiskerRight, Category.id_comp, Category.comp_id]; rfl),
    fun i => by
      simp only [Iso.refl_hom]
      erw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      rfl,
    fun i => by
      simp only [Iso.refl_hom]
      erw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      rfl⟩
  braiding X Y := map_braiding X Y
  duality X := by
    refine ⟨Iso.refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Iso.refl_hom, Iso.refl_inv]
    · exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    · exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    · rw [unitComparison_laxForget D]
      exact (map_evaluation X).trans ((congrArg (· ≫ X.capLeft ≫ 𝟙 D.A)
        (id_whiskerRight _ _)).trans ((Category.id_comp _).trans (Category.comp_id _))).symm
    · rw [unitComparison_laxForget D]
      exact ((Category.id_comp _).trans (map_coevaluation X)).trans
        (congrArg (X.cupLeft ≫ ·) ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
          (Category.id_comp _))).symm
    · rw [unitComparison_laxForget D]
      exact (pairProj_evaluationTwisted X).trans
        ((congrArg (· ≫ X.capRight ≫ 𝟙 D.A) (MonoidalCategory.whiskerLeft_id _ _)).trans
          ((Category.id_comp _).trans (Category.comp_id _))).symm
    · rw [unitComparison_laxForget D]
      exact ((Category.id_comp _).trans (coevaluationTwisted_fst hD X)).trans
        (congrArg (X.cupRight ≫ ·) ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
          (Category.id_comp _))).symm

end FieldTheoryResults.Orbifold

end
