/-
The twist of `C_A` is a ribbon structure.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pivotal
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Fusion
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.Nonzero
import Canon.Lemmas.TensorCat.RibbonOfSpherical
import Canon.Lemmas.TensorCat.SimpleEndScalar
import Canon.Lemmas.TensorCat.TwistPivotalTrace

/-!
# The twist of `C_A` is a ribbon structure

The trace for the twist of `C_A` is the loop of the caps and cups, hence for a simple datum
`tr (f ω²) / tr ψ⁴`.  The weight of a dual is the dual of the weight, so the dimensions of an
object and of its dual agree, and the twist is ribbon.

## Main results

* `FieldTheoryResults.Orbifold.smul_ribbonTrace_psi_eq`: the trace formula for the twist of `C_A`.
* `FieldTheoryResults.Orbifold.weightSq_dualObject`: the weight of a dual.
* `FieldTheoryResults.Orbifold.isRibbon_orbifoldTwist`: the twist is ribbon.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Pivotal DefectTQFT
  SpecialOrbifoldDatum SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

/-- The weight of a dual is the dual of the weight. -/
theorem weightSq_dualObject (X : D.CrossingObject) :
    X.dualObject.weightSq = rightAdjointMate X.weightSq := by
  unfold weightSq
  rw [comp_rightAdjointMate, rightAdjointMate_actRightBy D.isRibbon, rightAdjointMate_actLeftBy]
  rfl

variable [IsIdempotentComplete C]

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

/-- The trace for the twist of `C_A` is the loop of the cup and the cap. -/
theorem ribbonTrace_orbifoldTwist_fst (X : D.CrossingObject) (f : X ⟶ X) :
    Subtype.val (TensorCat.ribbonTrace (orbifoldTwist D) f) =
      X.cupLeft ≫ f.1 ▷ (X.Xᘁ : C) ≫ X.capRight := by
  have h : TensorCat.ribbonTrace (orbifoldTwist D) f =
      η_ X (Xᘁ : D.CrossingObject) ≫ (f ≫ (doubleDualIso X).hom) ▷ (Xᘁ : D.CrossingObject) ≫
        ε_ (Xᘁ : D.CrossingObject) ((Xᘁ : D.CrossingObject)ᘁ : D.CrossingObject) := by
    rw [← orbifoldTwist_comp_drinfeldMorphism X]
    rfl
  refine (congrArg Subtype.val h).trans ?_
  change (X.cupLeft ≫ pairProj X X.dualObject) ≫ _ = _
  refine (Category.assoc _ _ _).trans (congrArg (X.cupLeft ≫ ·) ?_)
  rw [comp_fst]
  erw [pairProj_whiskerRight_assoc, map_evaluation X.dualObject]
  rw [comp_fst, comp_whiskerRight]
  exact (Category.assoc _ _ _).trans
    (congrArg (f.1 ▷ (X.Xᘁ : C) ≫ ·) (doubleDual_capLeft X))

/-- The trace formula: the trace for the twist of `C_A` times the trace of `ψ⁴` is the trace in
`C` with the weight. -/
theorem smul_ribbonTrace_psi_eq (hD : D.IsSimple) {X : D.CrossingObject} (f : X ⟶ X) :
    TensorCat.endScalar k (TensorCat.ribbonTrace (orbifoldTwist D) f) •
        TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) =
      TensorCat.ribbonTrace θ (f.1 ≫ X.weightSq) := by
  refine smul_ribbonTrace_psi ?_
  rw [← ribbonTrace_orbifoldTwist_fst X f]
  exact congrArg Subtype.val
    (TensorCat.endScalar_smul_id_eq hD.bijective_algebraMap_unitObject _).symm

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- The dimension of a dual is the dimension of the object. -/
theorem ribbonDim_orbifoldTwist_dual (hD : D.IsSimple) (X : D.CrossingObject) :
    TensorCat.ribbonDim (orbifoldTwist D) (Xᘁ : D.CrossingObject) =
      TensorCat.ribbonDim (orbifoldTwist D) X := by
  have hb := hD.bijective_algebraMap_unitObject
  refine TensorCat.endScalar_injective hb (smul_left_injective k hD.ribbonTrace_psi_ne_zero ?_)
  simp only [TensorCat.ribbonDim]
  rw [smul_ribbonTrace_psi_eq hD, smul_ribbonTrace_psi_eq hD, id_fst, id_fst, Category.id_comp,
    Category.id_comp]
  exact (congrArg (TensorCat.ribbonTrace θ) (weightSq_dualObject X)).trans
    (TensorCat.ribbonTrace_rightMate D.isRibbon X.X (X.Xᘁ : C) X.weightSq)

variable (D) in
/-- The twist of `C_A` of a simple datum is a ribbon structure. -/
theorem isRibbon_orbifoldTwist (hD : D.IsSimple) : TensorCat.IsRibbon (orbifoldTwist D) := by
  have := isFusion_crossingObject D hD
  refine (isTwist_orbifoldTwist D).isRibbon_of_leftTrace_id_eq k
    (TensorCat.simple_end_scalar_of_isAlgClosed k) fun X _ => ?_
  rw [← @Pivotal.rightTrace_rightMate _ _ _ X (Xᘁ : D.CrossingObject) _
    (TensorCat.twistedPairing (orbifoldTwist D) X) (𝟙 X),
    ← (isTwist_orbifoldTwist D).ribbonTrace_eq_rightTrace_dual X (Xᘁ : D.CrossingObject)]
  refine Eq.trans ?_ (ribbonDim_orbifoldTwist_dual hD X)
  exact congrArg (TensorCat.ribbonTrace (orbifoldTwist D)) rightAdjointMate_id

end FieldTheoryResults.Orbifold

end
