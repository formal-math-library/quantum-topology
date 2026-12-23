/-
The sphere with four incoming circles.
-/
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsComm
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The sphere with four incoming circles

Two pairs of pants followed by the cylinder with both circles incoming make the sphere with four
incoming circles. As the pair of pants makes the circle a commutative monoid, exchanging two
neighbouring ones of the four circles does not change it.

## Main results

* `BordismB.braiding_left_comp_fourIncoming`, `BordismB.tensorμ_comp_fourIncoming`,
  `BordismB.braiding_right_comp_fourIncoming`: the three exchanges.
-/

noncomputable section

open scoped Manifold ContDiff

namespace BordismB

open CategoryTheory MonoidalCategory ClosedOrientedManifold

variable {m : ℕ}

/-- The exchange of the two middle ones of four manifolds. -/
def sumExchange (M N P Q : ClosedOrientedManifold m) :
    ((M.sum N).sum (P.sum Q)).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ ((M.sum P).sum (N.sum Q)).carrier :=
  (sumAssoc M N (P.sum Q)).trans ((sumCongr (Diffeomorph.refl (𝓡 m) M.carrier ∞)
    ((sumAssoc N P Q).symm.trans ((sumCongr (sumComm N P)
      (Diffeomorph.refl (𝓡 m) Q.carrier ∞)).trans (sumAssoc P N Q)))).trans
        (sumAssoc M P (N.sum Q)).symm)

/-- The exchange of the two middle ones of four manifolds preserves orientation. -/
theorem preserves_sumExchange (M N P Q : ClosedOrientedManifold m) :
    ((M.sum N).sum (P.sum Q)).orientation.Preserves ((M.sum P).sum (N.sum Q)).orientation
      (sumExchange M N P Q) :=
  preserves_trans (preserves_sumAssoc M N (P.sum Q)) (preserves_trans
    (preserves_sumCongr (preserves_refl M) (preserves_trans (preserves_sumAssoc_symm N P Q)
      (preserves_trans (preserves_sumCongr (preserves_sumComm N P) (preserves_refl Q))
        (preserves_sumAssoc P N Q)))) (preserves_sumAssoc_symm M P (N.sum Q)))

/-- The exchange as a morphism. -/
theorem ofDiffeo_sumExchange (M N P Q : ClosedOrientedManifold m) :
    Hom.ofDiffeo (sumExchange M N P Q) (preserves_sumExchange M N P Q) = tensorμ M N P Q := by
  have h : tensorμ M N P Q = (α_ M N (P ⊗ Q)).hom ≫
      (M ◁ ((α_ N P Q).inv ≫ ((β_ N P).hom ▷ Q) ≫ (α_ P N Q).hom)) ≫ (α_ M P (N ⊗ Q)).inv := by
    simp [tensorμ]
  rw [h]
  refine ((congrArg₂ Hom.comp rfl ((congrArg₂ Hom.comp ((congrArg₂ Hom.tensor rfl
    ((congrArg₂ Hom.comp rfl ((congrArg₂ Hom.comp
      (Hom.ofDiffeo_tensor_ofDiffeo _ _ _ (preserves_refl Q)) rfl).trans
        (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _))).trans (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _))).trans
          (Hom.ofDiffeo_tensor_ofDiffeo _ (preserves_refl M) _ _)) rfl).trans
            (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _))).trans (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)).symm

/-- The pair of pants makes the circle a monoid. -/
abbrev circleMonoid : MonObj circle where
  one := Hom.mk disc
  mul := Hom.mk pants
  one_mul := mk_disc_whiskerRight_comp_mk_pants
  mul_one := whiskerLeft_mk_disc_comp_mk_pants
  mul_assoc := mk_pants_whiskerRight_comp_mk_pants

/-- The sphere with four incoming circles: two pairs of pants followed by the cylinder with both
circles incoming. -/
def fourIncoming :
    ((circle.sum circle).sum (circle.sum circle)) ⟶ ClosedOrientedManifold.empty 1 :=
  Hom.tensor (Hom.mk pants) (Hom.mk pants) ≫ Hom.mk pants ≫ Hom.mk cap

/-- Exchanging the first two of four circles does not change the sphere with four holes. -/
theorem braiding_left_comp_fourIncoming :
    Hom.ofDiffeo
      (sumCongr (sumComm circle circle) (Diffeomorph.refl (𝓡 1) (circle.sum circle).carrier ∞))
      (preserves_sumCongr (preserves_sumComm circle circle) (preserves_refl (circle.sum circle))) ≫
        fourIncoming = fourIncoming := by
  have h : ((β_ circle circle).hom ▷ (circle ⊗ circle)) ≫
      ((Hom.mk pants : circle ⊗ circle ⟶ circle) ⊗ₘ (Hom.mk pants : circle ⊗ circle ⟶ circle)) =
        (Hom.mk pants : circle ⊗ circle ⟶ circle) ⊗ₘ (Hom.mk pants : circle ⊗ circle ⟶ circle) := by
    rw [tensorHom_def, ← comp_whiskerRight_assoc, braiding_hom_comp_mk_pants]
  rw [← Hom.ofDiffeo_tensor_ofDiffeo (sumComm circle circle) (preserves_sumComm circle circle)
    (Diffeomorph.refl (𝓡 1) (circle.sum circle).carrier ∞) (preserves_refl (circle.sum circle))]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Hom.mk pants ≫ Hom.mk cap) h)

/-- Exchanging the two middle ones of four circles does not change the sphere with four holes. -/
theorem tensorμ_comp_fourIncoming :
    Hom.ofDiffeo (sumExchange circle circle circle circle)
      (preserves_sumExchange circle circle circle circle) ≫ fourIncoming = fourIncoming := by
  let _ := circleMonoid
  have : IsCommMonObj circle := ⟨braiding_hom_comp_mk_pants⟩
  rw [ofDiffeo_sumExchange]
  exact MonObj.mul_mul_mul_comm_assoc circle (Hom.mk cap)

/-- Exchanging the last two of four circles does not change the sphere with four holes. -/
theorem braiding_right_comp_fourIncoming :
    Hom.ofDiffeo
      (sumCongr (Diffeomorph.refl (𝓡 1) (circle.sum circle).carrier ∞) (sumComm circle circle))
      (preserves_sumCongr (preserves_refl (circle.sum circle)) (preserves_sumComm circle circle)) ≫
        fourIncoming = fourIncoming := by
  have h : ((circle ⊗ circle) ◁ (β_ circle circle).hom) ≫
      ((Hom.mk pants : circle ⊗ circle ⟶ circle) ⊗ₘ (Hom.mk pants : circle ⊗ circle ⟶ circle)) =
        (Hom.mk pants : circle ⊗ circle ⟶ circle) ⊗ₘ (Hom.mk pants : circle ⊗ circle ⟶ circle) := by
    rw [tensorHom_def', ← whiskerLeft_comp_assoc, braiding_hom_comp_mk_pants]
  rw [← Hom.ofDiffeo_tensor_ofDiffeo (Diffeomorph.refl (𝓡 1) (circle.sum circle).carrier ∞)
    (preserves_refl (circle.sum circle)) (sumComm circle circle) (preserves_sumComm circle circle)]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Hom.mk pants ≫ Hom.mk cap) h)

end BordismB

end
