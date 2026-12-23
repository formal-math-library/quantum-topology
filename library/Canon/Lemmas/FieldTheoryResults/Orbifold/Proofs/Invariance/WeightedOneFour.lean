/-
Weighted balls of the pattern `{1, 4}`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.LegSlides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.OneFour
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.StrandSlides
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.OneFourReversed

/-!
# Weighted balls of the pattern `{1, 4}`

The identity of the pattern with one colour is kept when a map is put on one of its six outer
lines, and `α` and `ᾱ` with `ψ²` on the inner edge satisfy it.

## Main results

* `FieldTheoryResults.Orbifold.hasWeightedBall_oneFour`: the balls.
-/

open Function Finset
open CategoryTheory MonoidalCategory DefectTQFT TensorCat

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) (hθ : TensorCat.IsRibbon θ)

/-- The power of an edge of a bare coupon of a system. -/
theorem datumCoupon_leg (p : Bool) (f : Fin 4) (a : Fin 3) (n : ℕ) :
    datumCoupon D p (edgeExponent (edgeStart f a) (edgeEnd f a) n) =
      insertOnLeg D (couponSign p) f.rev (regionWeight D (![0, 2, 1] a) ^ n : End D.T)
        (if p then D.alphaBar else D.alpha) := by
  have h := datumCoupon_add_leg D p f a 0 n
  rwa [zero_add, datumCoupon_zero] at h

/-- The square of the weight of the left region. -/
theorem regionWeight_zero_sq : (regionWeight D 0 ^ 2 : End D.T) = D.weightLeft := by
  rw [pow_two]; rfl

set_option maxHeartbeats 1000000 in
/-- **Weighted balls of the pattern `{1, 4}`.** -/
theorem hasWeightedBall_oneFour (σ : Bool) : HasWeightedBall D hθ σ {1, 4} := by
  classical
  cases σ
  · refine hasWeightedBall_of_slide D
      (fun g => (α_ D.T D.T D.T).inv ≫ g 2 ▷ D.T ≫ (α_ _ _ _).hom ≫ D.T ◁ g 0 ≫
          (α_ _ _ _).inv ≫ g 3 ▷ D.T ≫ (α_ _ _ _).hom =
        D.T ◁ g 4 ≫ (α_ _ _ _).inv ≫ g 1 ▷ D.T ≫ (α_ _ _ _).hom ≫ D.T ◁ (β_ D.T D.T).inv)
      (fun g hg => hasColouredBall_oneFour hθ g (by rw [one_smul]; exact hg)) ?_ (by decide)
      (Pi.single 2 (edgeExponent 1 3 2)) (by decide) (by unfold IsBalanced; decide) ?_
    · intro g e l hl x hx h
      fin_cases l <;> simp at hl <;> fin_cases x <;> simp at hx
      all_goals
        simp (decide := true) [slidCoupons, insertOnLeg,
          -comp_whiskerRight, -MonoidalCategory.whiskerRight_tensor,
          -MonoidalCategory.tensor_whiskerLeft, -whiskerLeft_comp]
      all_goals
        first
          | (simp only [layer_pre_fst_assoc, layer_pre_snd_assoc,
              MonoidalCategory.whiskerLeft_comp, Category.assoc, ← layer_third_assoc,
              ← layer_first_assoc, e]; done)
          | simp only [layer_post_fst, layer_post_fst_assoc, layer_post_snd,
              layer_post_snd_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
              layer_third, layer_third_assoc, layer_first, layer_braiding_inv_left,
              layer_braiding_inv_right, reassoc_of% e]
    · simp only [show cellPositive false {1, 4} 2 = false from rfl,
        show cellPositive false {1, 4} 0 = false from rfl,
        show cellPositive false {1, 4} 3 = true from rfl,
        show cellPositive false {1, 4} 4 = true from rfl,
        show cellPositive false {1, 4} 1 = false from rfl]
      rw [Pi.single_eq_same, show edgeExponent 1 3 2 =
          edgeExponent (edgeStart 0 (0 : Fin 3)) (edgeEnd 0 (0 : Fin 3)) 2 from rfl,
        datumCoupon_leg]
      simpa [insertOnLeg, legTop, legPos, couponSign, datumCoupon_zero, regionWeight_zero_sq]
        using alpha_oneFour_reversed D
  · refine hasWeightedBall_of_slide D
      (fun g => (α_ D.T D.T D.T).inv ≫ g 3 ▷ D.T ≫ (α_ _ _ _).hom ≫ D.T ◁ g 0 ≫
          (α_ _ _ _).inv ≫ g 2 ▷ D.T ≫ (α_ _ _ _).hom =
        D.T ◁ (β_ D.T D.T).hom ≫ (α_ _ _ _).inv ≫ g 1 ▷ D.T ≫ (α_ _ _ _).hom ≫ D.T ◁ g 4)
      (fun g hg => hasColouredBall_oneFour_opposite hθ g (by rw [one_smul]; exact hg)) ?_
      (by decide) (Pi.single 2 (edgeExponent 1 3 2)) (by decide) (by unfold IsBalanced; decide) ?_
    · intro g e l hl x hx h
      fin_cases l <;> simp at hl <;> fin_cases x <;> simp at hx
      all_goals
        simp (decide := true) [slidCoupons, insertOnLeg,
          -comp_whiskerRight, -MonoidalCategory.whiskerRight_tensor,
          -MonoidalCategory.tensor_whiskerLeft, -whiskerLeft_comp]
      all_goals
        first
          | (simp only [layer_pre_fst_assoc, layer_pre_snd_assoc,
              MonoidalCategory.whiskerLeft_comp, Category.assoc, ← layer_third_assoc,
              ← layer_first_assoc, ← layer_braiding_left_assoc, ← layer_braiding_right_assoc,
              e]; done)
          | simp only [layer_post_fst, layer_post_fst_assoc, layer_post_snd,
              MonoidalCategory.whiskerLeft_comp, Category.assoc, layer_third, layer_first,
              reassoc_of% e]
    · simp only [show cellPositive true {1, 4} 2 = true from rfl,
        show cellPositive true {1, 4} 0 = true from rfl,
        show cellPositive true {1, 4} 3 = false from rfl,
        show cellPositive true {1, 4} 4 = false from rfl,
        show cellPositive true {1, 4} 1 = true from rfl]
      rw [Pi.single_eq_same, show edgeExponent 1 3 2 =
          edgeExponent (edgeStart 0 (0 : Fin 3)) (edgeEnd 0 (0 : Fin 3)) 2 from rfl,
        datumCoupon_leg]
      simpa [insertOnLeg, legTop, legPos, couponSign, datumCoupon_zero, regionWeight_zero_sq]
        using alpha_oneFour_reversed_opposite D

end FieldTheoryResults.Orbifold

end
