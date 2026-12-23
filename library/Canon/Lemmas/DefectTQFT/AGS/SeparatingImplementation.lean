import Canon.Lemmas.DefectTQFT.AGS.HandleImplementation
import Canon.Lemmas.DefectTQFT.AGS.SeparatingTwist

/-!
# The twists about separating curves are implemented

The loop around the first handles of a handle family is a multiplicative family that encloses
their loops and is apart from the others; its twist element implements the twist about it.

## Main results

* `DefectTQFT.exists_separatingFamily`: the loop around the first handles.
* `DefectTQFT.implements_twistSeparating`: the twist about it.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat
  _root_.AGS
open scoped commutatorElement

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {W : C}

/-- A loop apart from two linked loops is apart from the loop around them, on the left. -/
theorem exchange_commutatorFamily_left {θ : 𝟭 C ≅ 𝟭 C} (htw : IsTwist θ)
    {φ ψ χ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) φ ψ) (hχ : IsActionFamily χ)
    (h₁ : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) φ χ)
    (h₂ : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) ψ χ) :
    OperatorExchange (fun U V => 𝟙 (U ⊗ V)) (commutatorFamily θ hφ hψ) χ := by
  refine exchange_of_commute (isActionFamily_commutatorFamily htw hφ hψ h) hχ fun U V => ?_
  rw [show familyAut (isActionFamily_commutatorFamily htw hφ hψ h) V =
    commutatorOperator θ hφ hψ V from Iso.ext rfl]
  have a := commute_of_exchange hφ hχ h₁ U V
  have b := commute_of_exchange hψ hχ h₂ U V
  simp only [commutatorOperator, commutatorElement_def, inv_inv, Pi.mul_apply, Pi.inv_apply,
    Pi.pow_apply, map_mul, map_inv, map_pow]
  exact ((commute_innerStrand_strandTwist θ _).pow_left 2).inv_left.mul_left
    (((a.mul_left b.inv_left).mul_left a.inv_left).mul_left b)

/-- A loop apart from two linked loops is apart from the loop around them, on the right. -/
theorem exchange_commutatorFamily_right {θ : 𝟭 C ≅ 𝟭 C} (htw : IsTwist θ)
    {φ ψ χ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ) (hψ : IsActionFamily ψ)
    (h : OperatorExchange (fun U V => (β_ U V).hom ≫ (β_ V U).hom) φ ψ) (hχ : IsActionFamily χ)
    (h₁ : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) χ φ)
    (h₂ : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) χ ψ) :
    OperatorExchange (fun U V => 𝟙 (U ⊗ V)) χ (commutatorFamily θ hφ hψ) := by
  refine exchange_of_commute hχ (isActionFamily_commutatorFamily htw hφ hψ h) fun U V => ?_
  rw [show familyAut (isActionFamily_commutatorFamily htw hφ hψ h) U =
    commutatorOperator θ hφ hψ U from Iso.ext rfl]
  have a := commute_of_exchange hχ hφ h₁ U V
  have b := commute_of_exchange hχ hψ h₂ U V
  simp only [commutatorOperator, commutatorElement_def, inv_inv, Pi.mul_apply, Pi.inv_apply,
    Pi.pow_apply, map_mul, map_inv, map_pow]
  exact ((commute_outerStrand_strandTwist θ _).pow_right 2).inv_right.mul_right
    (((a.mul_right b.inv_right).mul_right a.inv_right).mul_right b)

variable {θ : 𝟭 C ≅ 𝟭 C} {F : CoendAlgebra C} {g : ℕ} {φ : ℕ → ∀ V : C, V ⊗ W ⟶ V ⊗ W}
  (hφ : IsHandleFamily F (fun V => θ.hom.app V ≫ θ.hom.app V) g φ)

include hφ in
/-- **The loop around the first `m` handles.** -/
theorem exists_separatingFamily (htw : IsTwist θ) {m : ℕ} (h : m ≤ g) :
    ∃ (χ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) (hχ : IsActionFamily χ),
      familyAut hχ = (strandTwist θ W ^ (2 * m))⁻¹ * handleLoopHom hφ (initialBoundary h) ∧
      (∀ i < 2 * m, IsEnclosed χ (φ i)) ∧
      ∀ i, 2 * m ≤ i → i < 2 * g → OperatorExchange (fun U V => 𝟙 (U ⊗ V)) χ (φ i) := by
  induction m with
  | zero =>
    have h₁ : IsActionFamily fun V : C => 𝟙 (V ⊗ W) :=
      ⟨fun f => by simp, fun U V => by simp, rfl⟩
    refine ⟨_, h₁, ?_, fun i hi => absurd hi (by omega), fun i _ _ U V => by simp⟩
    rw [initialBoundary_zero, map_one]
    exact funext fun V => Iso.ext (by simp [familyAut_hom]; rfl)
  | succ m ih =>
    obtain ⟨χ, hχ, hop, henc, hap⟩ := ih (Nat.le_of_succ_le h)
    have hA := hφ.action (2 * m) (by omega)
    have hB := hφ.action (2 * m + 1) (by omega)
    have hAB := exchange_sameHandle hφ ⟨m, h⟩
    have hc := isActionFamily_commutatorFamily htw hA hB hAB
    have hχc : OperatorExchange (fun U V => 𝟙 (U ⊗ V)) χ (commutatorFamily θ hA hB) :=
      exchange_commutatorFamily_right htw hA hB hAB hχ (hap _ le_rfl (by omega))
        (hap _ (by omega) (by omega))
    refine ⟨_, isActionFamily_productFamily hχ hc hχc, ?_, fun i hi => ?_, fun i hi hi' => ?_⟩
    · have hmul : familyAut (isActionFamily_productFamily hχ hc hχc) =
          familyAut hχ * commutatorOperator θ hA hB := funext fun V => Iso.ext rfl
      have hc₂ : ∀ v, Commute (strandTwist θ W ^ 2)⁻¹ (handleLoopHom hφ v) := fun v =>
        ((commute_strandTwist_loopHom θ _ v).pow_left 2).inv_left
      rw [hmul, hop, initialBoundary_succ, _root_.map_mul, commutatorOperator,
        commutatorElement_def, inv_inv]
      rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add, mul_inv_rev]
      rw [mul_assoc, ← mul_assoc (handleLoopHom hφ (initialBoundary _)), ← (hc₂ _).eq]
      simp only [_root_.map_mul, _root_.map_inv, handleLoopHom_of, mul_assoc]
    · by_cases hlt : i < 2 * m
      · exact (henc i hlt).productFamily_left (hφ.action i (by omega)) hχ hc hχc
          (exchange_commutatorFamily_right htw hA hB hAB (hφ.action i (by omega))
            (exchange_otherHandle hφ (by omega) (by omega) (by omega))
            (exchange_otherHandle hφ (by omega) (by omega) (by omega)))
      · rcases (show i = 2 * m ∨ i = 2 * m + 1 by omega) with rfl | rfl
        · exact (isEnclosed_commutatorFamily_first htw hA hB hAB).productFamily_right hA hχ hc hχc
            (hap _ le_rfl (by omega))
        · exact (isEnclosed_commutatorFamily_second htw hA hB hAB).productFamily_right hB hχ hc hχc
            (hap _ (by omega) (by omega))
    · exact operatorExchange_productFamily_right (hap i (by omega) hi')
        (exchange_commutatorFamily_left htw hA hB hAB (hφ.action i hi')
          (exchange_otherHandle hφ (by omega) (by omega) hi')
          (exchange_otherHandle hφ (by omega) (by omega) hi'))

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]

include hφ in
/-- **The twist about a separating curve** is implemented by the twist element of the loop around
the first handles. -/
theorem implements_twistSeparating (hθ : IsModular k θ) (hg : 1 ≤ g) {m : ℕ}
    (h : m ≤ g) {χ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hχ : IsActionFamily χ)
    (hop : familyAut hχ = (strandTwist θ W ^ (2 * m))⁻¹ * handleLoopHom hφ (initialBoundary h))
    (henc : ∀ i < 2 * m, IsEnclosed χ (φ i))
    (hap : ∀ i, 2 * m ≤ i → i < 2 * g → OperatorExchange (fun U V => 𝟙 (U ⊗ V)) χ (φ i)) :
    Implements (handleLoopHom hφ) (strandTwist θ W)
      (AGS.framingExponent (GluingPattern.puncturedTorus.rep g)) (operatorLift W)
      (twistSeparating h) (twistAut hθ F hχ) := by
  refine Implements.of_generators framingExponent_of
    (framingExponent_map_mul hg _ (twistSeparating_boundaryWord h))
    (commute_strandTwist_loopHom θ _) fun x => ?_
  rw [mul_inv_eq_iff_eq_mul, framingExponent_twistSeparating, neg_zero, zpow_zero, one_mul]
  by_cases hx : (x : ℕ) < 2 * m
  · have e : twistSeparating h (.of x) =
        initialBoundary h * .of x * (initialBoundary h)⁻¹ := by
      rcases exists_indexA_or_indexB x with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [(twistSeparating_apply h j).1, if_pos (by simp only at hx; omega)]
      · rw [(twistSeparating_apply h j).2, if_pos (by simp only at hx; omega)]
    rw [e, _root_.map_mul, _root_.map_mul, _root_.map_inv, handleLoopHom_of,
      twistAut_enclosed hθ F hχ (hφ.action x x.isLt) (henc x hx), hop]
    have hc : Commute (strandTwist θ W ^ (2 * m))⁻¹ (familyAut (hφ.action x x.isLt)) :=
      ((commute_strandTwist_familyAut θ _).pow_left _).inv_left
    have hc' : Commute (strandTwist θ W ^ (2 * m))⁻¹ (handleLoopHom hφ (initialBoundary h)) :=
      ((commute_strandTwist_loopHom θ _ _).pow_left _).inv_left
    generalize (strandTwist θ W ^ (2 * m))⁻¹ = z at hc hc'
    generalize handleLoopHom hφ (initialBoundary h) = R at hc' ⊢
    refine congrArg (· * _) ?_
    have hz := ((hc'.mul_right hc).mul_right hc'.inv_right).eq
    calc z * R * familyAut (hφ.action x x.isLt) * (z * R)⁻¹ =
          z * (R * familyAut (hφ.action x x.isLt) * R⁻¹) * z⁻¹ := by group
      _ = _ := by rw [hz, mul_inv_cancel_right]
  · have e : twistSeparating h (.of x) = .of x := by
      rcases exists_indexA_or_indexB x with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [(twistSeparating_apply h j).1, if_neg (by simp only at hx; omega)]
      · rw [(twistSeparating_apply h j).2, if_neg (by simp only at hx; omega)]
    rw [e, handleLoopHom_of]
    exact (twistAut_unlinked_first hθ F hχ _ (hap x (by omega) x.isLt)).eq

end DefectTQFT
