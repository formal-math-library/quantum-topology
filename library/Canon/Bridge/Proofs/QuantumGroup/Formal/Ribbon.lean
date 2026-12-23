/-
The balanced element and the ribbon element of `U_√h` in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Clasp
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Conjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.RibbonInverse

/-!
# The ribbon element of `U_√h` in the two parts of the library

The balanced element `K_(-2ρ)` of this library is the one of the other part of the library, and the formulas
`∑ S(R₁) g R₂` and `∑ R₂ g R₁` give the other part of the library's ribbon element and its inverse: the
antipode fixes the ribbon element and reverses the second formula to a sandwich by `R⁻¹`.

## Main statements

* `Bridge.UhFormal.single_balanced`: the balanced element.
* `Bridge.UhFormal.single_ribbonElement`: the ribbon element.
* `Bridge.UhFormal.single_ribbonInverse`: its inverse.
* `Bridge.UhFormal.single_twistElement`: both.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I} {w : List I} (h : IsStandardData C.toOther (scaling k C) w)

variable (k C w) in
omit [DecidableEq I] in
/-- The first power of the balanced element is `K` at minus the sum of the roots of the word. -/
theorem rootBalanced_one :
    rootBalanced C.toOther (scaling k C) w 1 = rootLeg C.toOther.a (scaling k C) 0
      (K C.toOther.a (scaling k C) (-∑ r : Fin w.length, C.toOther.wordRoot w r)) := by
  rw [rootBalanced, K, balancedSeries]
  refine congrArg _ (congrArg _ (congrArg (expSeries (k := k)) ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.sum_apply]

include h

/-- The balanced element `g = K_(-2ρ)`. -/
theorem single_balanced (hC : C.IsFiniteType) :
    single k C (QuantumGroup.UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho) : U k C) =
      rootBalanced C.toOther (scaling k C) w 1 := by
  rw [single_rootK, rootBalanced_one, h.sum_wordRoot, C.twoRho_toOther hC]

omit [DecidableEq I] h in
/-- The powers `g` and `g⁻¹` are inverse. -/
theorem rootBalanced_neg_mul :
    rootBalanced C.toOther (scaling k C) w (-1) * rootBalanced C.toOther (scaling k C) w 1 = 1 := by
  simpa using rootBalanced_mul_neg (D := C.toOther) (d := scaling k C) (w := w) (-1)

/-- The antipode of the balanced element is its inverse. -/
theorem rootAntipode_rootBalanced :
    rootAntipode h (rootBalanced C.toOther (scaling k C) w 1) =
      rootBalanced C.toOther (scaling k C) w (-1) := by
  have e : rootAntipode h (rootBalanced C.toOther (scaling k C) w 1) *
      rootBalanced C.toOther (scaling k C) w 1 = 1 := by
    rw [rootBalanced_one, rootAntipode_rootLeg, IsStandardData.antipode, antipodeHom_K, neg_neg,
      ← map_mul, K_mul_K, add_neg_cancel,
      K_zero_eq_one, map_one]
  have e' := rootBalanced_mul_neg (D := C.toOther) (d := scaling k C) (w := w) (1 : ℤ)
  calc _ = rootAntipode h (rootBalanced C.toOther (scaling k C) w 1) *
        (rootBalanced C.toOther (scaling k C) w 1 *
          rootBalanced C.toOther (scaling k C) w (-1)) := by rw [e', mul_one]
    _ = _ := by rw [← mul_assoc, e, one_mul]

/-- The square of the antipode. -/
theorem rootAntipode_twice (x : Power k C 1) :
    rootAntipode h (rootAntipode h x) = rootBalanced C.toOther (scaling k C) w 1 * x *
      rootBalanced C.toOther (scaling k C) w (-1) :=
  rootAntipode_rootAntipode h x

/-- The antipode is injective. -/
theorem rootAntipode_injective : Function.Injective (rootAntipode h) := fun x y hxy => by
  have e := congrArg (fun z => rootBalanced C.toOther (scaling k C) w (-1) *
    rootAntipode h z * rootBalanced C.toOther (scaling k C) w 1) hxy
  simp only [rootAntipode_twice h] at e
  simp only [← mul_assoc, rootBalanced_neg_mul, one_mul] at e
  simpa only [mul_assoc, rootBalanced_neg_mul, mul_one] using e

/-- The formula `∑ S(R₁) g R₂`, for any two-tensor. -/
theorem single_ribbonMap (g : U k C) (hg : single k C g = rootBalanced C.toOther (scaling k C) w 1)
    (z : Hadic.completedTensor k (U k C) (U k C)) :
    single k C (Hadic.ribbonFormula k
        (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k)) z g) =
      sandwichLeg h (0 : Fin 1) (rootAntipodeBoth h (square k C z)) 1 *
        rootBalanced C.toOther (scaling k C) w 1 := by
  refine LinearMap.congr_fun (Hadic.completedTensor_linearMap_ext k
    (g₁ := (single k C).toLinearMap ∘ₗ Hadic.completionLinearLift k
      (TensorProduct.lift ((LinearMap.mul k⟦X⟧ (U k C)).compl₁₂
        (LinearMap.mulRight k⟦X⟧ g ∘ₗ QuantumGroup.UhB.antipode k C (UhSqrt.parameter k))
        LinearMap.id)))
    (g₂ := LinearMap.mulRight k⟦X⟧ (rootBalanced C.toOther (scaling k C) w 1) ∘ₗ
      (sandwichLeg h (0 : Fin 1)).toLinearMap.flip 1 ∘ₗ rootAntipodeBoth h ∘ₗ
        (square k C).toLinearMap) fun a b => ?_) z
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.flip_apply,
    AlgHom.toLinearMap_apply, LinearMap.mulRight_apply, Hadic.completionLinearLift_lift_tmul,
    square_tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.id_apply]
  rw [← placeLeg_single, ← placeLeg_single, rootAntipodeBoth_pair, sandwichLeg_pair,
    rootPlace_singleLeg_zero, rootPlace_singleLeg_zero, one_mul, rootAntipode_twice h,
    map_mul, map_mul, hg, single_antipode h]
  simp only [mul_assoc, rootBalanced_neg_mul, mul_one]

/-- The antipode fixes the ribbon element. -/
theorem rootAntipode_ribbonUnit :
    rootAntipode h (ribbonUnit h : Power k C 1) = ribbonUnit h := by
  have hg := rootBalanced_neg_mul (k := k) (C := C) (w := w)
  have e1 : (ribbonUnit h : Power k C 1) = sandwichLeg h (0 : Fin 1)
      (rootAntipodeBoth h (rootRMatrix h : Power k C 2)) 1 *
        rootBalanced C.toOther (scaling k C) w 1 := by
    rw [rootAntipodeBoth_rootRMatrix, h.sandwichLeg_rMatrix_one, mul_assoc, hg, mul_one]
  conv_lhs => rw [e1]
  conv_rhs => rw [← h.sandwichLeg_flipRMatrix_balanced]
  change _ = sandwichLeg h (0 : Fin 1) (rootPlace C.toOther.a (scaling k C)
    (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) (rootRMatrix h : Power k C 2)) _
  conv_rhs => rw [← rootAntipodeBoth_rootRMatrix h]
  refine LinearMap.congr_fun (linearMap_ext_pair
    (F := rootAntipode h ∘ₗ LinearMap.mulRight k⟦X⟧ (rootBalanced C.toOther (scaling k C) w 1)
      ∘ₗ (sandwichLeg h (0 : Fin 1)).toLinearMap.flip 1 ∘ₗ rootAntipodeBoth h)
    (G := (sandwichLeg h (0 : Fin 1)).toLinearMap.flip
        (rootBalanced C.toOther (scaling k C) w (-1)) ∘ₗ
      (rootPlace C.toOther.a (scaling k C)
        (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap ∘ₗ rootAntipodeBoth h)
    fun x y => ?_) (rootRMatrix h : Power k C 2)
  have hswap : ∀ a b : Power k C 1,
      rootPlace C.toOther.a (scaling k C) (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
          (rootPlace C.toOther.a (scaling k C) (singleLeg 0) a *
            rootPlace C.toOther.a (scaling k C) (singleLeg 1) b) =
        rootPlace C.toOther.a (scaling k C) (singleLeg 0) b *
          rootPlace C.toOther.a (scaling k C) (singleLeg 1) a := fun a b => by
    rw [map_mul, rootPlace_rootPlace, rootPlace_rootPlace]
    exact (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply, rootAntipodeBoth_pair, hswap, sandwichLeg_pair,
    rootPlace_singleLeg_zero, one_mul, rootAntipode_mul, rootAntipode_rootBalanced h]
  rw [rootAntipode_twice h (rootAntipode h y)]
  simp only [← mul_assoc, hg, one_mul]

omit [Fintype I] [DecidableEq I] [CharZero k] h in
/-- The formula `∑ R₂ g R₁` on a pure tensor. -/
theorem ribbonInverse_tmul (g a b : U k C) :
    Hadic.ribbonInverse k (Hadic.tmul k a b) g = b * g * a := by
  rw [Hadic.ribbonInverse, Hadic.completionLinearLift_lift_tmul]
  simp

/-- The antipode of the formula `∑ R₂ g R₁` at the antipode in the second factor. -/
theorem rootAntipode_single_ribbonInverse (g : U k C)
    (hg : single k C g = rootBalanced C.toOther (scaling k C) w 1) (W : Power k C 2) :
    rootAntipode h (single k C (Hadic.ribbonInverse k
        ((square k C).symm (rootAntipodeSecond h W)) g)) =
      sandwichLeg h (0 : Fin 1) (rootAntipodeBoth h W)
        (rootBalanced C.toOther (scaling k C) w (-1)) := by
  refine LinearMap.congr_fun (linearMap_ext_pair
    (F := rootAntipode h ∘ₗ (single k C).toLinearMap ∘ₗ Hadic.completionLinearLift k
      (TensorProduct.lift ((LinearMap.mul k⟦X⟧ (U k C)).flip.compl₁₂ LinearMap.id
        (LinearMap.mulRight k⟦X⟧ g))) ∘ₗ (square k C).symm.toLinearMap ∘ₗ rootAntipodeSecond h)
    (G := (sandwichLeg h (0 : Fin 1)).toLinearMap.flip
      (rootBalanced C.toOther (scaling k C) w (-1)) ∘ₗ rootAntipodeBoth h) fun x y => ?_) W
  have e : (square k C).symm (rootPlace C.toOther.a (scaling k C) (singleLeg 0) x *
      rootPlace C.toOther.a (scaling k C) (singleLeg 1) (rootAntipode h y)) =
      Hadic.tmul k ((single k C).symm x) ((single k C).symm (rootAntipode h y)) := by
    refine (square k C).injective ?_
    rw [AlgEquiv.apply_symm_apply, square_tmul, legHom_single_symm, legHom_single_symm]
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, rootAntipodeSecond_pair, e,
    LinearMap.flip_apply, AlgHom.toLinearMap_apply, rootAntipodeBoth_pair, sandwichLeg_pair,
    rootPlace_singleLeg_zero]
  change rootAntipode h (single k C (Hadic.ribbonInverse k (Hadic.tmul k _ _) g)) = _
  rw [ribbonInverse_tmul, map_mul (single k C), map_mul (single k C), AlgEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply, hg, rootAntipode_mul, rootAntipode_mul,
    rootAntipode_rootBalanced h]

/-- The ribbon element of `U_√h`. -/
theorem single_ribbonElement (hC : C.IsFiniteType) :
    single k C (Hadic.ribbonFormula k (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k))
        (QuantumGroup.UhB.rMatrixOp k C (UhSqrt.parameter k) hC w)
        (QuantumGroup.UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho) : U k C)) =
      ribbonUnit h := by
  rw [single_ribbonMap h _ (single_balanced h hC), square_rMatrixOp hC h,
    rootAntipodeBoth_rootRMatrix, h.sandwichLeg_rMatrix_one, mul_assoc, rootBalanced_neg_mul,
    mul_one]

/-- The inverse of the ribbon element of `U_√h`. -/
theorem single_ribbonInverse (hC : C.IsFiniteType) :
    single k C (Hadic.ribbonInverse k
        (QuantumGroup.UhB.rMatrixOp k C (UhSqrt.parameter k) hC w)
        (QuantumGroup.UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho) : U k C)) =
      (↑(ribbonUnit h)⁻¹ : Power k C 1) := by
  refine rootAntipode_injective h ?_
  have hS : rootAntipode h (↑(ribbonUnit h)⁻¹ : Power k C 1) = ↑(ribbonUnit h)⁻¹ := by
    have e := rootAntipode_mul h (ribbonUnit h : Power k C 1) ↑(ribbonUnit h)⁻¹
    rw [Units.mul_inv, rootAntipode_one, rootAntipode_ribbonUnit h] at e
    exact Units.eq_inv_of_mul_eq_one_right e.symm
  have hR : QuantumGroup.UhB.rMatrixOp k C (UhSqrt.parameter k) hC w =
      (square k C).symm (rootAntipodeSecond h (↑(rootRMatrix h)⁻¹ : Power k C 2)) := by
    rw [h.antipodeRight_rootRMatrix_inv, ← square_rMatrixOp hC h, AlgEquiv.symm_apply_apply]
  rw [hS, hR, rootAntipode_single_ribbonInverse h _ (single_balanced h hC),
    rootAntipodeBoth_inv h (rootAntipodeBoth_rootRMatrix h), ← h.ribbonUnit_inv_eq_sandwichLeg]

/-- The twist elements of `U_√h`. -/
theorem single_twistElement (hC : C.IsFiniteType) (ε : ℤˣ) :
    single k C (Hadic.twistElement k (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k))
        (QuantumGroup.UhB.rMatrixOp k C (UhSqrt.parameter k) hC w)
        (QuantumGroup.UhB.rootK k C (UhSqrt.parameter k) (-C.twoRho) : U k C) ε) =
      if ε = 1 then (ribbonUnit h : Power k C 1) else ↑(ribbonUnit h)⁻¹ := by
  rw [Hadic.twistElement]
  split_ifs
  · exact single_ribbonElement h hC
  · exact single_ribbonInverse h hC

end Bridge.UhFormal
