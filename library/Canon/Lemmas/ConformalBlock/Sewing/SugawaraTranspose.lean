/-
The Sugawara operators of the contragredient.
-/
import Canon.Lemmas.ConformalBlock.Sewing.Element
import Canon.Lemmas.ConformalBlock.Sugawara.Virasoro

/-!
# The Sugawara operators of the contragredient

The Sugawara operator `L n` of the contragredient is the transpose of `L (-n)`; in particular the
energy of the two factors of a sewing element is the same.

## Main results

* `LieAlgebra.Currents.Grading.sugawaraSum_contragredient`.
* `LieAlgebra.Currents.Grading.sugawara_contragredient`.
* `LieAlgebra.Currents.Grading.sugawara_sewing`.
-/

open Module Finset TensorProduct

noncomputable section

namespace LieAlgebra.Currents.Grading

variable {k g M : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] [AddCommGroup M]
  [Module k M] {κ : LinearMap.BilinForm k g} {ℓ : k} {J : Currents κ ℓ M} (G : J.Grading)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (hκ : κ.Nondegenerate) (b : Basis ι k g)
  (hs : κ.IsSymm)

omit [CharZero k] in
include hs in
/-- The normally ordered products of the contragredient are transposes. -/
theorem orderedPair_contragredient (n p : ℤ) (φ : G.boundedDual) (w : M) :
    (G.contragredient.orderedPair hκ b n p φ : Module.Dual k M) w =
      (φ : Module.Dual k M) (J.orderedPair hκ b (-n) (p - n) w) := by
  have h1 : (G.contragredient.pairMode hκ b p (n - p) φ : Module.Dual k M) w =
      (φ : Module.Dual k M) (J.pairMode hκ b (p - n) (-p) w) := by
    have hsym := LinearMap.BilinForm.sum_apply_dualBasis_comm hκ hs b (J.mulModes (p - n) (-p))
    simp only [mulModes, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at hsym
    rw [show J.pairMode hκ b (p - n) (-p) = _ from hsym]
    simp only [pairMode, LinearMap.sum_apply, Module.End.mul_apply, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (G.dualMode p (b i) (G.dualMode (n - p) (κ.dualBasis hκ b i) φ) : Module.Dual k M) w = _
    rw [dualMode_apply, dualMode_apply, neg_neg, neg_sub]
  have hc : orderConstant ι ℓ n p = orderConstant ι ℓ (-n) (p - n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [orderConstant, hn]
  change (G.contragredient.pairMode hκ b p (n - p) φ : Module.Dual k M) w -
    orderConstant ι ℓ n p • (φ : Module.Dual k M) w = _
  rw [h1, hc, orderedPair, show -n - (p - n) = -p by ring]
  simp

/-- **The unnormalised Sugawara operator of the contragredient is a transpose.** -/
theorem sugawaraSum_contragredient (n : ℤ) (φ : G.boundedDual) (w : M) :
    (G.contragredient.sugawaraSum hκ b hs n φ : Module.Dual k M) w =
      (φ : Module.Dual k M) (J.sugawaraSum hκ b hs (-n) w) := by
  obtain ⟨N₁, hN₁, hφ⟩ := G.contragredient.exists_bound φ
  obtain ⟨N₂, hN₂, hw⟩ := J.exists_bound w
  set a := -(|n| + N₁ + N₂)
  set c := |n| + N₁ + N₂
  have := le_abs_self n
  have := neg_abs_le n
  have := abs_nonneg n
  rw [G.contragredient.sugawaraSum_apply_eq_sum hκ b hs n hN₁ hφ (a := a + n) (c := c + n)
      (by omega) (by omega),
    J.sugawaraSum_apply_eq_sum hκ b hs (-n) hN₂ hw (a := a) (c := c) (by omega) (by omega)]
  simp only [Submodule.coe_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_nbij' (fun p => p - n) (fun q => q + n) ?_ ?_ (fun p _ => by ring)
    (fun p _ => by ring) fun p _ => G.orderedPair_contragredient hκ b hs n p φ w
  · intro p hp
    simp only [mem_Icc] at hp ⊢
    omega
  · intro p hp
    simp only [mem_Icc] at hp ⊢
    omega

/-- **The Sugawara operator `L n` of the contragredient is the transpose of `L (-n)`.** -/
theorem sugawara_contragredient (h : k) (n : ℤ) (φ : G.boundedDual) (w : M) :
    (G.contragredient.sugawara hκ b hs h n φ : Module.Dual k M) w =
      (φ : Module.Dual k M) (J.sugawara hκ b hs h (-n) w) := by
  simp only [sugawara, LinearMap.smul_apply, Submodule.coe_smul, map_smul,
    sugawaraSum_contragredient]

/-- **The energy of the two factors of a sewing element agrees**: for any tensor whose
endomorphism commutes with `L 0`. -/
theorem sugawara_sewing (h : k) {z : M ⊗[k] G.boundedDual}
    (hz : J.sugawara hκ b hs h 0 * G.tensorHom z = G.tensorHom z * J.sugawara hκ b hs h 0) :
    (J.sugawara hκ b hs h 0).rTensor G.boundedDual z =
      (G.contragredient.sugawara hκ b hs h 0).lTensor M z := by
  refine G.tensorHom_injective ?_
  rw [tensorHom_rTensor, hz]
  clear hz
  induction z with
  | zero => simp
  | tmul m φ =>
    refine LinearMap.ext fun w => ?_
    simp [tensorHom_tmul, Module.End.mul_apply, sugawara_contragredient]
  | add a b ha hb => simp only [map_add, ← ha, ← hb, add_mul]

end LieAlgebra.Currents.Grading
