/-
The commutator of `E_i` with a polynomial in the `F_j` of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.CommutatorDer

/-!
# The commutator of `E_i` with the negative part: Kashiwara's `e'_i` and `e''_i`

In the quantum group `U_q(𝔤)` over `ℚ(q)`, for every noncommutative polynomial `P` in the
generators `F_j`,

`E_i P - P E_i = (K_i e''_i (P) - K_i⁻¹ e'_i (P)) / (q_i - q_i⁻¹)`,

where `e'_i = LusztigFree.der C i` is the twisted derivation with `e'_i (F_j) = δ_ij` and
`e'_i (F_j x) = δ_ij x + q ^ (-i·j) F_j e'_i (x)`, and `e''_i` is its conjugate by the bar
involution (`QuantumGroup.Uq.E_mul_lift_F_sub`).  This is the identity by which Kashiwara
introduces the two derivations.
-/

open FreeAlgebra

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- `F_j K_μ = q ^ (pairing j μ) K_μ F_j` over `ℚ(q)`. -/
theorem F_mul_K_ratFunc (μ : Λ) (j : I) :
    F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R j *
        K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R μ =
      ((RatFunc.X : RatFunc ℚ) ^ R.pairing j μ) •
        (K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R μ *
          F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R j) := by
  rw [K_mul_F, smul_smul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    ← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, one_smul]

/-- The commutator of `E_i` with a polynomial `P` in the `F_j`:
`E_i P - P E_i = (K_i e''_i (P) - K_i⁻¹ e'_i (P)) / (q_i - q_i⁻¹)`, where `e'_i` is the twisted
derivation `LusztigFree.der C i` and `e''_i = bar ∘ e'_i ∘ bar`. -/
theorem E_mul_lift_F_sub (i : I) (P : FreeAlgebra (RatFunc ℚ) I) :
    E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i *
          FreeAlgebra.lift (RatFunc ℚ)
            (F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) P -
        FreeAlgebra.lift (RatFunc ℚ)
            (F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) P *
          E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        (K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (R.root i) *
            FreeAlgebra.lift (RatFunc ℚ)
              (F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
              (LusztigFree.bar (LusztigFree.der C i (LusztigFree.bar P))) -
          K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (-R.root i) *
            FreeAlgebra.lift (RatFunc ℚ)
              (F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)
              (LusztigFree.der C i P)) := by
  classical
  have hb : ∀ x : FreeAlgebra (RatFunc ℚ) I,
      LusztigFree.bar (LusztigFree.der C i (LusztigFree.bar x)) = LusztigFree.derBar C i x :=
    fun x => (LusztigFree.derBar_apply C i x).symm
  rw [hb]
  induction P using LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil =>
      rw [LusztigFree.word_nil, LusztigFree.derBar_one, LusztigFree.der_one, map_one, map_zero,
        mul_one, one_mul, sub_self, mul_zero, mul_zero, sub_self, smul_zero]
    | cons j w ih =>
      have hE : E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i *
            F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R j -
          F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R j *
            E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i =
          if j = i then
            ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
              (K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (R.root i) -
                K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R
                  (-R.root i))
          else 0 := by
        by_cases hj : j = i
        · subst hj
          rw [if_pos rfl, E_mul_F_sub, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
            Units.val_pow_eq_pow_val, Units.val_mk0]
        · rw [if_neg hj, E_mul_F_comm (Ne.symm hj), sub_self]
      have hsplit :
          ∀ a f l : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R,
            a * (f * l) - f * l * a = (a * f - f * a) * l + f * (a * l - l * a) := fun a f l => by
        noncomm_ring
      rw [LusztigFree.derBar_word_cons, LusztigFree.word_cons, map_mul, lift_ι_apply, hsplit, ih,
        hE, LusztigFree.der_ι_mul, map_add, map_add,
        map_smul, map_smul, map_mul, map_mul, lift_ι_apply, mul_smul_comm, mul_sub, ← mul_assoc,
        ← mul_assoc, F_mul_K_ratFunc, F_mul_K_ratFunc, R.pairing_root, map_neg, R.pairing_root]
      have hp : (C.d i : ℤ) * C.cartan i j = C.pairing i j := rfl
      rw [hp]
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, if_pos rfl]
        simp only [smul_mul_assoc, mul_smul_comm, mul_add, smul_sub, sub_mul, mul_assoc, smul_add]
        abel
      · rw [if_neg hj, if_neg hj, zero_mul, map_zero, zero_add, zero_add, zero_add]
        simp only [smul_mul_assoc, mul_smul_comm, smul_sub, mul_assoc]
  | hadd x y hx hy =>
    rw [map_add, mul_add, add_mul, add_sub_add_comm, hx, hy, ← smul_add]
    congr 1
    simp only [map_add, mul_add]
    abel
  | hsmul a x hx =>
    rw [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, hx, smul_comm]
    congr 1
    simp only [map_smul, mul_smul_comm, smul_sub]

end Uq

end QuantumGroup
