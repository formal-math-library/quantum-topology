/-
Cartan factors, crossings and ribbon elements in the small quantum group.
-/
import Canon.Bridge.Proofs.HenningsSmall.SmallWeights
import Canon.Bridge.Proofs.HenningsSmall.TruncKink
import Canon.Bridge.Proofs.HenningsSmall.RibbonShift
import Canon.Models.QuantumSl2.SmallRibbon
import Canon.Lemmas.Hopf.RibbonMap
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RMatrix
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RibbonQuotient

/-!
# Crossings and curls of `u_ζ(sl₂)` from the truncated quantum group

The weight idempotents under the coproduct and the antipode, the Drinfeld element of a lifted
two-tensor followed by a Cartan factor, and the four elements of crossings and curls of
`u_ζ(sl₂)` as images of lifts followed by Cartan factors.

## Main results

* `UqSl2.drinfeldElement_map_mul_weightPair`: the Drinfeld element of a lift with a Cartan factor.
* `QuantumGroup.SmallSlTwo.rMatrix_eq_thetaNeg`, `QuantumGroup.SmallSlTwo.rMatrix_mul_comm`.
* `QuantumGroup.SmallSlTwo.ribbonElement_mul_ofQuotient_ribbonV`: the second ribbon element is the
  inverse of the first.
-/

noncomputable section

open TensorProduct HenningsSmall

universe u

namespace UqSl2

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]

/-- `K⁻ⁱ π_h = q^(-ih) π_h`. -/
theorem Kinv_pow_mul_weightIdem (hq : (q : k) ^ ℓ = 1) (i : ℕ) (h : ZMod ℓ) :
    toSmall q ℓ (gen .Kinv) ^ i * weightIdem q h =
      rootExp q (-((i : ZMod ℓ) * h)) • weightIdem q h := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, Kinv_mul_weightIdem hq, smul_smul,
      ← rootExp_add hq]
    congr 2
    push_cast
    ring

variable [IsSmallRoot q ℓ]

/-- The coproduct of a weight idempotent. -/
theorem comul_weightIdem (hζ : IsPrimitiveRoot (q : k) ℓ) (g : ZMod ℓ) :
    Coalgebra.comul (R := k) (weightIdem q g : SmallU q ℓ) =
      ∑ h, weightIdem q h ⊗ₜ[k] weightIdem q (g - h) := by
  have hK : ∀ n : ℕ, Coalgebra.comul (R := k) ((toSmall q ℓ (gen .K)) ^ n) =
      ((toSmall q ℓ (gen .K)) ^ n) ⊗ₜ[k] ((toSmall q ℓ (gen .K)) ^ n) := fun n => by
    rw [Bialgebra.comul_pow, Small.comul_toSmall_gen]
    simp [comulGen, Algebra.TensorProduct.tmul_pow]
  conv_lhs => rw [weightIdem]
  simp only [map_smul, map_sum, hK]
  simp only [← sum_rootExp_smul_weightIdem hζ, sum_tmul, tmul_sum, ← smul_tmul', tmul_smul,
    Finset.smul_sum, smul_smul, ← rootExp_add hζ.pow_eq_one]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.subLeft g) _ _ fun h => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single (g - h) (fun h' _ hh => ?_) (by simp),
    ← Finset.sum_smul, Equiv.subLeft_apply, sub_sub_cancel]
  · rw [← Finset.mul_sum]
    simp only [ZMod.natCast_zmod_val, ← mul_add, ← mul_neg, sum_rootExp_mul hζ]
    rw [if_pos (by ring), inv_mul_cancel₀ (natCast_order_ne_zero hζ), one_smul]
  · rw [← Finset.sum_smul, ← Finset.mul_sum]
    simp only [ZMod.natCast_zmod_val, ← mul_add, ← mul_neg, sum_rootExp_mul hζ]
    rw [if_neg fun e => hh (by linear_combination e), mul_zero, zero_smul]

/-- The antipode of a weight idempotent. -/
theorem antipode_weightIdem (hζ : IsPrimitiveRoot (q : k) ℓ) (h : ZMod ℓ) :
    HopfAlgebra.antipode k (weightIdem q h : SmallU q ℓ) = weightIdem q (-h) := by
  have key : ∀ g : ZMod ℓ, HopfAlgebra.antipode k (weightIdem q h : SmallU q ℓ) * weightIdem q g =
      if g = -h then weightIdem q g else 0 := fun g => by
    conv_lhs => arg 1; rw [weightIdem]
    simp only [map_smul, map_sum, antipode_K_pow, smul_mul_assoc, Finset.sum_mul,
      Kinv_pow_mul_weightIdem hζ.pow_eq_one, smul_smul, ← rootExp_add hζ.pow_eq_one,
      ← Finset.sum_smul, ZMod.natCast_zmod_val, ← mul_neg, ← mul_add, sum_rootExp_mul hζ]
    by_cases e : g = -h
    · rw [if_pos e, if_pos (by rw [e]; ring), inv_mul_cancel₀ (natCast_order_ne_zero hζ), one_smul]
    · rw [if_neg e, if_neg fun e' => e (by linear_combination -e'), mul_zero, zero_smul]
  calc HopfAlgebra.antipode k (weightIdem q h : SmallU q ℓ)
      = ∑ g, HopfAlgebra.antipode k (weightIdem q h : SmallU q ℓ) * weightIdem q g := by
        rw [← Finset.mul_sum, sum_weightIdem hζ, mul_one]
    _ = weightIdem q (-h) := by simp [key]

/-- The Drinfeld element of the image of a degree zero two-tensor followed by a Cartan factor. -/
theorem drinfeldElement_map_mul_weightPair (hℓ : 2 ≤ ℓ) (hζ : IsPrimitiveRoot (q : k) ℓ)
    {z : TruncU q ℓ ⊗[k] TruncU q ℓ} (hz : z ∈ TruncU.homPairs q ℓ 0) (s : ℤ) :
    Hopf.drinfeldElement k (Algebra.TensorProduct.map (truncToSmall q ℓ) (truncToSmall q ℓ) z *
        weightPair q ℓ s) =
      truncToSmall q ℓ (Hopf.drinfeldElement k z) *
        ∑ g, rootExp q (-(s : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ * g * g) • weightIdem q g := by
  have hq := hζ.pow_eq_one
  induction hz using Submodule.span_induction with
  | zero => simp [Hopf.drinfeldElement]
  | add u v _ _ hu hv =>
    simp only [Hopf.drinfeldElement, map_add, add_mul] at hu hv ⊢
    rw [hu, hv]
  | smul r u _ hu =>
    simp only [Hopf.drinfeldElement, map_smul, smul_mul_assoc] at hu ⊢
    rw [hu]
  | mem z hz =>
    obtain ⟨d, a, b, ha, hb, rfl⟩ := hz
    rw [TruncU.mem_piece] at ha hb
    have hM : TruncU.IsHom 0 (HopfAlgebra.antipode k b * a) := by
      have h := (TruncU.IsHom.antipode hℓ hb).mul ha
      rwa [zero_sub, neg_add_cancel] at h
    have hcomm : ∀ g, weightIdem q g * truncToSmall q ℓ (HopfAlgebra.antipode k b * a) =
        truncToSmall q ℓ (HopfAlgebra.antipode k b * a) * weightIdem q g := fun g => by
      rw [TruncU.truncToSmall_mul_weightIdem hℓ hq hM]
      simp
    simp only [Algebra.TensorProduct.map_tmul, weightPair, Finset.mul_sum, mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, Hopf.drinfeldElement, map_sum, map_smul,
      LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.mul'_apply,
      HopfAlgebra.antipode_mul_antidistrib, antipode_weightIdem hζ]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hterm : ∀ h : ZMod ℓ, weightIdem q (-h) * HopfAlgebra.antipode k (truncToSmall q ℓ b) *
        (truncToSmall q ℓ a * weightIdem q g) =
        truncToSmall q ℓ (HopfAlgebra.antipode k b * a) * (weightIdem q (-h) * weightIdem q g) :=
      fun h => by
      rw [TruncU.antipode_truncToSmall, mul_assoc (weightIdem q (-h)), ← mul_assoc (truncToSmall q ℓ
        (HopfAlgebra.antipode k b)), ← map_mul, ← mul_assoc, hcomm, mul_assoc]
    simp only [hterm, weightIdem_mul_weightIdem hζ, mul_ite, mul_zero, smul_ite, smul_zero,
      neg_eq_iff_eq_neg, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 2
    ring

end UqSl2

namespace QuantumGroup.SmallSlTwo

attribute [local instance] isSmallRoot

open UqSl2 (toSmall gen weightPair truncToSmall)

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)] [NeZero ℓ]

/-- `R_ζ` is the image of `π(Θ₋)` followed by a Cartan factor. -/
theorem rMatrix_eq_thetaNeg :
    rMatrix ζ ℓ = Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ)
      (Algebra.TensorProduct.map (truncToSmall ζ ℓ) (truncToSmall ζ ℓ) (UqSl2.thetaNeg ζ ℓ) *
        weightPair ζ ℓ (-1)) := by
  have h := congrArg (Algebra.TensorProduct.map (ofQuotient ζ ℓ) (ofQuotient ζ ℓ))
    (UqSl2.map_thetaNeg_mul_weightPair (q := ζ) hζ.out hodd.out).1
  rw [map_mul, map_one, show Algebra.TensorProduct.comm k (UqSl2.SmallU ζ ℓ) (UqSl2.SmallU ζ ℓ)
      (UqSl2.rMatrix ζ ℓ) = TensorProduct.comm k _ _ (UqSl2.rMatrix ζ ℓ) from rfl,
    ← Hopf.comm_map (A := UqSl2.SmallU ζ ℓ) (ofQuotient ζ ℓ) (UqSl2.rMatrix ζ ℓ)] at h
  exact (left_inv_eq_right_inv h (rMatrix_mul_comm ζ ℓ).2).symm


end QuantumGroup.SmallSlTwo

end
