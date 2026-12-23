/-
The truncated quantum group against the weight idempotents of the small one.
-/
import Canon.Lemmas.HenningsSmall.CartanGrading
import Canon.Bridge.Proofs.HenningsSmall.GradedAlgebra
import Canon.Bridge.Proofs.HenningsSmall.QuasiR
import Canon.Models.QuantumSl2.SmallWeightBasis

/-!
# The Cartan factor of `u_q(sl₂)` in the weight idempotents

For a primitive root `q` of odd order `ℓ` the image of a homogeneous element of degree `d` moves
the idempotent `π_h` to `π_{h+2d}`.  Conjugation by the Cartan factor
`∑_{h,h'} q^(s h h'/2) π_h ⊗ π_{h'}` is thus the twist `φ_{-s}`, so the R-matrix and its flipped
inverse are the images of `Θ₊` and `Θ₋` followed by Cartan factors.

## Main results

* `UqSl2.TruncU.cartanGrading`: the Cartan grading of `U'`.
* `UqSl2.TruncU.truncToSmall_mul_weightIdem`: the shift of the idempotents.
* `UqSl2.map_twist_mul_weightPair`: the Cartan factor as a twist.
* `UqSl2.rMatrix_eq_thetaPos`, `UqSl2.map_thetaNeg_mul_weightPair`: the R-matrix and the inverse of
  its flip.
-/

noncomputable section

open TensorProduct HenningsSmall

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

namespace TruncU

variable (q ℓ) in
/-- The Cartan grading of `U'`: the powers of `K` in the graded algebra. -/
def cartanGrading [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) : CartanGrading q (piece q ℓ) where
  Kz n := ((kUnit q ℓ ^ n : (TruncU q ℓ)ˣ) : TruncU q ℓ)
  Kz_zero := by simp
  Kz_add a b := by simp [zpow_add]
  Kz_mem n := isHom_kUnit_zpow n
  Kz_mul n d a ha := by
    rw [(mem_piece.mp ha).K_zpow_mul hℓ n, HenningsSmall.qp, Units.val_zpow_eq_zpow_val,
      show (2 * d * n : ℤ) = 2 * n * d by ring]

variable [NeZero ℓ]

/-- The image of `K^n` acts on `π_h` by `q^(nh)`. -/
theorem truncToSmall_kUnit_zpow_mul_weightIdem (hq : (q : k) ^ ℓ = 1) (n : ℤ) (h : ZMod ℓ) :
    truncToSmall q ℓ ((kUnit q ℓ ^ n : (TruncU q ℓ)ˣ) : TruncU q ℓ) * weightIdem q h =
      rootExp q ((n : ZMod ℓ) * h) • weightIdem q h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, map_mul, kUnit_val, truncToSmall_toTrunc, mul_assoc,
      K_mul_weightIdem hq, mul_smul_comm, ih, smul_smul, ← rootExp_add hq]
    congr 2
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, map_mul, kUnit_inv_val, truncToSmall_toTrunc, mul_assoc,
      Kinv_mul_weightIdem hq, mul_smul_comm, ih, smul_smul, ← rootExp_add hq]
    congr 2
    push_cast
    ring

/-- The image of an element of degree `d` moves `π_h` to `π_{h+2d}`. -/
theorem truncToSmall_mul_weightIdem [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) (hq : (q : k) ^ ℓ = 1)
    {d : ℤ} {x : TruncU q ℓ} (hx : IsHom d x) (h : ZMod ℓ) :
    truncToSmall q ℓ x * weightIdem q h =
      weightIdem q (h + 2 * (d : ZMod ℓ)) * truncToSmall q ℓ x := by
  simp only [weightIdem, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  have e := congrArg (truncToSmall q ℓ) (hx.K_zpow_mul hℓ (b.val : ℤ))
  simp only [map_mul, map_smul, zpow_natCast, Units.val_pow_eq_pow_val, kUnit_val, map_pow,
    truncToSmall_toTrunc] at e
  rw [e, smul_smul, ← rootExp_intCast hq, ← rootExp_add hq]
  congr 2
  push_cast
  rw [ZMod.natCast_zmod_val]
  ring

end TruncU

open TruncU

variable [NeZero ℓ]

variable (q ℓ) in
/-- The Cartan factor `∑_{h,h'} q^(s h h'/2) π_h ⊗ π_{h'}`. -/
def weightPair (s : ℤ) : SmallU q ℓ ⊗[k] SmallU q ℓ :=
  ∑ h : ZMod ℓ, ∑ h' : ZMod ℓ,
    rootExp q ((s : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ * h * h') • (weightIdem q h ⊗ₜ[k] weightIdem q h')

/-- The Cartan factor is symmetric under the flip. -/
theorem comm_weightPair (s : ℤ) :
    Algebra.TensorProduct.comm k _ _ (weightPair q ℓ s) = weightPair q ℓ s := by
  simp only [weightPair, map_sum, map_smul, Algebra.TensorProduct.comm_tmul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [mul_right_comm _ b a]

/-- Cartan factors multiply by adding their exponents. -/
theorem weightPair_mul_weightPair (hζ : IsPrimitiveRoot (q : k) ℓ) (s t : ℤ) :
    weightPair q ℓ s * weightPair q ℓ t = weightPair q ℓ (s + t) := by
  simp only [weightPair, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  simp only [Finset.mul_sum, smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    weightIdem_mul_weightIdem hζ]
  rw [Finset.sum_eq_single h (fun g _ hg => Finset.sum_eq_zero fun g' _ => by
      rw [if_neg (Ne.symm hg), zero_tmul, smul_zero]) (by simp),
    Finset.sum_eq_single h' (fun g _ hg => by
      rw [if_neg (Ne.symm hg), tmul_zero, smul_zero]) (by simp),
    if_pos rfl, if_pos rfl, ← rootExp_add hζ.pow_eq_one]
  congr 2
  push_cast
  ring

/-- The Cartan factor of exponent `0` is `1`. -/
theorem weightPair_zero (hζ : IsPrimitiveRoot (q : k) ℓ) : weightPair q ℓ 0 = 1 := by
  simp [weightPair, ← tmul_sum, ← sum_tmul, sum_weightIdem hζ, Algebra.TensorProduct.one_def]

variable [IsSmallRoot q ℓ]

omit [IsSmallRoot q ℓ] in
/-- The Cartan factor of the R-matrix in the weight idempotents. -/
theorem cartanR_eq_weightPair (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) :
    cartanR q ℓ = weightPair q ℓ 1 := by
  have h2 : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := ZMod.mul_inv_of_unit _ (isUnit_two hodd)
  rw [cartanR, weightPair]
  refine Finset.sum_bij' (fun j _ => 2 * (j : ZMod ℓ)) (fun h _ => ((2 : ZMod ℓ)⁻¹ * h).val)
    (fun j _ => Finset.mem_univ _) (fun h _ => Finset.mem_range.mpr (ZMod.val_lt _))
    (fun j hj => ?_) (fun h _ => ?_) fun j _ => ?_
  · rw [← mul_assoc, mul_comm _ (2 : ZMod ℓ), h2, one_mul,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
  · rw [ZMod.natCast_zmod_val, ← mul_assoc, h2, one_mul]
  · rw [kProj_eq_weightIdem hζ.pow_eq_one, ← sum_rootExp_smul_weightIdem hζ j, tmul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [tmul_smul]
    congr 2
    rw [Int.cast_one, one_mul, ← mul_assoc _ (2 : ZMod ℓ), mul_comm _ (2 : ZMod ℓ), h2, one_mul]

/-- The inverse Cartan factor in the weight idempotents. -/
theorem cartanRInv_eq_weightPair (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) :
    cartanRInv q ℓ = weightPair q ℓ (-1) := by
  calc cartanRInv q ℓ
      = cartanRInv q ℓ * (cartanR q ℓ * weightPair q ℓ (-1)) := by
        rw [cartanR_eq_weightPair hζ hodd, weightPair_mul_weightPair hζ, add_neg_cancel,
          weightPair_zero hζ, mul_one]
    _ = weightPair q ℓ (-1) := by
        rw [← mul_assoc, SmallR.cartanRInv_mul_cartanR, one_mul]

/-- Conjugation by the Cartan factor of exponent `s` is the twist `φ_{-s}`. -/
theorem map_twist_mul_weightPair (hℓ : 2 ≤ ℓ) (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ)
    (s : ℤ) (z : TruncU q ℓ ⊗[k] TruncU q ℓ) :
    Algebra.TensorProduct.map (truncToSmall q ℓ) (truncToSmall q ℓ) (pairTwist q ℓ hℓ (-s) z) *
        weightPair q ℓ s =
      weightPair q ℓ s * Algebra.TensorProduct.map (truncToSmall q ℓ) (truncToSmall q ℓ) z := by
  have hq := hζ.pow_eq_one
  have h2 : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := ZMod.mul_inv_of_unit _ (isUnit_two hodd)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, add_mul, mul_add, hz, hz']
  | tmul a b =>
    induction a using induction_on_hom with
    | zero => simp
    | add y y' hy hy' => simp only [add_tmul, map_add, add_mul, mul_add, hy, hy']
    | hom d x hx =>
    induction b using induction_on_hom with
    | zero => simp
    | add y y' hy hy' => simp only [tmul_add, map_add, add_mul, mul_add, hy, hy']
    | hom e y hy =>
    rw [pairTwist_tmul hℓ (-s) hx hy, map_smul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, weightPair, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight (2 * (d : ZMod ℓ))) _ _ fun g => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight (2 * (e : ZMod ℓ))) _ _ fun g' => ?_
    simp only [Equiv.coe_addRight]
    rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul,
      mul_assoc (truncToSmall q ℓ x), mul_assoc (truncToSmall q ℓ y),
      truncToSmall_kUnit_zpow_mul_weightIdem hq,
      truncToSmall_kUnit_zpow_mul_weightIdem hq, mul_smul_comm, mul_smul_comm,
      truncToSmall_mul_weightIdem hℓ hq hx, truncToSmall_mul_weightIdem hℓ hq hy, smul_tmul_smul,
      smul_smul, smul_smul, ← rootExp_intCast hq, ← rootExp_add hq, ← rootExp_add hq,
      ← rootExp_add hq]
    congr 2
    push_cast
    linear_combination (-((s : ZMod ℓ)) * ((d : ZMod ℓ) * g' + (e : ZMod ℓ) * g +
      2 * (d : ZMod ℓ) * (e : ZMod ℓ))) * h2

/-- `R = π(Θ₊) · ∑ q^(h h'/2) π_h ⊗ π_{h'}`. -/
theorem rMatrix_eq_thetaPos (hℓ : 2 ≤ ℓ) (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) :
    rMatrix q ℓ =
      Algebra.TensorProduct.map (truncToSmall q ℓ) (truncToSmall q ℓ) (thetaPos q ℓ hℓ) *
        weightPair q ℓ 1 := by
  rw [thetaPos, map_twist_mul_weightPair hℓ hζ hodd, map_truncToSmall_truncTheta, rMatrix,
    cartanR_eq_weightPair hζ hodd]

/-- `π(Θ₋) · ∑ q^(-h h'/2) π_h ⊗ π_{h'}` is the inverse of the flip of `R`. -/
theorem map_thetaNeg_mul_weightPair (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) :
    let w := Algebra.TensorProduct.map (truncToSmall q ℓ) (truncToSmall q ℓ) (thetaNeg q ℓ) *
      weightPair q ℓ (-1)
    w * Algebra.TensorProduct.comm k _ _ (rMatrix q ℓ) = 1 ∧
      Algebra.TensorProduct.comm k _ _ (rMatrix q ℓ) * w = 1 := by
  intro w
  set f := Algebra.TensorProduct.map (truncToSmall q ℓ) (truncToSmall q ℓ)
  have hcm : f (thetaNeg q ℓ) = Algebra.TensorProduct.comm k _ _ (f (truncThetaInv q ℓ)) := by
    simp [f, thetaNeg, truncThetaInv]
  have hw : w = Algebra.TensorProduct.comm k _ _ (f (truncThetaInv q ℓ) * cartanRInv q ℓ) := by
    rw [map_mul, ← hcm, cartanRInv_eq_weightPair hζ hodd, comm_weightPair]
  have h1 : f (truncThetaInv q ℓ) * thetaR q ℓ = 1 ∧ thetaR q ℓ * f (truncThetaInv q ℓ) = 1 := by
    rw [← map_truncToSmall_truncTheta, ← map_mul, ← map_mul, TruncU.truncTheta_mul_inv.1,
      TruncU.truncTheta_mul_inv.2, map_one]
    exact ⟨rfl, rfl⟩
  constructor <;> rw [hw, ← map_mul, rMatrix]
  · rw [mul_assoc, ← mul_assoc (cartanRInv q ℓ), SmallR.cartanRInv_mul_cartanR, one_mul, h1.1,
      map_one]
  · rw [mul_assoc, ← mul_assoc (thetaR q ℓ), h1.2, one_mul, SmallR.cartanR_mul_cartanRInv,
      map_one]

end UqSl2

end
