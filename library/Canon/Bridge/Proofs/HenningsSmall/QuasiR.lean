/-
The quasi-R-matrices of the truncated quantum group.
-/
import Canon.Bridge.Proofs.HenningsSmall.TruncatedHopf
import Canon.Bridge.Proofs.HenningsSmall.TwistPair
import Canon.Models.QuantumSl2.SmallTheta
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The quasi-R-matrices of `U_q(sl₂) / (E^ℓ, F^ℓ)`

The element `Θ = ∑_{n<ℓ} c_n E^n ⊗ F^n` of the small quantum group lifts to `U' ⊗ U'`, with the
same intertwining identities, as they only use `E^ℓ = F^ℓ = 0`.  With the twist `φ` by a Cartan
factor these become the two quasi-R-matrices `Θ₊ = φ₋₁(Θ)` and `Θ₋ = τ(Θ⁻¹)`, both of which
intertwine the twisted coproduct with the opposite one: `Θ φ(Δ x) = Δᵒᵖ(x) Θ`.

## Main results

* `UqSl2.thetaPos_mul_twist_comul`, `UqSl2.thetaNeg_mul_twist_comul`: the intertwining identities.
* `UqSl2.thetaPos_eq_sum`, `UqSl2.thetaNeg_eq_sum`: the two elements as sums.
-/

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

/-- The coefficients of the inverse of `∑_n c_n T^n`. -/
def thetaInvCoeff (q : kˣ) (n : ℕ) : k :=
  PowerSeries.coeff n (PowerSeries.mk (rCoeff q))⁻¹

variable (q ℓ) in
/-- The lift `∑_{n<ℓ} c_n E^n ⊗ F^n` of the quasi-R-matrix. -/
def truncTheta : TruncU q ℓ ⊗[k] TruncU q ℓ :=
  ∑ n ∈ Finset.range ℓ,
    rCoeff q n • ((toTrunc q ℓ (gen .E) ^ n) ⊗ₜ[k] (toTrunc q ℓ (gen .F) ^ n))

variable (q ℓ) in
/-- The inverse of `truncTheta`, again a sum of multiples of `E^n ⊗ F^n`. -/
def truncThetaInv : TruncU q ℓ ⊗[k] TruncU q ℓ :=
  ∑ n ∈ Finset.range ℓ,
    thetaInvCoeff q n • ((toTrunc q ℓ (gen .E) ^ n) ⊗ₜ[k] (toTrunc q ℓ (gen .F) ^ n))

namespace TruncU

/-- `E^ℓ = 0` in `U'`, as a power of the class of `E`. -/
theorem E_pow_ell : (toTrunc q ℓ (gen .E) : TruncU q ℓ) ^ ℓ = 0 := by
  rw [← map_pow, toTrunc_E_pow]

/-- `F^ℓ = 0` in `U'`, as a power of the class of `F`. -/
theorem F_pow_ell : (toTrunc q ℓ (gen .F) : TruncU q ℓ) ^ ℓ = 0 := by
  rw [← map_pow, toTrunc_F_pow]

/-- The product of two truncated series in a nilpotent element is the truncated product. -/
theorem sum_mul_sum_of_pow_eq_zero {A : Type*} [Semiring A] [Algebra k A] {x : A} {L : ℕ}
    (hx : x ^ L = 0) (f g : PowerSeries k) :
    (∑ n ∈ Finset.range L, PowerSeries.coeff n f • x ^ n) *
        ∑ n ∈ Finset.range L, PowerSeries.coeff n g • x ^ n =
      ∑ n ∈ Finset.range L, PowerSeries.coeff n (f * g) • x ^ n := by
  classical
  calc _ = ∑ p ∈ Finset.range L ×ˢ Finset.range L,
        (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) • x ^ (p.1 + p.2) := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    _ = ∑ p ∈ (Finset.range L ×ˢ Finset.range L).filter (fun p => p.1 + p.2 < L),
        (PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g) • x ^ (p.1 + p.2) := by
        refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
        by_contra h
        exact hp (by rw [pow_eq_zero_of_le (not_lt.mp h) hx, smul_zero])
    _ = _ := by
        refine (Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
          (t := Finset.range L)
          (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) _).symm.trans ?_
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [PowerSeries.coeff_mul, Finset.sum_smul]
        refine Finset.sum_congr ?_ fun p hp => ?_
        · ext p
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.HasAntidiagonal.mem_antidiagonal] at hn ⊢
          omega
        · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rw [hp]

/-- `Θ Θ⁻¹ = 1` and `Θ⁻¹ Θ = 1`. -/
theorem truncTheta_mul_inv [IsSmallRoot q ℓ] :
    truncTheta q ℓ * truncThetaInv q ℓ = 1 ∧ truncThetaInv q ℓ * truncTheta q ℓ = 1 := by
  set x : TruncU q ℓ ⊗[k] TruncU q ℓ := toTrunc q ℓ (gen .E) ⊗ₜ[k] toTrunc q ℓ (gen .F) with hx
  have hxn : x ^ ℓ = 0 := by
    rw [hx, Algebra.TensorProduct.tmul_pow, E_pow_ell, zero_tmul]
  have h1 : truncTheta q ℓ =
      ∑ n ∈ Finset.range ℓ, PowerSeries.coeff n (PowerSeries.mk (rCoeff q)) • x ^ n := by
    simp [truncTheta, hx, Algebra.TensorProduct.tmul_pow]
  have h2 : truncThetaInv q ℓ =
      ∑ n ∈ Finset.range ℓ, PowerSeries.coeff n (PowerSeries.mk (rCoeff q))⁻¹ • x ^ n := by
    simp [truncThetaInv, thetaInvCoeff, hx, Algebra.TensorProduct.tmul_pow]
  have hc : PowerSeries.constantCoeff (PowerSeries.mk (rCoeff q)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, SmallR.rCoeff_zero]
    exact one_ne_zero
  have hone : (∑ n ∈ Finset.range ℓ, PowerSeries.coeff n (1 : PowerSeries k) • x ^ n) = 1 := by
    simp only [PowerSeries.coeff_one, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_range, if_pos (IsSmallRoot.pos q (ℓ := ℓ)), pow_zero]
  rw [h1, h2]
  refine ⟨(sum_mul_sum_of_pow_eq_zero hxn _ _).trans ?_,
    (sum_mul_sum_of_pow_eq_zero hxn _ _).trans ?_⟩
  · rw [PowerSeries.mul_inv_cancel _ hc, hone]
  · rw [mul_comm, PowerSeries.mul_inv_cancel _ hc, hone]

variable [IsSmallRoot q ℓ]

/-- `((1 ⊗ E) + (E ⊗ K⁻¹)) Θ = Θ ((E ⊗ K) + (1 ⊗ E))` in `U' ⊗ U'`. -/
theorem truncTheta_E (hℓ : 2 ≤ ℓ) :
    ((1 : TruncU q ℓ) ⊗ₜ[k] toTrunc q ℓ (gen .E) +
        toTrunc q ℓ (gen .E) ⊗ₜ[k] toTrunc q ℓ (gen .Kinv)) * truncTheta q ℓ =
    truncTheta q ℓ * (toTrunc q ℓ (gen .E) ⊗ₜ[k] toTrunc q ℓ (gen .K) +
      (1 : TruncU q ℓ) ⊗ₜ[k] toTrunc q ℓ (gen .E)) := by
  have hsplit : ∀ n, toTrunc q ℓ (gen .E) * toTrunc q ℓ (gen .F) ^ n =
      toTrunc q ℓ (gen .F) ^ n * toTrunc q ℓ (gen .E) +
        toTrunc q ℓ (gen .E * gen .F ^ n - gen .F ^ n * gen .E) := fun n => by
    have := congrArg (toTrunc q ℓ)
      (add_sub_cancel (gen .F ^ n * gen .E : U q) (gen .E * gen .F ^ n)).symm
    simpa only [map_add, map_mul, map_pow] using this
  have lhs : ((1 : TruncU q ℓ) ⊗ₜ[k] toTrunc q ℓ (gen .E) +
        toTrunc q ℓ (gen .E) ⊗ₜ[k] toTrunc q ℓ (gen .Kinv)) * truncTheta q ℓ =
      ∑ n ∈ Finset.range ℓ, rCoeff q n •
          ((toTrunc q ℓ (gen .E) ^ n) ⊗ₜ[k]
            (toTrunc q ℓ (gen .F) ^ n * toTrunc q ℓ (gen .E))) +
      ∑ n ∈ Finset.range ℓ, (rCoeff q n •
          ((toTrunc q ℓ (gen .E) ^ n) ⊗ₜ[k]
            toTrunc q ℓ (gen .E * gen .F ^ n - gen .F ^ n * gen .E)) +
        rCoeff q n • ((toTrunc q ℓ (gen .E) ^ (n + 1)) ⊗ₜ[k]
          (toTrunc q ℓ (gen .Kinv) * toTrunc q ℓ (gen .F) ^ n))) := by
    rw [truncTheta, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [add_mul, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ']
    simp only [hsplit n, tmul_add, smul_add, add_assoc]
  have rhs : truncTheta q ℓ * (toTrunc q ℓ (gen .E) ⊗ₜ[k] toTrunc q ℓ (gen .K) +
        (1 : TruncU q ℓ) ⊗ₜ[k] toTrunc q ℓ (gen .E)) =
      ∑ n ∈ Finset.range ℓ, rCoeff q n •
          ((toTrunc q ℓ (gen .E) ^ n) ⊗ₜ[k]
            (toTrunc q ℓ (gen .F) ^ n * toTrunc q ℓ (gen .E))) +
      ∑ n ∈ Finset.range ℓ, rCoeff q n • ((toTrunc q ℓ (gen .E) ^ (n + 1)) ⊗ₜ[k]
        (toTrunc q ℓ (gen .F) ^ n * toTrunc q ℓ (gen .K))) := by
    rw [truncTheta, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [mul_add, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ]
    rw [add_comm]
  rw [lhs, rhs]
  congr 1
  refine SmallR.sum_shift _ _ _ (IsSmallRoot.pos q) (by simp) ?_ ?_ fun n hn => ?_
  · simp only [Nat.sub_add_cancel (IsSmallRoot.pos q (ℓ := ℓ)), E_pow_ell, zero_tmul, smul_zero]
  · simp only [Nat.sub_add_cancel (IsSmallRoot.pos q (ℓ := ℓ)), E_pow_ell, zero_tmul, smul_zero]
  · rw [← tmul_smul, ← tmul_smul, ← tmul_add, ← tmul_smul]
    congr 1
    simpa only [map_add, map_smul, map_mul, map_pow] using
      congrArg (toTrunc q ℓ) (SmallR.stepE hℓ hn)

/-- `((K ⊗ F) + (F ⊗ 1)) Θ = Θ ((F ⊗ 1) + (K⁻¹ ⊗ F))` in `U' ⊗ U'`. -/
theorem truncTheta_F (hℓ : 2 ≤ ℓ) :
    (toTrunc q ℓ (gen .K) ⊗ₜ[k] toTrunc q ℓ (gen .F) +
        toTrunc q ℓ (gen .F) ⊗ₜ[k] (1 : TruncU q ℓ)) * truncTheta q ℓ =
    truncTheta q ℓ * (toTrunc q ℓ (gen .F) ⊗ₜ[k] (1 : TruncU q ℓ) +
      toTrunc q ℓ (gen .Kinv) ⊗ₜ[k] toTrunc q ℓ (gen .F)) := by
  have hsplit : ∀ n, toTrunc q ℓ (gen .E) ^ n * toTrunc q ℓ (gen .F) =
      toTrunc q ℓ (gen .F) * toTrunc q ℓ (gen .E) ^ n +
        toTrunc q ℓ (gen .E ^ n * gen .F - gen .F * gen .E ^ n) := fun n => by
    have := congrArg (toTrunc q ℓ)
      (add_sub_cancel (gen .F * gen .E ^ n : U q) (gen .E ^ n * gen .F)).symm
    simpa only [map_add, map_mul, map_pow] using this
  have lhs : (toTrunc q ℓ (gen .K) ⊗ₜ[k] toTrunc q ℓ (gen .F) +
        toTrunc q ℓ (gen .F) ⊗ₜ[k] (1 : TruncU q ℓ)) * truncTheta q ℓ =
      ∑ n ∈ Finset.range ℓ, rCoeff q n •
          ((toTrunc q ℓ (gen .F) * toTrunc q ℓ (gen .E) ^ n) ⊗ₜ[k]
            (toTrunc q ℓ (gen .F) ^ n)) +
      ∑ n ∈ Finset.range ℓ, rCoeff q n • ((toTrunc q ℓ (gen .K) * toTrunc q ℓ (gen .E) ^ n) ⊗ₜ[k]
        (toTrunc q ℓ (gen .F) ^ (n + 1))) := by
    rw [truncTheta, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [add_mul, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ',
      smul_add, add_comm]
  have rhs : truncTheta q ℓ * (toTrunc q ℓ (gen .F) ⊗ₜ[k] (1 : TruncU q ℓ) +
        toTrunc q ℓ (gen .Kinv) ⊗ₜ[k] toTrunc q ℓ (gen .F)) =
      ∑ n ∈ Finset.range ℓ, rCoeff q n •
          ((toTrunc q ℓ (gen .F) * toTrunc q ℓ (gen .E) ^ n) ⊗ₜ[k]
            (toTrunc q ℓ (gen .F) ^ n)) +
      ∑ n ∈ Finset.range ℓ, (rCoeff q n •
          (toTrunc q ℓ (gen .E ^ n * gen .F - gen .F * gen .E ^ n) ⊗ₜ[k]
            (toTrunc q ℓ (gen .F) ^ n)) +
        rCoeff q n • ((toTrunc q ℓ (gen .E) ^ n * toTrunc q ℓ (gen .Kinv)) ⊗ₜ[k]
          (toTrunc q ℓ (gen .F) ^ (n + 1)))) := by
    rw [truncTheta, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [mul_add, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ]
    simp only [hsplit n, add_tmul, smul_add, add_assoc]
  rw [lhs, rhs]
  congr 1
  refine (SmallR.sum_shift _ _ _ (IsSmallRoot.pos q) (by simp) ?_ ?_ fun n hn => ?_).symm
  · simp only [Nat.sub_add_cancel (IsSmallRoot.pos q (ℓ := ℓ)), F_pow_ell, tmul_zero, smul_zero]
  · simp only [Nat.sub_add_cancel (IsSmallRoot.pos q (ℓ := ℓ)), F_pow_ell, tmul_zero, smul_zero]
  · rw [smul_tmul', smul_tmul', ← add_tmul, smul_tmul']
    congr 1
    simpa only [map_add, map_smul, map_mul, map_pow] using
      congrArg (toTrunc q ℓ) (SmallR.stepF hℓ hn)

omit [IsSmallRoot q ℓ] in
/-- `(K ⊗ K) Θ = Θ (K ⊗ K)` in `U' ⊗ U'`. -/
theorem commute_K_tmul_K_truncTheta :
    Commute (toTrunc q ℓ (gen .K) ⊗ₜ[k] toTrunc q ℓ (gen .K)) (truncTheta q ℓ) := by
  refine Commute.sum_right _ _ _ fun n _ => ?_
  show _ = _
  have hE := congrArg (toTrunc q ℓ) (K_mul_E_pow (q := q) n)
  have hF := congrArg (toTrunc q ℓ) (K_mul_F_pow (q := q) n)
  simp only [map_mul, map_pow, map_smul] at hE hF
  rw [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, hE, hF, smul_tmul_smul, ← mul_pow, SmallR.qp_mul_qm,
    one_pow, one_smul]

omit [IsSmallRoot q ℓ] in
/-- An intertwining identity need only be checked on `E`, `F` and `K`. -/
theorem mul_algHom_eq_of_gen {A : Type*} [Semiring A] [Algebra k A] (t : A)
    (f g : TruncU q ℓ →ₐ[k] A)
    (hE : t * f (toTrunc q ℓ (gen .E)) = g (toTrunc q ℓ (gen .E)) * t)
    (hF : t * f (toTrunc q ℓ (gen .F)) = g (toTrunc q ℓ (gen .F)) * t)
    (hK : t * f (toTrunc q ℓ (gen .K)) = g (toTrunc q ℓ (gen .K)) * t) (x : TruncU q ℓ) :
    t * f x = g x * t := by
  obtain ⟨y, rfl⟩ := toTrunc_surjective (q := q) (ℓ := ℓ) x
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel q) y
  induction z using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]; exact (Algebra.commutes r t).symm
  | grade1 g' =>
    cases g' with
    | E => exact hE
    | F => exact hF
    | K => exact hK
    | Kinv =>
      have h1 : f (toTrunc q ℓ (gen .K)) * f (toTrunc q ℓ (gen .Kinv)) = 1 := by
        rw [← map_mul, ← map_mul, K_mul_Kinv, map_one, map_one]
      have h2 : g (toTrunc q ℓ (gen .Kinv)) * g (toTrunc q ℓ (gen .K)) = 1 := by
        rw [← map_mul, ← map_mul, Kinv_mul_K, map_one, map_one]
      calc t * f (toTrunc q ℓ (gen .Kinv))
          = g (toTrunc q ℓ (gen .Kinv)) * g (toTrunc q ℓ (gen .K)) * t *
              f (toTrunc q ℓ (gen .Kinv)) := by rw [h2, one_mul]
        _ = g (toTrunc q ℓ (gen .Kinv)) * (t * f (toTrunc q ℓ (gen .K))) *
              f (toTrunc q ℓ (gen .Kinv)) := by
            rw [hK, mul_assoc (g (toTrunc q ℓ (gen .Kinv)))]
        _ = g (toTrunc q ℓ (gen .Kinv)) * t := by rw [mul_assoc, mul_assoc, h1, mul_one]
  | mul a b ha hb =>
    simp only [map_mul]
    rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]

end TruncU

variable (q ℓ) in
/-- The quasi-R-matrix `Θ₊ = φ₋₁(Θ)`. -/
def thetaPos [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) : TruncU q ℓ ⊗[k] TruncU q ℓ :=
  pairTwist q ℓ hℓ (-1) (truncTheta q ℓ)

variable (q ℓ) in
/-- The quasi-R-matrix `Θ₋ = τ(Θ⁻¹)`. -/
def thetaNeg : TruncU q ℓ ⊗[k] TruncU q ℓ :=
  Algebra.TensorProduct.comm k _ _ (truncThetaInv q ℓ)

namespace TruncU

variable [IsSmallRoot q ℓ]

/-- The values of the twist on a generator in one factor. -/
theorem pairTwist_gen (hℓ : 2 ≤ ℓ) (c : ℤ) (g : Gen) :
    pairTwist q ℓ hℓ c (toTrunc q ℓ (gen g) ⊗ₜ[k] 1) =
      toTrunc q ℓ (gen g) ⊗ₜ[k]
        ((kUnit q ℓ ^ (-(c * genDeg g)) : (TruncU q ℓ)ˣ) : TruncU q ℓ) ∧
    pairTwist q ℓ hℓ c (1 ⊗ₜ[k] toTrunc q ℓ (gen g)) =
      ((kUnit q ℓ ^ (-(c * genDeg g)) : (TruncU q ℓ)ˣ) : TruncU q ℓ) ⊗ₜ[k]
        toTrunc q ℓ (gen g) := by
  constructor
  · rw [pairTwist_tmul hℓ c (isHom_gen g) isHom_one]
    simp
  · rw [pairTwist_tmul hℓ c isHom_one (isHom_gen g)]
    simp

/-- The twist of a tensor of two generators of which one is `K` or `K⁻¹`. -/
theorem pairTwist_gen_gen (hℓ : 2 ≤ ℓ) (c : ℤ) (g g' : Gen) :
    pairTwist q ℓ hℓ c (toTrunc q ℓ (gen g) ⊗ₜ[k] toTrunc q ℓ (gen g')) =
      (toTrunc q ℓ (gen g) ⊗ₜ[k]
          ((kUnit q ℓ ^ (-(c * genDeg g)) : (TruncU q ℓ)ˣ) : TruncU q ℓ)) *
        (((kUnit q ℓ ^ (-(c * genDeg g')) : (TruncU q ℓ)ˣ) : TruncU q ℓ) ⊗ₜ[k]
          toTrunc q ℓ (gen g')) := by
  rw [← (pairTwist_gen hℓ c g).1, ← (pairTwist_gen hℓ c g').2, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end TruncU

open TruncU

variable [IsSmallRoot q ℓ]

/-- `Θ₊ φ₋₁(Δ x) = Δᵒᵖ(x) Θ₊`. -/
theorem thetaPos_mul_twist_comul (hℓ : 2 ≤ ℓ) (x : TruncU q ℓ) :
    thetaPos q ℓ hℓ * pairTwist q ℓ hℓ (-1) (Coalgebra.comul (R := k) x) =
      TensorProduct.comm k _ _ (Coalgebra.comul (R := k) x) * thetaPos q ℓ hℓ := by
  let f : TruncU q ℓ →ₐ[k] TruncU q ℓ ⊗[k] TruncU q ℓ :=
    (pairTwist q ℓ hℓ (-1)).comp (truncComul q ℓ)
  let g : TruncU q ℓ →ₐ[k] TruncU q ℓ ⊗[k] TruncU q ℓ :=
    (Algebra.TensorProduct.comm k _ _).toAlgHom.comp (truncComul q ℓ)
  have e1 : toTrunc q ℓ (gen .K : U q) * toTrunc q ℓ (gen .Kinv) = 1 := by
    rw [← map_mul, K_mul_Kinv, map_one]
  have e2 : toTrunc q ℓ (gen .Kinv : U q) * toTrunc q ℓ (gen .K) = 1 := by
    rw [← map_mul, Kinv_mul_K, map_one]
  refine mul_algHom_eq_of_gen (thetaPos q ℓ hℓ) f g ?_ ?_ ?_ x
  · have h := congrArg (pairTwist q ℓ hℓ (-1)) (truncTheta_E (q := q) hℓ)
    simp only [map_mul, map_add, (pairTwist_gen hℓ (-1) .E).2, pairTwist_gen_gen] at h
    simpa [f, g, thetaPos, comulAlgHom_gen, comulGen, genDeg, kUnit_val, kUnit_inv_val, e1, e2,
      (pairTwist_gen hℓ (-1) .E).2, pairTwist_gen_gen] using h.symm
  · have h := congrArg (pairTwist q ℓ hℓ (-1)) (truncTheta_F (q := q) hℓ)
    simp only [map_mul, map_add, (pairTwist_gen hℓ (-1) .F).1, pairTwist_gen_gen] at h
    simpa [f, g, thetaPos, comulAlgHom_gen, comulGen, genDeg, kUnit_val, kUnit_inv_val, e1, e2,
      (pairTwist_gen hℓ (-1) .F).1, pairTwist_gen_gen] using h.symm
  · have h := congrArg (pairTwist q ℓ hℓ (-1)) (commute_K_tmul_K_truncTheta (q := q) (ℓ := ℓ)).eq
    simp only [map_mul, pairTwist_gen_gen] at h
    simpa [f, g, thetaPos, comulAlgHom_gen, comulGen, genDeg, pairTwist_gen_gen] using h.symm

/-- `Θ₋ φ₁(Δ x) = Δᵒᵖ(x) Θ₋`. -/
theorem thetaNeg_mul_twist_comul (hℓ : 2 ≤ ℓ) (x : TruncU q ℓ) :
    thetaNeg q ℓ * pairTwist q ℓ hℓ 1 (Coalgebra.comul (R := k) x) =
      TensorProduct.comm k _ _ (Coalgebra.comul (R := k) x) * thetaNeg q ℓ := by
  let f : TruncU q ℓ →ₐ[k] TruncU q ℓ ⊗[k] TruncU q ℓ :=
    (pairTwist q ℓ hℓ 1).comp (truncComul q ℓ)
  let g : TruncU q ℓ →ₐ[k] TruncU q ℓ ⊗[k] TruncU q ℓ :=
    (Algebra.TensorProduct.comm k _ _).toAlgHom.comp (truncComul q ℓ)
  have e1 : toTrunc q ℓ (gen .K : U q) * toTrunc q ℓ (gen .Kinv) = 1 := by
    rw [← map_mul, K_mul_Kinv, map_one]
  have e2 : toTrunc q ℓ (gen .Kinv : U q) * toTrunc q ℓ (gen .K) = 1 := by
    rw [← map_mul, Kinv_mul_K, map_one]
  set τ := Algebra.TensorProduct.comm k (TruncU q ℓ) (TruncU q ℓ)
  have inv : thetaNeg q ℓ * τ (truncTheta q ℓ) = 1 ∧ τ (truncTheta q ℓ) * thetaNeg q ℓ = 1 := by
    constructor <;> rw [thetaNeg, ← map_mul]
    · rw [truncTheta_mul_inv.2, map_one]
    · rw [truncTheta_mul_inv.1, map_one]
  have key : ∀ a b : TruncU q ℓ ⊗[k] TruncU q ℓ, a * truncTheta q ℓ = truncTheta q ℓ * b →
      thetaNeg q ℓ * τ a = τ b * thetaNeg q ℓ := fun a b h => by
    calc thetaNeg q ℓ * τ a
        = thetaNeg q ℓ * (τ a * τ (truncTheta q ℓ)) * thetaNeg q ℓ := by
          rw [mul_assoc, mul_assoc (τ a), inv.2, mul_one]
      _ = thetaNeg q ℓ * τ (truncTheta q ℓ) * τ b * thetaNeg q ℓ := by
          rw [← map_mul, h, map_mul, ← mul_assoc]
      _ = τ b * thetaNeg q ℓ := by rw [inv.1, one_mul]
  refine mul_algHom_eq_of_gen (thetaNeg q ℓ) f g ?_ ?_ ?_ x
  · simpa [f, g, τ, comulAlgHom_gen, comulGen, genDeg, kUnit_val, kUnit_inv_val, e1, e2,
      (pairTwist_gen hℓ 1 .E).2, pairTwist_gen_gen, add_comm] using
      key _ _ (truncTheta_E (q := q) hℓ)
  · simpa [f, g, τ, comulAlgHom_gen, comulGen, genDeg, kUnit_val, kUnit_inv_val, e1, e2,
      (pairTwist_gen hℓ 1 .F).1, pairTwist_gen_gen, add_comm] using
      key _ _ (truncTheta_F (q := q) hℓ)
  · simpa [f, g, τ, comulAlgHom_gen, comulGen, genDeg, pairTwist_gen_gen] using
      key _ _ (commute_K_tmul_K_truncTheta (q := q) (ℓ := ℓ)).eq

/-- `Θ₊ = ∑_{n<ℓ} c_n q^(-2n²) E^n K^(-n) ⊗ F^n K^n`. -/
theorem thetaPos_eq_sum (hℓ : 2 ≤ ℓ) : thetaPos q ℓ hℓ = ∑ n ∈ Finset.range ℓ,
    (rCoeff q n * (q : k) ^ (-(2 * (n : ℤ) * n))) •
      ((toTrunc q ℓ (gen .E) ^ n * ((kUnit q ℓ ^ (-(n : ℤ)) : (TruncU q ℓ)ˣ) : TruncU q ℓ)) ⊗ₜ[k]
        (toTrunc q ℓ (gen .F) ^ n * ((kUnit q ℓ ^ (n : ℤ) : (TruncU q ℓ)ˣ) : TruncU q ℓ))) := by
  rw [thetaPos, truncTheta, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, pairTwist_tmul hℓ (-1) ((isHom_gen .E).pow n) ((isHom_gen .F).pow n), smul_smul]
  simp [genDeg, mul_assoc]

omit [IsSmallRoot q ℓ] in
/-- `Θ₋ = ∑_{n<ℓ} c'_n F^n ⊗ E^n`, with `c'` the coefficients of the inverse series. -/
theorem thetaNeg_eq_sum : thetaNeg q ℓ = ∑ n ∈ Finset.range ℓ, thetaInvCoeff q n •
    ((toTrunc q ℓ (gen .F) ^ n) ⊗ₜ[k] (toTrunc q ℓ (gen .E) ^ n)) := by
  simp [thetaNeg, truncThetaInv]

omit [IsSmallRoot q ℓ] in
/-- The projection of `Θ` to the small quantum group is its quasi-R-matrix. -/
theorem map_truncToSmall_truncTheta :
    Algebra.TensorProduct.map (truncToSmall q ℓ) (truncToSmall q ℓ) (truncTheta q ℓ) =
      thetaR q ℓ := by
  simp [truncTheta, thetaR]

end UqSl2

end
