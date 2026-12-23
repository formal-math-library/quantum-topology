/-
The coproduct of the small quantum group of sl₂ is determined by its R-matrix.
-/
import Canon.Lemmas.Links2.QuantumGroup.SmallSlTwoPBW
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.SmallSlTwo.Witnesses.RMatrix
import Mathlib.Algebra.Field.GeomSum

/-!
# The coproduct of the small quantum group

The source of the small quantum group `u_ζ(sl₂)` gives its algebra and its R-matrix `R_ζ` and does
not write the coproduct.  There is exactly one: the left factors of `R_ζ` generate `F` and `K`, its
right factors generate `E` and `K`, and the two hexagons give the coproduct of these factors.

## Main results

* `Checks.SmallCoproduct.forall_eq_comul_iff`: among all algebra maps only the coproduct of the
  library satisfies the two hexagons of `R_ζ`.
-/

noncomputable section

open TensorProduct Finset QuantumGroup QuantumGroup.SmallSlTwo

namespace Checks.SmallCoproduct

section Factors

variable {k A B C ι : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C] [Fintype ι] {D : A →ₗ[k] C}

/-- If `D ⊗ id` kills `∑ a i ⊗ b i` and the `b i` are independent, then `D` kills every `a i`. -/
theorem apply_eq_zero_of_rTensor {a : ι → A} {b : ι → B} (hb : LinearIndependent k b)
    (h : D.rTensor B (∑ i, a i ⊗ₜ[k] b i) = 0) (i : ι) : D (a i) = 0 := by
  classical
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination k b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hb)
  have hgb (j : ι) : g (b j) = Finsupp.single j 1 := by
    simpa using LinearMap.congr_fun hg (Finsupp.single j 1)
  have h2 := congrArg (fun x => TensorProduct.rid k C ((Finsupp.lapply i ∘ₗ g).lTensor C x)) h
  simpa [map_sum, hgb, Finsupp.single_apply] using h2

/-- If `id ⊗ D` kills `∑ b i ⊗ a i` and the `b i` are independent, then `D` kills every `a i`. -/
theorem apply_eq_zero_of_lTensor {a : ι → A} {b : ι → B} (hb : LinearIndependent k b)
    (h : D.lTensor B (∑ i, b i ⊗ₜ[k] a i) = 0) (i : ι) : D (a i) = 0 := by
  refine apply_eq_zero_of_rTensor (a := a) hb ?_ i
  have h2 := congrArg (TensorProduct.comm k B C) h
  simpa [map_sum] using h2

end Factors

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)]
  [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The characters of the cyclic group of order `ℓ` are independent. -/
theorem eq_zero_of_sum_smul {V : Type*} [AddCommGroup V] [Module k V] {u : ℕ → V}
    (h : ∀ j < ℓ, ∑ i ∈ range ℓ, (ζ : k) ^ (2 * i * j) • u i = 0) {n : ℕ} (hn : n < ℓ) :
    u n = 0 := by
  have h2 := isPrimitiveRoot_sq ζ ℓ
  have hz : (ζ : k) ^ 2 ≠ 0 := pow_ne_zero _ ζ.ne_zero
  have : NeZero ℓ := ⟨(order_pos ℓ).ne'⟩
  have hℓ : (ℓ : k) ≠ 0 := hζ.out.neZero'.ne
  simp only [mul_assoc 2, pow_mul (ζ : k) 2] at h
  generalize (ζ : k) ^ 2 = z at *
  have key (i : ℕ) (hi : i ∈ range ℓ) :
      ∑ j ∈ range ℓ, (z ^ (n * j))⁻¹ * z ^ (i * j) = if i = n then (ℓ : k) else 0 := by
    split_ifs with hin
    · subst hin
      simp [inv_mul_cancel₀ (pow_ne_zero _ hz)]
    · have h1 : (z ^ n)⁻¹ * z ^ i ≠ 1 := fun h1 => hin
        (h2.pow_inj (mem_range.1 hi) hn ((inv_mul_eq_one₀ (pow_ne_zero n hz)).1 h1).symm)
      rw [sum_congr rfl fun j _ => by rw [pow_mul, pow_mul, ← inv_pow, ← mul_pow],
        geom_sum_eq h1, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm n, mul_comm i, pow_mul,
        pow_mul z ℓ, h2.pow_eq_one, one_pow, one_pow, inv_one, one_mul, sub_self, zero_div]
  have h3 : ∑ j ∈ range ℓ, (z ^ (n * j))⁻¹ • ∑ i ∈ range ℓ, z ^ (i * j) • u i = 0 :=
    sum_eq_zero fun j hj => by rw [h j (mem_range.1 hj), smul_zero]
  simp only [smul_sum, smul_smul] at h3
  rw [sum_comm] at h3
  simp only [← sum_smul] at h3
  rw [sum_congr rfl fun i hi => by rw [key i hi]] at h3
  simpa [hn, hℓ] using h3

/-- The coefficient of `F ^ m ⊗ E ^ m` in the quasi-R-matrix. -/
def thetaCoeff (m : ℕ) : k :=
  ((ζ : k)⁻¹ - ζ) ^ m / ((ζ : k) ^ (m * (m - 1) / 2) * QuantumGroup.qFactorial ζ m)

omit [Fact (Odd ℓ)] hζ in
/-- The R-matrix as a sum over the right factors `E ^ m K ^ j`. -/
theorem rMatrix_eq_sum_right : rMatrix ζ ℓ = ∑ p : Fin ℓ × Fin ℓ,
    (((ℓ : k)⁻¹ * thetaCoeff ζ p.1) • ∑ i ∈ range ℓ, (ζ : k) ^ (2 * i * p.2) •
      (F ζ ℓ ^ (p.1 : ℕ) * K ζ ℓ ^ i)) ⊗ₜ[k] (E ζ ℓ ^ (p.1 : ℕ) * K ζ ℓ ^ (p.2 : ℕ)) := by
  rw [rMatrix, Fintype.sum_prod_type, sum_range, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm, sum_range, mul_smul_comm, mul_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, smul_sum, smul_sum, sum_tmul]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, smul_smul, smul_smul,
    smul_tmul', thetaCoeff]
  ring_nf

omit [Fact (Odd ℓ)] hζ in
/-- The R-matrix as a sum over the left factors `F ^ m K ^ i`. -/
theorem rMatrix_eq_sum_left : rMatrix ζ ℓ = ∑ p : Fin ℓ × Fin ℓ,
    (F ζ ℓ ^ (p.1 : ℕ) * K ζ ℓ ^ (p.2 : ℕ)) ⊗ₜ[k] (((ℓ : k)⁻¹ * thetaCoeff ζ p.1) •
      ∑ j ∈ range ℓ, (ζ : k) ^ (2 * j * p.2) • (E ζ ℓ ^ (p.1 : ℕ) * K ζ ℓ ^ j)) := by
  rw [rMatrix, Fintype.sum_prod_type, sum_range, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_range, mul_smul_comm, mul_sum, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, smul_sum, smul_sum, tmul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, smul_smul, smul_smul,
    tmul_smul, thetaCoeff]
  ring_nf

omit [Fact (Odd ℓ)] hζ in
/-- `K ^ n E ^ m = ζ ^ (2 n m) E ^ m K ^ n`. -/
theorem K_pow_mul_E_pow (n m : ℕ) :
    K ζ ℓ ^ n * E ζ ℓ ^ m = (((ζ ^ 2) ^ n) ^ m : kˣ) • (E ζ ℓ ^ m * K ζ ℓ ^ n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, K_pow_mul_E, mul_smul_comm,
      ← mul_assoc, pow_succ _ m, mul_smul]
    rfl

/-- The left factors `F ^ m K ^ i` are independent. -/
theorem linearIndependent_left : LinearIndependent k fun p : Fin ℓ × Fin ℓ =>
    F ζ ℓ ^ (p.1 : ℕ) * K ζ ℓ ^ (p.2 : ℕ) := by
  have : NeZero ℓ := ⟨(order_pos ℓ).ne'⟩
  have h := (Published2.SmallSlTwoPBW.linearIndependent_monomials (ζ := ζ) ℓ (by
    rw [pow_mul, (isPrimitiveRoot_sq ζ ℓ).pow_eq_one])).comp
      (fun p : Fin ℓ × Fin ℓ => (p.1, p.2, (0 : Fin ℓ))) fun p q h => by
        simpa [Prod.ext_iff] using h
  simpa [Function.comp_def] using h

/-- The right factors `E ^ m K ^ j` are independent. -/
theorem linearIndependent_right : LinearIndependent k fun p : Fin ℓ × Fin ℓ =>
    E ζ ℓ ^ (p.1 : ℕ) * K ζ ℓ ^ (p.2 : ℕ) := by
  have : NeZero ℓ := ⟨(order_pos ℓ).ne'⟩
  have h := (Published2.SmallSlTwoPBW.linearIndependent_monomials (ζ := ζ) ℓ (by
    rw [pow_mul, (isPrimitiveRoot_sq ζ ℓ).pow_eq_one])).comp
      (fun p : Fin ℓ × Fin ℓ => ((0 : Fin ℓ), p.2, p.1)) fun p q h => by
        simpa [Prod.ext_iff, and_comm] using h
  convert h.units_smul fun p => (((ζ ^ 2) ^ (p.2 : ℕ)) ^ (p.1 : ℕ))⁻¹ using 1
  funext p
  simp [K_pow_mul_E_pow]

variable {C : Type*} [AddCommGroup C] [Module k C] {D : SmallSlTwo ζ ℓ →ₗ[k] C} {m n : ℕ}

/-- A linear map that kills the left factors of the R-matrix kills `F ^ m K ^ n`. -/
theorem apply_F_mul_K (h : D.rTensor _ (rMatrix ζ ℓ) = 0) (hm : m < ℓ) (hn : n < ℓ)
    (hc : thetaCoeff ζ m ≠ 0) : D (F ζ ℓ ^ m * K ζ ℓ ^ n) = 0 := by
  have : NeZero ℓ := ⟨(order_pos ℓ).ne'⟩
  have hℓ : (ℓ : k) ≠ 0 := hζ.out.neZero'.ne
  refine eq_zero_of_sum_smul ζ ℓ (u := fun n => D (F ζ ℓ ^ m * K ζ ℓ ^ n)) (fun j hj => ?_) hn
  rw [rMatrix_eq_sum_right] at h
  have h1 := apply_eq_zero_of_rTensor (linearIndependent_right ζ ℓ) h (⟨m, hm⟩, ⟨j, hj⟩)
  rw [map_smul, smul_eq_zero, map_sum] at h1
  simpa [hℓ, hc] using h1

/-- A linear map that kills the right factors of the R-matrix kills `E ^ m K ^ n`. -/
theorem apply_E_mul_K (h : D.lTensor _ (rMatrix ζ ℓ) = 0) (hm : m < ℓ) (hn : n < ℓ)
    (hc : thetaCoeff ζ m ≠ 0) : D (E ζ ℓ ^ m * K ζ ℓ ^ n) = 0 := by
  have : NeZero ℓ := ⟨(order_pos ℓ).ne'⟩
  have hℓ : (ℓ : k) ≠ 0 := hζ.out.neZero'.ne
  refine eq_zero_of_sum_smul ζ ℓ (u := fun n => D (E ζ ℓ ^ m * K ζ ℓ ^ n)) (fun j hj => ?_) hn
  rw [rMatrix_eq_sum_left] at h
  have h1 := apply_eq_zero_of_lTensor (linearIndependent_left ζ ℓ) h (⟨m, hm⟩, ⟨j, hj⟩)
  rw [map_smul, smul_eq_zero, map_sum] at h1
  simpa [hℓ, hc] using h1

/-- **The coproduct is determined by the R-matrix.**  Among the algebra maps `Δ` from `u_ζ(sl₂)` to
its square only the coproduct satisfies `(Δ ⊗ id)(R) = R₁₃ R₂₃` and `(id ⊗ Δ)(R) = R₁₃ R₁₂` for the
R-matrix `R_ζ`. -/
theorem forall_eq_comul_iff (Δ : SmallSlTwo ζ ℓ →ₐ[k] SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ) :
    (∀ x, Δ x = (hopfAlgebra ζ ℓ).comul x) ↔
      Δ.toLinearMap.rTensor (SmallSlTwo ζ ℓ) (rMatrix ζ ℓ) =
          Hopf.leg13 k (rMatrix ζ ℓ) * Hopf.leg23 k (rMatrix ζ ℓ) ∧
        (TensorProduct.assoc k (SmallSlTwo ζ ℓ) (SmallSlTwo ζ ℓ) (SmallSlTwo ζ ℓ)).symm
            (Δ.toLinearMap.lTensor (SmallSlTwo ζ ℓ) (rMatrix ζ ℓ)) =
          Hopf.leg13 k (rMatrix ζ ℓ) * Hopf.leg12 k (rMatrix ζ ℓ) := by
  have hR := isUniversalRMatrix ζ ℓ
  constructor
  · intro h
    have h' : Δ.toLinearMap = Coalgebra.comul := LinearMap.ext h
    rw [h']
    exact ⟨hR.comul_fst, hR.comul_snd⟩
  · rintro ⟨h1, h2⟩
    let D : SmallSlTwo ζ ℓ →ₗ[k] SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ :=
      Δ.toLinearMap - Coalgebra.comul
    have hr : D.rTensor _ (rMatrix ζ ℓ) = 0 := by
      rw [LinearMap.rTensor_sub, LinearMap.sub_apply, h1, hR.comul_fst, sub_self]
    have hl : D.lTensor _ (rMatrix ζ ℓ) = 0 := by
      rw [LinearMap.lTensor_sub, LinearMap.sub_apply, sub_eq_zero]
      exact (TensorProduct.assoc k _ _ _).symm.injective (h2.trans hR.comul_snd.symm)
    have h0 : thetaCoeff ζ 0 ≠ 0 := by simp [thetaCoeff, QuantumGroup.qFactorial]
    have hD {x : SmallSlTwo ζ ℓ} (hx : D x = 0) : Δ x = Bialgebra.comulAlgHom k _ x :=
      sub_eq_zero.1 hx
    suffices h : Δ = Bialgebra.comulAlgHom k _ from fun x => by rw [h]; rfl
    rcases (Nat.one_le_iff_ne_zero.2 (order_pos ℓ).ne').eq_or_lt with hℓ | hℓ
    · have hE := E_pow ζ ℓ
      have hF := F_pow ζ ℓ
      have hK := K_pow ζ ℓ
      rw [← hℓ, pow_one] at hE hF hK
      subst hℓ
      exact algHom_ext ζ 1 (by rw [hE, map_zero, map_zero]) (by rw [hF, map_zero, map_zero])
        (by rw [hK, map_one, map_one])
    · have h1 : thetaCoeff ζ 1 ≠ 0 := by
        have h2 := (isPrimitiveRoot_sq ζ ℓ).ne_one hℓ
        have h3 : (ζ : k)⁻¹ - ζ ≠ 0 := fun h => h2 (by
          rw [sq]
          nth_rewrite 1 [← sub_eq_zero.1 h]
          exact inv_mul_cancel₀ ζ.ne_zero)
        simpa [thetaCoeff, QuantumGroup.qFactorial, QuantumGroup.qInt_one] using h3
      refine algHom_ext ζ ℓ (hD ?_) (hD ?_) (hD ?_)
      · simpa using apply_E_mul_K ζ ℓ hl hℓ (order_pos ℓ) h1
      · simpa using apply_F_mul_K ζ ℓ hr hℓ (order_pos ℓ) h1
      · simpa using apply_F_mul_K ζ ℓ hr (order_pos ℓ) hℓ h0

end Checks.SmallCoproduct
