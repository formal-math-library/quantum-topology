import Canon.Algebra.TwistedTensorSquare
import Canon.Lemmas.NilHecke.SmallPlus.TwistedBialgebra

/-!
# The comultiplication of the positive half of small quantum `sl₂`

The source fixes the comultiplication by its value `E ⊗ 1 + 1 ⊗ E` on the generator and by its being
multiplicative for a twisted product of tensors; the library by its values on the divided powers.
There is only one map of the first kind, and it is the one of the library
(`Checks.SmallQuantumComultiplication.eq_comul_iff`).

This needs the factor `q^(-2 m n)` for exchanging `E^m` and `E^n`.  The source prints `q^(m n)`; but
as `E^p = 0`, the factor `v` for exchanging `E` with itself must satisfy `v^p = 1`
(`Checks.SmallQuantumComultiplication.pow_eq_one_of_mul`), and no odd power of `q` does.
-/

noncomputable section

open scoped TensorProduct

namespace Checks.SmallQuantumComultiplication

open SmallQuantumPlus

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- A linear map out of `u⁺_O` is known by its values on the powers of `E`. -/
theorem ext_gen_pow {M : Type*} [AddCommGroup M] [Module (SmallQuantumRing p) M]
    {f g : SmallQuantumPlus p →ₗ[SmallQuantumRing p] M} (h : ∀ n, f (gen p ^ n) = g (gen p ^ n)) :
    f = g := by
  refine (SmallQuantumPlus.basis p).ext fun i => ?_
  rw [show SmallQuantumPlus.basis p i = gen p ^ (i : ℕ) from
    (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := SmallQuantumRing p) p)).basis_eq_pow i]
  exact h i

/-- The comultiplication is the only linear map with `Δ 1 = 1 ⊗ 1` and `Δ E = E ⊗ 1 + 1 ⊗ E` that
takes products to products, where exchanging `E^m` and `E^n` costs `q^(-2 m n)`. -/
theorem eq_comul_iff [inst : GradedAlgebra (piece p)]
    (Δ : SmallQuantumPlus p →ₗ[SmallQuantumRing p]
      SmallQuantumPlus p ⊗[SmallQuantumRing p] SmallQuantumPlus p) :
    Δ = comul p ↔
      Δ 1 = 1 ⊗ₜ 1 ∧ Δ (gen p) = gen p ⊗ₜ 1 + 1 ⊗ₜ gen p ∧
        ∀ x y, Δ (x * y) = TwistedBialgebra.mul (SmallQuantumRing.q p ^ 2)
          ((AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ)) (piece p) (Δ x) (Δ y) := by
  obtain ⟨i, h⟩ := exists_gradedAlgebra_isTwistedBialgebra p
  obtain rfl : inst = i := by
    cases i
    cases inst
    congr
    exact Subsingleton.elim _ _
  have hE : comul p (gen p) = gen p ⊗ₜ 1 + 1 ⊗ₜ gen p := by
    have h1 : dividedPower p 1 = gen p := by simp [dividedPower_eq]
    rw [← h1, comul_dividedPower p hp.out.one_lt, ← dividedPower_zero_eq_one]
    simp [Finset.Nat.sum_antidiagonal_succ, add_comm]
  constructor
  · rintro rfl
    exact ⟨h.comul_one, hE, h.comul_mul⟩
  · rintro ⟨h₀, h₁, h₂⟩
    refine ext_gen_pow fun n => ?_
    induction n with
    | zero => rw [pow_zero, h₀, h.comul_one]
    | succ n ih => rw [pow_succ, h₂, h.comul_mul, ih, h₁, hE]

/-- For `p > 2` no other unit `u` lets the exchange of `E` with itself cost `u⁻¹`: the coefficient
of `E ⊗ E` in `Δ (E²)` decides. -/
theorem eq_q_sq_of_comul_mul [GradedAlgebra (piece p)] (h2 : 2 < p) {u : (SmallQuantumRing p)ˣ}
    (hu : comul p (gen p * gen p) = TwistedBialgebra.mul u
      ((AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ)) (piece p)
        (comul p (gen p)) (comul p (gen p))) :
    u = SmallQuantumRing.q p ^ 2 := by
  have hE := ((eq_comul_iff (comul p)).1 rfl).2
  have h0 : (1 : SmallQuantumPlus p) ∈ piece p 0 :=
    Submodule.subset_span (dividedPower_zero_eq_one p).symm
  have h1 : gen p ∈ piece p 1 := Submodule.subset_span (by simp [dividedPower_eq])
  have key (v : (SmallQuantumRing p)ˣ) : TwistedBialgebra.mul v
      ((AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ)) (piece p)
        (comul p (gen p)) (comul p (gen p)) = (gen p * gen p) ⊗ₜ 1 + 1 ⊗ₜ (gen p * gen p) +
          gen p ⊗ₜ gen p + ((v⁻¹ : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) •
            (gen p ⊗ₜ gen p) := by
    rw [hE.1, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      TwistedBialgebra.mul_tmul_of_mem _ _ (piece p) _ _ h0 h1,
      TwistedBialgebra.mul_tmul_of_mem _ _ (piece p) _ _ h0 h0,
      TwistedBialgebra.mul_tmul_of_mem _ _ (piece p) _ _ h1 h1,
      TwistedBialgebra.mul_tmul_of_mem _ _ (piece p) _ _ h1 h0]
    simp
    abel
  rw [hE.2, key, key, add_right_inj] at hu
  obtain ⟨e, he⟩ := exists_basis p
  have hb : (e.tensorProduct e) (⟨1, by omega⟩, ⟨1, by omega⟩) = gen p ⊗ₜ gen p := by
    rw [Module.Basis.tensorProduct_apply, he]
    simp [dividedPower_eq]
  rw [← hb] at hu
  have h := congrArg (fun x => (e.tensorProduct e).repr x (⟨1, by omega⟩, ⟨1, by omega⟩)) hu
  simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h
  exact (inv_injective (Units.ext h)).symm

/-- If `y x = v x y` and `x^(m+2) = 0`, then only two terms of the expansion of
`x^m (x + y)^(n+1)` are left. -/
theorem pow_mul_add_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {v : R} {x y : A}
    (hyx : y * x = v • (x * y)) {m : ℕ} (hx : x ^ (m + 2) = 0) (n : ℕ) :
    x ^ m * (x + y) ^ (n + 1) =
      x ^ m * y ^ (n + 1) + (∑ i ∈ Finset.range (n + 1), v ^ i) • (x ^ (m + 1) * y ^ n) := by
  have hy (n : ℕ) : y ^ n * x = v ^ n • (x * y ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, hyx, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_succ, ← pow_succ']
  induction n with
  | zero => simp [mul_add, pow_succ, add_comm]
  | succ n ih =>
    have h0 : x ^ (m + 1) * (x * y ^ n) = 0 := by
      rw [← mul_assoc, ← pow_succ, hx, zero_mul]
    rw [pow_succ (x + y), ← mul_assoc, ih, Finset.sum_range_succ _ (n + 1)]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_assoc, hy, mul_smul_comm, h0, smul_zero,
      ← pow_succ]
    rw [add_smul, ← mul_assoc (x ^ m), ← pow_succ]
    abel

/-- If `Δ 1 = 1 ⊗ 1` and `Δ E = E ⊗ 1 + 1 ⊗ E` for a linear map that takes products to products,
where exchanging `E^m` and `E^n` costs `u^(-m n)`, then `u^p = 1`. -/
theorem pow_eq_one_of_mul [GradedAlgebra (piece p)] {u : (SmallQuantumRing p)ˣ}
    {Δ : SmallQuantumPlus p →ₗ[SmallQuantumRing p]
      SmallQuantumPlus p ⊗[SmallQuantumRing p] SmallQuantumPlus p}
    (h₀ : Δ 1 = 1 ⊗ₜ 1) (h₁ : Δ (gen p) = gen p ⊗ₜ 1 + 1 ⊗ₜ gen p)
    (h₂ : ∀ x y, Δ (x * y) = TwistedBialgebra.mul u
      ((AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ)) (piece p) (Δ x) (Δ y)) :
    u ^ p = 1 := by
  let b : ℕ →+ ℕ →+ ℤ := (AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ)
  let s := TwistedBialgebra.TensorSquare.of u b (piece p)
  let x := s (gen p ⊗ₜ 1)
  let y := s (1 ⊗ₜ gen p)
  have m0 : (1 : SmallQuantumPlus p) ∈ piece p 0 :=
    Submodule.subset_span (dividedPower_zero_eq_one p).symm
  have m1 : gen p ∈ piece p 1 := Submodule.subset_span (by simp [dividedPower_eq])
  have hmul {m n : ℕ} (a d : SmallQuantumPlus p) {c e : SmallQuantumPlus p} (hc : c ∈ piece p m)
      (he : e ∈ piece p n) : s (a ⊗ₜ c) * s (e ⊗ₜ d) =
        ((u ^ (-((m * n : ℕ) : ℤ)) : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) •
          s ((a * e) ⊗ₜ (c * d)) :=
    (congrArg s (TwistedBialgebra.mul_tmul_of_mem u b (piece p) a d hc he)).trans (map_smul s _ _)
  have hx (n : ℕ) : x ^ n = s ((gen p ^ n) ⊗ₜ 1) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih => rw [pow_succ, ih, hmul _ _ m0 m1]; simp [pow_succ]
  have hy (n : ℕ) : y ^ n = s (1 ⊗ₜ (gen p ^ n)) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih => rw [pow_succ', ih, hmul _ _ m1 m0]; simp [pow_succ']
  have hΔ (n : ℕ) : (x + y) ^ n = s (Δ (gen p ^ n)) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, h₀]; rfl
    | succ n ih => rw [pow_succ, pow_succ, ih, h₂, h₁]; rfl
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hp.out.two_le
  have hyx : y * x = ((u⁻¹ : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) • (x * y) := by
    rw [hmul _ _ m1 m1, hmul _ _ m0 m0]
    simp
  have key := pow_mul_add_pow hyx (m := m) (by rw [← hm, hx, root_pow_eq_zero]; simp) (m + 1)
  rw [← hm.trans (add_assoc m 1 1).symm, hΔ, hy p, root_pow_eq_zero, map_zero, map_zero,
    TensorProduct.tmul_zero, map_zero, mul_zero, zero_add, hx, hy, hmul _ _ m0 m0] at key
  have := SmallQuantumRing.nontrivial p
  have hdim : (AdjoinRoot.powerBasis'
      (Polynomial.monic_X_pow (R := SmallQuantumRing p) p)).dim = p :=
    Polynomial.natDegree_X_pow p
  let i : Fin (AdjoinRoot.powerBasis'
    (Polynomial.monic_X_pow (R := SmallQuantumRing p) p)).dim := ⟨m + 1, by omega⟩
  have hi : gen p ^ (m + 1) = SmallQuantumPlus.basis p i := (basis_eq_pow p i).symm
  rw [hi, one_mul, mul_one, ← Module.Basis.tensorProduct_apply, ← map_smul, ← map_smul, eq_comm,
    map_eq_zero_iff s s.injective] at key
  have hsum : ∑ j ∈ Finset.range p,
      ((u⁻¹ : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) ^ j = 0 := by
    simpa using congrArg (fun t => ((SmallQuantumPlus.basis p).tensorProduct
      (SmallQuantumPlus.basis p)).repr t (i, i)) key
  have h := geom_sum_mul ((u⁻¹ : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) p
  rwa [hsum, zero_mul, eq_comm, sub_eq_zero, ← Units.val_pow_eq_pow_val, Units.val_eq_one, inv_pow,
    inv_eq_one] at h

end Checks.SmallQuantumComultiplication
