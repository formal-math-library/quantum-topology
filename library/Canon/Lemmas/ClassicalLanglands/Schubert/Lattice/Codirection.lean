/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.BlockEigenvalues
import Canon.RingTheory.LaurentSeries.Derivation

/-!
# Lattices that a matrix keeps

A matrix `a` over `K⟦t⟧` keeps a lattice `g K⟦t⟧ⁿ`. The residue of the trace of `a g' g⁻¹`, the
codirection of the lattice, is expressed by the elementary divisors and the eigenvalues of `a (0)`.
If `a` commutes with `t ^ w` and `w` is the value of an additive map on the eigenvalues, then this
codirection singles out the lattice `t ^ w K⟦t⟧ⁿ` among those that are not longer.

## Main results

* `LaurentSeries.coeff_trace_mul_derivationT_mul_inv`: the codirection.
* `LaurentSeries.exists_eq_diagonal_mul`: the lattice with the codirection of `t ^ w`.
-/

open Matrix
open scoped PowerSeries LaurentSeries

namespace LaurentSeries

/-- The derivative of a power series is that of the Laurent series. -/
theorem derivative_coe {R : Type*} [CommRing R] (f : R⟦X⟧) :
    derivative R (f : R⸨X⸩) = (PowerSeries.derivative R f : R⟦X⟧) := by
  ext m
  rw [derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right,
    PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_trichotomy m (-1) with h | rfl | h
  · rw [if_pos (by omega), if_pos (by omega), smul_zero]
  · simp
  · rw [if_neg (by omega), if_neg (by omega), PowerSeries.coeff_derivative]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
    rw [show ((m : ℤ) + 1).natAbs = m + 1 by omega, Int.natAbs_natCast]
    simp [mul_comm]

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem derivationT_coe (f : K⟦X⟧) :
    derivationT K K (f : K⸨X⸩) = (PowerSeries.derivative K f : K⟦X⟧) :=
  derivative_coe f

omit [DecidableEq n] in
/-- The trace of a product of matrices of power series has no residue. -/
theorem coeff_trace_map (a : Matrix n n K⟦X⟧) :
    (a.map (HahnSeries.ofPowerSeries ℤ K)).trace.coeff (-1) = 0 := by
  rw [Matrix.trace, HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun i _ => (PowerSeries.coeff_coe _ _).trans (if_pos (by omega))

omit [DecidableEq n] in
/-- The derivative of a product of matrices of series. -/
theorem map_derivationT_mul {m : Type*} (a : Matrix m n K⸨X⸩) (b : Matrix n m K⸨X⸩) :
    (a * b).map (derivationT K K) =
      a.map (derivationT K K) * b + a * b.map (derivationT K K) := by
  ext i j : 1
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

omit [DecidableEq n] in
/-- The first coefficient of a product with a matrix of power series, on the left. -/
theorem coeff_map_mul {m : Type*} (a : Matrix n n K⟦X⟧) {x : Matrix n m K⸨X⸩} {j : ℤ}
    (hx : ∀ i k, ∀ l < j, (x i k).coeff l = 0) :
    (a.map (HahnSeries.ofPowerSeries ℤ K) * x).map (·.coeff j) =
      a.map PowerSeries.constantCoeff * x.map (·.coeff j) := by
  ext i k
  simp only [map_apply, mul_apply, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h0 : PowerSeries.constantCoeff (a i l) = (a i l : K⸨X⸩).coeff 0 := by
    rw [PowerSeries.coeff_coe]; simp
  rw [HahnSeries.coeff_mul, h0]
  refine Finset.sum_eq_single (0, j) (fun p hp hne => ?_) fun hp => ?_
  · obtain ⟨-, -, hp⟩ := Finset.mem_antidiagonal.1 hp
    rcases lt_trichotomy p.1 0 with h | h | h
    · rw [PowerSeries.coeff_coe, if_pos h, zero_mul]
    · exact absurd (Prod.ext h (by omega)) hne
    · rw [hx l k p.2 (by omega), mul_zero]
  · by_contra h
    exact hp (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, zero_add j⟩)

/-- A matrix of power series and its inverse, as matrices of Laurent series. -/
theorem map_mul_map_inv (u : GL n K⟦X⟧) : u.1.map (HahnSeries.ofPowerSeries ℤ K) *
    u⁻¹.1.map (HahnSeries.ofPowerSeries ℤ K) = 1 := by
  rw [← Matrix.map_mul, Units.mul_inv]
  simp

/-- The conjugates of a matrix and of its action on the lattice by the elementary divisors. -/
theorem map_conj_mul_diagonal {a b : Matrix n n K⟦X⟧} {ν : n → ℤ}
    {h h' : GL n K⟦X⟧} {g : Matrix n n K⸨X⸩}
    (hg : g = h.1.map (HahnSeries.ofPowerSeries ℤ K) *
      diagonal (fun i ↦ HahnSeries.single (ν i) 1) * h'.1.map (HahnSeries.ofPowerSeries ℤ K))
    (hab : a.map (HahnSeries.ofPowerSeries ℤ K) * g = g * b.map (HahnSeries.ofPowerSeries ℤ K)) :
    (h⁻¹.1 * a * h.1).map (HahnSeries.ofPowerSeries ℤ K) *
        diagonal (fun i ↦ HahnSeries.single (ν i) 1) =
      diagonal (fun i ↦ HahnSeries.single (ν i) 1) *
        (h'.1 * b * h'⁻¹.1).map (HahnSeries.ofPowerSeries ℤ K) := by
  have hinv := map_mul_map_inv h'
  set φ := HahnSeries.ofPowerSeries ℤ K
  have h1 := congrArg (fun z => h⁻¹.1.map φ * z * h'⁻¹.1.map φ) hab
  simp only [hg, mul_assoc, hinv, mul_one] at h1
  rw [← mul_assoc (h⁻¹.1.map φ) (h.1.map φ), mul_eq_one_comm.1 (map_mul_map_inv h), one_mul] at h1
  simp only [Matrix.map_mul, mul_assoc]
  exact h1

/-- The codirection of a lattice that a matrix keeps, in terms of its elementary divisors. -/
theorem coeff_trace_mul_derivationT_mul_inv {a b : Matrix n n K⟦X⟧} {ν : n → ℤ}
    {h h' : GL n K⟦X⟧} {g : Matrix n n K⸨X⸩}
    (hg : g = h.1.map (HahnSeries.ofPowerSeries ℤ K) *
      diagonal (fun i ↦ HahnSeries.single (ν i) 1) * h'.1.map (HahnSeries.ofPowerSeries ℤ K))
    (hab : a.map (HahnSeries.ofPowerSeries ℤ K) * g = g * b.map (HahnSeries.ofPowerSeries ℤ K)) :
    (a.map (HahnSeries.ofPowerSeries ℤ K) * g.map (derivationT K K) * g⁻¹).trace.coeff (-1) =
      ∑ i, ν i * PowerSeries.constantCoeff ((h⁻¹.1 * a * h.1) i i) := by
  have hct := map_conj_mul_diagonal hg hab
  set φ := HahnSeries.ofPowerSeries ℤ K
  set c := h⁻¹.1 * a * h.1 with hc
  set b' := h'.1 * b * h'⁻¹.1
  set T : Matrix n n K⸨X⸩ := diagonal fun i => HahnSeries.single (ν i) 1
  set T' : Matrix n n K⸨X⸩ := diagonal fun i => HahnSeries.single (-ν i) 1
  have hT : T * T' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i : 1
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    rfl
  have hgi : g⁻¹ = h'⁻¹.1.map φ * T' * h⁻¹.1.map φ := by
    refine inv_eq_right_inv ?_
    rw [hg]
    calc h.1.map φ * T * h'.1.map φ * (h'⁻¹.1.map φ * T' * h⁻¹.1.map φ)
        = h.1.map φ * (T * (h'.1.map φ * h'⁻¹.1.map φ) * T') * h⁻¹.1.map φ := by
          simp only [mul_assoc]
      _ = 1 := by rw [map_mul_map_inv, mul_one, hT, mul_one, map_mul_map_inv]
  have hderiv : ∀ u : Matrix n n K⟦X⟧, (u.map φ).map (derivationT K K) =
      (u.map (PowerSeries.derivative K)).map φ := fun u => by
    ext i j : 1
    exact derivationT_coe (u i j)
  have hac : a.map φ * h.1.map φ = h.1.map φ * c.map φ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hc, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  -- the three parts of the derivative
  have hsum : a.map φ * g.map (derivationT K K) * g⁻¹ =
      (a * h.1.map (PowerSeries.derivative K) * h⁻¹.1).map φ +
      h.1.map φ * (c.map φ * (T.map (derivationT K K) * T')) * h⁻¹.1.map φ +
      h.1.map φ * T * (b' * h'.1.map (PowerSeries.derivative K) * h'⁻¹.1).map φ *
        (T' * h⁻¹.1.map φ) := by
    have hK : ∀ Z, h'.1.map φ * (h'⁻¹.1.map φ * Z) = Z := fun Z => by
      rw [← mul_assoc, map_mul_map_inv, one_mul]
    have hTZ : ∀ Z, T * (T' * Z) = Z := fun Z => by rw [← mul_assoc, hT, one_mul]
    rw [hgi, hg, map_derivationT_mul, map_derivationT_mul, hderiv, hderiv]
    simp only [mul_add, add_mul]
    congr 1
    · congr 1
      · simp only [Matrix.map_mul, mul_assoc, hK, hTZ]
      · rw [← mul_assoc (h.1.map φ), ← hac]
        simp only [mul_assoc, hK]
    · rw [Matrix.map_mul, Matrix.map_mul]
      refine Eq.trans (b := a.map φ * h.1.map φ * T *
        ((h'.1.map (PowerSeries.derivative K)).map φ * h'⁻¹.1.map φ * (T' * h⁻¹.1.map φ)))
          (by simp only [mul_assoc]) ?_
      rw [hac, mul_assoc (h.1.map φ), hct]
      simp only [mul_assoc]
  have h3 : T' * h⁻¹.1.map φ * (h.1.map φ * T) = 1 := by
    rw [mul_assoc, ← mul_assoc (h⁻¹.1.map φ), mul_eq_one_comm.1 (map_mul_map_inv h), one_mul,
      mul_eq_one_comm.1 hT]
  have hD : T.map (derivationT K K) * T' = diagonal fun i => HahnSeries.single (-1) (ν i : K) := by
    rw [diagonal_map (map_zero _), diagonal_mul_diagonal]
    congr 1
    ext i : 1
    rw [derivationT_apply, derivative_apply, hasseDeriv_single, HahnSeries.single_mul_single,
      mul_one, Ring.choose_one_right, zsmul_one, show ν i - (1 : ℕ) + -ν i = -1 by omega]
  rw [hsum, trace_add, trace_add, HahnSeries.coeff_add, HahnSeries.coeff_add, coeff_trace_map,
    zero_add, trace_mul_comm _ (h⁻¹.1.map φ), ← mul_assoc (h⁻¹.1.map φ),
    mul_eq_one_comm.1 (map_mul_map_inv h), one_mul, hD, trace_mul_comm _ (T' * h⁻¹.1.map φ),
    ← mul_assoc (T' * h⁻¹.1.map φ), h3, one_mul, coeff_trace_map, add_zero, Matrix.trace,
    HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, mul_diagonal, HahnSeries.coeff_mul_single, sub_self, mul_comm]
  exact congrArg _ ((PowerSeries.coeff_coe _ _).trans (by simp))

variable [IsAlgClosed K]

/-- A matrix of series that intertwines two matrices of power series has no polar part, if its poles
lie only at places where these have different eigenvalues. -/
theorem coeff_eq_zero_of_map_mul_eq {a b : Matrix n n K⟦X⟧} {x : Matrix n n K⸨X⸩} {w ν : n → ℤ}
    {ℓ : K →+ ℚ}
    (hℓ : ∀ (μ : K) (v : n → K), a.map PowerSeries.constantCoeff *ᵥ v = μ • v →
      ∀ i, v i ≠ 0 → ℓ μ = w i)
    (hb : ∀ i k, ν i < ν k → PowerSeries.constantCoeff (b i k) = 0)
    (hν : ∀ k, ∀ μ ∈ ((b.map PowerSeries.constantCoeff).toSquareBlock ν (ν k)).charpoly.roots,
      ℓ μ = ν k)
    (hx : ∀ i k, ∀ l < ν k - w i, (x i k).coeff l = 0)
    (h : a.map (HahnSeries.ofPowerSeries ℤ K) * x = x * b.map (HahnSeries.ofPowerSeries ℤ K))
    (i k : n) {l : ℤ} (hl : l < 0) : (x i k).coeff l = 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := (Set.finite_range fun p : n × n => ν p.2 - w p.1).bddBelow
  obtain ⟨j, ⟨hj, i₀, k₀, hj₀⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun j => j < 0 ∧ ∃ i k, (x i k).coeff j ≠ 0)
    ⟨m, fun j ⟨_, i, k, hj⟩ => (hm ⟨(i, k), rfl⟩).trans
      (not_lt.1 fun hlt => hj (hx i k j hlt))⟩ ⟨l, hl, i, k, hne⟩
  have hlow : ∀ i k, ∀ l < j, (x i k).coeff l = 0 := fun i k l hlj => by_contra fun h0 =>
    absurd (hmin l ⟨hlj.trans hj, i, k, h0⟩) (not_le.2 hlj)
  have h1 := congrArg (fun z : Matrix n n K⸨X⸩ => z.map (·.coeff j)) h
  have h2 : (x * b.map (HahnSeries.ofPowerSeries ℤ K)).map (·.coeff j) =
      x.map (·.coeff j) * b.map PowerSeries.constantCoeff := by
    rw [← transpose_inj, ← transpose_map, transpose_mul, transpose_mul, ← transpose_map,
      ← transpose_map, ← transpose_map, coeff_map_mul (x := xᵀ) _ fun i k => hlow k i]
  rw [coeff_map_mul a hlow, h2] at h1
  refine hj₀ (congrFun (congrFun (eq_zero_of_mul_eq_mul hℓ hb hν (fun i k hik => ?_) h1) i₀) k₀)
  by_contra hle
  exact hik (hx i k j (by omega))

/-- Let `a` be a matrix over `K⟦t⟧` that commutes with the diagonal matrix `w`, such that `ℓ` sends
the eigenvalues of `a (0)` to those of `w`. A lattice `g K⟦t⟧ⁿ` that `a` keeps, whose elementary
divisors have at most the length of `w`, and whose codirection `res tr (a g' g⁻¹)` is that of
`t ^ w`, is `t ^ w K⟦t⟧ⁿ`. -/
theorem exists_eq_diagonal_mul {w : n → ℤ} {a b : Matrix n n K⟦X⟧}
    (ha : ∀ i j, w i ≠ w j → a i j = 0) {ℓ : K →+ ℚ}
    (hℓ : ∀ (μ : K) (v : n → K), a.map PowerSeries.constantCoeff *ᵥ v = μ • v →
      ∀ i, v i ≠ 0 → ℓ μ = w i)
    {ν : n → ℤ} (hν : ∑ i, ν i ^ 2 ≤ ∑ i, w i ^ 2) {h h' : GL n K⟦X⟧} {g : Matrix n n K⸨X⸩}
    (hg : g = h.1.map (HahnSeries.ofPowerSeries ℤ K) *
      diagonal (fun i ↦ HahnSeries.single (ν i) 1) * h'.1.map (HahnSeries.ofPowerSeries ℤ K))
    (hab : a.map (HahnSeries.ofPowerSeries ℤ K) * g = g * b.map (HahnSeries.ofPowerSeries ℤ K))
    (hres : (a.map (HahnSeries.ofPowerSeries ℤ K) * g.map (derivationT K K) *
      g⁻¹).trace.coeff (-1) = ∑ i, w i * PowerSeries.constantCoeff (a i i)) :
    ∃ c : GL n K⟦X⟧, g = diagonal (fun i ↦ HahnSeries.single (w i) 1) *
      c.1.map (HahnSeries.ofPowerSeries ℤ K) := by
  rw [coeff_trace_mul_derivationT_mul_inv hg hab] at hres
  have hct := map_conj_mul_diagonal hg hab
  set φ := HahnSeries.ofPowerSeries ℤ K
  set c := h⁻¹.1 * a * h.1 with hc
  set b' := h'.1 * b * h'⁻¹.1 with hb'
  have hcb : ∀ i k m, (φ (c i k)).coeff m = (φ (b' i k)).coeff (m + ν k - ν i) := fun i k m => by
    have h1 := congrArg (fun z : Matrix n n K⸨X⸩ => (z i k).coeff (m + ν k)) hct
    rwa [mul_diagonal, diagonal_mul, HahnSeries.coeff_mul_single, HahnSeries.coeff_single_mul,
      mul_one, one_mul, add_sub_cancel_right] at h1
  have h0 : ∀ f : K⟦X⟧, PowerSeries.constantCoeff f = (f : K⸨X⸩).coeff 0 := fun f => by
    rw [PowerSeries.coeff_coe]; simp
  have hneg : ∀ (f : K⟦X⟧) (m : ℤ), m < 0 → (f : K⸨X⸩).coeff m = 0 := fun f m hm => by
    rw [PowerSeries.coeff_coe, if_pos hm]
  -- the eigenvalues on the steps of the flag of the lattice
  obtain ⟨hroots, hsum⟩ := BlockTriangular.apply_eq_of_mem_roots (ν := ν)
    (c := c.map PowerSeries.constantCoeff) (fun i j hij => by rw [map_apply, ha i j hij, map_zero])
    hℓ (fun i k hik => by rw [map_apply, h0, hcb, hneg _ _ (by omega)]) (by
      have h1 : c.map PowerSeries.constantCoeff =
          (GeneralLinearGroup.map PowerSeries.constantCoeff h)⁻¹.1 *
            a.map PowerSeries.constantCoeff *
              (GeneralLinearGroup.map PowerSeries.constantCoeff h).1 := by
        rw [hc, Matrix.map_mul, Matrix.map_mul, ← map_inv]
        rfl
      rw [h1, coe_units_inv, charpoly_units_conj']) hres hν
  -- the lattice in the coordinates of `t ^ w`
  set T : Matrix n n K⸨X⸩ := diagonal fun i ↦ HahnSeries.single (ν i) 1
  set W : Matrix n n K⸨X⸩ := diagonal fun i ↦ HahnSeries.single (w i) 1 with hW
  set x : Matrix n n K⸨X⸩ := .of fun i k => HahnSeries.single (ν k - w i) 1 * φ (h.1 i k) with hx'
  have hdx : h.1.map φ * T = W * x := by
    ext i k : 1
    rw [mul_diagonal, hW, diagonal_mul, hx', of_apply, ← mul_assoc, HahnSeries.single_mul_single,
      add_sub_cancel, one_mul, mul_comm, map_apply]
  have hWa : W * a.map φ = a.map φ * W := by
    ext i k : 1
    rw [hW, mul_diagonal, diagonal_mul, map_apply]
    by_cases hik : w i = w k
    · rw [hik, mul_comm]
    · rw [ha i k hik, map_zero, mul_zero, zero_mul]
  have hac : a.map φ * h.1.map φ = h.1.map φ * c.map φ := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hc, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hx : a.map φ * x = x * b'.map φ := by
    have h1 : W * (a.map φ * x) = W * (x * b'.map φ) := by
      rw [← mul_assoc, hWa, mul_assoc, ← hdx, ← mul_assoc, hac, mul_assoc, hct, ← mul_assoc, hdx,
        mul_assoc]
    ext i k : 1
    have h2 := congrFun (congrFun h1 i) k
    rw [diagonal_mul, diagonal_mul] at h2
    exact mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) h2
  have hint := coeff_eq_zero_of_map_mul_eq hℓ (b := b') (ν := ν)
    (fun i k hik => by
      have h1 := hcb i k (ν i - ν k)
      rw [hneg _ _ (by omega), sub_add_cancel, sub_self] at h1
      rw [h0, h1])
    (fun k => by
      have h1 : (b'.map PowerSeries.constantCoeff).toSquareBlock ν (ν k) =
          (c.map PowerSeries.constantCoeff).toSquareBlock ν (ν k) := by
        ext i l : 1
        have h2 := hcb i l 0
        rw [i.2, l.2, zero_add, sub_self] at h2
        change PowerSeries.constantCoeff (b' i l) = PowerSeries.constantCoeff (c i l)
        rw [h0, h0, h2]
      rw [h1]
      exact hroots k)
    (fun i k l hl => by
      rw [hx', of_apply, HahnSeries.coeff_single_mul, hneg _ _ (by omega), mul_zero]) hx
  -- it is integral, with an invertible determinant
  set x₀ : Matrix n n K⟦X⟧ := .of fun i k => PowerSeries.mk fun m => (x i k).coeff m with hx₀
  have hx₀x : x₀.map φ = x := by
    ext i k : 1
    ext m
    refine (PowerSeries.coeff_coe _ _).trans ?_
    split_ifs with hm
    · exact (hint i k hm).symm
    · rw [hx₀, of_apply, PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hm)]
  have hdet : x₀.det = h.1.det := by
    have hprod : ∀ f : n → ℤ, ∀ s : Finset n, ∏ i ∈ s, HahnSeries.single (f i) (1 : K) =
        HahnSeries.single (∑ i ∈ s, f i) 1 := fun f s => by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, HahnSeries.single_mul_single, mul_one]
    have h1 := congrArg det hdx
    rw [det_mul, det_mul, hW, det_diagonal, det_diagonal, hprod, hprod, hsum, mul_comm] at h1
    refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) ?_
    have h2 := mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero) h1
    rw [← hx₀x] at h2
    exact (φ.map_det x₀).trans (h2.symm.trans (φ.map_det h.1).symm)
  refine ⟨.mk'' x₀ (by rw [hdet]; exact h.isUnit.map detMonoidHom) * h', ?_⟩
  rw [hg, hdx, ← hx₀x, mul_assoc, ← Matrix.map_mul]
  rfl

end LaurentSeries
