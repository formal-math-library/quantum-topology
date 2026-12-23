/-
The tilde-normalisation is the quotient by the lowest monomial.
-/
import Canon.DAHA.TypeA.Superpolynomial

/-!
# The lowest monomial

Let `u` and `v` be algebraically independent roots of `q` and `t`.  A sum of monomials in them with
integral exponents is tilde-normalised by division by its lowest monomial.

## Main result

* `DAHA.TypeA.isTildeNormalization_iff_lowest`
-/

open MvPolynomial

namespace DAHA.TypeA

variable {K : Type*} [Field K] {u v : Kˣ} {d : ℕ}

/-- Monomials in independent elements, also with negative exponents, are independent. -/
private theorem eq_zero_of_sum_eq_zero (h : AlgebraicIndependent ℤ ![(u : K), (v : K)])
    {φ : ℤ × ℤ →₀ ℤ} (hφ : φ.sum (fun m c => (c : K) * ((u ^ m.1 * v ^ m.2 : Kˣ) : K)) = 0) :
    φ = 0 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ m ∈ φ.support, 0 ≤ m.1 + N ∧ 0 ≤ m.2 + N := by
    refine ⟨φ.support.sup fun m => m.1.natAbs + m.2.natAbs, fun m hm => ?_⟩
    have : m.1.natAbs + m.2.natAbs ≤ φ.support.sup fun m => m.1.natAbs + m.2.natAbs :=
      Finset.le_sup (f := fun m : ℤ × ℤ => m.1.natAbs + m.2.natAbs) hm
    omega
  let e : ℤ × ℤ → Fin 2 →₀ ℕ := fun m =>
    Finsupp.single 0 (m.1 + N).toNat + Finsupp.single 1 (m.2 + N).toNat
  have he : ∀ m ∈ φ.support, ∀ m' ∈ φ.support, e m = e m' → m = m' := fun m hm m' hm' h => by
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp only [e, Finsupp.add_apply, Finsupp.single_apply] at h0 h1
    have := hN m hm
    have := hN m' hm'
    refine Prod.ext ?_ ?_ <;> simp at h0 h1 <;> omega
  have hP : ∑ m ∈ φ.support, monomial (e m) (φ m) = (0 : MvPolynomial (Fin 2) ℤ) := by
    refine h ?_
    rw [map_zero, map_sum, ← mul_zero ((u ^ N * v ^ N : Kˣ) : K), ← hφ, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨h1, h2⟩ := hN m hm
    rw [aeval_monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
    have h3 : ∀ (w : Kˣ) {i : ℤ}, 0 ≤ i + N →
        (w : K) ^ (i + N).toNat = ((w ^ N * w ^ i : Kˣ) : K) := fun w i hi => by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg hi, zpow_add,
        zpow_natCast, mul_comm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h3 _ h1, h3 _ h2]
    push_cast
    simp
    ring
  ext m
  by_contra hm
  have hm' : m ∈ φ.support := Finsupp.mem_support_iff.2 hm
  refine hm ?_
  have h4 := congrArg (coeff (e m)) hP
  rw [coeff_sum, Finset.sum_eq_single_of_mem m hm' fun m' h' hne => ?_, coeff_monomial, if_pos rfl,
    coeff_zero] at h4
  · exact h4
  · rw [coeff_monomial, if_neg fun h5 => hne (he m' h' m hm' h5)]

/-- The exponents of `u ^ i v ^ j p(u ^ d, v ^ 2)`. -/
private theorem exists_exponents (hd : 0 < d) (p : MvPolynomial (Fin 2) ℤ) (m : ℤ × ℤ) :
    ∃ ψ : ℤ × ℤ →₀ ℤ, (∀ s : Fin 2 →₀ ℕ, ψ (m.1 + d * s 0, m.2 + 2 * s 1) = coeff s p) ∧
      (∀ m' ∈ ψ.support, m.1 ≤ m'.1 ∧ m.2 ≤ m'.2) ∧
      ψ.sum (fun m c => (c : K) * ((u ^ m.1 * v ^ m.2 : Kˣ) : K)) =
        ((u ^ m.1 * v ^ m.2 : Kˣ) : K) *
          eval₂ (Int.castRingHom K) ![(u : K) ^ d, (v : K) ^ 2] p := by
  classical
  let e : (Fin 2 →₀ ℕ) → ℤ × ℤ := fun s => (m.1 + d * s 0, m.2 + 2 * s 1)
  have he : Function.Injective e := fun s s' h => by
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 h
    have h0' := mul_left_cancel₀ (Int.natCast_ne_zero.2 hd.ne') (add_left_cancel h0)
    have h1' := mul_left_cancel₀ two_ne_zero (add_left_cancel h1)
    ext i
    fin_cases i
    exacts [Int.natCast_inj.1 h0', Int.natCast_inj.1 h1']
  let ψ : ℤ × ℤ →₀ ℤ := ∑ s ∈ p.support, Finsupp.single (e s) (coeff s p)
  refine ⟨ψ, fun s => ?_, fun m' hm' => ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    by_cases hs : s ∈ p.support
    · rw [Finset.sum_eq_single_of_mem s hs fun s' _ hne => Finsupp.single_eq_of_ne fun h =>
        hne (he h).symm]
      exact Finsupp.single_eq_same
    · rw [notMem_support_iff.1 hs]
      exact Finset.sum_eq_zero fun s' hs' => Finsupp.single_eq_of_ne fun h => hs (he h ▸ hs')
  · obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hm')
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs)
    exact ⟨le_add_of_nonneg_right (by positivity), le_add_of_nonneg_right (by positivity)⟩
  · let L : (ℤ × ℤ →₀ ℤ) →+ K := Finsupp.liftAddHom fun m =>
      (AddMonoidHom.mulRight ((u ^ m.1 * v ^ m.2 : Kˣ) : K)).comp (Int.castAddHom K)
    refine (map_sum L _ _).trans ?_
    rw [eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine (Finsupp.liftAddHom_apply_single _ _ _).trans ?_
    have h0 : u ^ (m.1 + d * s 0) = u ^ m.1 * (u ^ d) ^ s 0 := by
      rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
    have h1 : v ^ (m.2 + 2 * s 1) = v ^ m.2 * (v ^ 2) ^ s 1 := by
      rw [zpow_add, zpow_mul, zpow_natCast, zpow_ofNat]
    change ((coeff s p : ℤ) : K) * ((u ^ (m.1 + d * s 0) * v ^ (m.2 + 2 * s 1) : Kˣ) : K) = _
    rw [h0, h1, Fin.prod_univ_two]
    push_cast
    simp only [eq_intCast]
    ring!

/-- **The tilde-normalisation is the quotient by the lowest monomial.**  Let `q = u ^ d` and
`t = v ^ 2` for algebraically independent `u` and `v`, and let `F` be a sum of monomials
`φ (i, j) u ^ i v ^ j` with integral coefficients and exponents.  Then `p` is the
tilde-normalisation of `F` exactly when `F` has a lowest monomial `u ^ i v ^ j`, whose exponents are
at most those of all the others, and `p(q, t)` is the quotient of `F` by it. -/
theorem isTildeNormalization_iff_lowest (hd : 0 < d)
    (h : AlgebraicIndependent ℤ ![(u : K), (v : K)]) (φ : ℤ × ℤ →₀ ℤ)
    (p : MvPolynomial (Fin 2) ℤ) :
    IsTildeNormalization u v d (φ.sum fun m c => (c : K) * ((u ^ m.1 * v ^ m.2 : Kˣ) : K)) p ↔
      ∃ m ∈ φ.support, (∀ m' ∈ φ.support, m.1 ≤ m'.1 ∧ m.2 ≤ m'.2) ∧
        (φ.sum fun m c => (c : K) * ((u ^ m.1 * v ^ m.2 : Kˣ) : K)) /
          ((u ^ m.1 * v ^ m.2 : Kˣ) : K) =
            eval₂ (Int.castRingHom K) ![(u : K) ^ d, (v : K) ^ 2] p := by
  have key : ∀ m : ℤ × ℤ, (φ.sum fun m c => (c : K) * ((u ^ m.1 * v ^ m.2 : Kˣ) : K)) =
      ((u ^ m.1 * v ^ m.2 : Kˣ) : K) * eval₂ (Int.castRingHom K) ![(u : K) ^ d, (v : K) ^ 2] p →
      φ m = coeff 0 p ∧ ∀ m' ∈ φ.support, m.1 ≤ m'.1 ∧ m.2 ≤ m'.2 := fun m hm => by
    obtain ⟨ψ, h1, h2, h3⟩ := exists_exponents (u := u) (v := v) hd p m
    obtain rfl : φ = ψ := sub_eq_zero.1 (eq_zero_of_sum_eq_zero h (by
      rw [Finsupp.sum_sub_index (fun _ _ _ => by push_cast; ring), hm, h3, sub_self]))
    exact ⟨by simpa using h1 0, h2⟩
  constructor
  · rintro ⟨-, -, hp, a, b, hF⟩
    obtain ⟨h1, h2⟩ := key (a, b) (by simpa using hF)
    exact ⟨(a, b), Finsupp.mem_support_iff.2 (h1 ▸ hp), h2, by
      rw [div_eq_iff (Units.ne_zero _), mul_comm]; simpa using hF⟩
  · rintro ⟨m, hm, -, hF⟩
    rw [div_eq_iff (Units.ne_zero _), mul_comm] at hF
    exact ⟨hd, h, (key m hF).1 ▸ Finsupp.mem_support_iff.1 hm, m.1, m.2, by simpa using hF⟩

end DAHA.TypeA
