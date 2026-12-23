/-
The density of the constant terms of Macdonald polynomials.
-/
import Canon.Lemmas.DAHA.TypeA.ConstantTerm.Series
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# The density of the constant terms

With `F(z) = ∏ (1 - q^k z) / (1 - t q^k z)` over `k ≥ 0` and `t = v²`, the density is the product of
the `F(X_i / X_j)` over `i ≠ j`.  It is a power series in `q` and `v` with Laurent polynomials as
coefficients.

The quotient `F'(z) = F(z) / (1 - z)` has `(1 - t z) F'(z) = F(q z)`.  So the product `ε` of the
`F'(X_i / X_j)` gives the density and the functions in which `q X_i / X_j` takes the place of
`X_i / X_j` for one `i`, by multiplication with Laurent polynomials.

## Main results

* `DAHA.TypeA.exists_densityFactor`: the functions `F` and `F'`.
* `DAHA.TypeA.exists_density`: the density and its symmetries.
-/

noncomputable section

open MvPowerSeries Filter
open scoped MvPowerSeries.WithPiTopology

namespace DAHA.TypeA

variable {n : ℕ}

/-- The product `∏ (1 - q^k y)` converges. -/
theorem multipliable_one_sub [TopologicalSpace (Laurent ℚ n)]
    (y : MvPowerSeries (Fin 2) (Laurent ℚ n)) : Multipliable fun k : ℕ => 1 - X 0 ^ k * y := by
  simp only [sub_eq_add_neg]
  refine WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
    (ENat.tendsto_nhds_top_iff_natCast_lt.2 fun m => eventually_atTop.2 ⟨m + 1, fun k hk => ?_⟩)
  rw [order_neg]
  exact (Nat.cast_lt.2 hk).trans_le ((le_order_pow_of_constantCoeff_eq_zero k
    (constantCoeff_X 0)).trans (le_self_add.trans le_order_mul))

/-- Products of series that are `1` modulo `d` are `1` modulo `d`. -/
theorem dvd_prod_sub_one {ι R : Type*} [CommRing R] {d : R} {f : ι → R} (s : Finset ι)
    (h : ∀ i, d ∣ f i - 1) : d ∣ ∏ i ∈ s, f i - 1 := by
  refine s.prod_induction f (d ∣ · - 1) (fun x y hx hy => ?_) (by simp) fun i _ => h i
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
  exact dvd_add (hy.mul_left _) hx

variable (n) in
/-- The products `P(y) = ∏ (1 - q^k y)`. -/
theorem exists_qProduct :
    ∃ P : MvPowerSeries (Fin 2) (Laurent ℚ n) → MvPowerSeries (Fin 2) (Laurent ℚ n),
      (∀ m y, P y = (∏ k ∈ Finset.range m, (1 - X 0 ^ k * y)) * P (X 0 ^ m * y)) ∧
      (∀ i m y, X i ^ m ∣ P (X i ^ m * y) - 1) ∧
      ∀ φ w y y', (y, y') ∈ substitutionGraph φ w → (P y, P y') ∈ substitutionGraph φ w := by
  let : TopologicalSpace (Laurent ℚ n) := ⊥
  have : DiscreteTopology (Laurent ℚ n) := ⟨rfl⟩
  refine ⟨fun y => ∏' k : ℕ, (1 - X 0 ^ k * y), fun m y => ?_, fun i m y => ?_,
    fun φ w y y' h => isClosed_substitutionGraph.mem_of_tendsto
      ((multipliable_one_sub y).hasProd.prodMk (multipliable_one_sub y').hasProd)
      (.of_forall fun s => prod_mem fun k _ => ?_)⟩
  · have h := multipliable_one_sub (X 0 ^ m * y)
    have e : ∀ k : ℕ, 1 - X 0 ^ k * (X 0 ^ m * y) = 1 - X 0 ^ (k + m) * y := fun k => by
      rw [← mul_assoc, ← pow_add]
    simp only [e] at h ⊢
    exact (Multipliable.prod_mul_tprod_nat_mul' (f := fun k => 1 - X 0 ^ k * y) h).symm
  · have hc : IsClosed {r : MvPowerSeries (Fin 2) (Laurent ℚ n) | X i ^ m ∣ r - 1} := by
      simp only [X_pow_dvd_iff, Set.ofPred_forall]
      exact isClosed_iInter fun d => isClosed_iInter fun _ => isClosed_eq
        ((WithPiTopology.continuous_coeff _ d).comp (continuous_id.sub continuous_const))
        continuous_const
    exact hc.mem_of_tendsto (multipliable_one_sub _).hasProd (.of_forall fun s =>
      dvd_prod_sub_one s fun k => Dvd.intro (-(X 0 ^ k * y)) (by ring))
  · have hk := monomial_mem_substitutionGraph (φ := φ) (w := w) (X 0 ^ k) (i := 0) (i' := 0)
      (map_zero φ) (by simp)
    rw [pow_zero, one_mul, mon_zero, map_one, mul_one, map_pow, map_X] at hk
    have h1 := sub_mem (one_mem _) (mul_mem hk h)
    rwa [Prod.mk_mul_mk, ← Prod.mk_one_one, Prod.mk_sub_mk] at h1

/-- A substitution is compatible with inverses. -/
theorem invOfUnit_mem_substitutionGraph {φ : Exponent n ≃+ Exponent n} {w : Exponent n →+ ℤ}
    {r r' : MvPowerSeries (Fin 2) (Laurent ℚ n)} (h : (r, r') ∈ substitutionGraph φ w)
    (hr : constantCoeff r = 1) (hr' : constantCoeff r' = 1) :
    (invOfUnit r 1, invOfUnit r' 1) ∈ substitutionGraph φ w := by
  let : TopologicalSpace (Laurent ℚ n) := ⊥
  have : DiscreteTopology (Laurent ℚ n) := ⟨rfl⟩
  have key : ∀ r : MvPowerSeries (Fin 2) (Laurent ℚ n), constantCoeff r = 1 →
      HasSum (fun i => (1 - r) ^ i) (invOfUnit r 1) := fun r hr => by
    have h0 : constantCoeff (1 - r) = 0 := by simp [hr]
    have h1 := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0
    have h2 := mul_invOfUnit r 1 (by simpa using hr)
    rw [sub_sub_cancel] at h1
    rw [← left_inv_eq_right_inv h1 h2]
    exact (WithPiTopology.summable_pow_of_constantCoeff_eq_zero h0).hasSum
  exact isClosed_substitutionGraph.mem_of_tendsto ((key r hr).prodMk (key r' hr'))
    (.of_forall fun s => sum_mem fun k _ => pow_mem (sub_mem (one_mem _) h) k)

variable (n) in
/-- The functions `F(z) = ∏ (1 - q^k z) / (1 - t q^k z)` and `F'(z) = F(z) / (1 - z)`, with the
value of `F` modulo `q^m`. -/
theorem exists_densityFactor :
    ∃ F F' : MvPowerSeries (Fin 2) (Laurent ℚ n) → MvPowerSeries (Fin 2) (Laurent ℚ n),
      (∀ z, (1 - z) * F' z = F z ∧ (1 - X 1 ^ 2 * z) * F' z = F (X 0 * z)) ∧
      (∀ m z, ∃ a b, X 0 ^ m ∣ a - 1 ∧ X 0 ^ m ∣ b - 1 ∧
        F z * (∏ k ∈ Finset.range m, (1 - X 1 ^ 2 * X 0 ^ k * z)) * a =
          (∏ k ∈ Finset.range m, (1 - X 0 ^ k * z)) * b) ∧
      ∀ φ w z z', (z, z') ∈ substitutionGraph φ w → (F z, F z') ∈ substitutionGraph φ w := by
  obtain ⟨P, hP, hP1, hG⟩ := exists_qProduct n
  have hc : ∀ z, constantCoeff (P (X 1 ^ 2 * z)) = 1 := fun z => by
    obtain ⟨r, hr⟩ := hP1 1 2 z
    rw [← sub_add_cancel (P _) 1, hr]
    simp
  obtain ⟨Q, hQ, hQG⟩ : ∃ Q : MvPowerSeries (Fin 2) (Laurent ℚ n) →
      MvPowerSeries (Fin 2) (Laurent ℚ n), (∀ z, P (X 1 ^ 2 * z) * Q z = 1) ∧
      ∀ φ w z z', (z, z') ∈ substitutionGraph φ w → (Q z, Q z') ∈ substitutionGraph φ w := by
    refine ⟨fun z => invOfUnit (P (X 1 ^ 2 * z)) 1, fun z => ?_, fun φ w z z' h => ?_⟩
    · exact mul_invOfUnit (P (X 1 ^ 2 * z)) 1 (by rw [hc z, Units.val_one])
    · have hv := monomial_mem_substitutionGraph (φ := φ) (w := w) (X 1 ^ 2) (i := 0) (i' := 0)
        (map_zero φ) (by simp)
      rw [pow_zero, one_mul, mon_zero, map_one, mul_one, map_pow, map_X] at hv
      have hz := mul_mem hv h
      rw [Prod.mk_mul_mk] at hz
      exact invOfUnit_mem_substitutionGraph (hG _ _ _ _ hz) (hc z) (hc z')
  have hQ1 : ∀ z, (1 - X 1 ^ 2 * z) * Q z = Q (X 0 * z) := fun z => by
    have h := hP 1 (X 1 ^ 2 * z)
    rw [Finset.prod_range_one, pow_zero, one_mul, pow_one, mul_left_comm] at h
    linear_combination Q (X 0 * z) * hQ z - (1 - X 1 ^ 2 * z) * Q z * hQ (X 0 * z) -
      Q z * Q (X 0 * z) * h
  refine ⟨fun z => P z * Q z, fun z => P (X 0 * z) * Q z, fun z => ⟨?_, ?_⟩, fun m z =>
    ⟨P (X 0 ^ m * (X 1 ^ 2 * z)), P (X 0 ^ m * z), hP1 0 m _, hP1 0 m z, ?_⟩,
    fun φ w z z' h => ?_⟩
  · have h := hP 1 z
    rw [Finset.prod_range_one, pow_zero, one_mul, pow_one] at h
    linear_combination -Q z * h
  · linear_combination P (X 0 * z) * hQ1 z
  · have e : ∀ k, X 1 ^ 2 * X 0 ^ k * z = X 0 ^ k * (X 1 ^ 2 * z) := fun k => by ring
    simp only [e]
    linear_combination hP m z - P z * Q z * hP m (X 1 ^ 2 * z) + P z * hQ z
  · have := mul_mem (hG _ _ _ _ h) (hQG _ _ _ _ h)
    rwa [Prod.mk_mul_mk] at this

/-- The exponent of `X_(i+1) / X_(j+1)`. -/
abbrev rootExponent (p : Fin (n + 1) × Fin (n + 1)) : Exponent n := eps p.1 - eps p.2

variable (n) in
/-- The density `∏ (1 - X_i / X_j) ε`: its value modulo `q^m`, and the substitutions that permute
the factors of it or of one of the products with some `q X_i / X_j` in place of `X_i / X_j`. -/
theorem exists_density : ∃ ε : MvPowerSeries (Fin 2) (Laurent ℚ n),
    (∀ m, X 0 ^ m ∣ (∏ p ∈ Finset.univ.offDiag, (1 - C (mon (rootExponent p)))) * ε *
        (∏ k ∈ Finset.range m, ∏ p ∈ Finset.univ.offDiag,
          (1 - X 1 ^ 2 * X 0 ^ k * C (mon (rootExponent p)))) -
        ∏ k ∈ Finset.range m, ∏ p ∈ Finset.univ.offDiag,
          (1 - X 0 ^ k * C (mon (rootExponent p)))) ∧
      ∀ (φ : Exponent n ≃+ Exponent n) (w : Exponent n →+ ℤ)
        (π : Equiv.Perm (Fin (n + 1) × Fin (n + 1))) (s : Fin (n + 1) × Fin (n + 1) → ℕ),
        (∀ p, p ∈ Finset.univ.offDiag ↔ π p ∈ Finset.univ.offDiag) → (∀ p, s p = 0 ∨ s p = 1) →
        (∀ p, φ (rootExponent p) = rootExponent (π p) ∧
          (s p : ℤ) = s (π p) + w (rootExponent p)) →
        ((∏ p ∈ Finset.univ.offDiag, (1 - X 1 ^ (2 * s p) * C (mon (rootExponent p)))) * ε,
          (∏ p ∈ Finset.univ.offDiag, (1 - X 1 ^ (2 * s p) * C (mon (rootExponent p)))) * ε) ∈
            substitutionGraph φ w := by
  obtain ⟨F, F', h1, h2, h3⟩ := exists_densityFactor n
  refine ⟨∏ p ∈ Finset.univ.offDiag, F' (C (mon (rootExponent p))), fun m => ?_,
    fun φ w π s hπ hs hφ => ?_⟩
  · choose a b ha hb hab using fun p : Fin (n + 1) × Fin (n + 1) => h2 m (C (mon (rootExponent p)))
    have key := Finset.prod_congr (s₁ := Finset.univ.offDiag) rfl fun p _ => hab p
    simp only [Finset.prod_mul_distrib, ← (h1 _).1] at key
    rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ.offDiag)] at key
    have hdiff : ∀ u u' x y : MvPowerSeries (Fin 2) (Laurent ℚ n), u * x = u' * y →
        X 0 ^ m ∣ x - 1 → X 0 ^ m ∣ y - 1 → X 0 ^ m ∣ u - u' := by
      rintro u u' x y h ⟨x', hx⟩ ⟨y', hy⟩
      exact ⟨u' * y' - u * x', by linear_combination h - u * hx + u' * hy⟩
    exact hdiff _ _ _ _ key (dvd_prod_sub_one _ ha) (dvd_prod_sub_one _ hb)
  · have h : ∀ p, (1 - X 1 ^ (2 * s p) * C (mon (rootExponent p))) * F' (C (mon (rootExponent p))) =
        F (X 0 ^ s p * C (mon (rootExponent p))) := fun p => by
      rcases hs p with h | h
      · simpa [h] using (h1 (C (mon (rootExponent p)))).1
      · simpa [h] using (h1 (C (mon (rootExponent p)))).2
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun p _ => h p]
    have hr : ∏ p ∈ Finset.univ.offDiag, F (X 0 ^ s (π p) * C (mon (rootExponent (π p)))) =
        ∏ p ∈ Finset.univ.offDiag, F (X 0 ^ s p * C (mon (rootExponent p))) :=
      Finset.prod_equiv π hπ fun p _ => rfl
    have hm : (∏ p ∈ Finset.univ.offDiag, F (X 0 ^ s (π p) * C (mon (rootExponent (π p)))),
        ∏ p ∈ Finset.univ.offDiag, F (X 0 ^ s p * C (mon (rootExponent p)))) ∈
        substitutionGraph φ w := by
      rw [prod_mk_prod]
      refine prod_mem fun p _ => h3 _ _ _ _ ?_
      simpa using monomial_mem_substitutionGraph 1 (hφ p).1 (hφ p).2
    rwa [hr] at hm

end DAHA.TypeA

end
