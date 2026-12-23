import Canon.Lemmas.ComplementaryLemmas.FormalGroup.HazewinkelStrict

/-!
# The universal pair of a formal group law and a strict isomorphism

The series `h_{U,S}` of `MvFormalGroup.hazewinkelLogUS` is the logarithm of a formal group law over
`ℤ[U;S]`, and `h_{U,S}⁻¹(h_U(X))` has its coefficients in `ℤ[U;S]`.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open MvFormalGroup

variable {m : ℕ} (χ : HazewinkelChoice)

/-- `S_n^{(k)}` has the `k`-th powers of the entries of `S_n`. -/
theorem expand_hazewinkelS {R : Type*} [CommSemiring R] {k : ℕ} (hk : k ≠ 0) (i : Fin m)
    (n : Fin m →₀ ℕ) :
    MvPolynomial.expand k (hazewinkelS R m i n) = hazewinkelS R m i n ^ k := by
  rw [hazewinkelS, hazewinkelU]
  split_ifs
  · rw [MvPolynomial.rename_X, MvPolynomial.expand_X]
  · rw [map_one, map_one, one_pow]
  · rw [map_zero, map_zero, zero_pow hk]

/-- The coefficients of `h_{U,S}` as sums over divisors. -/
theorem hazewinkelLogCoeffUS_eq_sum {n : Fin m →₀ ℕ} (hn : n ≠ 0) (i : Fin m) :
    hazewinkelLogCoeffUS m χ n i = ∑ k ∈ divisorsOf n, ∑ l,
      MvPolynomial.rename Sum.inl (hazewinkelA m χ k i l) *
        MvPolynomial.expand k (hazewinkelS ℚ m l (quot k n)) := by
  have hset : {k : ℕ × (Fin m →₀ ℕ) | 1 ≤ k.1 ∧ k.1 • k.2 = n} =
      ((divisorsOf n).image fun k ↦ (k, quot k n) : Finset _) := by
    ext ⟨k, n'⟩
    rw [Set.mem_ofPred_eq, coe_image, Set.mem_image]
    constructor
    · rintro ⟨hk, rfl⟩
      exact ⟨k, mem_coe.2 ((mem_divisorsOf hn).2 fun l ↦ dvd_mul_right k (n' l)), by
        rw [quot_smul (Nat.one_le_iff_ne_zero.1 hk)]⟩
    · rintro ⟨k, hk, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [mem_coe, divisorsOf, mem_filter, mem_Icc] at hk
      exact ⟨hk.1.1, smul_quot hk.2⟩
  rw [hazewinkelLogCoeffUS, hset, finsum_mem_coe_finset, Finset.sum_apply,
    sum_image fun _ _ _ _ h ↦ congrArg Prod.fst h]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [divisorsOf, mem_filter, mem_Icc] at hk
  rw [Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [expand_hazewinkelS (Nat.one_le_iff_ne_zero.1 hk.1.1), Matrix.map_apply]

/-- `h_{U,S}` has no constant term. -/
theorem constantCoeff_hazewinkelLogUS (i : Fin m) : constantCoeff (hazewinkelLogUS m χ i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change hazewinkelLogCoeffUS m χ 0 i = 0
  rw [hazewinkelLogCoeffUS, finsum_mem_congr rfl (g := fun _ ↦ 0), finsum_mem_zero, Pi.zero_apply]
  rintro ⟨k, n⟩ ⟨hk, h⟩
  have hn : n = 0 := (smul_eq_zero.1 h).resolve_left (by omega)
  have hS : (fun i ↦ hazewinkelS ℚ m i n ^ k) = 0 := funext fun i ↦ by
    rw [hazewinkelS, hazewinkelU, hn, dif_neg (by simp), if_neg, map_zero, zero_pow (by omega)]
    · rfl
    · exact fun h ↦ by simpa using DFunLike.congr_fun h i
  rw [hS, Matrix.mulVec_zero]

/-- There is a formal group law over `ℤ[U;S]` with logarithm `h_{U,S}`. -/
theorem exists_hazewinkelUniversalUS :
    ∃ F : MvFormalGroup (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ) m, ∀ i,
      (hazewinkelLogUS m χ i).subst
          (fun j ↦ (F.toFun j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
        (hazewinkelLogUS m χ i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) _)) +
          (hazewinkelLogUS m χ i).subst (fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) _)) := by
  obtain ⟨F, -, hF⟩ := exists_law_of_coeff_eq χ (constantCoeff_hazewinkelLogUS χ)
    fun _ hn ↦ hazewinkelLogCoeffUS_eq_sum χ hn
  exact ⟨F, hF⟩

/-- There is a tuple `α` over `ℤ[U;S]` with `h_{U,S}(α(X)) = h_U(X)`. -/
theorem exists_hazewinkelAlphaUS :
    ∃ α : Fin m → MvPowerSeries (Fin m)
        (MvPolynomial (HazewinkelIndex m ⊕ HazewinkelIndex m) ℤ),
      (∀ i, coeff 0 (α i) = 0) ∧ ∀ i, (hazewinkelLogUS m χ i).subst
          (fun j ↦ (α j).map (MvPolynomial.map (Int.castRingHom ℚ))) =
        (hazewinkelLog m χ i).map (MvPolynomial.rename Sum.inl).toRingHom :=
  exists_iso_of_coeff_eq χ (constantCoeff_hazewinkelLogUS χ)
    fun _ hn ↦ hazewinkelLogCoeffUS_eq_sum χ hn

end ComplementaryLemmas.FunctionalEquation
