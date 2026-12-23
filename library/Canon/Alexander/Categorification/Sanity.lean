import Canon.Alexander.Categorification
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.ConwayNormalized
import Canon.Lemmas.Alexander.LaurentExpansion
import Canon.Lemmas.LaurentPolynomial.Derivative

/-!
# Tests for categorifications of `Δ_K(t) / (1 - t) ^ 2`

* Forms of the definition: the Alexander polynomial may be quantified universally, since a knot
  has exactly one normalised Alexander polynomial; the numbers `c_k` are the coefficients of the
  one Laurent series `F` with `(1 - t) ^ 2 * F = Δ_K`; explicitly
  `c_k = ∑_{j ≤ k} (k - j + 1) a_j` for `Δ_K = ∑ a_j t ^ j`.
* Free families: the free abelian groups on index types `ι k ε` categorify the series exactly
  when the types are finite and `|ι k 0| - |ι k 1| = c_k`.
* Values: for the trefoil, `c_k` is `k + 1` for `k ≥ 0`, `1` for `k = -1` and `0` below, the
  series `t⁻¹ + 1 + 2 t + 3 t ^ 2 + …`; for the unknot, `c_k` is `k + 1` for `k ≥ 0` and `0`
  below; for the torus knot `T(2, 5)` the series is
  `t⁻² + t⁻¹ + 2 + 2 t + 3 t ^ 2 + 4 t ^ 3 + …`.
* Examples: the groups `ℤ ^ (c_k)` in even degree, for the trefoil and for the unknot.
* Properties: isomorphic families categorify together; the column Euler characteristics of two
  categorifications of one knot agree; for every knot they are `k + 1` for all large `k` and
  `0` for all small `k`, and some column has a non-zero Euler characteristic; the mirror image
  of the trefoil has the same categorifications as the trefoil.
* Non-examples: a family of trivial groups; a categorification with its two parities
  exchanged; a categorification of the trefoil, for the unknot; free groups with a column of
  infinite rank, although the ranks that Lean assigns give the right differences.
-/

namespace Knot.Link.AlexanderCategorificationSanity

open scoped LaurentPolynomial Manifold

open LaurentPolynomial Metric

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-! ### Forms of the definition -/

/-- The Alexander polynomial may be quantified universally: the Euler characteristics of the
columns are the coefficients of the expansion for every normalised Alexander polynomial of the
knot, of which there is exactly one. -/
theorem isAlexanderCategorification_iff_forall {H : ℤ → ZMod 2 → Type*}
    [∀ k ε, AddCommGroup (H k ε)] :
    K.IsAlexanderCategorification H ↔ (∀ k ε, Module.Finite ℤ (H k ε)) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ →
        ∀ k : ℤ, (Module.finrank ℤ (H k 0) : ℤ) - Module.finrank ℤ (H k 1) =
          (Alexander.doublePoleExpansion Δ).coeff k := by
  obtain ⟨Δ₀, h₀, hu⟩ := Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized K
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨Δ₀, h₀, h Δ₀ h₀⟩⟩
  rintro ⟨Δ, hΔ, h⟩ Δ' hΔ'
  rw [hu Δ' hΔ', ← hu Δ hΔ]
  exact h

/-- The source's form: the numbers `c_k` are the coefficients of a formal Laurent series `F`
with `(1 - t) ^ 2 * F = Δ_K`. -/
theorem isAlexanderCategorification_iff_one_sub_sq_mul {H : ℤ → ZMod 2 → Type*}
    [∀ k ε, AddCommGroup (H k ε)] :
    K.IsAlexanderCategorification H ↔ (∀ k ε, Module.Finite ℤ (H k ε)) ∧
      ∃ (Δ : ℤ[T;T⁻¹]) (F : LaurentSeries ℤ),
        Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧
        (1 - HahnSeries.single 1 1 : LaurentSeries ℤ) ^ 2 * F = HahnSeries.ofFinsupp Δ.coeff ∧
        ∀ k : ℤ, (Module.finrank ℤ (H k 0) : ℤ) - Module.finrank ℤ (H k 1) = F.coeff k := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨Δ, hΔ, h⟩
    refine ⟨Δ, _, hΔ, ?_, h⟩
    rw [Alexander.doublePoleExpansion, mul_left_comm,
      LaurentSeries.one_sub_single_sq_mul_mk_succ, mul_one]
  · rintro ⟨Δ, F, hΔ, hF, h⟩
    refine ⟨Δ, hΔ, ?_⟩
    rw [Alexander.doublePoleExpansion,
      ← LaurentSeries.eq_mul_mk_succ_of_one_sub_single_sq_mul_eq hF]
    exact h

/-- The explicit form: for `Δ_K = ∑ a_j t ^ j` the Euler characteristic of the column `k` is
`∑_{j ≤ k} (k - j + 1) a_j`. -/
theorem isAlexanderCategorification_iff_sum {H : ℤ → ZMod 2 → Type*}
    [∀ k ε, AddCommGroup (H k ε)] :
    K.IsAlexanderCategorification H ↔ (∀ k ε, Module.Finite ℤ (H k ε)) ∧
      ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧
        ∀ k : ℤ, (Module.finrank ℤ (H k 0) : ℤ) - Module.finrank ℤ (H k 1) =
          Δ.coeff.sum fun j a => if j ≤ k then a * (k - j + 1) else 0 := by
  refine and_congr_right fun _ => exists_congr fun Δ => and_congr_right fun _ =>
    forall_congr' fun k => ?_
  rw [Alexander.doublePoleExpansion, LaurentSeries.coeff_ofFinsupp_mul_mk_succ]

/-! ### Free families -/

/-- The free abelian groups on the index types `ι k ε` categorify the series exactly when every
`ι k ε` is finite and `|ι k 0| - |ι k 1|` is the coefficient `c_k`. -/
theorem isAlexanderCategorification_finsupp_iff (ι : ℤ → ZMod 2 → Type) :
    K.IsAlexanderCategorification (fun k ε => ι k ε →₀ ℤ) ↔ (∀ k ε, Finite (ι k ε)) ∧
      ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧
        ∀ k : ℤ, (Nat.card (ι k 0) : ℤ) - Nat.card (ι k 1) =
          (Alexander.doublePoleExpansion Δ).coeff k := by
  refine and_congr (forall_congr' fun k => forall_congr' fun ε => ?_)
    (exists_congr fun Δ => and_congr_right fun _ => forall_congr' fun k => ?_)
  · rw [Module.finite_finsupp_self_iff]
    exact or_iff_right (not_subsingleton ℤ)
  · rw [Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ι k 0)),
      Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ι k 1))]

/-- For a knot whose normalised Alexander polynomial is `Δ₀`, the free abelian groups of ranks
`n k ε` categorify the series exactly when `n k 0 - n k 1` is the coefficient of `t ^ k` in the
expansion of `Δ₀ / (1 - t) ^ 2`. -/
theorem isAlexanderCategorification_fin_iff {Δ₀ : ℤ[T;T⁻¹]}
    (hK : ∀ Δ, Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ↔ Δ = Δ₀)
    (n : ℤ → ZMod 2 → ℕ) :
    K.IsAlexanderCategorification (fun k ε => Fin (n k ε) →₀ ℤ) ↔
      ∀ k : ℤ, (n k 0 : ℤ) - n k 1 = (Alexander.doublePoleExpansion Δ₀).coeff k := by
  rw [isAlexanderCategorification_finsupp_iff]
  simp only [Nat.card_fin]
  refine ⟨?_, fun h => ⟨fun k ε => inferInstance, Δ₀, (hK Δ₀).2 rfl, h⟩⟩
  rintro ⟨-, Δ, hΔ, h⟩
  rwa [(hK Δ).1 hΔ] at h

/-! ### Values -/

/-- The expansion for the trefoil, `(t - 1 + t⁻¹) / (1 - t) ^ 2 = t⁻¹ + 1 + 2 t + 3 t ^ 2 + …`:
free groups of ranks `n k ε` categorify it exactly when `n k 0 - n k 1` is `k + 1` for `k ≥ 0`,
`1` for `k = -1` and `0` for `k < -1`. -/
theorem isAlexanderCategorification_trefoil_iff (h : Int.gcd 2 3 = 1) (n : ℤ → ZMod 2 → ℕ) :
    (Knot.torusKnot 2 3 h).IsAlexanderCategorification (fun k ε => Fin (n k ε) →₀ ℤ) ↔
      ∀ k : ℤ, (n k 0 : ℤ) - n k 1 = if 0 ≤ k then k + 1 else if k = -1 then 1 else 0 :=
  (isAlexanderCategorification_fin_iff
    (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h) n).trans
    (forall_congr' fun k => by
      rw [show (Alexander.doublePoleExpansion (T 1 - 1 + T (-1))).coeff k = _ from
        LaurentSeries.coeff_ofFinsupp_coeff_trefoil_mul_mk_succ k])

/-- The expansion for the unknot, `1 / (1 - t) ^ 2 = 1 + 2 t + 3 t ^ 2 + …`: free groups of
ranks `n k ε` categorify it exactly when `n k 0 - n k 1` is `k + 1` for `k ≥ 0` and `0` for
`k < 0`. -/
theorem isAlexanderCategorification_unknot_iff (n : ℤ → ZMod 2 → ℕ) :
    Knot.unknot.toSphere.IsAlexanderCategorification (fun k ε => Fin (n k ε) →₀ ℤ) ↔
      ∀ k : ℤ, (n k 0 : ℤ) - n k 1 = if 0 ≤ k then k + 1 else 0 :=
  (isAlexanderCategorification_fin_iff
    Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff n).trans
    (forall_congr' fun k => by
      rw [show (Alexander.doublePoleExpansion 1).coeff k = _ from
        LaurentSeries.coeff_ofFinsupp_coeff_one_mul_mk_succ k])

/-- The expansion for the torus knot `T(2, 5)`,
`(t² - t + 1 - t⁻¹ + t⁻²) / (1 - t) ^ 2 = t⁻² + t⁻¹ + 2 + 2 t + 3 t ^ 2 + 4 t ^ 3 + …`. -/
theorem isAlexanderCategorification_torusKnot_two_five_iff (h : Int.gcd 2 5 = 1)
    (n : ℤ → ZMod 2 → ℕ) :
    (Knot.torusKnot 2 5 h).IsAlexanderCategorification (fun k ε => Fin (n k ε) →₀ ℤ) ↔
      ∀ k : ℤ, (n k 0 : ℤ) - n k 1 =
        if 2 ≤ k then k + 1 else if 0 ≤ k then 2 else if -2 ≤ k then 1 else 0 :=
  (isAlexanderCategorification_fin_iff
    (Alexander.isAlexanderPolynomial_torusKnot_two_five_and_isConwayNormalized_iff h) n).trans
    (forall_congr' fun k => by
      rw [show (Alexander.doublePoleExpansion (T 2 - T 1 + 1 - T (-1) + T (-2))).coeff k = _
        from LaurentSeries.coeff_ofFinsupp_coeff_cinquefoil_mul_mk_succ k])

/-! ### Examples -/

/-- The trefoil: the groups `ℤ ^ (c_k)` in even degree, with `c_(-1) = 1` and `c_k = k + 1` for
`k ≥ 0`, and nothing in odd degree, categorify `Δ(t) / (1 - t) ^ 2`. -/
theorem isAlexanderCategorification_trefoil (h : Int.gcd 2 3 = 1) :
    (Knot.torusKnot 2 3 h).IsAlexanderCategorification
      (fun k ε => Fin (if ε = 0 then (if k = -1 then 1 else (k + 1).toNat) else 0) →₀ ℤ) := by
  refine (isAlexanderCategorification_trefoil_iff h _).2 fun k => ?_
  have h1 : ¬ ((1 : ZMod 2) = 0) := by decide
  rw [if_pos rfl, if_neg h1]
  split_ifs <;> omega

/-- The unknot: the groups `ℤ ^ (k + 1)` in even degree for `k ≥ 0`, and nothing else,
categorify `1 / (1 - t) ^ 2`. -/
theorem isAlexanderCategorification_unknot :
    Knot.unknot.toSphere.IsAlexanderCategorification
      (fun k ε => Fin (if ε = 0 then (k + 1).toNat else 0) →₀ ℤ) := by
  refine (isAlexanderCategorification_unknot_iff _).2 fun k => ?_
  have h1 : ¬ ((1 : ZMod 2) = 0) := by decide
  rw [if_pos rfl, if_neg h1]
  split_ifs <;> omega

/-- A categorification with odd part: for the unknot, the groups `ℤ ^ (k + 4)` in even degree
and `ℤ ^ 3` in odd degree, in the columns `k ≥ 0`. -/
theorem isAlexanderCategorification_unknot_odd :
    Knot.unknot.toSphere.IsAlexanderCategorification
      (fun k ε => Fin (if 0 ≤ k then (if ε = 0 then (k + 4).toNat else 3) else 0) →₀ ℤ) := by
  refine (isAlexanderCategorification_unknot_iff _).2 fun k => ?_
  have h1 : ¬ ((1 : ZMod 2) = 0) := by decide
  rw [if_pos rfl, if_neg h1]
  split_ifs <;> omega

/-! ### Properties -/

/-- Families of isomorphic groups categorify the series together. -/
theorem isAlexanderCategorification_congr {H H' : ℤ → ZMod 2 → Type*}
    [∀ k ε, AddCommGroup (H k ε)] [∀ k ε, AddCommGroup (H' k ε)]
    (e : ∀ k ε, H k ε ≃+ H' k ε) :
    K.IsAlexanderCategorification H ↔ K.IsAlexanderCategorification H' := by
  refine and_congr (forall_congr' fun k => forall_congr' fun ε =>
    Module.Finite.equiv_iff (e k ε).toIntLinearEquiv)
    (exists_congr fun Δ => and_congr_right fun _ => forall_congr' fun k => ?_)
  rw [(e k 0).toIntLinearEquiv.finrank_eq, (e k 1).toIntLinearEquiv.finrank_eq]

/-- The Euler characteristics of the columns are determined by the knot: two categorifications
for one knot have the same ones. -/
theorem finrank_sub_finrank_eq_of_isAlexanderCategorification {H H' : ℤ → ZMod 2 → Type*}
    [∀ k ε, AddCommGroup (H k ε)] [∀ k ε, AddCommGroup (H' k ε)]
    (h : K.IsAlexanderCategorification H) (h' : K.IsAlexanderCategorification H') (k : ℤ) :
    (Module.finrank ℤ (H k 0) : ℤ) - Module.finrank ℤ (H k 1) =
      (Module.finrank ℤ (H' k 0) : ℤ) - Module.finrank ℤ (H' k 1) := by
  obtain ⟨Δ₀, h₀, -⟩ := Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized K
  rw [(isAlexanderCategorification_iff_forall.1 h).2 Δ₀ h₀ k,
    (isAlexanderCategorification_iff_forall.1 h').2 Δ₀ h₀ k]

/-- For every knot the Euler characteristic of the column `k` of a categorification is `k + 1`
for all large `k`: the series agrees with `1 / (1 - t) ^ 2` far out, as `Δ_K(1) = 1` and
`Δ_K'(1) = 0`. -/
theorem exists_forall_ge_finrank_sub_finrank_eq {H : ℤ → ZMod 2 → Type*}
    [∀ k ε, AddCommGroup (H k ε)] (h : K.IsAlexanderCategorification H) :
    ∃ N : ℤ, ∀ k ≥ N, (Module.finrank ℤ (H k 0) : ℤ) - Module.finrank ℤ (H k 1) = k + 1 := by
  obtain ⟨-, Δ, hΔ, hk⟩ := h
  obtain ⟨N, hN⟩ := LaurentSeries.exists_forall_ge_coeff_ofFinsupp_mul_mk_succ Δ.coeff
  refine ⟨N, fun k hkN => ?_⟩
  have h1 : (Δ.coeff.sum fun _ a => a) = 1 := by
    rw [← LaurentPolynomial.eval₂_one_eq_sum]
    exact hΔ.2.2
  have h2 : (Δ.coeff.sum fun j a => j * a) = 0 := by
    have h3 := LaurentPolynomial.eval₂_one_derivative Δ
    rw [LaurentPolynomial.eval₂_one_derivative_of_invert_eq hΔ.2.1] at h3
    rw [h3]
    exact Finsupp.sum_congr fun j _ => (smul_eq_mul j _).symm
  rw [hk k, Alexander.doublePoleExpansion, hN k hkN, h1, h2, mul_one, sub_zero]

/-- The columns of a categorification have Euler characteristic `0` for all small `k`: the
series has finitely many negative powers. -/
theorem exists_forall_le_finrank_sub_finrank_eq_zero {H : ℤ → ZMod 2 → Type*}
    [∀ k ε, AddCommGroup (H k ε)] (h : K.IsAlexanderCategorification H) :
    ∃ N : ℤ, ∀ k ≤ N, (Module.finrank ℤ (H k 0) : ℤ) - Module.finrank ℤ (H k 1) = 0 := by
  obtain ⟨-, Δ, -, hk⟩ := h
  obtain ⟨N, hN⟩ := LaurentSeries.exists_forall_le_coeff_ofFinsupp_mul_mk_succ_eq_zero Δ.coeff
  exact ⟨N, fun k hkN => (hk k).trans (hN k hkN)⟩

/-- Some column of a categorification has a non-zero Euler characteristic. -/
theorem exists_finrank_sub_finrank_ne_zero {H : ℤ → ZMod 2 → Type*}
    [∀ k ε, AddCommGroup (H k ε)] (h : K.IsAlexanderCategorification H) :
    ∃ k : ℤ, (Module.finrank ℤ (H k 0) : ℤ) - Module.finrank ℤ (H k 1) ≠ 0 := by
  obtain ⟨-, Δ, hΔ, hk⟩ := h
  have hne : Δ.coeff ≠ 0 := fun h0 =>
    Alexander.IsConwayNormalized.ne_zero hΔ.2 (AddMonoidAlgebra.coeff_injective h0)
  obtain ⟨k, hk0⟩ := LaurentSeries.exists_coeff_ofFinsupp_mul_mk_succ_ne_zero hne
  exact ⟨k, by rw [hk k]; exact hk0⟩

/-- The mirror image `T(-3, 2)` of the trefoil has the same categorifications as the trefoil
`T(2, 3)`: the Alexander polynomial does not see the mirror image. -/
theorem isAlexanderCategorification_mirror_trefoil_iff (h : Int.gcd 2 3 = 1)
    (h' : Int.gcd (-3) 2 = 1) {H : ℤ → ZMod 2 → Type*} [∀ k ε, AddCommGroup (H k ε)] :
    (Knot.torusKnot (-3) 2 h').IsAlexanderCategorification H ↔
      (Knot.torusKnot 2 3 h).IsAlexanderCategorification H := by
  refine and_congr_right fun _ => exists_congr fun Δ => and_congr_left fun _ => ?_
  exact (Alexander.isAlexanderPolynomial_torusKnot_neg_three_two_and_isConwayNormalized_iff
    h' Δ).trans
    (Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h Δ).symm

/-! ### Non-examples -/

/-- A family of trivial groups categorifies the series of no knot. -/
theorem not_isAlexanderCategorification_of_subsingleton {H : ℤ → ZMod 2 → Type*}
    [∀ k ε, AddCommGroup (H k ε)] [∀ k ε, Subsingleton (H k ε)] :
    ¬ K.IsAlexanderCategorification H := by
  intro h
  obtain ⟨k, hk⟩ := exists_finrank_sub_finrank_ne_zero h
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton] at hk
  exact hk (by simp)

/-- The parity matters: a family whose even and odd parts are the odd and even parts of a
categorification is not a categorification. -/
theorem not_isAlexanderCategorification_of_swap {H H' : ℤ → ZMod 2 → Type*}
    [∀ k ε, AddCommGroup (H k ε)] [∀ k ε, AddCommGroup (H' k ε)]
    (e₀ : ∀ k, H' k 0 ≃+ H k 1) (e₁ : ∀ k, H' k 1 ≃+ H k 0)
    (h : K.IsAlexanderCategorification H) : ¬ K.IsAlexanderCategorification H' := by
  intro h'
  obtain ⟨k, hk⟩ := exists_finrank_sub_finrank_ne_zero h
  obtain ⟨Δ₀, h₀, -⟩ := Alexander.existsUnique_isAlexanderPolynomial_and_isConwayNormalized K
  have h1 := (isAlexanderCategorification_iff_forall.1 h).2 Δ₀ h₀ k
  have h2 := (isAlexanderCategorification_iff_forall.1 h').2 Δ₀ h₀ k
  rw [(e₀ k).toIntLinearEquiv.finrank_eq, (e₁ k).toIntLinearEquiv.finrank_eq] at h2
  omega

/-- The notion depends on the knot: a categorification for the trefoil is not one for the
unknot, as the column `k = -1` has Euler characteristic `1` for the trefoil and `0` for the
unknot. -/
theorem not_isAlexanderCategorification_unknot_of_trefoil (h : Int.gcd 2 3 = 1)
    {H : ℤ → ZMod 2 → Type*} [∀ k ε, AddCommGroup (H k ε)]
    (hH : (Knot.torusKnot 2 3 h).IsAlexanderCategorification H) :
    ¬ Knot.unknot.toSphere.IsAlexanderCategorification H := by
  rintro ⟨-, Δ', hΔ', hk'⟩
  obtain ⟨-, Δ, hΔ, hk⟩ := hH
  rw [(Alexander.isAlexanderPolynomial_torusKnot_two_three_and_isConwayNormalized_iff h Δ).1
    hΔ] at hk
  rw [(Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff Δ').1
    hΔ'] at hk'
  have h1 := hk (-1)
  have h2 := hk' (-1)
  rw [show (Alexander.doublePoleExpansion (T 1 - 1 + T (-1))).coeff (-1) = _ from
    LaurentSeries.coeff_ofFinsupp_coeff_trefoil_mul_mk_succ (-1)] at h1
  rw [show (Alexander.doublePoleExpansion 1).coeff (-1) = _ from
    LaurentSeries.coeff_ofFinsupp_coeff_one_mul_mk_succ (-1)] at h2
  norm_num at h1 h2
  omega

/-- Finite generation is needed. For the unknot, take the free groups of rank `k + 1` in even
degree, and in the column `k = -1` free groups of infinite rank in both degrees. The ranks that
Lean assigns to the columns (`0` for an infinite rank) have the differences `k + 1` for `k ≥ 0`
and `0` for `k < 0`, those of the unknot, and the family is no categorification. -/
theorem not_isAlexanderCategorification_unknot_of_infinite :
    (∀ k : ℤ, (Module.finrank ℤ
          ((if k = -1 then ℕ else Fin (if (0 : ZMod 2) = 0 then (k + 1).toNat else 0)) →₀ ℤ) : ℤ) -
        Module.finrank ℤ
          ((if k = -1 then ℕ else Fin (if (1 : ZMod 2) = 0 then (k + 1).toNat else 0)) →₀ ℤ) =
        if 0 ≤ k then k + 1 else 0) ∧
      ¬ Knot.unknot.toSphere.IsAlexanderCategorification
        (fun k ε => (if k = -1 then ℕ else Fin (if ε = 0 then (k + 1).toNat else 0)) →₀ ℤ) := by
  refine ⟨fun k => ?_, fun h => ?_⟩
  · rw [Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (R := ℤ)),
      Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (R := ℤ))]
    have h1 : ¬ ((1 : ZMod 2) = 0) := by decide
    rw [if_pos rfl, if_neg h1]
    by_cases hk : k = -1
    · rw [if_pos hk, if_pos hk, Nat.card_eq_zero_of_infinite, if_neg (by omega)]
      simp
    · rw [if_neg hk, if_neg hk, Nat.card_fin, Nat.card_fin]
      split_ifs <;> omega
  · have h2 := ((isAlexanderCategorification_finsupp_iff _).1 h).1 (-1) 0
    rw [if_pos rfl] at h2
    exact not_finite ℕ

end Knot.Link.AlexanderCategorificationSanity
