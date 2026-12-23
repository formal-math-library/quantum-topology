/-
The polynomial of a banded link with twists in its bands.
-/
import Canon.CyclicExpansion.LinkPolynomial
import Canon.CyclicExpansion.Sanity
import Canon.Lemmas.Checks.WRT.BandTwist

/-!
# The polynomial of a banded link up to units

Full twists in the bands of a banded link multiply its polynomial by a unit of `ℤ[A, A⁻¹]`, so the
polynomial of a coloured link without bands is defined up to a unit:
marche-santharoubane-asymptotics, p. 5.

## Main result

* `Checks.CyclicExpansion.isLinkPolynomial_twist`
-/

open scoped Manifold ContDiff
open Polynomial CyclicExpansion

noncomputable section

namespace Checks.CyclicExpansion

/-- A product of powers of twist factors is a power of the variable up to sign. -/
theorem exists_prod_twistFactor {k : ℕ} (n : Fin k → ℕ) (κ : Fin k → ℤ) :
    ∃ N S : ℤ, ∀ (R : Type) [CommRing R] (U : Rˣ),
      ∏ j, WRT.twistFactor U (n j) ^ κ j = (-1) ^ N * U ^ S := by
  suffices h : ∀ s : Finset (Fin k), ∃ N S : ℤ, ∀ (R : Type) [CommRing R] (U : Rˣ),
      ∏ j ∈ s, WRT.twistFactor U (n j) ^ κ j = (-1) ^ N * U ^ S from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun R _ U => by simp⟩
  | insert j s hj ih =>
    obtain ⟨N, S, h⟩ := ih
    refine ⟨n j * κ j + N, n j * (n j + 2) * κ j + S, fun R _ U => ?_⟩
    rw [Finset.prod_insert hj, h, WRT.twistFactor, mul_zpow, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, zpow_add, zpow_add]
    push_cast
    exact mul_mul_mul_comm _ _ _ _

/-- The negative of a sequence with a cyclic expansion has the negative polynomial. -/
theorem hasCyclicExpansionWith_neg {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    {P : LaurentPolynomial ℤ} (h : HasCyclicExpansionWith x P) :
    HasCyclicExpansionWith (fun p => -x p) (-P) := by
  obtain ⟨β, f, C, p₀, hf, hb⟩ := h
  refine ⟨β, fun α => (-1 : ℝ) • f α, C, p₀, fun α => smul_mem_classC _ (hf α),
    fun p hp hev => ?_⟩
  have hsum : cyclicSum p β (fun α => (-1 : ℝ) • f α) = -cyclicSum p β f := by
    simp only [cyclicSum, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, neg_smul,
      finsum_neg_distrib, Finset.sum_neg_distrib, smul_neg]
  refine le_of_eq_of_le ?_ (hb p hp hev)
  rw [hsum, map_neg, map_neg, ← coeffNorm_neg]
  congr 1
  ring

/-- The generator of the field at the level `p`, as a unit. -/
theorem isUnit_root {p : ℕ} (hp : p ≠ 0) :
    IsUnit (AdjoinRoot.root (cyclotomic (2 * p) ℚ)) :=
  IsUnit.of_mul_eq_one (-AdjoinRoot.root _ ^ (p - 1)) (by
    rw [mul_neg, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hp),
      root_pow_eq_neg_one_rat p hp, neg_neg])

/-- The powers of the unit `T` of the Laurent polynomials. -/
theorem unit_T_zpow (S : ℤ) :
    (((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ S : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) = LaurentPolynomial.T S := by
  have h (n : ℕ) : (((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ n : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ) = LaurentPolynomial.T n := by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, LaurentPolynomial.T_pow, mul_one]
  obtain ⟨n, rfl | rfl⟩ := S.eq_nat_or_neg
  · rw [zpow_natCast, h]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [h, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {k : ℕ} {K : Knot.Link (𝓡 3) M k}

/-- **The polynomial of a banded link up to units.**  `κ j` full twists in the band of the `j`-th
component, of colour `c j`, multiply the polynomial by the unit `∏ j, μ_{c j - 1} ^ κ j` of
`ℤ[A, A⁻¹]`, where `μ_n = (-1) ^ n A ^ (n (n + 2))`. -/
theorem isLinkPolynomial_twist {o : Manifold.Orientation (𝓡 3) M} {TK : Knot.Tube K}
    (hTK : TK.PreservesOrientation o) {c : Fin k → ℕ} {P : LaurentPolynomial ℤ}
    (h : IsLinkPolynomial o TK c P) (κ : Fin k → ℤ) :
    IsLinkPolynomial o (TK.twist κ) c
      (((∏ j, WRT.twistFactor (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit (c j - 1) ^ κ j :
        (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) * P) := by
  obtain ⟨tr, htr, hP⟩ := h
  obtain ⟨N, S, hNS⟩ := exists_prod_twistFactor (fun j => c j - 1) κ
  let y (p : ℕ) : AdjoinRoot (cyclotomic (2 * p) ℚ) :=
    if hp : p ≠ 0 then (((isUnit_root hp).unit ^ S : (AdjoinRoot (cyclotomic (2 * p) ℚ))ˣ) :
      AdjoinRoot (cyclotomic (2 * p) ℚ)) * tr p else 0
  have hy : HasCyclicExpansionWith y (LaurentPolynomial.T S * P) := by
    refine hP.of_toReal_eq_zpow_mul S 1 fun p hp _ => ?_
    have hp0 : p ≠ 0 := by omega
    have hU : Units.map (toReal p : _ →* _) (isUnit_root hp0).unit = rootUnit p :=
      Units.ext (AdjoinRoot.map_root _ _ _ (map_cyclotomic _ _).symm.dvd)
    rw [← hU, ← map_zpow]
    simp only [y, dif_pos hp0, map_mul]
    rfl
  rw [hNS, Units.val_mul, unit_T_zpow]
  have htr' (r : ℕ) (hr : 3 ≤ r) (A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ)
      (hA : (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _) :
      WRT.IsColouredLinkTrace A r o (TK.twist κ) c ((((-1) ^ N :
        (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ) : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) *
          y (2 * r)) := by
    have h := BandTwist.isColouredLinkTrace_twist hTK (htr r hr A hA) κ
    rw [← Units.coe_prod, hNS, Units.val_mul, mul_assoc] at h
    have hA' : A = (isUnit_root (p := 2 * r) (by omega)).unit := Units.ext hA
    simp only [y, dif_pos (show 2 * r ≠ 0 by omega)]
    rwa [← hA']
  rcases Int.even_or_odd N with hN | hN
  · refine ⟨y, fun r hr A hA => ?_, ?_⟩
    · have h := htr' r hr A hA
      rwa [hN.neg_one_zpow, Units.val_one, one_mul] at h
    · rwa [hN.neg_one_zpow, Units.val_one, one_mul]
  · have hneg (R : Type) [CommRing R] : (((-1) ^ N : Rˣ) : R) = -1 := by
      obtain ⟨m, rfl⟩ := hN
      rw [zpow_add, (even_two_mul m).neg_one_zpow, one_mul, zpow_one, Units.val_neg, Units.val_one]
    refine ⟨fun p => -y p, fun r hr A hA => ?_, ?_⟩
    · have h := htr' r hr A hA
      rwa [hneg, neg_one_mul] at h
    · rw [hneg, neg_one_mul, neg_mul]
      exact hasCyclicExpansionWith_neg hy

end Checks.CyclicExpansion
