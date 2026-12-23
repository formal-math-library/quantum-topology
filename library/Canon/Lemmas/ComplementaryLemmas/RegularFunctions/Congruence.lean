import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.PowerSeriesUnits

/-!
# The congruence subgroups of the group of invertible power series

The invertible power series that are `1` modulo `Xⁱ` form a subgroup. Every regular function on the
group of invertible power series is invariant under one of these subgroups, and the Lie algebra of
the `i`-th one consists of the multiples of `Xⁱ`.

## Main results

* `ComplementaryLemmas.RegularFunctions.congruenceSubgroup`: the subgroups.
* `ComplementaryLemmas.RegularFunctions.exists_congruenceSubgroup_invariant`: a regular function is
  invariant under one of them.
* `ComplementaryLemmas.RegularFunctions.forall_toForm_eq_zero_iff_dvd`: their Lie algebras.
-/

noncomputable section

open HopfAlgebra PowerSeries

namespace ComplementaryLemmas.RegularFunctions

variable {k : Type*} [Field k]

/-- The invertible power series that are `1` modulo `Xⁱ`. -/
def congruenceSubgroup (i : ℕ) : Subgroup k⟦X⟧ˣ where
  carrier := {u | X ^ i ∣ (u : k⟦X⟧) - 1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have h : ((u * v : k⟦X⟧ˣ) : k⟦X⟧) - 1 = u * (v - 1) + (u - 1) := by
      rw [Units.val_mul]
      ring
    exact (h ▸ (hv.mul_left _).add hu :)
  inv_mem' {u} hu := by
    have h : ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) - 1 = -(↑u⁻¹ * (u - 1)) := by
      rw [mul_sub, Units.inv_mul]
      ring
    exact (h ▸ (hu.mul_left _).neg_right :)

/-- The elements of the congruence subgroup. -/
theorem mem_congruenceSubgroup {i : ℕ} {u : k⟦X⟧ˣ} :
    u ∈ congruenceSubgroup i ↔ X ^ i ∣ (u : k⟦X⟧) - 1 :=
  Iff.rfl

/-- The coefficients of an element of the congruence subgroup. -/
theorem coeff_eq_of_mem_congruenceSubgroup {i n : ℕ} (hn : n < i) {u : k⟦X⟧ˣ}
    (hu : u ∈ congruenceSubgroup i) : coeff n (u : k⟦X⟧) = coeff n (1 : k⟦X⟧) := by
  rw [← sub_eq_zero, ← map_sub]
  exact X_pow_dvd_iff.1 hu n hn

/-- The congruence subgroups decrease. -/
theorem congruenceSubgroup_antitone : Antitone (congruenceSubgroup (k := k)) := fun _ _ h _ hu ↦
  (pow_dvd_pow X h).trans hu

/-- The product with an element of the congruence subgroup has the same first coefficients. -/
theorem coeff_mul_of_mem_congruenceSubgroup {i n : ℕ} (hn : n < i) {κ : k⟦X⟧ˣ}
    (hκ : κ ∈ congruenceSubgroup i) (u : k⟦X⟧ˣ) :
    coeff n ((u * κ : k⟦X⟧ˣ) : k⟦X⟧) = coeff n (u : k⟦X⟧) := by
  have h : ((u * κ : k⟦X⟧ˣ) : k⟦X⟧) - u = u * (κ - 1) := by
    rw [Units.val_mul]
    ring
  rw [← sub_eq_zero, ← map_sub, h]
  exact X_pow_dvd_iff.1 (hκ.mul_left _) n hn

/-- A regular function on the group of invertible power series is invariant under some congruence
subgroup. -/
theorem exists_congruenceSubgroup_invariant {f : k⟦X⟧ˣ → k}
    (hf : f ∈ (powerSeriesUnits k).toSubalgebra) :
    ∃ i : ℕ, ∀ κ ∈ congruenceSubgroup i, ∀ x, f (x * κ) = f x := by
  replace hf : f ∈ Algebra.adjoin k (powerSeriesGenerators k) := hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | ⟨n, rfl⟩
    · refine ⟨1, fun κ hκ x ↦ ?_⟩
      have := coeff_mul_of_mem_congruenceSubgroup one_pos (Subgroup.inv_mem _ hκ) x⁻¹
      simpa [mul_comm] using this
    · exact ⟨n + 1, fun κ hκ x ↦ coeff_mul_of_mem_congruenceSubgroup n.lt_succ_self hκ x⟩
  | algebraMap r => exact ⟨0, fun _ _ _ ↦ rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hg
    refine ⟨max i j, fun κ hκ x ↦ ?_⟩
    exact congrArg₂ (· + ·) (hi κ (congruenceSubgroup_antitone (le_max_left i j) hκ) x)
      (hj κ (congruenceSubgroup_antitone (le_max_right i j) hκ) x)
  | mul f g _ _ hf hg =>
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hg
    refine ⟨max i j, fun κ hκ x ↦ ?_⟩
    exact congrArg₂ (· * ·) (hi κ (congruenceSubgroup_antitone (le_max_left i j) hκ) x)
      (hj κ (congruenceSubgroup_antitone (le_max_right i j) hκ) x)

/-- The substitution that gives the first `i` coefficients their values at the unit. -/
def truncate (i : ℕ) : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k :=
  MvPolynomial.aeval fun n ↦ if n < i then .C (coeff n (1 : k⟦X⟧)) else .X n

/-- A polynomial in the coefficients that vanishes on the `i`-th congruence subgroup, `i ≠ 0`, is
zero after the substitution. -/
theorem truncate_eq_zero [Infinite k] {i : ℕ} (hi : i ≠ 0) {p : MvPolynomial ℕ k}
    (hp : ∀ κ ∈ congruenceSubgroup i, (powerSeriesUnits k).eval κ
      (MvPolynomial.aeval coeffFunction p) = 0) : truncate i p = 0 :=
  MvPolynomial.funext fun x ↦ by
    let y (n : ℕ) : k := if n < i then coeff n (1 : k⟦X⟧) else x n
    have hy : MvPolynomial.eval x (truncate i p) = MvPolynomial.eval y p := by
      have : (MvPolynomial.aeval x).comp (truncate i) = MvPolynomial.aeval (R := k) y := by
        refine MvPolynomial.algHom_ext fun n ↦ ?_
        by_cases hn : n < i <;> simp [truncate, y, hn]
      exact DFunLike.congr_fun this p
    have hu : IsUnit (PowerSeries.mk y) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
      simp [y, Nat.pos_of_ne_zero hi]
    obtain ⟨u, hu⟩ := hu
    have hu' : u ∈ congruenceSubgroup i := by
      rw [mem_congruenceSubgroup, hu, X_pow_dvd_iff]
      intro n hn
      rw [map_sub, coeff_mk, sub_eq_zero]
      simp [y, hn]
    have := hp u hu'
    rw [eval_aeval_coeffFunction, hu] at this
    simpa [hy] using this

/-- The substitution keeps the value at the unit. -/
theorem counit_aeval_truncate (i : ℕ) (p : MvPolynomial ℕ k) :
    Coalgebra.counit (R := k) (MvPolynomial.aeval (coeffFunction (k := k)) (truncate i p)) =
      Coalgebra.counit (R := k) (MvPolynomial.aeval (coeffFunction (k := k)) p) := by
  have h : ((powerSeriesUnits k).eval 1).comp
      ((MvPolynomial.aeval (coeffFunction (k := k))).comp (truncate i)) =
      ((powerSeriesUnits k).eval 1).comp (MvPolynomial.aeval coeffFunction) := by
    refine MvPolynomial.algHom_ext fun n ↦ ?_
    by_cases hn : n < i <;> simp [truncate, hn, eval_coeffFunction]
  exact DFunLike.congr_fun h p

/-- A point derivation that kills the first `i` coefficients does not see the substitution. -/
theorem toForm_aeval_truncate {i : ℕ} {ξ : PointDerivation k (powerSeriesUnits k).Ring}
    (hξ : ∀ n < i, PointDerivation.toForm k _ ξ (coeffFunction n) = 0) (p : MvPolynomial ℕ k) :
    PointDerivation.toForm k _ ξ (MvPolynomial.aeval coeffFunction (truncate i p)) =
      PointDerivation.toForm k _ ξ (MvPolynomial.aeval coeffFunction p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hn : PointDerivation.toForm k _ ξ
        (MvPolynomial.aeval coeffFunction (truncate i (.X n : MvPolynomial ℕ k))) =
        PointDerivation.toForm k _ ξ (MvPolynomial.aeval coeffFunction
          (.X n : MvPolynomial ℕ k)) := by
      by_cases hn : n < i
      · rw [MvPolynomial.aeval_X, hξ n hn, truncate, MvPolynomial.aeval_X, if_pos hn,
          ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
          PointDerivation.toForm_one, smul_zero]
      · simp [truncate, hn]
    simp only [map_mul, PointDerivation.toForm_mul, hp, hn, counit_aeval_truncate]

/-- **The Lie algebra of the `i`-th congruence subgroup** of the group of invertible power series
consists of the multiples of `Xⁱ`. -/
theorem forall_toForm_eq_zero_iff_dvd [Infinite k] (i : ℕ)
    (ξ : PointDerivation k (powerSeriesUnits k).Ring) :
    (∀ f : (powerSeriesUnits k).Ring,
      (∀ κ ∈ congruenceSubgroup i, (powerSeriesUnits k).eval κ f = 0) →
        PointDerivation.toForm k _ ξ f = 0) ↔ X ^ i ∣ powerSeriesUnitsLieEquiv ξ := by
  simp only [X_pow_dvd_iff, coeff_powerSeriesUnitsLieEquiv]
  refine ⟨fun h n hn ↦ ?_, fun h f hf ↦ ?_⟩
  · have := h (coeffFunction n - algebraMap k _ (coeff n (1 : k⟦X⟧))) fun κ hκ ↦ by
      rw [map_sub, AlgHom.commutes, eval_coeffFunction, coeff_eq_of_mem_congruenceSubgroup hn hκ]
      exact sub_self _
    rwa [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero,
      sub_zero] at this
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [show f = 0 from Ring.ext fun x ↦ (hf x (one_dvd _)).trans (map_zero _).symm, map_zero]
    obtain ⟨m, p, hp⟩ := exists_mul_pow_eq_aeval f
    have h₀ : truncate i p = 0 := truncate_eq_zero hi fun κ hκ ↦ by
      rw [← hp, map_mul, hf κ hκ, zero_mul]
    have h₁ := toForm_aeval_truncate h p
    have h₂ : Coalgebra.counit (R := k) f = 0 := hf 1 (one_mem _)
    have h₃ : Coalgebra.counit (R := k) (coeffFunction (k := k) 0 ^ m) = 1 := by
      change (powerSeriesUnits k).eval 1 _ = 1
      simp [eval_coeffFunction]
    rw [h₀, map_zero, map_zero, ← hp, PointDerivation.toForm_mul, h₂, h₃, zero_mul, zero_add,
      mul_one] at h₁
    exact h₁.symm

end ComplementaryLemmas.RegularFunctions
