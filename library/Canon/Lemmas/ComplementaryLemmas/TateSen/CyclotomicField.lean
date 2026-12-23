import Canon.Lemmas.ComplementaryLemmas.TateSen.CyclotomicNorm
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic

open Polynomial

namespace ComplementaryLemmas.TateSen

variable (p : ℕ) [hp : Fact p.Prime] {E : Type*} [NormedField E] [NormedAlgebra ℚ_[p] E]
  [IsCyclotomicExtension (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E]

omit hp [NormedAlgebra ℚ_[p] E] [IsCyclotomicExtension (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E] in
/-- A root of unity of order dividing `p^n` is a power of any primitive `p^(n+m)`-th one. -/
theorem exists_pow_eq [hp : Fact p.Prime] {n m : ℕ} (h : n ≤ m) {ζ η : E}
    (hζ : IsPrimitiveRoot ζ (p ^ m)) (hη : η ^ p ^ n = 1) : ∃ i : ℕ, ζ ^ i = η := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := η) (by rw [pow_add, pow_mul, hη, one_pow])
  exact ⟨i, hi⟩

variable (E) in
/-- `ℚ_p(μ_{p^∞})` contains primitive `p^n`-th roots of unity. -/
theorem exists_primitiveRoot (n : ℕ) : ∃ ζ : E, IsPrimitiveRoot ζ (p ^ n) :=
  IsCyclotomicExtension.exists_isPrimitiveRoot ℚ_[p] E (Set.mem_range_self n)
    (pow_ne_zero _ hp.out.ne_zero)

/-- Every element of `ℚ_p(μ_{p^∞})` lies in `ℚ_p(ζ)` for `ζ` of large enough `p`-power order. -/
theorem exists_mem_adjoin (x : E) : ∃ N : ℕ, ∀ n ≥ N, ∀ ζ : E, IsPrimitiveRoot ζ (p ^ n) →
    x ∈ Algebra.adjoin ℚ_[p] {ζ} := by
  have hx := IsCyclotomicExtension.adjoin_roots (S := Set.range (p ^ · : ℕ → ℕ)) (A := ℚ_[p]) x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨-, ⟨k, rfl⟩, -, hk⟩ := hx
    refine ⟨k, fun n hn ζ hζ => ?_⟩
    obtain ⟨i, rfl⟩ := exists_pow_eq p hn hζ hk
    exact pow_mem (Algebra.self_mem_adjoin_singleton _ _) i
  | algebraMap r => exact ⟨0, fun _ _ _ _ => Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, fun n hn ζ hζ => add_mem (hN n (le_of_max_le_left hn) ζ hζ)
      (hM n (le_of_max_le_right hn) ζ hζ)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    exact ⟨max N M, fun n hn ζ hζ => mul_mem (hN n (le_of_max_le_left hn) ζ hζ)
      (hM n (le_of_max_le_right hn) ζ hζ)⟩

/-- The `p^{n+1}`-th cyclotomic polynomial over `ℚ_p`, shifted by one. -/
noncomputable def shiftedCyclotomic (n : ℕ) : ℚ_[p][X] :=
  (cyclotomic (p ^ (n + 1)) ℚ_[p]).comp (X + C 1)

/-- The shifted cyclotomic polynomial is monic. -/
theorem shiftedCyclotomic_monic (n : ℕ) : (shiftedCyclotomic p n).Monic :=
  (cyclotomic.monic _ _).comp_X_add_C 1

/-- The degree of the shifted cyclotomic polynomial. -/
theorem natDegree_shiftedCyclotomic (n : ℕ) :
    (shiftedCyclotomic p n).natDegree = (p ^ (n + 1)).totient := by
  rw [shiftedCyclotomic, natDegree_comp, natDegree_cyclotomic, natDegree_X_add_C, mul_one]

omit [IsCyclotomicExtension (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E] in
/-- The shifted cyclotomic polynomial vanishes at `ζ - 1`. -/
theorem aeval_shiftedCyclotomic {n : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    aeval (ζ - 1) (shiftedCyclotomic p n) = 0 := by
  rw [shiftedCyclotomic, aeval_comp, map_add, aeval_X, aeval_C, map_one, sub_add_cancel, aeval_def,
    eval₂_eq_eval_map, map_cyclotomic]
  exact hζ.isRoot_cyclotomic (pow_pos hp.out.pos _)

/-- Every element of `ℚ_p(μ_{p^∞})` is `∑_{j < φ(p^{n+1})} c_j (ζ - 1)^j` with `c_j ∈ ℚ_p`, for
`ζ` a primitive `p^{n+1}`-th root of unity, `n` large enough. -/
theorem exists_eq_sum (x : E) : ∃ N : ℕ, ∀ n ≥ N, ∀ ζ : E, IsPrimitiveRoot ζ (p ^ (n + 1)) →
    ∃ c : ℕ → ℚ_[p], x = ∑ j ∈ Finset.range (p ^ (n + 1)).totient, c j • (ζ - 1) ^ j := by
  obtain ⟨N, hN⟩ := exists_mem_adjoin p x
  refine ⟨N, fun n hn ζ hζ => ?_⟩
  have hx := hN (n + 1) (by omega) ζ hζ
  have hx' : x ∈ Algebra.adjoin ℚ_[p] {ζ - 1} := by
    refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_) hx
    have := add_mem (Algebra.self_mem_adjoin_singleton ℚ_[p] (ζ - 1)) (one_mem _)
    rwa [sub_add_cancel] at this
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨f, rfl⟩ := hx'
  have hm := shiftedCyclotomic_monic p n
  refine ⟨(f %ₘ shiftedCyclotomic p n).coeff, ?_⟩
  have h1 := aeval_modByMonic_eq_self_of_root (p := f) (aeval_shiftedCyclotomic p hζ)
  refine h1.symm.trans (aeval_eq_sum_range' ?_ _)
  rw [← natDegree_shiftedCyclotomic]
  refine natDegree_modByMonic_lt f hm fun h => ?_
  have := natDegree_shiftedCyclotomic p n
  rw [h, natDegree_one] at this
  exact (Nat.totient_pos.2 (pow_pos hp.out.pos (n + 1))).ne this

variable [IsUltrametricDist E]

/-- Induction over the unit ball of `ℚ_p(μ_{p^∞})`, the `ℤ_p`-span of the roots of unity of
`p`-power order. -/
theorem unitBall_induction {P : E → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (root : ∀ (c : ℚ_[p]) (n : ℕ) (ζ : E), ‖c‖ ≤ 1 → ζ ^ p ^ n = 1 → P (c • ζ)) {x : E}
    (hx : ‖x‖ ≤ 1) : P x := by
  obtain ⟨N, hN⟩ := exists_eq_sum p x
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot p E (N + 1)
  obtain ⟨c, rfl⟩ := hN N le_rfl ζ hζ
  have hc := fun i hi => norm_coeff_le_one (norm_sub_one_pow hζ) c hx (i := i) hi
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → E), (∀ i ∈ s, P (g i)) → P (∑ i ∈ s, g i) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simpa using zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact add _ _ (hg a (Finset.mem_insert_self a s))
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  refine hsum _ _ fun j hj => ?_
  rw [sub_eq_add_neg, add_pow, Finset.smul_sum]
  refine hsum _ _ fun i hi => ?_
  have e : c j • (ζ ^ i * (-1) ^ (j - i) * (j.choose i : E)) =
      (c j * ((-1) ^ (j - i) * (j.choose i : ℚ_[p]))) • ζ ^ i := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [e]
  refine root _ (N + 1) _ ?_ ?_
  · rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact mul_le_one₀ (hc j (Finset.mem_range.1 hj)) (norm_nonneg _)
      (by exact_mod_cast Padic.norm_int_le_one (p := p) (j.choose i))
  · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

omit [IsCyclotomicExtension (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E] in
/-- The cyclotomic polynomial of a power of `p` is the minimal polynomial over `ℚ_p` of each of its
roots. -/
theorem minpoly_eq_cyclotomic {n : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    minpoly ℚ_[p] ζ = cyclotomic (p ^ (n + 1)) ℚ_[p] := by
  have hint : IsIntegral ℚ_[p] ζ := (hζ.isIntegral (pow_pos hp.out.pos _)).tower_top
  have hint' : IsIntegral ℚ_[p] (ζ - 1) := hint.sub isIntegral_one
  have hroot : aeval ζ (cyclotomic (p ^ (n + 1)) ℚ_[p]) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hζ.isRoot_cyclotomic (pow_pos hp.out.pos _)
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (cyclotomic.monic _ _)
    (minpoly.dvd _ _ hroot) ?_).symm
  rw [natDegree_cyclotomic]
  have hdeg : (minpoly ℚ_[p] (ζ - 1)).natDegree = (minpoly ℚ_[p] ζ).natDegree := by
    have := minpoly.sub_algebraMap (A := ℚ_[p]) ζ (1 : ℚ_[p])
    rw [map_one] at this
    rw [this, natDegree_comp, natDegree_X_add_C, mul_one]
  rw [← hdeg]
  by_contra hlt
  push Not at hlt
  have h0 := minpoly.aeval ℚ_[p] (ζ - 1)
  rw [aeval_eq_sum_range' hlt] at h0
  have h1 := norm_smul_pow_le_norm_sum (norm_sub_one_pow hζ) (minpoly ℚ_[p] (ζ - 1)).coeff hlt
  rw [h0, norm_zero, (minpoly.monic hint').coeff_natDegree, one_smul, norm_pow] at h1
  have h2 := (pow_eq_zero_iff (minpoly.natDegree_pos hint').ne').1 (le_antisymm h1 (by positivity))
  have h3 := norm_sub_one_pow (p := p) hζ
  rw [h2, zero_pow (Nat.totient_pos.2 (pow_pos hp.out.pos (n + 1))).ne'] at h3
  exact (inv_pos.2 (Nat.cast_pos.2 hp.out.pos)).ne h3

/-- Two primitive `p^n`-th roots of unity are conjugate over `ℚ_p`. -/
theorem exists_algEquiv_eq {n : ℕ} {ζ η : E} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (hη : IsPrimitiveRoot η (p ^ n)) : ∃ g : Gal(E/ℚ_[p]), g ζ = η := by
  rcases n with _ | n
  · rw [pow_zero, IsPrimitiveRoot.one_right_iff] at hζ hη
    exact ⟨1, by rw [hζ, hη, map_one]⟩
  have : IsGalois ℚ_[p] E := IsCyclotomicExtension.isGalois (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E
  exact (Normal.minpoly_eq_iff_mem_orbit E).1
    ((minpoly_eq_cyclotomic p hη).trans (minpoly_eq_cyclotomic p hζ).symm)

end ComplementaryLemmas.TateSen
