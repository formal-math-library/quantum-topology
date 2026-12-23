import Canon.Lemmas.ComplementaryLemmas.TateSen.NormalizedTrace

open Polynomial

namespace ComplementaryLemmas.TateSen

variable (p : ℕ) [hp : Fact p.Prime] {E : Type*} [NormedField E] [NormedAlgebra ℚ_[p] E]
  [IsCyclotomicExtension (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E]

/-- The Galois group of `ℚ_p(μ_{p^∞})` acts by isometries. -/
theorem norm_apply (g : Gal(E/ℚ_[p])) (x : E) : ‖g x‖ = ‖x‖ := by
  have : Algebra.IsIntegral ℚ_[p] E :=
    IsCyclotomicExtension.integral (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E
  have : Algebra.IsAlgebraic ℚ_[p] E := Algebra.IsIntegral.isAlgebraic
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p], NormedAlgebra.norm_eq_spectralNorm ℚ_[p] x,
    ← spectralNorm_eq_of_equiv]

/-- Every element of `ℚ_p(μ_{p^∞})` is fixed by a positive power of each automorphism. -/
theorem exists_pow_apply_eq (g : Gal(E/ℚ_[p])) (x : E) : ∃ N : ℕ, 0 < N ∧ (g ^ N) x = x := by
  have : Algebra.IsIntegral ℚ_[p] E :=
    IsCyclotomicExtension.integral (Set.range (p ^ · : ℕ → ℕ)) ℚ_[p] E
  have hx := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x
  let f : ℕ → (minpoly ℚ_[p] x).rootSet E := fun i => ⟨(g ^ i) x, by
    rw [mem_rootSet_of_ne (minpoly.ne_zero hx)]
    change aeval (((g ^ i : Gal(E/ℚ_[p])) : E →ₐ[ℚ_[p]] E) x) _ = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have key : ∀ i j : ℕ, i < j → (g ^ i) x = (g ^ j) x → ∃ N : ℕ, 0 < N ∧ (g ^ N) x = x := by
    refine fun i j hlt h => ⟨j - i, by omega, (g ^ i).injective ?_⟩
    rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, h]
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h : (g ^ i) x = (g ^ j) x := congrArg Subtype.val h
  exact (Nat.lt_or_gt_of_ne hij).elim (fun hlt => key i j hlt h) fun hlt => key j i hlt h.symm

variable [IsUltrametricDist E]

/-- The normalized traces are bounded by `p`. -/
theorem norm_normTrace_le (n : ℕ) (x : E) : ‖normTrace p n x‖ ≤ p * ‖x‖ := by
  have hunit : ∀ x : E, ‖x‖ ≤ 1 → ‖normTrace p n x‖ ≤ 1 := fun x hx => by
    refine unitBall_induction p (P := fun x => ‖normTrace p n x‖ ≤ 1) (by simp)
      (fun x y hx hy => ?_) (fun c k ζ hc hζ => ?_) hx
    · rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    · rw [map_smul]
      by_cases h : ζ ^ p ^ (n + 1) = 1
      · rw [normTrace_of_mem p (mem_layer p h), norm_smul,
          (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.out.pos k, hζ⟩).norm_eq_one, mul_one]
        exact hc
      · rw [normTrace_of_ne p hζ h, smul_zero, norm_zero]
        exact zero_le_one
  obtain ⟨y, rfl, hy⟩ := exists_norm_le_of_unitBall p (P := fun x y => y = normTrace p n x)
    (fun c x y hy => by rw [map_smul, hy]) (fun x hx => ⟨_, rfl, hunit x hx⟩) x
  rwa [one_mul] at hy

/-- An automorphism `γ` of `ℚ_p(μ_{p^∞})` is *transversal to the `n`-th layer* if for each root of
unity `ζ` of `p`-power order outside the layer some power of `γ` moves `ζ` but not `ζ^p`. -/
def IsTransversal (n : ℕ) (γ : Gal(E/ℚ_[p])) : Prop :=
  ∀ (k : ℕ) (ζ : E), ζ ^ p ^ k = 1 → ζ ^ p ^ (n + 1) ≠ 1 →
    ∃ e : ℕ, (γ ^ e) ζ ≠ ζ ∧ (γ ^ e) (ζ ^ p) = ζ ^ p

variable {p} {n : ℕ} {γ : Gal(E/ℚ_[p])}

/-- For `γ` transversal to the `n`-th layer each root of unity of `p`-power order outside the layer
is `γ y - y` with `y` in the kernel of the normalized trace, `‖y‖ ≤ p`. -/
theorem IsTransversal.exists_root (hγ : IsTransversal p n γ) {k : ℕ} {ζ : E} (hζ : ζ ^ p ^ k = 1)
    (hζ' : ζ ^ p ^ (n + 1) ≠ 1) : ∃ y : E, normTrace p n y = 0 ∧ γ y - y = ζ ∧ ‖y‖ ≤ p := by
  obtain ⟨e, he, he'⟩ := hγ k ζ hζ hζ'
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)] at hζ
    exact zero_ne_one hζ
  set ω : E := (γ ^ e) ζ / ζ with hω
  have hω1 : ω ≠ 1 := fun h => he (by rwa [hω, div_eq_one_iff_eq hζ0] at h)
  have hωp : ω ^ p = 1 := by rw [hω, div_pow, ← map_pow, he', div_self (pow_ne_zero _ hζ0)]
  have hprim : IsPrimitiveRoot ω (p ^ (0 + 1)) := by
    rw [zero_add, pow_one]
    exact IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime hωp hω1)
  have hωn : ‖ω - 1‖⁻¹ ≤ p := by
    have h1 := norm_sub_one_pow (p := p) hprim
    have h2 : ‖ω - 1‖ ≤ 1 := by
      by_contra h
      push Not at h
      have := one_le_pow₀ h.le (n := (p ^ (0 + 1)).totient)
      rw [h1] at this
      exact absurd this (not_le.2 (inv_lt_one_of_one_lt₀ hp1))
    have h3 := pow_le_of_le_one (norm_nonneg _) h2
      (Nat.totient_pos.2 (pow_pos hp.out.pos (0 + 1))).ne'
    rw [h1] at h3
    exact inv_le_of_inv_le₀ (by positivity) h3
  have hωe : (γ ^ e) ω = ω := by
    obtain ⟨m, hm⟩ := exists_isPrimitiveRoot p hζ
    have hnm : n + 1 < m := by
      by_contra hle
      push Not at hle
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hle
      exact hζ' (by rw [hi, pow_add, pow_mul, hm.pow_eq_one, one_pow])
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hm' : IsPrimitiveRoot (ζ ^ p) (p ^ m) := hm.pow (pow_pos hp.out.pos _) (pow_succ' p m)
    obtain ⟨i, hi⟩ := exists_pow_eq p (by omega : 1 ≤ m) hm' (η := ω) (by rwa [pow_one])
    rw [← hi, map_pow, he']
  have hωl : (ω - 1)⁻¹ ∈ layer p E n := by
    refine inv_mem (sub_mem (mem_layer p ?_) (one_mem _))
    rw [pow_succ', pow_mul, hωp, one_pow]
  set z : E := (ω - 1)⁻¹ * ζ
  have hz : normTrace p n z = 0 := by rw [normTrace_mul p hωl, normTrace_of_ne p hζ hζ', mul_zero]
  refine ⟨∑ i ∈ Finset.range e, (γ ^ i) z, ?_, ?_, ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← apply_normTrace, hz, map_zero]
  · rw [map_sum, ← Finset.sum_sub_distrib]
    have h1 : ∀ i, γ ((γ ^ i) z) - (γ ^ i) z = (γ ^ (i + 1)) z - (γ ^ i) z := fun i => by
      rw [pow_succ', AlgEquiv.mul_apply]
    simp only [h1]
    rw [Finset.sum_range_sub fun i => (γ ^ i) z]
    have h2 : (γ ^ e) ζ = ω * ζ := by rw [hω, div_mul_cancel₀ _ hζ0]
    rw [pow_zero, AlgEquiv.one_apply, map_mul, map_inv₀, map_sub, map_one, hωe, h2, ← mul_sub,
      ← sub_one_mul, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hω1), one_mul]
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [norm_apply, norm_mul, norm_inv,
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.out.pos k, hζ⟩).norm_eq_one, mul_one]
    exact hωn

/-- For `γ` transversal to the `n`-th layer every `x - R_n x` is `γ y - y` with `R_n y = 0` and
`‖y‖ ≤ p² ‖x‖`. -/
theorem IsTransversal.exists_eq (hγ : IsTransversal p n γ) (x : E) :
    ∃ y : E, (normTrace p n y = 0 ∧ γ y - y = x - normTrace p n x) ∧ ‖y‖ ≤ p * p * ‖x‖ := by
  refine exists_norm_le_of_unitBall p (C := p)
    (P := fun x y => normTrace p n y = 0 ∧ γ y - y = x - normTrace p n x)
    (fun c x y hy => ?_) (fun x hx => ?_) x
  · rw [map_smul, map_smul, map_smul, hy.1, smul_zero, ← smul_sub, ← smul_sub, hy.2]
    exact ⟨rfl, rfl⟩
  refine unitBall_induction p (P := fun x => ∃ y : E, (normTrace p n y = 0 ∧
    γ y - y = x - normTrace p n x) ∧ ‖y‖ ≤ p) ⟨0, by simp⟩ ?_ ?_ hx
  · rintro x x' ⟨y, ⟨h1, h2⟩, h3⟩ ⟨y', ⟨h1', h2'⟩, h3'⟩
    refine ⟨y + y', ⟨by rw [map_add, h1, h1', add_zero], ?_⟩,
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h3 h3')⟩
    rw [map_add, map_add, add_sub_add_comm, h2, h2', add_sub_add_comm]
  · intro c k ζ hc hζ
    by_cases h : ζ ^ p ^ (n + 1) = 1
    · exact ⟨0, ⟨map_zero _, by
        rw [map_zero, map_smul, normTrace_of_mem p (mem_layer p h), sub_self, sub_self]⟩, by simp⟩
    · obtain ⟨y, h1, h2, h3⟩ := hγ.exists_root hζ h
      refine ⟨c • y, ⟨by rw [map_smul, h1, smul_zero], ?_⟩, ?_⟩
      · rw [map_smul, map_smul, ← smul_sub, h2, normTrace_of_ne p hζ h, smul_zero, sub_zero]
      · rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h3

/-- For `γ` transversal to the `n`-th layer no non-zero element of the kernel of the normalized
trace is fixed by `γ`. -/
theorem IsTransversal.eq_zero (hγ : IsTransversal p n γ) {x : E} (hx : normTrace p n x = 0)
    (hx' : γ x = x) : x = 0 := by
  obtain ⟨y, ⟨-, hy⟩, -⟩ := hγ.exists_eq x
  rw [hx, sub_zero] at hy
  have h1 : ∀ i : ℕ, (γ ^ i) y = y + i • x := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_nsmul, hx', ← sub_add_cancel (γ y) y, hy,
        succ_nsmul]
      abel
  obtain ⟨N, hN, h⟩ := exists_pow_apply_eq p γ y
  rw [h1, add_eq_left, nsmul_eq_mul] at h
  refine (mul_eq_zero.1 h).resolve_left ?_
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  exact_mod_cast hN.ne'

/-- For `γ` transversal to the `n`-th layer `‖x‖ ≤ p² ‖γ x - x‖` on the kernel of the normalized
trace. -/
theorem IsTransversal.norm_le (hγ : IsTransversal p n γ) {x : E} (hx : normTrace p n x = 0) :
    ‖x‖ ≤ p * p * ‖γ x - x‖ := by
  have h0 : normTrace p n (γ x - x) = 0 := by
    rw [map_sub, ← apply_normTrace, hx, map_zero, sub_zero]
  obtain ⟨y, ⟨h1, h2⟩, h3⟩ := hγ.exists_eq (γ x - x)
  rw [h0, sub_zero] at h2
  have h4 : y - x = 0 := hγ.eq_zero (by rw [map_sub, h1, hx, sub_zero]) (by
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, h2])
  rwa [sub_eq_zero.1 h4] at h3

end ComplementaryLemmas.TateSen
