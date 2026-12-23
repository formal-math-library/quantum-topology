import Canon.Lemmas.ComplementaryLemmas.FiniteAdele.TateSystem

/-!
# Linearity over the finite adeles

A linear form over `ℚ` on the compatible systems with fractions which has a bounded denominator on
the systems without fractions is linear over the finite adeles: it is determined by its values on
`L`.

## Main results

* `ComplementaryLemmas.FiniteAdele.IsTateSystem.exists_eq_add_nsmul`: a compatible system is an element of
  `L` up to a multiple of `n`.
* `ComplementaryLemmas.FiniteAdele.eq_apply_tateEquiv`: the linearity.
-/

open IsDedekindDomain Module
open scoped FiniteAdeleRing TensorProduct

noncomputable section

namespace ComplementaryLemmas.FiniteAdele

variable {P ι L V : Type*} [CommGroup P] [AddCommGroup L] [AddCommGroup V] [Module ℚ V]
  {T : Subgroup (ℕ+ → P)} {τ : L →+ Additive T} (h : IsTateSystem T τ)

include h in
/-- A compatible system is an element of `L` up to a multiple of `n`. -/
theorem IsTateSystem.exists_eq_add_nsmul (t : Additive T) (n : ℕ+) :
    ∃ l t', t = τ l + (n : ℕ) • t' := by
  obtain ⟨l, hl⟩ := h.exists_eq n (t.toMul.1 n) (h.pow_eq_one _ n)
  let x : T := (t - τ l).toMul
  have hx : x.1 n = 1 := by
    change t.toMul.1 n / (τ l).toMul.1 n = 1
    rw [hl, div_self']
  have hx' := ((h.mem_iff _).1 x.2).2
  refine ⟨l, .ofMul ⟨fun m => x.1 (m * n), (h.mem_iff _).2
    ⟨by rw [one_mul, hx], fun m k => ?_⟩⟩, ?_⟩
  · rw [mul_right_comm, hx']
  · rw [← sub_eq_iff_eq_add']
    refine Additive.toMul.injective (Subtype.ext (funext fun m => ?_))
    exact (hx' m n).symm

/-- A linear form over the finite adeles has a bounded denominator on a lattice. -/
theorem exists_forall_mul_apply_mem [Finite ι] (b : Basis ι ℚ V)
    (φ : 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V →ₗ[𝔸ᶠ[ℤ, ℚ]] 𝔸ᶠ[ℤ, ℚ]) : ∃ N : ℕ+, ∀ x,
      (∀ j, (b.baseChange 𝔸ᶠ[ℤ, ℚ]).repr x j ∈ integralSubring) →
        ((N : ℕ) : 𝔸ᶠ[ℤ, ℚ]) * φ x ∈ integralSubring := by
  cases nonempty_fintype ι
  obtain ⟨N, hN⟩ := exists_forall_mul_mem_integralSubring fun j => φ (b.baseChange 𝔸ᶠ[ℤ, ℚ] j)
  refine ⟨N, fun x hx => ?_⟩
  rw [← (b.baseChange 𝔸ᶠ[ℤ, ℚ]).sum_repr x, map_sum, Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_left_comm]
  exact mul_mem (hx j) (hN j)

/-- **Linearity over the finite adeles.** A linear form over `ℚ` which has a bounded denominator on
the compatible systems is determined by its values on `L`. -/
theorem eq_apply_tateEquiv [Finite ι] (c : Basis ι ℤ L) (b : Basis ι ℚ V) (i : L →+ V)
    (hi : ∀ j, i (c j) = b j) (F : ℚ ⊗[ℤ] Additive T →ₗ[ℚ] 𝔸ᶠ[ℤ, ℚ]) (N : ℕ+)
    (hF : ∀ t, ((N : ℕ) : 𝔸ᶠ[ℤ, ℚ]) * F ((1 : ℚ) ⊗ₜ[ℤ] t) ∈ integralSubring)
    (φ : 𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V →ₗ[𝔸ᶠ[ℤ, ℚ]] 𝔸ᶠ[ℤ, ℚ])
    (hφ : ∀ l, F ((1 : ℚ) ⊗ₜ[ℤ] τ l) = φ ((1 : 𝔸ᶠ[ℤ, ℚ]) ⊗ₜ[ℚ] i l))
    (x : ℚ ⊗[ℤ] Additive T) : F x = φ (tateEquiv h c b x) := by
  obtain ⟨M, hM⟩ := exists_forall_mul_apply_mem b φ
  have hn (n : ℕ+) (a : 𝔸ᶠ[ℤ, ℚ]) (ha : (n : ℕ) * a = 0) : a = 0 := by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at ha
    exact (smul_eq_zero.1 ha).resolve_left (Nat.cast_ne_zero.2 n.ne_zero)
  have key (t : Additive T) : F ((1 : ℚ) ⊗ₜ[ℤ] t) = φ (tateEquiv h c b ((1 : ℚ) ⊗ₜ[ℤ] t)) := by
    refine sub_eq_zero.1 (hn N _ (hn M _ (eq_zero_of_forall_eq_mul fun n => ?_)))
    obtain ⟨l, t', rfl⟩ := h.exists_eq_add_nsmul t n
    refine ⟨M * (N * F ((1 : ℚ) ⊗ₜ[ℤ] t')) - N * (M * φ (tateEquiv h c b ((1 : ℚ) ⊗ₜ[ℤ] t'))),
      sub_mem (mul_mem (natCast_mem _ _) (hF t'))
        (mul_mem (natCast_mem _ _) (hM _ fun j => ?_)), ?_⟩
    · rw [repr_tateEquiv]
      exact coord_mem h c _ j
    · rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_add, map_add, map_nsmul,
        map_nsmul, map_nsmul, hφ, tateEquiv_apply h c b i hi, nsmul_eq_mul, nsmul_eq_mul]
      ring
  obtain ⟨n, t, ht⟩ := exists_nsmul_eq_tmul x
  refine sub_eq_zero.1 (hn n _ ?_)
  rw [mul_sub, ← nsmul_eq_mul, ← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, ← map_nsmul, ht, key,
    sub_self]

end ComplementaryLemmas.FiniteAdele
