import Canon.AlgebraicGeometry.Perfectoid.Space

open Filter Topology

universe u

namespace IsPerfectoidTateRing

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- For a unit `ϖ`, `p ≥ 1` and `y, c ∈ A°` with `yᵖ = ϖᵖ · c`, some `d ∈ A°` has `y = ϖ · d`:
`d = ϖ⁻¹ y` has `dᵖ = c`, and an element whose `p`-th power is power-bounded is power-bounded in a
topological ring. (The hypothesis `y ∈ A°` is part of the statement as the source words it; the
proof does not need it.)
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Remark 6.1.3.
Catalogue: nt-def-perfectoid-ring. -/
theorem exists_powerBounded_eq_mul_of_pow_eq [IsTopologicalRing A] {ϖ y c : A} {p : ℕ}
    (hϖ : IsUnit ϖ) (hp : 1 ≤ p) (_hy : y ∈ powerBounded A) (hc : c ∈ powerBounded A)
    (h : y ^ p = ϖ ^ p * c) : ∃ d ∈ powerBounded A, y = ϖ * d := by
  obtain ⟨u, rfl⟩ := hϖ
  have hdp : ((↑u⁻¹ : A) * y) ^ p = c := by
    rw [mul_pow, h, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  refine ⟨(↑u⁻¹ : A) * y, fun U hU => ?_, by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
  obtain ⟨V₁, hV₁, hV₁U⟩ := hc U hU
  have hev : ∀ᶠ v in 𝓝 (0 : A), ∀ r : Fin p, v * ((↑u⁻¹ : A) * y) ^ (r : ℕ) ∈ V₁ := by
    refine eventually_all.2 fun r => ?_
    have ht : Tendsto (fun v : A => v * ((↑u⁻¹ : A) * y) ^ (r : ℕ)) (𝓝 0)
        (𝓝 (0 * ((↑u⁻¹ : A) * y) ^ (r : ℕ))) :=
      (continuous_mul_const _).tendsto 0
    rw [zero_mul] at ht
    exact ht hV₁
  obtain ⟨V, hV, hVV₁⟩ := hev.exists_mem
  refine ⟨V, hV, fun v hv s hs => ?_⟩
  obtain ⟨n, rfl⟩ := hs
  have hn : ((↑u⁻¹ : A) * y) ^ n =
      ((↑u⁻¹ : A) * y) ^ (n % p) * c ^ (n / p) := by
    rw [← hdp, ← pow_mul, ← pow_add, Nat.mod_add_div]
  show v * ((↑u⁻¹ : A) * y) ^ n ∈ U
  rw [hn, ← mul_assoc]
  exact hV₁U _ (hVV₁ v hv ⟨n % p, Nat.mod_lt n hp⟩) _ ⟨n / p, rfl⟩

variable (A) in
/-- For `p ≥ 1`, `A` is a perfectoid Tate ring iff it satisfies the definition's clauses without
the last one (injectivity of Frobenius `R°/ϖ → R°/ϖᵖ`): a Tate ring, uniform, Hausdorff and
complete, with a pseudo-uniformizer `ϖ` such that `ϖᵖ ∣ p` in `R°` and every `x ∈ R°` is
`yᵖ + ϖᵖc` with `y, c ∈ R°` (Frobenius onto). The dropped clause follows from
`exists_powerBounded_eq_mul_of_pow_eq`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.1.1 and
Remark 6.1.3.
Catalogue: nt-def-perfectoid-ring. -/
theorem iff_frobenius_surjective (p : ℕ) (hp : 1 ≤ p) :
    IsPerfectoidTateRing A p ↔
      IsTateRing A ∧ IsUniformHuberRing A ∧ T2Space A ∧
        (∀ F : Filter A, F.NeBot →
          (∀ V ∈ 𝓝 (0 : A), ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V) → ∃ a, F ≤ 𝓝 a) ∧
        ∃ ϖ : A, IsPseudoUniformizer ϖ ∧ (∃ c ∈ powerBounded A, (p : A) = ϖ ^ p * c) ∧
          (∀ x ∈ powerBounded A, ∃ y ∈ powerBounded A, ∃ c ∈ powerBounded A,
            x = y ^ p + ϖ ^ p * c) := by
  constructor
  · rintro ⟨hT, hU, h2, hC, ϖ, hϖ, hpc, hs, -⟩
    exact ⟨hT, hU, h2, hC, ϖ, hϖ, hpc, hs⟩
  · rintro ⟨hT, hU, h2, hC, ϖ, hϖ, hpc, hs⟩
    have := hT
    exact ⟨hT, hU, h2, hC, ϖ, hϖ, hpc, hs, fun y hy ⟨c, hc, h⟩ =>
      exists_powerBounded_eq_mul_of_pow_eq hϖ.1 hp hy hc h⟩

end IsPerfectoidTateRing
