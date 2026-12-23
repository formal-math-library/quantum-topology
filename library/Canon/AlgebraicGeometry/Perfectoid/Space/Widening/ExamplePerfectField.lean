import Canon.AlgebraicGeometry.Perfectoid.Space
import Canon.Models.SpaFieldDoubled

noncomputable section

open Filter Topology

namespace Canon.AlgebraicGeometry.Perfectoid.Space.ExamplePerfectField

open Canon.Models.SpaFieldDoubled

/-- The completed algebraic closure `C = (F₂((t))^alg)^∧` of `F₂((t))` is a perfectoid Tate ring
for `p = 2`: it is a complete nonarchimedean field of characteristic `2` in which every element is
a square, so `C° = {‖x‖ ≤ 1}` is bounded, any `ϖ` with `0 < ‖ϖ‖ < 1` is a pseudo-uniformizer,
`ϖ² ∣ 2 = 0`, and Frobenius `C°/ϖ → C°/ϖ²` is bijective.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.1.1 (pdf p. 51).
Catalogue: nt-def-perfectoid-ring. -/
theorem isPerfectoidTateRing_laurentFpComplete_two :
    IsPerfectoidTateRing (LaurentFpComplete 2) 2 :=
  isPerfectoidTateRing 2 (LaurentFpComplete 2) (laurentFpComplete_exists_pow_eq 2)

/-- The example is not degenerate: `C = (F₂((t))^alg)^∧` is not the zero ring, its characteristic
is `2`, and it has a pseudo-uniformizer `ϖ` (a topologically nilpotent unit) with `‖ϖ‖ < 1`,
`ϖ ≠ 0` and `ϖ² ≠ ϖ`. (In the zero ring the only pseudo-uniformizer is `ϖ = 0`.)
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.1.1.
Catalogue: nt-def-perfectoid-ring. -/
theorem laurentFpComplete_two_nondegenerate :
    (0 : LaurentFpComplete 2) ≠ 1 ∧ ringChar (LaurentFpComplete 2) = 2 ∧
      ∃ ϖ : LaurentFpComplete 2, IsPseudoUniformizer ϖ ∧ ϖ ≠ 0 ∧ ϖ ^ 2 ≠ ϖ ∧ ‖ϖ‖ < 1 := by
  obtain ⟨ϖ, h0, h1⟩ := NormedField.exists_norm_lt_one (LaurentFpComplete 2)
  have hne : ϖ ≠ 0 := norm_pos_iff.1 h0
  refine ⟨zero_ne_one, ringChar.eq _ 2, ϖ,
    ⟨hne.isUnit, tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1⟩, hne, fun h => ?_, h1⟩
  have hlt : ‖ϖ‖ ^ 2 < ‖ϖ‖ := pow_lt_self_of_lt_one₀ h0 h1 one_lt_two
  rw [← norm_pow, h] at hlt
  exact lt_irrefl _ hlt

/-- A near miss: `C = (F₂((t))^alg)^∧` is not a perfectoid Tate ring for `p = 3`. In
characteristic `2` one has `3 = 1`; a pseudo-uniformizer `ϖ` has `‖ϖ‖ < 1` and `c ∈ C°` has
`‖c‖ ≤ 1`, so `‖ϖ³ c‖ < 1 = ‖1‖`: the clause `ϖᵖ ∣ p` in `C°` fails, while the clauses that do not
involve `p` (Tate, uniform, Hausdorff, complete) hold as for `p = 2`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.1.1.
Catalogue: nt-def-perfectoid-ring. -/
theorem not_isPerfectoidTateRing_laurentFpComplete_two_three :
    ¬ IsPerfectoidTateRing (LaurentFpComplete 2) 3 := by
  rintro ⟨-, -, -, -, ϖ, ⟨-, hn⟩, ⟨c, hc, hpc⟩, -⟩
  have hc1 : ‖c‖ ≤ 1 := (mem_powerBounded_iff _ c).1 hc
  have hϖ1 : ‖ϖ‖ < 1 := by
    have hev : ∀ᶠ n in atTop, ϖ ^ n ∈ Metric.ball (0 : LaurentFpComplete 2) 1 :=
      hn (Metric.ball_mem_nhds (0 : LaurentFpComplete 2) one_pos)
    obtain ⟨n, hn⟩ := hev.exists
    rw [mem_ball_zero_iff, norm_pow] at hn
    by_contra h
    exact (one_le_pow₀ (not_lt.1 h)).not_gt hn
  have h3 : ((3 : ℕ) : LaurentFpComplete 2) = 1 := by
    have h2 : ((2 : ℕ) : LaurentFpComplete 2) = 0 := CharP.cast_eq_zero _ 2
    push_cast at h2 ⊢
    linear_combination h2
  rw [h3] at hpc
  have hlt : ‖(1 : LaurentFpComplete 2)‖ < 1 := by
    rw [hpc, norm_mul, norm_pow]
    calc ‖ϖ‖ ^ 3 * ‖c‖ ≤ ‖ϖ‖ ^ 3 * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (norm_nonneg _) hϖ1 (by norm_num)
  rw [norm_one] at hlt
  exact lt_irrefl _ hlt

end Canon.AlgebraicGeometry.Perfectoid.Space.ExamplePerfectField
