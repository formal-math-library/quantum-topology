import Canon.AlgebraicGeometry.FarguesFontaine.Relative
import Mathlib.NumberTheory.Padics.PadicNumbers

namespace YOverIntegers

open FarguesFontaine

/-- The ring homomorphism `W(ℤ) → ℚ₂`, `a ↦ w₀(a)`: the zeroth ghost component followed by the
inclusion `ℤ ⊆ ℚ₂`. It sends `[n]` to `n`.
See more: caraiani-scholze-generic-part, §3.3, unnumbered, pdf p. 29.

Catalogue: nt-con-the-relative-space-y-0-r-r. -/
noncomputable def ghostZero : WittVector 2 ℤ →+* ℚ_[2] :=
  (Int.castRingHom ℚ_[2]).comp (WittVector.ghostComponent 0)

/-- `ghostZero` sends the Teichmüller lift `[n]` to `n`.
See more: caraiani-scholze-generic-part, §3.3, unnumbered, pdf p. 29.

Catalogue: nt-con-the-relative-space-y-0-r-r. -/
theorem ghostZero_teichmuller (n : ℤ) : ghostZero (WittVector.teichmuller 2 n) = n := by
  simp [ghostZero, WittVector.ghostComponent_teichmuller]

/-- A point of `Y_(0,∞)` for `p = 2`, `O = ℤ`, `ϖ = 2`: the rank-one valuation `a ↦ |w₀(a)|₂` on
`W(ℤ)`. It is not degenerate: `Y 2 (2 : ℤ)` is not empty.
See more: caraiani-scholze-generic-part, §3.3, unnumbered, pdf p. 29.
Catalogue: nt-con-the-relative-space-y-0-r-r. -/
noncomputable def point : Y 2 (2 : ℤ) :=
  Y.ofRingHom 2 ghostZero
    (fun a => by simpa [ghostZero] using Padic.norm_int_le_one (p := 2) _)
    Padic.norm_p_lt_one
    (by
      rw [ghostZero_teichmuller]
      exact_mod_cast Padic.norm_p_lt_one (p := 2))
    (by
      rw [map_mul, map_natCast, ghostZero_teichmuller]
      norm_num)

/-- At `point`, `|[2]ⁿ| ≤ |2ᵐ|` holds exactly when `m ≤ n`.
See more: caraiani-scholze-generic-part, §3.3, unnumbered, pdf p. 29.

Catalogue: nt-con-the-relative-space-y-0-r-r. -/
theorem point_vle_iff (m n : ℕ) :
    point.1.vle (WittVector.teichmuller 2 (2 : ℤ) ^ n) ((2 : ℕ) ^ m : WittVector 2 ℤ) ↔ m ≤ n := by
  have h2 : ‖(2 : ℚ_[2])‖ < 1 := by exact_mod_cast Padic.norm_p_lt_one (p := 2)
  have h0 : 0 < ‖(2 : ℚ_[2])‖ := norm_pos_iff.2 two_ne_zero
  change NormedField.valuation (ghostZero _) ≤ NormedField.valuation (ghostZero _) ↔ _
  simp only [NormedField.valuation_apply, ← NNReal.coe_le_coe, map_pow,
    ghostZero_teichmuller, map_natCast]
  push_cast
  constructor
  · intro h
    by_contra hmn
    exact absurd h (not_le.2 (pow_lt_pow_right_of_lt_one₀ h0 h2 (not_le.1 hmn)))
  · intro h
    exact pow_le_pow_of_le_one h0.le h2.le h

/-- The radius of `point` is `1`: `α(x) = sup {m/n | n > 0, m ≤ n} = 1`.
See more: caraiani-scholze-generic-part, §3.3, unnumbered, pdf p. 29.
Catalogue: nt-con-the-relative-space-y-0-r-r. -/
theorem radius_point : point.radius = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨1, 1, one_pos, by norm_num, ?_⟩, ?_⟩
  · exact (point_vle_iff 1 1).2 le_rfl
  · rintro q ⟨m, n, hn, rfl, h⟩
    have hmn := (point_vle_iff m n).1 (by exact_mod_cast h)
    rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast hmn

/-- `point` does not lie in `Y_{(1,∞)}`: its radius `1` is not in `(1, ∞)`.
See more: caraiani-scholze-generic-part, §3.3, unnumbered, pdf p. 29.
Catalogue: nt-con-the-relative-space-y-0-r-r. -/
theorem point_not_mem_interval_Ioi_one : point ∉ Y.interval 2 (2 : ℤ) (Set.Ioi 1) := fun h => by
  have h' := interior_subset h
  simp only [Set.mem_preimage, Set.mem_Ioi, radius_point, lt_irrefl] at h'

/-- The assumption dropped at this instance: the source's `R⁺` is a subring of a ring `R` of
characteristic `p = 2`, but `ℤ` is not of characteristic `2` (so not perfect of characteristic `2`
either: Mathlib's `PerfectRing ℤ 2` needs `ExpChar ℤ 2`, which for the prime `2` carries
`CharP ℤ 2`).
See more: caraiani-scholze-generic-part, §3.3, unnumbered, pdf p. 29.
Catalogue: nt-con-the-relative-space-y-0-r-r. -/
theorem not_charP_two : ¬ CharP ℤ 2 := fun h => by
  have := CharP.cast_eq_zero ℤ 2
  norm_num at this

end YOverIntegers
