import Canon.Lemmas.Braid.PositiveLattice
import Canon.Lemmas.Garside.CanonicalLength

/-!
# The classical Garside structure of the braid group

The braid group on `n ≥ 2` strands with the Artin generators, the Garside element and the
exponent sum satisfies the hypotheses `Garside.Summit.Hyp` under which infimum, supremum,
canonical length and super summit sets are studied in `Canon.Lemmas.Garside.SuperSummit` and
`Canon.Lemmas.Garside.CanonicalLength`.

* `Braid.positiveSubmonoid_dvd_iff`: left divisibility of positive braids is the prefix
  relation of the braid group.
* `Braid.summitHyp`: the hypotheses hold.
-/

namespace Braid

variable {n : ℕ}

/-- For positive braids, left divisibility in the monoid of positive braids is the prefix
relation of the braid group. -/
theorem positiveSubmonoid_dvd_iff (a b : positiveSubmonoid n) :
    a ∣ b ↔ Garside.Summit.Le (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n))
      (a : BraidGroup n) (b : BraidGroup n) := by
  constructor
  · rintro ⟨c, rfl⟩
    change (a : BraidGroup n)⁻¹ * ((a : BraidGroup n) * (c : BraidGroup n)) ∈ positiveSubmonoid n
    rw [inv_mul_cancel_left]
    exact c.2
  · intro h
    exact ⟨⟨(a : BraidGroup n)⁻¹ * (b : BraidGroup n), h⟩, Subtype.ext (by simp)⟩

/-- The braid group on `n ≥ 2` strands, with the Artin generators, the Garside element and the
exponent sum, satisfies the hypotheses of the theory of super summit sets. -/
theorem summitHyp (n : ℕ) (hn : 2 ≤ n) :
    Garside.Summit.Hyp (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) (garside n)
      (fun b => Multiplicative.toAdd (BraidGroup.exponentSum n b)) where
  len_mul := BraidGroup.toAdd_exponentSum_mul
  len_gen := by
    rintro _ ⟨i, rfl⟩
    exact BraidGroup.toAdd_exponentSum_σ i
  nonempty := ⟨BraidGroup.σ ⟨0, by omega⟩, Set.mem_range_self _⟩
  finite := Set.finite_range _
  gen := BraidGroup.closure_range_σ n
  delta_mem := garside_mem_positiveSubmonoid n
  simple := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨r, hr, h⟩ := exists_garside_eq_σ_mul i
    rw [h, inv_mul_cancel_left]
    exact hr
  conj := by
    rintro _ ⟨i, rfl⟩
    rw [mul_assoc, σ_mul_garside, inv_mul_cancel_left]
    exact Submonoid.subset_closure (Set.mem_range_self _)
  conj' := by
    rintro _ ⟨i, rfl⟩
    rw [garside_mul_σ, mul_inv_cancel_right]
    exact Submonoid.subset_closure (Set.mem_range_self _)
  lcm := by
    intro x hx y hy
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨l, hxl, hyl, hl⟩ := (garsideSystem_positive m).exists_lcm ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨l, (positiveSubmonoid_dvd_iff _ _).1 hxl, (positiveSubmonoid_dvd_iff _ _).1 hyl,
      fun z hxz hyz => ?_⟩
    have hz : z ∈ positiveSubmonoid (m + 1) := by
      have := Submonoid.mul_mem _ hx hxz
      rwa [mul_inv_cancel_left] at this
    exact (positiveSubmonoid_dvd_iff l ⟨z, hz⟩).1
      (hl ⟨z, hz⟩ ((positiveSubmonoid_dvd_iff _ _).2 hxz) ((positiveSubmonoid_dvd_iff _ _).2 hyz))

end Braid
