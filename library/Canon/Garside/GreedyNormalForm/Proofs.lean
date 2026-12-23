import Canon.Garside.GreedyNormalForm.Statements
import Canon.Lemmas.Braid.ClassicalGarside
import Canon.Lemmas.Braid.Summit

/-!
# Proof of the uniqueness and left-greedy property of Thurston's normal form

The positive part `P` of a braid is a positive braid because the infimum is attained
(`Garside.Summit.Hyp.inf_mem` for `Braid.summitHyp`), the infimum is the greatest exponent with
a positive quotient (`Garside.Summit.Hyp.le_inf_iff`), and so `Δ` does not divide `P` on the
left. The positive braids form a Garside braid system (`Braid.garsideSystem_positive`), in
which every element has exactly one left-greedy normal form
(`Garside.Perm.GarsideSystem.existsUnique_greedy`); `Braid.existsUnique_greedy_of_mem`
restates this for lists of simple elements of the braid group.
-/

namespace Braid

/-- Uniqueness and left-greedy property of Thurston's normal form: the positive part of a braid
is a positive braid that `Δ` does not divide on the left, the infimum being the greatest
exponent with a positive quotient, and it is the product of exactly one list of permutation
braids that is as short as possible and in which every factor but the last is a longest
possible first factor of the product of the factors from it onwards.

Route: the positive part is a positive braid since the infimum is attained: every braid is a
power of `Δ` times a positive braid and the exponent sum bounds the power
(`Garside.Summit.Hyp.inf_mem`, applied to `Braid.summitHyp`). The infimum is the greatest
exponent with a positive quotient (`Garside.Summit.Hyp.le_inf_iff`); were the positive part
`Δ * Q` with `Q` positive, the infimum plus one would be such an exponent, so `Δ` does not
divide the positive part on the left. Garside's theorem, that the positive braids are left
cancellative with least common right multiples, is `Braid.garsideSystem_positive`; the
permutation braids are the left divisors of `Δ`
(`Braid.coe_mem_simples_iff`, `Garside.Perm.BraidSystem.dvd_fundamental_iff`) and the length
of a positive braid is its exponent sum (`Braid.positiveLength_coe`). The first factor of the
normal form is the greatest common left divisor of the braid and `Δ`
(`Garside.Perm.GarsideSystem.exists_gcd`), which is not trivial
(`Garside.Perm.BraidSystem.gcd_fundamental_ne_one`); this gives existence
(`Garside.Perm.GarsideSystem.exists_isNormal`) and uniqueness
(`Garside.Perm.GarsideSystem.IsNormal.unique`) of the list in which every factor is the
greatest permutation braid dividing the product from it onwards. The lemma of ElRifai and
Morton that a permutation braid dividing `a * b` divides `a` times the first factor of `b`
(`Garside.Perm.GarsideSystem.dvd_mul_gcd`), together with the fact that a right factor of a
permutation braid is a permutation braid
(`Garside.Perm.BraidSystem.dvd_fundamental_of_mul_dvd`), shows that multiplying by a
permutation braid lengthens the normal form by at most one factor
(`Garside.Perm.GarsideSystem.mul_simple`), so that the normal form is a shortest factorisation
(`Garside.Perm.GarsideSystem.IsNormal.length_le`). Conversely a shortest factorisation whose
factors are longest first factors is the normal form
(`Garside.Perm.GarsideSystem.isNormal_of_greedy`), and the two directions are assembled in
`Garside.Perm.GarsideSystem.existsUnique_greedy` and `Braid.existsUnique_greedy_of_mem`.
Departure: the sources build the factors by choosing a permutation braid of greatest length at
each step and refer to Adyan, to Thurston and to ElRifai and Morton for uniqueness; here the
factor is defined as the greatest common left divisor with `Δ`, for which uniqueness is immediate,
and the property of having greatest length is derived from divisibility. -/
theorem existsUnique_greedy_normal_form_proved (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
    (garside n ^ Garside.inf (Set.range BraidGroup.σ) (garside n) W)⁻¹ * W ∈
        positiveSubmonoid n ∧
      (∀ j : ℤ, (garside n ^ j)⁻¹ * W ∈ positiveSubmonoid n →
        j ≤ Garside.inf (Set.range BraidGroup.σ) (garside n) W) ∧
      (∀ Q ∈ positiveSubmonoid n,
        (garside n ^ Garside.inf (Set.range BraidGroup.σ) (garside n) W)⁻¹ * W ≠
          garside n * Q) ∧
      ∃! l : List (BraidGroup n),
        (∀ A ∈ l, A ∈ Garside.simples (Set.range BraidGroup.σ) (garside n)) ∧
          l.prod = (garside n ^ Garside.inf (Set.range BraidGroup.σ) (garside n) W)⁻¹ * W ∧
          (∀ l' : List (BraidGroup n),
            (∀ A ∈ l', A ∈ Garside.simples (Set.range BraidGroup.σ) (garside n)) →
              l'.prod = (garside n ^ Garside.inf (Set.range BraidGroup.σ) (garside n) W)⁻¹ * W →
                l.length ≤ l'.length) ∧
          ∀ (l₁ l₂ : List (BraidGroup n)) (A Q : BraidGroup n) (l' : List (BraidGroup n)),
            l = l₁ ++ A :: l₂ → l₂ ≠ [] →
              (∀ B ∈ Q :: l', B ∈ Garside.simples (Set.range BraidGroup.σ) (garside n)) →
                (Q :: l').prod = (A :: l₂).prod →
                  Garside.positiveLength (Set.range BraidGroup.σ) Q ≤
                    Garside.positiveLength (Set.range BraidGroup.σ) A := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := summitHyp (m + 1) hn
  refine ⟨h.inf_mem W, fun j hj => h.le_inf_iff.2 hj, fun Q hQ hP => ?_,
    existsUnique_greedy_of_mem m (h.inf_mem W)⟩
  have hmem : (garside (m + 1) ^
      (Garside.inf (Set.range BraidGroup.σ) (garside (m + 1)) W + 1))⁻¹ * W ∈
        Submonoid.closure (Set.range (BraidGroup.σ : Fin (m + 1 - 1) → BraidGroup (m + 1))) := by
    rw [zpow_add_one, mul_inv_rev, mul_assoc, hP, inv_mul_cancel_left]
    exact hQ
  have hle := h.le_inf_iff.2 hmem
  omega

end Braid
