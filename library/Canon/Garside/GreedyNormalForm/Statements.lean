import Canon.Braid.Positive
import Canon.Garside.Basic

/-!
# Thurston's left-greedy normal form

A braid `W` is `Δ ^ k * P` with `k` greatest and `P` a positive braid that `Δ` does not divide
on the left. This positive part factors into permutation braids in exactly one way such that
the number of factors is least and every factor but the last is a longest possible first factor
of the product of the factors from it onwards.
-/

namespace Braid

/-- **Uniqueness and left-greedy property of Thurston's normal form.** Let `n ≥ 2`, let `W` be
a braid on `n` strands, let `k` be the infimum of `W` for the Artin generators and the half
twist `Δ_n`, and let `P = (Δ_n ^ k)⁻¹ * W`. Then `P` is a positive braid; `k` is the greatest
integer `j` for which `(Δ_n ^ j)⁻¹ * W` is a positive braid; and `P` is not `Δ_n * Q` for any
positive braid `Q`. Moreover there is exactly one list `P₁, …, Pₛ` of permutation braids with
product `P` such that (a) no list of permutation braids with product `P` is shorter, and
(b) for every factor `Pᵢ` other than the last, no list of permutation braids whose product is
`Pᵢ * ⋯ * Pₛ` begins with a braid longer than `Pᵢ`.

Catalogue: qt-thm-uniqueness-and-left-greedy-form-of-the-garside-normal-form
First proved or stated (we believe): Adian (1984), Fragments of the word Δ in the braid group; Thurston (1992), Word Processing in Groups [chapter in Epstein et al.]; Elrifai, Morton (1994), Algorithms for positive braids. -/
theorem existsUnique_greedy_normal_form (n : ℕ) (hn : 2 ≤ n) (W : BraidGroup n) :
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
                    Garside.positiveLength (Set.range BraidGroup.σ) A := sorry

end Braid
