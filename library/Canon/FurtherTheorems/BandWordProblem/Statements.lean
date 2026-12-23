import Canon.Braid.BandWord
import Canon.Computability.RAM
import Canon.Garside.Basic

/-!
# The left-canonical form in quadratic time

One program for a random access machine computes, for every number `n ≥ 2` of strands and every
word `W` in the band generators and their inverses, the left-canonical form of Birman, Ko and Lee
of the braid that `W` represents, within a number of steps bounded by a constant times `|W|² · n`.
Two words represent the same braid exactly when their left-canonical forms agree, and this is
decided within the same bound.
-/

namespace FurtherTheorems.BandWordProblem

open Braid

/-- **The left-canonical form, and with it the word problem, in quadratic time** (Birman, Ko and
Lee).  Words in the band generators and their inverses are lists of letters `((t, s), ε)` with
`s < t`.

* There are one program `P` for a random access machine and one constant `C` such that, for every
  `n ≥ 2` and every word `W` in the band generators of the braid group on `n` strands, `P` computes
  the left-canonical form `δ ^ u * (A₁ * ⋯ * Aₖ)` of the braid of `W` in at most
  `C · (|W|² · n + 1)` instructions.  It is started on the memory that holds `n` in the cell 0, the
  length of `W` in the cell 1 and then, for each letter, its two strands and its exponent; it
  leaves `u` in the cell 0, `k` in the cell 1 and then, for each of the factors `A₁, …, Aₖ`, the
  length and the letters of a positive word in the band generators that represents it.
* Two braids are equal exactly when they have the same left-canonical form.
* There are one program `Q` and one constant `C` such that, for every `n ≥ 2` and every two words
  `V` and `W`, `Q` decides in at most `C · ((|V| + |W|)² · n + 1)` instructions whether `V` and `W`
  represent the same braid, answering with the number 1 or 0 in the cell 0.

At no moment of these runs does a cell hold a number larger than `(n + ℓ) ^ C` in absolute value,
where `ℓ` is the length of the input, so that the machine works on words of `O(log (n + ℓ))` bits.

Catalogue: qt-thm-w-part-garside-normal-form-1
Convention: strands are numbered from 1 in the memory, as in the source, so the letter `((t, s), ε)` is stored as `t + 1`, `s + 1` and `1` or `-1`, and a letter of a positive word as `t + 1`, `s + 1`; the summand 1 in the bounds pays for the empty word. -/
theorem leftCanonicalForm_quadratic_time :
    (∃ (P : List (Σ f, RAM.Instruction f)) (C : ℕ), ∀ n : ℕ, 2 ≤ n →
      ∀ W : List ((Fin n × Fin n) × Bool), (∀ x ∈ W, x.1.2 < x.1.1) →
        ∀ m : ℕ → ℤ,
          (∀ a, m a = ((n : ℤ) :: (W.length : ℤ) :: W.flatMap fun x =>
            [(x.1.1 : ℤ) + 1, (x.1.2 : ℤ) + 1, cond x.2 1 (-1)]).getD a 0) →
          ∃ (t : ℕ) (m' : ℕ → ℤ) (u : ℤ) (A : List (List (Fin n × Fin n))),
            RAM.HaltsIn P m t m' ∧ t ≤ C * (W.length ^ 2 * n + 1) ∧
            (∀ (k : ℕ) (s : ℕ × (ℕ → ℤ)), RAM.exec P m k = some s →
              ∀ a : ℕ, (s.2 a).natAbs ≤ (n + W.length) ^ C) ∧
            (∀ w ∈ A, ∀ x ∈ w, x.2 < x.1) ∧
            Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n)
              (bandMk n (FreeGroup.mk W)) u
              (A.map fun w => (w.map fun x => band x.1 x.2).prod) ∧
            ∀ (a : ℕ) (v : ℤ), (u :: (A.length : ℤ) :: A.flatMap fun w =>
              (w.length : ℤ) :: w.flatMap fun x => [(x.1 : ℤ) + 1, (x.2 : ℤ) + 1])[a]? = some v →
                m' a = v) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ (V W : BraidGroup n) (u v : ℤ) (l l' : List (BraidGroup n)),
      Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n) V u l →
      Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n) W v l' →
        (V = W ↔ u = v ∧ l = l')) ∧
    ∃ (Q : List (Σ f, RAM.Instruction f)) (C : ℕ), ∀ n : ℕ, 2 ≤ n →
      ∀ V W : List ((Fin n × Fin n) × Bool), (∀ x ∈ V ++ W, x.1.2 < x.1.1) →
        ∀ m : ℕ → ℤ,
          (∀ a, m a = ((n : ℤ) :: (V.length : ℤ) :: (W.length : ℤ) :: (V ++ W).flatMap fun x =>
            [(x.1.1 : ℤ) + 1, (x.1.2 : ℤ) + 1, cond x.2 1 (-1)]).getD a 0) →
          ∃ (t : ℕ) (m' : ℕ → ℤ),
            RAM.HaltsIn Q m t m' ∧ t ≤ C * ((V.length + W.length) ^ 2 * n + 1) ∧
            (∀ (k : ℕ) (s : ℕ × (ℕ → ℤ)), RAM.exec Q m k = some s →
              ∀ a : ℕ, (s.2 a).natAbs ≤ (n + V.length + W.length) ^ C) ∧
            (m' 0 = 1 ∨ m' 0 = 0) ∧
            (m' 0 = 1 ↔ bandMk n (FreeGroup.mk V) = bandMk n (FreeGroup.mk W)) := sorry

end FurtherTheorems.BandWordProblem
