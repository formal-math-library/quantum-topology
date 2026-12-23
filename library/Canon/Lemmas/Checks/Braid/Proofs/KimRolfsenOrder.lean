import Canon.Braid.KimRolfsenOrder.Proofs

/-!
# Positive pure braids in the ordering of Kim and Rolfsen

Kim and Rolfsen's ordering of the pure braid group has two properties by which it is known: the
pure braids without inverses of generators are greater than the identity, and they are well ordered.
The second is `Braid.PureBraidGroup.positive_pure_wellOrdered`; here is the first.

## Main statement

* `Checks.KimRolfsen.one_lt`: a positive pure braid other than `1` is greater than `1`.
-/

namespace Checks.KimRolfsen

open Braid Braid.PureBraidGroup

variable {n : ℕ} {β : ↥(PureBraidGroup n)}

/-- **A positive pure braid is greater than the identity.**  Otherwise its powers would descend
for ever. -/
theorem one_lt (hβ : (β : BraidGroup n) ∈ positiveSubmonoid n) (h : β ≠ 1) :
    KimRolfsenLT 1 β := by
  obtain ⟨hlt, hmul⟩ := kimRolfsenLT_biInvariant n
  by_contra hn
  have hdesc : KimRolfsenLT β 1 := by_contra fun h' => h (hlt.trichotomous 1 β hn h').symm
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_least_combedLT_of_positive n (Set.range fun k : ℕ => β ^ k)
    ⟨_, 0, rfl⟩ (by rintro _ ⟨k, rfl⟩; exact (positiveSubmonoid n).pow_mem hβ k)
  refine hlt.irrefl _ (hlt.trans _ _ _ ((kimRolfsenLT_iff _ _).2 (hk _ ⟨k + 1, rfl⟩ ?_))
    (by simpa [pow_succ] using hmul β 1 (β ^ k) 1 hdesc))
  simpa [pow_succ] using h

/-- A positive pure braid other than `1` makes a pure braid greater, on either side. -/
theorem lt_mul_and_lt_mul (hβ : (β : BraidGroup n) ∈ positiveSubmonoid n) (h : β ≠ 1)
    (γ : ↥(PureBraidGroup n)) : KimRolfsenLT γ (γ * β) ∧ KimRolfsenLT γ (β * γ) := by
  have hmul := (kimRolfsenLT_biInvariant n).2
  exact ⟨by simpa using hmul 1 β γ 1 (one_lt hβ h), by simpa using hmul 1 β 1 γ (one_lt hβ h)⟩

end Checks.KimRolfsen
