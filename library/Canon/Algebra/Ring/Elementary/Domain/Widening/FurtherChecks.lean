import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.ZMod.Basic

namespace RingDomainFurtherChecks

/-- Agreement of Mathlib's `IsDomain` with Shoup's integral domain: a commutative ring is an
integral domain (`IsDomain`) if and only if it is non-trivial and the product of two non-zero
elements is non-zero (it has no zero divisors). `IsDomain` is stated by Mathlib for any semiring
and asks no commutativity; here it is read on a `CommRing`, the source's setting.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.2,
unnumbered, p. 171.
Catalogue: nt-def-integral-domain. -/
theorem isDomain_agreement (R : Type*) [CommRing R] :
    IsDomain R ↔ Nontrivial R ∧ ∀ a b : R, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial, and_comm]
  refine and_congr_right fun _ => ⟨fun h a b ha hb hab => ?_, fun h => ⟨fun {a b} hab => ?_⟩⟩
  · rcases h.eq_zero_or_eq_zero_of_mul_eq_zero hab with h0 | h0
    · exact ha h0
    · exact hb h0
  · by_contra hne
    rw [not_or] at hne
    exact h a b hne.1 hne.2 hab

/-- Values of `IsDomain` against Shoup's integral domain: `ℤ` is an integral domain (Shoup,
Example 7.18), and `ℤ/4ℤ` is not, since `[2] ≠ 0` and `[2][2] = [0]` (Shoup, Example 7.19:
`ℤ/nℤ` for `n > 1` is one only for `n` prime). The second half goes through
`isDomain_agreement`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, §7.1.2,
unnumbered, p. 171.
Catalogue: nt-def-integral-domain. -/
theorem isDomain_int_and_not_isDomain_zmod_four : IsDomain ℤ ∧ ¬ IsDomain (ZMod 4) := by
  refine ⟨inferInstance, fun h => ?_⟩
  have h2 : (2 : ZMod 4) * 2 = 0 := by decide
  exact ((isDomain_agreement (ZMod 4)).mp h).2 2 2 (by decide) (by decide) h2

/-- Agreement of Mathlib's `CommRing` with Shoup's ring (a commutative ring with unity): a ring
structure on `R` is the ring of a `CommRing` structure if and only if its multiplication is
commutative. From left to right: the `CommRing` is built from the given `Ring` and the
commutativity law, and its underlying ring is the given one; from right to left: any `CommRing`
whose underlying ring is the given one makes the given multiplication commute.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Definition 7.1,
p. 166.
Catalogue: nt-def-integral-domain. -/
theorem commRing_agreement (R : Type*) [Ring R] :
    (∀ a b : R, a * b = b * a) ↔ ∃ inst : CommRing R, inst.toRing = ‹Ring R› := by
  refine ⟨fun h => ⟨{ ‹Ring R› with mul_comm := h }, rfl⟩, fun ⟨inst, hinst⟩ => ?_⟩
  subst hinst
  exact fun a b => mul_comm a b

/-- The converse half for `CommRing`, in the source's own form: on a `CommRing` the
multiplication is commutative (Shoup's clause (v)), read through the underlying `Ring`.
See more: Shoup, *A Computational Introduction to Number Theory and Algebra*, Definition 7.1,
p. 166.
Catalogue: nt-def-integral-domain. -/
theorem mul_comm_of_commRing (R : Type*) [CommRing R] :
    ∀ a b : R, a * b = b * a :=
  (commRing_agreement R).mpr ⟨‹CommRing R›, rfl⟩

end RingDomainFurtherChecks
