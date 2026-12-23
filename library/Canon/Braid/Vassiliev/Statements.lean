import Canon.Braid.Pure
import Canon.Braid.Vassiliev

/-!
# Vassiliev invariants separate braids: statement

The braids with the permutation of a braid `b` form the coset `b P_m` of the pure braid group,
left multiplication by `b` identifies the Vassiliev invariants of that class with those of the
pure braids, and two different braids with the same permutation are told apart by a Vassiliev
invariant of their class.
-/

universe u

open Pointwise

namespace Braid

/-- Vassiliev invariants separate braids. For `m ≥ 1` and every braid `b` on `m` strands, the
braids with the permutation of `b` are exactly the left coset of `b` with respect to the pure
braid group, and left multiplication by `b` is a bijection from the pure braids onto that class.
Under it a function on braids is a Vassiliev invariant of order at most `k` of the class of `b`
if and only if its translate by `b` is a Vassiliev invariant of order at most `k` of pure braids.
Two different braids with the same permutation take different values under some integer-valued
Vassiliev invariant of their class; in particular two different pure braids are told apart by an
integer-valued Vassiliev invariant of pure braids.

Catalogue: qt-cor-vassiliev-invariants-separate-braids
First proved or stated (we believe): Kohno (1987), Monodromy representations of braid groups and Yang-Baxter equations; Kohno (1994), Vassiliev invariants and de Rham complex on the space of knots; Bar-Natan (1995), Vassiliev homotopy string link invariants. -/
theorem vassiliev_invariants_separate_braids (m : ℕ) (hm : 1 ≤ m) :
    (∀ b : BraidGroup m,
      {β : BraidGroup m | BraidGroup.toPerm m β = BraidGroup.toPerm m b} =
        b • (PureBraidGroup m : Set (BraidGroup m))) ∧
    (∀ b : BraidGroup m,
      Set.BijOn (fun p : BraidGroup m => b * p) (PureBraidGroup m : Set (BraidGroup m))
        {β : BraidGroup m | BraidGroup.toPerm m β = BraidGroup.toPerm m b}) ∧
    (∀ (b : BraidGroup m) (k : ℕ) (A : Type u) [AddCommGroup A] (v : BraidGroup m → A),
      IsVassilievOn (BraidGroup.toPerm m b) k v ↔
        IsVassilievOn (1 : Equiv.Perm (Fin m)) k fun p : BraidGroup m => v (b * p)) ∧
    (∀ β β' : BraidGroup m, β ≠ β' → BraidGroup.toPerm m β = BraidGroup.toPerm m β' →
      ∃ (k : ℕ) (v : BraidGroup m → ℤ),
        IsVassilievOn (BraidGroup.toPerm m β) k v ∧ v β ≠ v β') ∧
    ∀ p p' : BraidGroup m, p ∈ PureBraidGroup m → p' ∈ PureBraidGroup m → p ≠ p' →
      ∃ (k : ℕ) (v : BraidGroup m → ℤ),
        IsVassilievOn (1 : Equiv.Perm (Fin m)) k v ∧ v p ≠ v p' := sorry

end Braid
