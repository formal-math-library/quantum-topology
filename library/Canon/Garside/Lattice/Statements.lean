import Canon.Braid.Positive
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The lattice of positive braids under left divisibility

Left divisibility is a partial order on the monoid of positive braids, any two positive braids
have a greatest common left divisor and a least common right multiple, and the left divisors of
the Garside element are closed under both and are `n!` in number.
-/

namespace Braid

/-- **The positive braid monoid is a lattice under left divisibility.** On the monoid of
positive braids on `n ≥ 1` strands, `A ∣ B` means that `B = A * C` for a positive braid `C`.
This relation is reflexive, transitive and antisymmetric; any two positive braids have a
greatest common left divisor and a least common right multiple; for two left divisors of the
Garside element `Δ_n` these again divide `Δ_n`; and `Δ_n` has exactly `n!` left divisors.

Catalogue: qt-thm-positive-braid-monoid-lattice-under-left-divisibility
First proved or stated (we believe): Garside (1969), The braid group and other groups; Brieskorn, Saito (1972), Artin-Gruppen und Coxeter-Gruppen; Deligne (1972), Les immeubles des groupes de tresses généralisés. -/
theorem positiveSubmonoid_lattice (n : ℕ) (hn : 1 ≤ n) :
    ((∀ A : positiveSubmonoid n, A ∣ A) ∧
        (∀ A B C : positiveSubmonoid n, A ∣ B → B ∣ C → A ∣ C) ∧
        ∀ A B : positiveSubmonoid n, A ∣ B → B ∣ A → A = B) ∧
      (∀ A B : positiveSubmonoid n, ∃ D : positiveSubmonoid n,
        D ∣ A ∧ D ∣ B ∧ ∀ X : positiveSubmonoid n, X ∣ A → X ∣ B → X ∣ D) ∧
      (∀ A B : positiveSubmonoid n, ∃ L : positiveSubmonoid n,
        A ∣ L ∧ B ∣ L ∧ ∀ X : positiveSubmonoid n, A ∣ X → B ∣ X → L ∣ X) ∧
      ∃ Δ : positiveSubmonoid n, (Δ : BraidGroup n) = garside n ∧
        (∀ A B D : positiveSubmonoid n, A ∣ Δ → B ∣ Δ → D ∣ A → D ∣ B →
          (∀ X : positiveSubmonoid n, X ∣ A → X ∣ B → X ∣ D) → D ∣ Δ) ∧
        (∀ A B L : positiveSubmonoid n, A ∣ Δ → B ∣ Δ → A ∣ L → B ∣ L →
          (∀ X : positiveSubmonoid n, A ∣ X → B ∣ X → L ∣ X) → L ∣ Δ) ∧
        {A : positiveSubmonoid n | A ∣ Δ}.Finite ∧
        {A : positiveSubmonoid n | A ∣ Δ}.ncard = n.factorial := sorry

end Braid
