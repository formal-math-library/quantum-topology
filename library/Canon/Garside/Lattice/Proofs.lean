import Canon.Garside.Lattice.Statements
import Canon.Lemmas.Braid.PositiveLattice

/-!
# Proof that the positive braids form a lattice under left divisibility

The submonoid of positive braids on `m + 1` strands is a Garside braid system
(`Braid.garsideSystem_positive`) whose fundamental element is the Garside element
(`Braid.fundamental_posGen`). The statement then follows from the general results on such
systems in `Canon.Lemmas.Garside.NormalForm` and `Canon.Lemmas.Garside.PermBraid`.
-/

open Garside.Perm

namespace Braid

/-- The positive braid monoid is a lattice under left divisibility, and the Garside element has
`n!` left divisors, which are closed under greatest common divisors and least common multiples.

Route: Garside's cancellation theorem for Artin's presentation, by word reversing under the cube
condition (`Complemented.main`, `Garside.slCompl_cube`), gives left cancellation and least common
right multiples of elements with a common multiple (`Braid.PositiveBraidMonoid.exists_lcm`);
Garside's embedding theorem (`Braid.PositiveBraidMonoid.injective_of_map_σ`, through Ore's
theorem `Garside.injective_of_common_left_mul`) carries them to the positive braids of the
group (`Braid.positiveEquiv`). Common multiples exist because every positive braid of length `k`
divides `Δ ^ k` (`Garside.Perm.BraidSystem.dvd_fundamental_pow`); greatest common divisors are
common divisors of greatest length (`Garside.Perm.GarsideSystem.exists_gcd`); antisymmetry uses
the exponent sum. The left divisors of `Δ` are the positive permutation braids, in bijection
with the permutations by Matsumoto's lemma (`Garside.Perm.matsumoto`,
`Garside.Perm.BraidSystem.card_dvd_fundamental`). Departure: Garside's paper obtains the least
common multiples from his Theorem H by induction on length and does not count the divisors of
`Δ`; here the lattice is derived from conditional least common multiples in the manner of
Dehornoy and Paris, and the count `n!` follows Elrifai and Morton's description of the divisors
of `Δ` as permutation braids. -/
theorem positiveSubmonoid_lattice_proved (n : ℕ) (hn : 1 ≤ n) :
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
        {A : positiveSubmonoid n | A ∣ Δ}.ncard = n.factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := garsideSystem_positive m
  refine ⟨⟨fun A => dvd_refl A, fun A B C hAB hBC => dvd_trans hAB hBC,
    fun A B hAB hBA => h.toBraidSystem.dvd_antisymm hAB hBA⟩,
    fun A B => h.exists_gcd A B, fun A B => h.exists_lcm A B,
    fundamental (posGen m), fundamental_posGen m, ?_⟩
  have hcard := h.toBraidSystem.card_dvd_fundamental
  have hcard' : {A : positiveSubmonoid (m + 1) | A ∣ fundamental (posGen m)}.ncard
      = (m + 1).factorial := by
    rw [← Nat.card_coe_set_eq]
    exact hcard
  refine ⟨fun A B D hA _ hDA _ _ => dvd_trans hDA hA, fun A B L hA hB _ _ hL => hL _ hA hB,
    ?_, hcard'⟩
  exact Set.finite_of_ncard_ne_zero (by rw [hcard']; exact Nat.factorial_ne_zero _)

end Braid
