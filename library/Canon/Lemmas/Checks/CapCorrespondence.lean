/-
The correspondence of a cap in the varieties of Cautis and Kamnitzer, by images.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Loci

/-!
# The correspondence of a cap

The correspondence of a cap in `Y_n × Y_{n+2}` consists of the pairs of chains `M`, `L` with
`M k = L k` up to the place of the cap and `M k = z (L (k + 2))` from there on.

## Main results

* `Checks.inCapCorrespondence_iff_images`
-/

open CautisKamnitzer

namespace Checks

/-- **The correspondence of the cap at `i`** consists of the pairs `(M, L)` with `M k = L k` for
`k ≤ i` and `M k = z (L (k + 2))` for `k ≥ i`. -/
theorem inCapCorrespondence_iff_images {A : Type} [CommRing A] {N n : ℕ} (hN : n + 2 ≤ N)
    (i : Fin (n + 1)) (M : Chain A N n) (L : Chain A N (n + 2)) :
    Chain.InCapCorrespondence i M L ↔ (∀ k ≤ (i : ℕ), M.member k = L.member k) ∧
      ∀ k, (i : ℕ) ≤ k → k ≤ n → M.member k = (L.member (k + 2)).map (shift A N) := by
  refine ⟨fun h => ⟨fun k hk => (h.1 k hk).symm, fun k hk hn => (h.map_shift hN hk hn).symm⟩,
    fun h => ⟨fun k hk => (h.1 k hk).symm, fun k hk hn => ?_⟩⟩
  have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.2
  have hL := (L.map_shift_member_le_iff hi hN).1 ((h.2 i le_rfl hi).symm.trans (h.1 i le_rfl)).le
  rw [h.2 k hk hn, L.comap_map_shift_member hL hk]

end Checks
