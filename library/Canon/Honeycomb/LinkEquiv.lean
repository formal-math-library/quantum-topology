import Mathlib.Data.ZMod.Basic

/-!
# The effective spins of the honeycomb model as links of a square lattice

When `|J_z|` is much larger than `|J_x|` and `|J_y|` in the Kitaev honeycomb model, the two spins
at the ends of each `z`-link are aligned and form one effective spin. Kitaev places the effective
spins on the links of a square lattice `Λ′`. This file defines that identification, on the infinite
lattice and on periodic lattices.

## Coordinates

With the `z`-links drawn vertically, the centres of the `z`-links form a lattice `Λ` with basis
`n₁`, `n₂` (pointing up and to the right, and up and to the left). Put `m₁ = n₁ - n₂`, which is
horizontal, and `m₂ = n₁ + n₂`, which is vertical; then `m₁` and `n₂` also form a basis of `Λ`, and
`m₂ = m₁ + 2 n₂`. The effective spin with coordinates `(a, c)` stands at `a m₁ + c n₂`. The lattice
`Λ′` has the basis `m₁`, `m₂`; its links are indexed as in the toric code: the link `(x, y, 0)` is
horizontal and joins the vertex `x m₁ + y m₂` to the next one on the right, the link `(x, y, 1)` is
vertical and joins it to the next one above.

For `L = 0` the coordinates are integers (`ZMod 0` is `ℤ`): this is the infinite lattice of the
source. For `L ≥ 1` the lattice is taken periodic with periods `L m₁` and `L m₂`, so that the
effective spins are indexed by `ZMod L × ZMod (2 * L)` and the links of `Λ′` by
`ZMod L × ZMod L × Fin 2`.
-/

namespace Honeycomb

/-- The identification of the effective spins with the links of the square lattice `Λ′` with basis
`m₁`, `m₂`: the effective spin `(a, c)` sits on the link `(a - y, y, t)`, where `y` and `t` are the
quotient and the remainder of `c` by `2`. Spins in even rows sit on horizontal links (`t = 0`),
spins in odd rows on vertical links (`t = 1`). Conversely the horizontal link from the vertex
`(x, y)` to `(x + 1, y)` carries the effective spin `(x + y, 2 y)`, and the vertical link from
`(x, y)` to `(x, y + 1)` carries `(x + y, 2 y + 1)`. For `L = 0` the coordinates are integers and
the lattices are the infinite lattices of the source; for `L ≥ 1` they are taken with the periods
`L m₁` and `L m₂`, and the quotient and the remainder are those of the representative of `c` in
`{0, …, 2 L - 1}`. The vertex `(x, y)` is the centre of the hexagon whose right `z`-link is
`(x + y, 2 y)`.

See more: kitaev-anyons p.21
Convention: the spin `(a, c)` is `a m₁ + c n₂` in `Λ = ℤ n₁ + ℤ n₂`, `m₁ = n₁ - n₂`; `Λ′ = ℤ m₁ + ℤ m₂`, `m₂ = n₁ + n₂`; the link `(x, y, t)` of `Λ′`, horizontal if `t = 0`, vertical if `t = 1`, has midpoint `x m₁ + y m₂ + t n₂`; `L = 0`: the source's infinite lattices; `L ≥ 1`: periods `L m₁`, `L m₂`. -/
def linkEquiv (L : ℕ) : ZMod L × ZMod (2 * L) ≃ ZMod L × ZMod L × Fin 2 where
  toFun z :=
    (z.1 - (((z.2.cast : ℤ) / 2 : ℤ) : ZMod L), (((z.2.cast : ℤ) / 2 : ℤ) : ZMod L),
      Fin.ofNat 2 ((z.2.cast : ℤ) % 2).toNat)
  invFun e := (e.1 + e.2.1, ((2 * (e.2.1.cast : ℤ) + e.2.2.val : ℤ) : ZMod (2 * L)))
  left_inv z := by
    obtain ⟨a, c⟩ := z
    have h2 : (0 : ℤ) ≤ (c.cast : ℤ) % 2 := Int.emod_nonneg _ (by decide)
    have h3 : (c.cast : ℤ) % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
    have ht : ((Fin.ofNat 2 ((c.cast : ℤ) % 2).toNat).val : ℤ) = (c.cast : ℤ) % 2 := by
      rw [Fin.val_ofNat]
      omega
    ext
    · simp
    · simp only
      rw [ht, ZMod.coe_intCast]
      have key : (2 * ((c.cast : ℤ) / 2 % (L : ℤ)) + (c.cast : ℤ) % 2) ≡ (c.cast : ℤ)
          [ZMOD ((2 * L : ℕ) : ℤ)] := by
        have h1 : (c.cast : ℤ) / 2 % (L : ℤ) ≡ (c.cast : ℤ) / 2 [ZMOD (L : ℤ)] :=
          Int.mod_modEq _ _
        have h4 := (h1.mul_left' (c := 2)).add_right ((c.cast : ℤ) % 2)
        rw [Int.mul_ediv_add_emod] at h4
        simpa using h4
      rw [(ZMod.intCast_eq_intCast_iff _ _ _).mpr key, ZMod.intCast_zmod_cast]
  right_inv e := by
    obtain ⟨x, y, t⟩ := e
    have ht := t.isLt
    have hy : (y.cast : ℤ) % L = y.cast := by
      have h := ZMod.coe_intCast (n := L) (y.cast : ℤ)
      rw [ZMod.intCast_zmod_cast] at h
      exact h.symm
    have hr : (((2 * (y.cast : ℤ) + t.val : ℤ) : ZMod (2 * L)).cast : ℤ) =
        2 * (y.cast : ℤ) + t.val := by
      rw [ZMod.coe_intCast]
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · simp
      · have hL' : (0 : ℤ) < L := by exact_mod_cast hL
        have h0 := Int.emod_nonneg (y.cast : ℤ) hL'.ne'
        have h1 := Int.emod_lt_of_pos (y.cast : ℤ) hL'
        rw [hy] at h0 h1
        apply Int.emod_eq_of_lt
        · omega
        · push_cast
          omega
    simp only [hr]
    have hq : (2 * (y.cast : ℤ) + (t.val : ℤ)) / 2 = y.cast := by omega
    have hm : ((2 * (y.cast : ℤ) + (t.val : ℤ)) % 2).toNat = t.val := by omega
    rw [hq, hm, ZMod.intCast_zmod_cast]
    ext
    · simp
    · simp
    · simp only [Fin.val_ofNat]
      omega

end Honeycomb
