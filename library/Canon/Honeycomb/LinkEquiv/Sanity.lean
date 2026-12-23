import Canon.Honeycomb.LinkEquiv
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the identification of effective spins with links of the square lattice

The effective spin `(a, c)` stands at `a m₁ + c n₂`, and the lattice `Λ′` has the basis `m₁`,
`m₂ = m₁ + 2 n₂`. The tests check that `Honeycomb.linkEquiv` is the geometric identification. On
the infinite lattice (`L = 0`) they give both directions in integer coordinates; on the periodic
lattices they show that the identification is the one of the infinite lattice read modulo the
periods. For every `L`: the horizontal link at the origin carries the spin at the origin, the
vertical link at a vertex carries the spin one step `n₂` further than the horizontal link there,
and moving a link by one step to the right or upwards moves its spin by `m₁` or by `m₂`; these four
facts determine the identification. The tests then show that the four spins around a hexagon in an
even row are the four links at a vertex of `Λ′`, that the four spins around a hexagon in an odd row
are the four links around a face, and compute values on small tori.
-/

namespace Honeycomb

namespace LinkEquivTest

/-! ### The infinite lattice -/

/-- On the infinite lattice the effective spin `(a, c)` sits on the link `(a - y, y, t)`, where
`y = ⌊c / 2⌋` and `t` is the remainder of `c` by `2`. -/
theorem apply_zero (a c : ℤ) :
    linkEquiv 0 (a, c) = (a - c / 2, c / 2, Fin.ofNat 2 (c % 2).toNat) := rfl

/-- On the infinite lattice the link `(x, y, t)` carries the effective spin `(x + y, 2 y + t)`,
which stands at `x m₁ + y m₂ + t n₂`, the midpoint of the link. -/
theorem symm_apply_zero (x y : ℤ) (t : Fin 2) :
    (linkEquiv 0).symm (x, y, t) = (x + y, 2 * y + t.val) := rfl

/-- On the infinite lattice the spin at `-n₂`, in the row below the origin, sits on the vertical
link leaving the vertex `m₁ - m₂`. -/
theorem zero_zero_neg_one : linkEquiv 0 (0, -1) = (1, -1, 1) := by decide

/-! ### Integer coordinates on the periodic lattices -/

variable (L : ℕ)

/-- Doubling is well defined from the integers modulo `L` to the integers modulo `2 L`. -/
theorem intCast_two_mul_cast (k : ℤ) :
    ((2 * ((k : ZMod L).cast : ℤ) : ℤ) : ZMod (2 * L)) = ((2 * k : ℤ) : ZMod (2 * L)) := by
  rw [ZMod.coe_intCast, ZMod.intCast_eq_intCast_iff]
  have h1 : k % (L : ℤ) ≡ k [ZMOD (L : ℤ)] := Int.mod_modEq _ _
  simpa using h1.mul_left' (c := 2)

/-- The link `(x, y, t)`, with integers `x`, `y` read modulo `L`, carries the effective spin
`(x + y, 2 y + t)` read modulo `L` and modulo `2 L`: the identification on a periodic lattice is
the one of the infinite lattice modulo the periods. -/
theorem symm_intCast (x y : ℤ) (t : Fin 2) :
    (linkEquiv L).symm ((x : ZMod L), (y : ZMod L), t) =
      (((x + y : ℤ) : ZMod L), ((2 * y + t.val : ℤ) : ZMod (2 * L))) := by
  change ((x : ZMod L) + (y : ZMod L),
    ((2 * ((y : ZMod L).cast : ℤ) + t.val : ℤ) : ZMod (2 * L))) = _
  ext
  · simp
  · simp only
    rw [Int.cast_add, intCast_two_mul_cast, Int.cast_add]

/-- The effective spin `(a, c)`, with integers `a` and `c` read modulo `L` and modulo `2 L`, sits
on the link `(a - y, y, t)`, where `y = ⌊c / 2⌋` and `t` is the remainder of `c` by `2`. -/
theorem apply_intCast (a c : ℤ) :
    linkEquiv L ((a : ZMod L), (c : ZMod (2 * L))) =
      (((a - c / 2 : ℤ) : ZMod L), ((c / 2 : ℤ) : ZMod L), Fin.ofNat 2 (c % 2).toNat) := by
  rw [← Equiv.eq_symm_apply, symm_intCast]
  have h2 : (0 : ℤ) ≤ c % 2 := Int.emod_nonneg _ (by norm_num)
  have h3 : c % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  have ht : ((Fin.ofNat 2 (c % 2).toNat).val : ℤ) = c % 2 := by
    rw [Fin.val_ofNat]
    omega
  rw [ht, Int.mul_ediv_add_emod, sub_add_cancel]

/-! ### The four facts that determine the identification -/

/-- The horizontal link leaving the origin carries the effective spin at the origin. -/
theorem symm_origin : (linkEquiv L).symm (0, 0, 0) = (0, 0) := by
  have h := symm_intCast L 0 0 0
  simpa using h

/-- The vertical link leaving the vertex `(x, y)` carries the effective spin one step `n₂` further
than the spin of the horizontal link leaving that vertex. -/
theorem symm_vertical (x y : ZMod L) :
    (linkEquiv L).symm (x, y, 1) = (linkEquiv L).symm (x, y, 0) + (0, 1) := by
  have h0 := symm_intCast L x.cast y.cast 0
  have h1 := symm_intCast L x.cast y.cast 1
  rw [ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast] at h0 h1
  rw [h0, h1]
  ext <;> simp

/-- Moving a link by one step to the right moves its effective spin by `m₁`. -/
theorem symm_add_right (x y : ZMod L) (t : Fin 2) :
    (linkEquiv L).symm (x + 1, y, t) = (linkEquiv L).symm (x, y, t) + (1, 0) := by
  have h0 := symm_intCast L x.cast y.cast t
  have h1 := symm_intCast L (x.cast + 1) y.cast t
  rw [Int.cast_add, Int.cast_one] at h1
  rw [ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast] at h0 h1
  rw [h0, h1]
  ext
  · simp only [Prod.fst_add]
    push_cast
    ring
  · simp

/-- Moving a link by one step upwards moves its effective spin by `m₂ = m₁ + 2 n₂`. -/
theorem symm_add_up (x y : ZMod L) (t : Fin 2) :
    (linkEquiv L).symm (x, y + 1, t) = (linkEquiv L).symm (x, y, t) + (1, 2) := by
  have h0 := symm_intCast L x.cast y.cast t
  have h1 := symm_intCast L x.cast (y.cast + 1) t
  rw [Int.cast_add, Int.cast_one] at h1
  rw [ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast] at h0 h1
  rw [h0, h1]
  ext
  · simp only [Prod.fst_add]
    push_cast
    ring
  · simp only [Prod.snd_add]
    push_cast
    ring

/-! ### Rows and orientations -/

/-- Effective spins in even rows sit on horizontal links, those in odd rows on vertical links. -/
theorem snd_snd_eq_zero_iff (z : ZMod L × ZMod (2 * L)) :
    (linkEquiv L z).2.2 = 0 ↔ Even (z.2.cast : ℤ) := by
  change Fin.ofNat 2 ((z.2.cast : ℤ) % 2).toNat = 0 ↔ _
  rw [Int.even_iff, Fin.ext_iff, Fin.val_ofNat]
  have h2 : (0 : ℤ) ≤ (z.2.cast : ℤ) % 2 := Int.emod_nonneg _ (by norm_num)
  have h3 : (z.2.cast : ℤ) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  constructor
  · intro h
    have : ((z.2.cast : ℤ) % 2).toNat % 2 = 0 := h
    omega
  · intro h
    rw [h]
    rfl

/-! ### Hexagons of the effective spin lattice and vertices and faces of `Λ′`

The hexagon whose left `z`-link is `p` has the right, upper and lower `z`-links `p + (1, 0)`,
`p + (1, 1)` and `p - (0, 1)`. -/

/-- For a hexagon whose left `z`-link sits on the horizontal link `(x, y, 0)`, the right `z`-link
sits on the horizontal link leaving the vertex `(x + 1, y)`. -/
theorem right_of_horizontal (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 0) + (1, 0)) = (x + 1, y, 0) := by
  rw [← Equiv.eq_symm_apply, symm_add_right]

/-- For a hexagon whose left `z`-link sits on the horizontal link `(x, y, 0)`, the upper `z`-link
sits on the vertical link leaving the vertex `(x + 1, y)`. -/
theorem up_of_horizontal (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 0) + (1, 1)) = (x + 1, y, 1) := by
  rw [← Equiv.eq_symm_apply, symm_vertical, symm_add_right, add_assoc]
  simp

/-- For a hexagon whose left `z`-link sits on the horizontal link `(x, y, 0)`, the lower `z`-link
sits on the vertical link arriving at the vertex `(x + 1, y)` from below. Together with the link
`(x, y, 0)` itself these are the four links at the vertex `(x + 1, y)`. -/
theorem down_of_horizontal (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 0) - (0, 1)) = (x + 1, y - 1, 1) := by
  have h := symm_add_up L (x + 1) (y - 1) 0
  rw [sub_add_cancel, symm_add_right] at h
  rw [← Equiv.eq_symm_apply, symm_vertical, eq_sub_of_add_eq h.symm]
  ext
  · simp
  · simp only [Prod.snd_sub, Prod.snd_add]
    ring

/-- For a hexagon whose left `z`-link sits on the vertical link `(x, y, 1)`, the right `z`-link
sits on the vertical link leaving the vertex `(x + 1, y)`. -/
theorem right_of_vertical (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 1) + (1, 0)) = (x + 1, y, 1) := by
  rw [← Equiv.eq_symm_apply, symm_add_right]

/-- For a hexagon whose left `z`-link sits on the vertical link `(x, y, 1)`, the upper `z`-link
sits on the horizontal link leaving the vertex `(x, y + 1)`. -/
theorem up_of_vertical (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 1) + (1, 1)) = (x, y + 1, 0) := by
  rw [← Equiv.eq_symm_apply, symm_vertical, symm_add_up]
  ext
  · simp
  · simp only [Prod.snd_add]
    ring

/-- For a hexagon whose left `z`-link sits on the vertical link `(x, y, 1)`, the lower `z`-link
sits on the horizontal link leaving the vertex `(x, y)`. Together with the link `(x, y, 1)` itself
these are the four links around the face whose lower left corner is the vertex `(x, y)`. -/
theorem down_of_vertical (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 1) - (0, 1)) = (x, y, 0) := by
  rw [← Equiv.eq_symm_apply, symm_vertical, add_sub_cancel_right]

/-! ### Values on small tori -/

/-- On the `1 × 1` torus the two effective spins sit on the horizontal and on the vertical
link. -/
theorem one_zero_one : linkEquiv 1 (0, 1) = (0, 0, 1) := by decide

/-- On the `2 × 2` torus the spin at `2 n₂ = m₂ - m₁` sits on the horizontal link leaving the
vertex `-m₁ + m₂ = (1, 1)`. -/
theorem two_zero_two : linkEquiv 2 (0, 2) = (1, 1, 0) := by decide

/-- On the `2 × 2` torus the spin at `m₁ + 3 n₂` sits on the vertical link leaving the vertex
`(0, 1)`. -/
theorem two_one_three : linkEquiv 2 (1, 3) = (0, 1, 1) := by decide

/-- On the `3 × 3` torus the spin at `2 n₂ = m₂ - m₁` sits on the horizontal link leaving the
vertex `-m₁ + m₂ = (2, 1)`. -/
theorem three_zero_two : linkEquiv 3 (0, 2) = (2, 1, 0) := by decide

/-- The identification is not the one that forgets the shear between the two bases: on the
`3 × 3` torus the spin at `2 n₂` does not sit on the link `(0, 1, 0)`. -/
theorem three_zero_two_ne : linkEquiv 3 (0, 2) ≠ (0, 1, 0) := by decide

end LinkEquivTest

end Honeycomb
