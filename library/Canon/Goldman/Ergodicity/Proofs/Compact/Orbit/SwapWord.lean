/-
Nine Dehn twists that swap two neighbouring handles of a surface.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

/-!
# A word of twists that swaps two neighbouring handles

On the values `a, b, c, d` of the generators `aᵢ, bᵢ, aⱼ, bⱼ` of two neighbouring handles of a
surface the Dehn twists along `aᵢ`, `bᵢ`, `aⱼ`, `bⱼ` and along `y = bᵢ⁻¹ aⱼ bⱼ aⱼ⁻¹` act by
`b ↦ b a`, `a ↦ a b`, `d ↦ d c`, `c ↦ c d` and `(a, b, c) ↦ (a y, y⁻¹ b y, y⁻¹ c)`.  All keep the
product of the two commutators.  Nine of them and their inverses carry the second pair to the
pair `(a b a⁻¹, a⁻¹)`, which has the commutator of the first, and the first pair to the same
pair formed from the second, conjugated by that commutator.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_swap_of_twist_closed`: the word, as a property of what
  is kept by five of these maps.
-/

namespace Goldman.CompactErgodicity.Orbit

/-- **The swap word.**  A property of quadruples kept by the inverse twists along `aᵢ`, `aⱼ`, `y`
and the twists along `bᵢ`, `bⱼ` holds, with each quadruple, at the one with the second pair
`(a b a⁻¹, a⁻¹)` and the first pair `(c d c⁻¹, c⁻¹)` conjugated by `[a, b]`. -/
theorem exists_swap_of_twist_closed {G : Type*} [Group G] {P : G → G → G → G → Prop}
    (ha : ∀ a b c d, P a b c d → P a (b * a⁻¹) c d)
    (hb : ∀ a b c d, P a b c d → P (a * b) b c d)
    (hc : ∀ a b c d, P a b c d → P a b c (d * c⁻¹))
    (hd : ∀ a b c d, P a b c d → P a b (c * d) d)
    (hy : ∀ a b c d, P a b c d → P (a * (b⁻¹ * (c * d * c⁻¹))⁻¹)
      (b⁻¹ * (c * d * c⁻¹) * b * (b⁻¹ * (c * d * c⁻¹))⁻¹) (b⁻¹ * (c * d * c⁻¹) * c) d)
    {a b c d : G} (h : P a b c d) :
    P (a * b * a⁻¹ * b⁻¹ * (c * d * c⁻¹) * (a * b * a⁻¹ * b⁻¹)⁻¹)
      (a * b * a⁻¹ * b⁻¹ * c⁻¹ * (a * b * a⁻¹ * b⁻¹)⁻¹) (a * b * a⁻¹) a⁻¹ := by
  have h1 : P (a * c * d⁻¹ * c⁻¹ * b) (b⁻¹ * c * d * c⁻¹ * b * c * d⁻¹ * c⁻¹ * b)
      (b⁻¹ * c * d) d := by
    convert hy _ _ _ _ h using 1 <;> group
  have h3 : P (a * c * d⁻¹ * c⁻¹ * b) (b⁻¹ * c * d * c⁻¹ * b * a⁻¹) (b⁻¹ * c * d)
      (c⁻¹ * b) := by
    convert ha _ _ _ _ (hc _ _ _ _ h1) using 1 <;> group
  have h4 : P (a * c * a⁻¹) (a * c⁻¹ * b * a⁻¹ * b⁻¹ * c * d * a⁻¹) a (c⁻¹ * b) := by
    convert hy _ _ _ _ h3 using 1 <;> group
  have h6 : P (a * b * a⁻¹ * b⁻¹ * c * d * a⁻¹) (a * c⁻¹ * a⁻¹) a (c⁻¹ * b) := by
    convert ha _ _ _ _ (hb _ _ _ _ h4) using 1 <;> group
  have h8 : P (a * b * a⁻¹ * b⁻¹ * c * d * a⁻¹) (a * c⁻¹ * a⁻¹) (a * c⁻¹ * b) a⁻¹ := by
    convert hc _ _ _ _ (hd _ _ _ _ h6) using 1 <;> group
  convert hy _ _ _ _ h8 using 1 <;> group

end Goldman.CompactErgodicity.Orbit
