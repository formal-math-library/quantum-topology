import Canon.Data.ZMod.Elementary
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs

namespace Int

/-- The residue class `[a]_n = a + nℤ` of the integer `a` modulo `n`: the set of integers `z`
with `z ≡ a (mod n)`, i.e. the equivalence class of `a` for congruence modulo `n`, equivalently
`{a + ny : y ∈ ℤ}`. Any member is a representative. The source fixes `n > 0`; here `n : ℤ` is
arbitrary, `n = 0` giving the singleton `{a}` and `−n` the same class as `n`. The class as an
element of the ring `ℤ/nℤ` is `(a : ZMod n)` (`Canon.Data.ZMod.Elementary`).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §2.5, unnumbered,
p. 25.
Catalogue: nt-def-residue-class. -/
def residueClass (n a : ℤ) : Set ℤ :=
  {z | z ≡ a [ZMOD n]}

/-- The integer `z` is a multiplicative inverse of the integer `a` modulo `n` when
`az ≡ 1 (mod n)`. Such a `z` exists exactly when `gcd(a, n) = 1`, and is then unique modulo `n`.
The source fixes `n > 0`; for `n = 0` the condition is `az = 1`, and for `n = ±1` every `z` is
an inverse of every `a` (the zero ring).
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §2.3, unnumbered,
prose definition, 'Modular inverses'.
Catalogue: nt-def-modular-multiplicative-inverse. -/
def IsModInverse (n a z : ℤ) : Prop :=
  a * z ≡ 1 [ZMOD n]

/-- The multiplication-by-`a` map `τ_a : I_n → I_n` on `I_n = {0, …, n − 1}` (here `Fin n`),
sending `z` to `az mod n`, the least non-negative residue of `az` modulo `n`. The integer `a` may
be negative; `az mod n` is Mathlib's `Int.emod`, which is non-negative. For `n = 0`, `I_0` is
empty and so is the map.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, §2.3, unnumbered,
following Theorem 2.5.
Catalogue: nt-con-multiplication-by-a-map-on-residues-mod-n. -/
def mulModMap (n : ℕ) (a : ℤ) (z : Fin n) : Fin n :=
  ⟨(a * (z : ℕ) % n).toNat, by
    have hn : (0 : ℤ) < n := by have := z.pos; omega
    rw [Int.toNat_lt (Int.emod_nonneg _ hn.ne')]
    exact Int.emod_lt_of_pos _ hn⟩

end Int

namespace Rat

/-- The operation `s mod n` for a rational number `s`: when `s = b / a` with `gcd(a, n) = 1`, it
is the unique integer `z` with `0 ≤ z < n` and `az ≡ b (mod n)`. Written with the reduced
fraction `s = num / den` (whose `den` divides `a`, hence is coprime to `n`), it is the class
`num · den⁻¹` in `ℤ/|n|ℤ`, lifted to `ℤ` and reduced by `Int.emod`; so it does not depend on the
fraction chosen for `s`. On an integer `s` it is the integer `s mod n`, also for `n = 0`. When
`den` is not invertible modulo `n` the value is Mathlib's junk inverse, outside the source.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, p. 22, unnumbered,
prose definition.
Catalogue: nt-def-the-mod-operation-extended-to-rational-numbers. -/
def emod (s : ℚ) (n : ℤ) : ℤ :=
  (ZMod.cast ((s.num : ZMod n.natAbs) * (s.den : ZMod n.natAbs)⁻¹) : ℤ) % n

end Rat

namespace Int

/-- The notation `a⁻¹ mod n`: the rational mod operation applied to `s = 1 / a`, which for
`gcd(a, n) = 1` and `n > 0` is the unique multiplicative inverse of `a` modulo `n` in
`{0, …, n − 1}`. Off the hypothesis `gcd(a, n) = 1` the value is not an inverse.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, p. 22, unnumbered.
Catalogue: nt-not-a-1-mod-n. -/
def invMod (a n : ℤ) : ℤ :=
  ((a : ℚ)⁻¹).emod n

end Int
