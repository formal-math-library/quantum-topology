/-
Berge's list of knots with a lens space surgery, as a table of pairs of numbers.
-/
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq

/-!
# Berge's table

Berge enumerated twelve types of knots in the 3-sphere with a surgery that gives a lens space.  If
the slope `p` is positive, the lens space is `L(p, q)` with `q ≡ -k² (mod p)`, where `k` is the
homology class of the dual knot, and the table lists the pairs `(p, k)`.

## Main definition

* `FurtherTheorems.BergeKnots.IsBergePair p k`: the pair `(p, k)` stands in the table.
-/

namespace FurtherTheorems.BergeKnots

/-- The pair `(p, k)` of a positive integer `p` and an integer `k` stands in **Berge's table** of the
knots in lens spaces of order `p` with a positive surgery to the 3-sphere, `k` being the homology
class of the knot.  Each constructor is one line of the table, with `ε = ±1` for its two signs; `k`
is positive in the lines of types I to VIII.  Type VI is a special case of type V, and a negative
`k` in the lines of types IX and X gives types XI and XII.

See more: greene-lens-space-realization p.3 ; greene-lens-space-realization p.4 -/
inductive IsBergePair (p : ℕ) (k : ℤ) : Prop
  /-- Type I: `p = i k ± 1` with `gcd (i, k) = 1`. -/
  | typeI (i : ℤ) (ε : ℤˣ) (hp : 0 < p) (hk : 0 < k) (hik : Int.gcd i k = 1)
      (h : (p : ℤ) = i * k + ε)
  /-- Type II: `p = i k ± 1` with `gcd (i, k) = 2` and `i, k ≥ 4`. -/
  | typeII (i : ℤ) (ε : ℤˣ) (hi : 4 ≤ i) (hk : 4 ≤ k) (hik : Int.gcd i k = 2)
      (h : (p : ℤ) = i * k + ε)
  /-- Type III (a): `p ≡ ±(2k - 1) d (mod k²)` with `d ∣ k + 1` and `(k + 1) / d` odd. -/
  | typeIIIa (d : ℤ) (ε : ℤˣ) (hp : 0 < p) (hk : 0 < k) (hd : d ∣ k + 1) (hodd : Odd ((k + 1) / d))
      (h : p ≡ ε * ((2 * k - 1) * d) [ZMOD k ^ 2])
  /-- Type III (b): `p ≡ ±(2k + 1) d (mod k²)` with `d ∣ k - 1` and `(k - 1) / d` odd. -/
  | typeIIIb (d : ℤ) (ε : ℤˣ) (hp : 0 < p) (hk : 0 < k) (hd : d ∣ k - 1) (hodd : Odd ((k - 1) / d))
      (h : p ≡ ε * ((2 * k + 1) * d) [ZMOD k ^ 2])
  /-- Type IV (a): `p ≡ ±(k - 1) d (mod k²)` with `d ∣ 2k + 1`. -/
  | typeIVa (d : ℤ) (ε : ℤˣ) (hp : 0 < p) (hk : 0 < k) (hd : d ∣ 2 * k + 1)
      (h : p ≡ ε * ((k - 1) * d) [ZMOD k ^ 2])
  /-- Type IV (b): `p ≡ ±(k + 1) d (mod k²)` with `d ∣ 2k - 1`. -/
  | typeIVb (d : ℤ) (ε : ℤˣ) (hp : 0 < p) (hk : 0 < k) (hd : d ∣ 2 * k - 1)
      (h : p ≡ ε * ((k + 1) * d) [ZMOD k ^ 2])
  /-- Type V (a): `p ≡ ±(k + 1) d (mod k²)` with `d ∣ k + 1` and `d` odd. -/
  | typeVa (d : ℤ) (ε : ℤˣ) (hp : 0 < p) (hk : 0 < k) (hd : d ∣ k + 1) (hodd : Odd d)
      (h : p ≡ ε * ((k + 1) * d) [ZMOD k ^ 2])
  /-- Type V (b): `p ≡ ±(k - 1) d (mod k²)` with `d ∣ k - 1` and `d` odd. -/
  | typeVb (d : ℤ) (ε : ℤˣ) (hp : 0 < p) (hk : 0 < k) (hd : d ∣ k - 1) (hodd : Odd d)
      (h : p ≡ ε * ((k - 1) * d) [ZMOD k ^ 2])
  /-- Type VII: `k² + k + 1 ≡ 0 (mod p)`. -/
  | typeVII (hk : 0 < k) (h : k ^ 2 + k + 1 ≡ 0 [ZMOD p])
  /-- Type VIII: `k² - k - 1 ≡ 0 (mod p)`. -/
  | typeVIII (hk : 0 < k) (h : k ^ 2 - k - 1 ≡ 0 [ZMOD p])
  /-- Types IX and XI: `p = (2k² + k + 1) / 11` with `k ≡ 2 (mod 11)`. -/
  | typeIX (h : 11 * (p : ℤ) = 2 * k ^ 2 + k + 1) (hk : k ≡ 2 [ZMOD 11])
  /-- Types X and XII: `p = (2k² + k + 1) / 11` with `k ≡ 3 (mod 11)`. -/
  | typeX (h : 11 * (p : ℤ) = 2 * k ^ 2 + k + 1) (hk : k ≡ 3 [ZMOD 11])

end FurtherTheorems.BergeKnots
