import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Seminorm
import Mathlib.Algebra.Star.StarAlgHom

/-!
# C*-seminorms

## Main definitions

* `CStarSeminorm S`: the C*-seminorms of a complex `*`-algebra `S`.
-/

noncomputable section

universe u

/-- A C*-seminorm on a complex `*`-algebra `S`: a seminorm `p` with `p (x * y) ≤ p x * p y` and
`p (star x * x) = p x ^ 2`.  The star of a `*`-algebra conjugates scalars, `StarModule ℂ S`; the
definition is stated without this assumption.

See more: standard textbooks -/
structure CStarSeminorm (S : Type u) [Ring S] [Algebra ℂ S] [StarRing S]
    extends Seminorm ℂ S where
  /-- Submultiplicativity. -/
  map_mul_le' : ∀ x y, toFun (x * y) ≤ toFun x * toFun y
  /-- The C*-identity. -/
  map_star_mul_self' : ∀ x, toFun (star x * x) = toFun x ^ 2

namespace CStarSeminorm

variable {S : Type u} [Ring S] [Algebra ℂ S] [StarRing S]

instance : CoeFun (CStarSeminorm S) fun _ => S → ℝ := ⟨fun p => p.toFun⟩

theorem coe_toSeminorm (p : CStarSeminorm S) (x : S) : p.toSeminorm x = p x := rfl

variable (p : CStarSeminorm S)

theorem map_mul_le (x y : S) : p (x * y) ≤ p x * p y := p.map_mul_le' x y

theorem map_star_mul_self (x : S) : p (star x * x) = p x ^ 2 := p.map_star_mul_self' x

theorem nonneg (x : S) : 0 ≤ p x := apply_nonneg p.toSeminorm x

end CStarSeminorm

end
