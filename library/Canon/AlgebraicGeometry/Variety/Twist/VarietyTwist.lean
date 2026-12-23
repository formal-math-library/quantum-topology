import Canon.AlgebraicGeometry.Variety.Twist
import Canon.AlgebraicGeometry.Variety.Zariski

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k']

/-- A `k`-scheme `Y` is a `k'/k`-twist (a `k'/k`-form) of the `k`-scheme `X` if `Y` is a
`k`-variety (`Y → Spec k` separated and of finite type) and `X_{k'} ≅ Y_{k'}` as `k'`-schemes. A
twist of `X` without qualification is a `kˢ/k`-twist (`k' = SeparableClosure k`).
Not claimed: that `X` is a quasi-projective `k`-variety or that `k'/k` is Galois; these are
Poonen's standing hypotheses, not clauses of the definition.
If `X` is a `k`-variety, the clause on `Y` follows from the isomorphism by descent (not proved here); it bites only off varieties (`not_isVarietyTwist_ratFunc`).
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), §1.3.2.
Catalogue: nt-def-twist-of-a-variety. -/
def IsVarietyTwist (X Y : Over (Spec (.of k))) : Prop :=
  IsVariety Y.hom ∧ IsTwist k' X Y

end AlgebraicGeometry.Scheme
