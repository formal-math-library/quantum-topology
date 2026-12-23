/-
The values of the twists on the six generators of the genus two spherical DAHA.
-/
import Canon.DAHA.GenusTwo.Operators

/-!
# The images of the generators under the twists

For each of the six loops the twist fixes the operators of the disjoint loops and of the loop
itself and sends the operator of a loop that crosses it once to a `q`-commutator of the two.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K]

/-- The `q`-commutator `(q^{1/4} f g - q^{-1/4} g f) / (q^{1/2} - q^{-1/2})`. -/
def qCommutator (u : Kˣ) (f g : Module.End K (RatFun K)) : Module.End K (RatFun K) :=
  ((u : K) ^ 2 - (↑u⁻¹ : K) ^ 2)⁻¹ • ((u : K) • (f * g) - (↑u⁻¹ : K) • (g * f))

/-- The image of the operator of the loop `l` under the twist of the loop `c`.  The loops `A k`
and `B i` cross exactly when `i ≠ k`; every other pair is disjoint or equal. -/
def twistImage (u w : Kˣ) : Loop → Loop → Module.End K (RatFun K)
  | .A k, .B i => if i = k then knotOperator u w (.B i)
      else qCommutator u (knotOperator u w (.B i)) (knotOperator u w (.A k))
  | .B k, .A i => if i = k then knotOperator u w (.A i)
      else qCommutator u (knotOperator u w (.A i)) (knotOperator u w (.B k))
  | .A _, .A i => knotOperator u w (.A i)
  | .B _, .B i => knotOperator u w (.B i)

end GenusTwoDAHA
