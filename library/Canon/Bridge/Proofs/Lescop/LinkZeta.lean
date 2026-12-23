/-
Lescop's `ζ` read from the Alexander–Conway function of a link in space.
-/
import Canon.Lemmas.Lescop.PotentialFamily
import Canon.Other.Proofs.KnotPolynomial.ConwayPotential
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SymmetrisedPotential

/-!
# `ζ` from the Alexander–Conway function

The Alexander–Conway function of a link of period one, sign included, is the value of a finite
exponential sum; `Canon.Link.HasZeta M z` says that `z` is Lescop's `ζ` read from that sum.

## Main definitions

* `Canon.Link.HasZeta`

## Main results

* `Canon.alexanderConwayValue_eq_squaresHom`, `Canon.squaresHom_bracket`
-/

noncomputable section

namespace Canon

open Complex in
/-- The value of the Alexander–Conway function as a value of a homomorphism. -/
theorem alexanderConwayValue_eq_squaresHom {m : ℕ} (p : AddMonoidAlgebra ℤ (Fin m → ℚ))
    (w : Fin m → ℂ) :
    alexanderConwayValue p w =
      squaresHom w p / if m = 1 then ∏ j, (exp (w j) - exp (-w j)) else 1 := by
  rw [squaresHom_apply, alexanderConwayValue]

open AddMonoidAlgebra Complex Lescop in
/-- The value of a bracket. -/
theorem squaresHom_bracket {n : ℕ} (w : Fin n → ℂ) (v : Fin n → ℚ) :
    squaresHom w (bracket v) =
      exp (∑ j, (v j : ℂ) * w j) - exp (-∑ j, (v j : ℂ) * w j) := by
  rw [bracket, map_sub, squaresHom_single, squaresHom_single]
  congr 2
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp; ring
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp; ring

namespace Link

/-- The number `z` is Lescop's `ζ` of the link `M`, read from the exponential sum of its
Alexander–Conway function. -/
def HasZeta (M : Link) (z : ℚ) : Prop :=
  ∃ p : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ),
    M.IsAlexanderConwayFunction (alexanderConwayValue p) ∧
      z = Lescop.linkZeta Finset.univ p

end Link

end Canon
