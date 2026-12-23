import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetStrands

/-!
# Alternating sums over deleted strands

Forgetting a strand and giving it the number `1` deletes it. The alternating sum over the subsets
of some strands of the classes with these deleted is the braid form of the bracket of the link
made of these components.

## Main definitions

* `Canon.BraidGroup.cutFraming`: the numbers with `1` at deleted strands.
* `Canon.BraidGroup.cutSum`: the alternating sum.
-/

noncomputable section

namespace Canon.BraidGroup

variable {n : ℕ}

/-- The numbers `φ` with the number `1` at the strands in `U`. -/
def cutFraming (φ : Fin n → ℤ) (U : Finset (Fin n)) : Fin n → ℤ :=
  fun p => if p ∈ U then 1 else φ p

/-- Cutting two sets of strands in turn cuts their union. -/
theorem cutFraming_cutFraming (φ : Fin n → ℤ) (U V : Finset (Fin n)) :
    cutFraming (cutFraming φ V) U = cutFraming φ (U ∪ V) := by
  funext p
  by_cases hU : p ∈ U <;> simp [cutFraming, hU]

/-- The alternating sum of the classes with the sets of strands in `S` deleted. -/
def cutSum (φ : Fin n → ℤ) (S : Finset (Fin n)) (β : pureBraidGroup n) :
    HomologySphereClass →₀ ℚ :=
  ∑ U ∈ S.powerset, (-1 : ℚ) ^ U.card •
    closureClass (forgetStrands U β : BraidGroup n) (cutFraming φ U)

end Canon.BraidGroup

end
