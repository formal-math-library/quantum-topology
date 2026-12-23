/-
Unitaries under homomorphisms and antihomomorphisms of von Neumann algebras.
-/
import Canon.ConformalNet.Defect

/-!
# Unitaries under oriented homomorphisms

The maps of a conformal net and of a defect are homomorphisms or antihomomorphisms, as they keep or
reverse the orientation. Both carry unitaries to unitaries.

## Main results

* `AdditionalLemmas.ConformalNets.mem_unitary_of_isOrientedHom`
-/

open ConformalNet

namespace AdditionalLemmas.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- Maps that keep or reverse products carry unitaries to unitaries. -/
theorem mem_unitary_of_isOrientedHom {M N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] N.Elements} (h : IsOrientedHom p φ) {x : M.Elements}
    (hx : x ∈ unitary M.Elements) : φ x ∈ unitary N.Elements := by
  have h₁ : star x * x = 1 := Unitary.star_mul_self_of_mem hx
  have h₂ : x * star x = 1 := Unitary.mul_star_self_of_mem hx
  refine Unitary.mem_iff.2 ?_
  rw [← h.map_star]
  by_cases hp : p
  · rw [← h.map_mul hp, ← h.map_mul hp, h₁, h₂]
    exact ⟨h.map_one, h.map_one⟩
  · rw [← h.map_mul_rev hp, ← h.map_mul_rev hp, h₁, h₂]
    exact ⟨h.map_one, h.map_one⟩

end AdditionalLemmas.ConformalNets
