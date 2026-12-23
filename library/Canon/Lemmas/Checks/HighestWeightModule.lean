/-
Irreducible representations of semisimple Lie algebras as highest weight representations.
-/
import Canon.Lemmas.FurtherTheory.CompactFormModules

/-!
# Irreducible representations are highest weight representations

Some weight of a finite-dimensional representation of a complex semisimple Lie algebra is maximal
for the order given by the positive roots.  If the representation is irreducible, a vector of this
weight generates it.

## Main statement

* `Checks.HighestWeightModule.exists_isHighestWeightModule`: an irreducible finite-dimensional
  representation is a highest weight representation.
-/

namespace Checks.HighestWeightModule

open LieAlgebra.IsKilling LieModule Module

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [IsTriangularizable ℂ H L] {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : L →ₗ[ℂ] Module.End ℂ M}

/-- An irreducible finite-dimensional representation of a complex semisimple Lie algebra is a
highest weight representation, for every system of positive roots. -/
theorem exists_isHighestWeightModule [FiniteDimensional ℂ M] [Nontrivial M]
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ M, (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤)
    (b : (rootSystem H).Base) : ∃ μ : Dual ℂ H, IsHighestWeightModule H b ρ μ := by
  obtain ⟨_, _, hact⟩ := FurtherTheory.exists_envelopingModule hρ
  obtain ⟨v, μ, hv, hpos, hwt⟩ := exists_highest_of_finiteDimensional (V := M) b
  refine ⟨μ, hρ, v, hv, fun α hα x hx => (hact x v).symm.trans (hpos α hα x hx),
    fun h => (hact _ v).symm.trans (hwt h), fun W hW hvW => (hirr W hW).resolve_left ?_⟩
  rintro rfl
  exact hv hvW

end Checks.HighestWeightModule
