/-
Cohomology of degree two and further properties of the pants centre.
-/
import Canon.Lemmas.CassonGordon.Gadget.PantsCohomology

/-!
# The pants centre as the centre of a gadget

The pants centre is locally compact, the roots of unity act freely on it, and it has no rational
cohomology in degree two: with `PantsCentre.exists_extension` this is what a gadget needs to have
one period.

## Main results

* `CassonGordon.PantsCentre.exists_coboundary_two`: closed cochains of degree two are coboundaries.
-/

open Set Topology AlgebraicTopology
open scoped Manifold

noncomputable section

namespace CassonGordon

namespace PantsCentre

variable {n : ℕ} [NeZero n] {a b : ℤ}

instance : LocallyCompactSpace (PantsCentre n a b) :=
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) _

instance : IsCancelSMul (rootsOfUnity n ℂ) (PantsCentre n a b) where
  right_cancel' g h p e := by
    have e' : (h⁻¹ * g) • p = p := by rw [mul_smul, e, inv_smul_smul]
    exact (inv_mul_eq_one.1 (eq_one_of_smul e')).symm

/-- A closed cochain of degree two on the centre is a coboundary. -/
theorem exists_coboundary_two :
    ∀ φ ∈ singularCocyclesB ℚ (PantsCentre n a b) ℚ 2,
      ∃ c, φ = singularCoboundary ℚ (PantsCentre n a b) ℚ 1 c := fun φ hφ => by
  obtain ⟨c, hc⟩ := exists_primitive_two (φ := φ) (by
    rw [mem_singularCocycles_iff.1 hφ]
    exact isVanishingOn_zero _ _)
  exact ⟨c, sub_eq_zero.1 (isVanishingOn_univ_iff.1 hc)⟩

end PantsCentre

end CassonGordon
