/-
The torsion half-density of a polarised manifold.
-/
import Canon.FieldTheory.BVBFV.Proofs.TorsionHalfDensity

/-!
# The torsion half-density

## Main results

* `BVBFV.existsUnique_torsionHalfDensity`: every polarised manifold has exactly one.
-/

namespace BVBFV

/-- **The torsion half-density** `T_M` of a polarised manifold exists and is unique. -/
theorem existsUnique_torsionHalfDensity {n : ℕ} (P : PolarisedManifold n) (ħ : ℝ) :
    ∃! T, IsTorsionHalfDensity P ħ T :=
  existsUnique_of_exists_of_unique (exists_isTorsionHalfDensity P ħ) fun _ _ h h' => h.eq h'

end BVBFV
