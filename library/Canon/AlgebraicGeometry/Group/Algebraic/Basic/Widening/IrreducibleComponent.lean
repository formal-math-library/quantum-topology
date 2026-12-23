import Canon.AlgebraicGeometry.Group.Algebraic.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace IrreducibleComponentWidening

/-- The widening at the real line: `ℝ` is homeomorphic to the prime spectrum of no commutative
ring `R : Type`, `{0}` is an irreducible component of `ℝ`, and `ℝ` is not an irreducible space. -/
theorem widening_real :
    (¬ ∃ (R : Type) (_ : CommRing R), Nonempty (ℝ ≃ₜ PrimeSpectrum R)) ∧
      ({0} : Set ℝ) ∈ irreducibleComponents ℝ ∧ ¬ IrreducibleSpace ℝ := by
  refine ⟨?_, ⟨isIrreducible_singleton, fun _ hs hsub _ hy =>
    hs.isPreirreducible.subsingleton hy (hsub rfl)⟩, fun h => ?_⟩
  · rintro ⟨R, _, ⟨e⟩⟩
    have : CompactSpace ℝ := e.symm.compactSpace
    exact not_compactSpace_iff.mpr inferInstance this
  · have h01 := (IrreducibleSpace.isIrreducible_univ ℝ).isPreirreducible.subsingleton
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ 1)
    exact zero_ne_one h01

/-- The printed case: the prime spectrum of the polynomial ring `ℚ[X]` (the affine line over `ℚ`,
a Zariski space) is irreducible, since `ℚ[X]` is a domain. -/
theorem printed_primeSpectrum :
    IrreducibleSpace (PrimeSpectrum (Polynomial ℚ)) :=
  inferInstance

end IrreducibleComponentWidening
