/-
Principal triples and Kostant slices exist.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.Lemmas.FurtherProofs.CurveTorsor.FixedSection

/-!
# Existence of Kostant slices

The Lie algebra of a connected semisimple complex algebraic group that is not trivial has a
principal `sl₂`-triple, so the group has a Kostant slice.

## Main results

* `ComplexAlgebraicGroup.exists_isPrincipalSl2Triple`: principal triples.
* `ComplexAlgebraicGroup.exists_isKostantSlice`: Kostant slices.
-/

open HopfAlgebra LieAlgebra

namespace ComplexAlgebraicGroup

variable (G : ComplexAlgebraicGroup) [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] [Nontrivial G.LieAlg]

/-- **Principal triples exist.** -/
theorem exists_isPrincipalSl2Triple : ∃ e h f : G.LieAlg, IsPrincipalSl2Triple e h f := by
  obtain ⟨h, e, f, t, he⟩ := CurveTorsor.exists_principalTriple (k := ℂ) (H := G.functions)
  exact ⟨e, h, f, t, he⟩

/-- **Kostant slices exist.** -/
theorem exists_isKostantSlice : ∃ S, IsKostantSlice (G := G) S := by
  obtain ⟨e, h, f, t⟩ := G.exists_isPrincipalSl2Triple
  exact ⟨_, inferInstance, e, h, f, t, rfl⟩

end ComplexAlgebraicGroup
