/-
The faces of two vertices cancel by the classical master equation.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairFaces
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.Cancellation

/-!
# The faces of two vertices

The faces where two vertices of a Feynman graph come together in the bulk cancel in the sum over all
diagrams, because the interaction solves the classical master equation.  In dimension one, and in
dimension three for interactions that are not unimodular, they need not.

## Main result

* `FieldTheoryResults.BVBFV.ResidualSpace.facesCancel_two_of_isUnimodular`.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV

/-- **The faces where two vertices come together in the bulk cancel** in the sum over all diagrams,
for every gauge fixing and every interaction in dimension `n + 1`; the dimension is not one, and in
dimension three the interaction is unimodular. -/
theorem facesCancel_two_of_isUnimodular {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}
    (c : ResidualBases gf) {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : BFLikeTheory n P.M (1 : ι → ℤ)) (h0 : n ≠ 0) (h2 : n = 2 → V.IsUnimodular) :
    (ofBases c).FacesCancel V (· = 2) := by
  refine facesCancel_two _ ?_
  have hcme := V.satisfiesCME_toInteraction
  rcases le_or_gt 4 n with h | h
  · exact QuantisationTheory.BVBFV.twoVertexFacesVanish_gaugeData_of_four_le h c hcme
  · exact QuantisationTheory.BVBFV.twoVertexFacesVanish_gaugeData (Nat.one_le_iff_ne_zero.2 h0) c hcme
      fun ⟨k, hk⟩ => V.isUnimodular_toInteraction.2 (h2 (by omega))

end FieldTheoryResults.BVBFV.ResidualSpace
