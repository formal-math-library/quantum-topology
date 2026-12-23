/-
The vertices of torus localisation and their numbers.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.FlagNumber
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.Vertex
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.HasNumbers

/-!
# The vertices of torus localisation and their numbers

## Main results

* `GromovWitten.HasHodgeNumbers.markedVertexContribution_eq`: a vertex is its number if the Hodge
  integrals are the numbers of the recursions.
-/

noncomputable section

namespace GromovWitten

/-- **The factor of a vertex is its number** if the Hodge integrals are. -/
theorem HasHodgeNumbers.markedVertexContribution_eq {K : Type*} [Field K] [Algebra ℚ K] {g h : ℕ}
    (H : HasHodgeNumbers g) (hg : h ≤ g) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K) :
    markedVertexContribution h w z 0 = flagNumber h w z := by
  rw [vertex_eq_ite, flagNumber]
  simp only [H.hodgeIntegral_eq hg]

end GromovWitten
