/-
Existence of parity coloured values.
-/
import Canon.Lemmas.WRT.LinkValue
import Canon.WRT.SpinRefinement

/-!
# Parity coloured values exist

## Main results

* `WRT.exists_isParityColouredValue`
-/

noncomputable section

open scoped Manifold ContDiff

namespace WRT

/-- Every framed link has a parity coloured value for every choice of parities. -/
theorem exists_isParityColouredValue {m : ℕ} (r : ℕ) (A : ℂˣ) (L : Knot.IntFramedLink (𝓡 3)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (d : Fin m → ℤˣ) :
    ∃ F, IsParityColouredValue r A L d F := by
  obtain ⟨P, o, f, K, D, comp, par, e, hiso, hD, hm, he, hfe⟩ := exists_isFramedDiagramOfSphere L
  exact ⟨_, P, o, f, e, ⟨e.bijective, K, D, comp, par, hiso, hD, hm, he, hfe⟩, rfl⟩

end WRT

end
