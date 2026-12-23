/-
Values of the Århus integral from surgery presentations.
-/
import Canon.Aarhus.Integral
import Canon.Aarhus.Proofs.SurgerySide
import Canon.Lemmas.Tangle.Closure.Existence

/-!
# Values of the Århus integral from surgery presentations
-/

open scoped Manifold

namespace Aarhus

/-- Every rational homology sphere has a value of the Århus integral. -/
theorem exists_isValue (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) : ∃ z, IsValue M z := by
  obtain ⟨m, L, hL, hdet⟩ := exists_isSurgery_det_ne_zero hM
  obtain ⟨T, hT, hTL⟩ := TangleB.exists_isMorse_closesTo L.toLink
  exact ⟨integral T L, m, L, T, hdet, hL, hT, hTL, rfl⟩

end Aarhus
