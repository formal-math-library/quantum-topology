import Canon.Bridge.Proofs.MullerSkein.Surjective.Lift
import Canon.Bridge.Proofs.MullerSkein.Value
import Canon.Bridge.Proofs.MullerPosition.VerticalGerm

/-!
# The class of every marked tangle is the class of a lift

Every tangle of a marked surface with marked boundary is isotopic to the lift of a link of the
surface: in normal position its bands are vertical over generic shadows.

## Main results

* `Canon.MarkedSurface.exists_mk_eq_smul_liftClass`: the class of a tangle is that of a lift.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- The class of every tangle of a marked surface with marked boundary is a multiple, in fact
equal, of the class of the lift of a link. -/
theorem exists_mk_eq_smul_liftClass (hS : S.BoundaryMarked)
    (o : _root_.Manifold.Orientation (𝓡∂ 2) S.carrier) {R : Type*} [CommRing R] (v : Rˣ)
    (T : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)) :
    ∃ (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) (H : IsLiftHeight L h r) (c : R),
      _root_.Skein.MullerSkein.mk o _ R (v ^ 2) T = c • liftClass hS o v H := by
  obtain ⟨n, m, c, a, σ, τ, hg, he, hs, hτ, hvert, hiso⟩ :=
    _root_.Skein.StatedTangle.exists_verticalGerm o hS T
  obtain ⟨L, h, r, H, hT⟩ := exists_isotopicB_liftTangle hS hg he hs hτ hvert hiso
  exact ⟨L, h, r, H, 1, (_root_.Skein.MullerSkein.mk_eq_of_isotopic o _ R (v ^ 2) hT).trans
    (one_smul R _).symm⟩

end Canon.MarkedSurface
