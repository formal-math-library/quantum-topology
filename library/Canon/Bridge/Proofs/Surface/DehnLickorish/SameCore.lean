/-
Bands about one curve have one twist class.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# Bands about one curve have one twist class
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff

namespace Surface.DehnLickorish

variable {S : ClosedOrientedManifold 2}

/-- Positive bands about one set have one twist class. -/
theorem twistClass_eq_of_range_core {e e' : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    (he' : IsAnnularBand (𝓡 2) e')
    (hp : IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e)
    (hp' : IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation e')
    (h : range (fun x : ℝ => e (x, 0)) = range fun x : ℝ => e' (x, 0)) (n : ℤ) :
    Band.twistClass S.orientation he n = Band.twistClass S.orientation he' n :=
  Band.twistClass_eq_of_range_eq Skein.Torus.planeOrientation
    finrank_euclideanSpace_fin (γ := he.parallel 0) (γ' := he'.parallel 0) h he hp (fun _ => rfl)
    he' hp' (fun _ => rfl) n

end Surface.DehnLickorish
