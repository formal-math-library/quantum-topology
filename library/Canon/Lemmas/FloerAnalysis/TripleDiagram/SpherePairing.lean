/-
The first Chern class of Spin^c structures on the three-sphere.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.HeegaardFloer.ChernPairingUnique

/-!
# Pairings on the three-sphere

## Main result

* `FloerAnalysis.eq_zero_of_hasChernPairing_sphere`: the first Chern class is zero.
-/

open FloerAnalysis.StabilisationExample (baseSphere)

namespace FloerAnalysis

/-- The first Chern class has the value zero on each periodic domain in the three-sphere. -/
theorem eq_zero_of_hasChernPairing_sphere {g : ℕ} {H₁ H₂ : Set baseSphere.carrier}
    {a b : Fin g → Circle → baseSphere.carrier} {P : baseSphere.carrier → ℤ}
    {s : baseSphere.SpinClass} {k : ℤ}
    (h : HeegaardFloer.HasChernPairing baseSphere.orientation H₁ H₂ a b P s k) : k = 0 :=
  have : SimplyConnectedSpace baseSphere.carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  h.eq_zero_of_simplyConnected

end FloerAnalysis
