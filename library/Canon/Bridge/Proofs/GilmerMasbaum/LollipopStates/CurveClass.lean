/-
Homotopic systems of curves of an oriented surface have the same class in the skein algebra.
-/
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.CurveSystem
import Canon.Lemmas.Skein.StripGraph.HomotopyInvariant

/-!
# The classes of homotopic systems of curves

Curve systems of an oriented surface which are homotopic curve by curve, without null-homotopic
curves, are isotopic by removing their bigons.  So homotopic systems of curves have the same class
in the skein algebra.

## Main results

* `WRT.homotopyInvariant`.
-/

open scoped Manifold ContDiff

namespace WRT

/-- On an oriented surface homotopic systems of curves have the same class. -/
theorem homotopyInvariant {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (R : Type*) [CommRing R] (A : Rˣ) :
    Skein.HomotopyInvariant o R A :=
  Skein.homotopyInvariant_of_forall (fun _ _ _ _ _ o' =>
    ⟨fun hγ hC => FurtherProofs.CurveIsotopy.not_nullHomotopic o' hγ hC,
      fun hγ hγ' hnull hH => (FurtherProofs.CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic
        o' hγ hγ' hnull hH).2⟩) o R A

end WRT
