import Canon.Lemmas.ComplementaryLemmas.LinearSphereRing.Functor
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.OrdinaryRings

/-!
# The Eilenberg–MacLane functor of spectral algebraic geometry

The linear combinations of points of the spheres give an Eilenberg–MacLane functor. So ordinary
schemes are derived schemes, and ordinary elliptic curves are elliptic curves over ring spectra.

## Main definitions

* `ComplementaryLemmas.SpectralScheme.ordinaryRings`: the functor.
-/

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

/-- The Eilenberg–MacLane functor given by the linear combinations of points of the spheres. -/
def ordinaryRings : OrdinaryRings where
  functor := LinearSphereRing.functor
  iso := LinearSphereRing.functorIso
  subsingleton R _ hk := LinearSphereRing.subsingleton_homotopyPiece R hk

end ComplementaryLemmas.SpectralScheme
