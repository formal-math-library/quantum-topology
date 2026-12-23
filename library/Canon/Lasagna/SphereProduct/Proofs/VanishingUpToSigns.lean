/-
The vanishing of the skein lasagna module of the product of two 2-spheres for homology known up to
signs.
-/
import Canon.Lasagna.SphereProduct.Proofs.Vanishing
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.Vanishing
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two

/-!
# The vanishing of `S₀(S² × S²)` for `gl₂` homology known up to signs

A lasagna algebra of `gl₂` homology known up to signs has a class of one dot, and its group of a
link vanishes where the Khovanov cohomology of the link does: the two inputs of the vanishing.

## Main result

* `Lasagna.SphereSquare.subsingleton_skeinModule_sphereProduct`
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna.SphereSquare

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- The skein lasagna module of `S² × S²` vanishes for every orientation. -/
theorem subsingleton_skeinModule_sphereProduct [CharZero k] (hA : A.IsKhRTwo)
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Subsingleton (SkeinModule A o (OrientedFramedLink.empty ((𝓡 2).prod (𝓡 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) := by
  obtain ⟨x, hx⟩ := Theory.exists_isDot_of_isKhRTwo hA
  exact subsingleton_skeinModule_of_support hx (fun _ _ _ _ hK hw _ _ hKh =>
    hK.subsingleton_space_of_khovanovCohomology hA hw hKh) o

end Lasagna.SphereSquare

end
