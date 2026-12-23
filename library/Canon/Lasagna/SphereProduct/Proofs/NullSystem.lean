/-
The cabled homology of the 0-framed Hopf link from its handlebody.
-/
import Canon.Knot.Framing
import Canon.Knot.Standard
import Canon.Lasagna.SphereProduct.Proofs.Puncture.Vanishing
import Canon.Lasagna.SphereProduct.Proofs.TwoHandle
import Canon.Lasagna.SphereProduct.Proofs.VanishingUpToSigns
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.HandleMaps

/-!
# The cabled homology of the 0-framed Hopf link vanishes

The handlebody of a 0-framed Hopf link is `S² × S²` less an open ball, so its skein lasagna module
is zero when that of `S² × S²` is, and the two-handle formula carries this to the cabled homology.

## Main results

* `Lasagna.exists_isZeroFramed_hopf`: a 0-framed tube of the Hopf link.
* `Lasagna.subsingleton_cabledHomology_hopf`: the vanishing.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna

/-- The Hopf link has a 0-framed tube. -/
theorem exists_isZeroFramed_hopf : ∃ T : Knot.Tube Knot.hopfLink.toSphere, T.IsZeroFramed := by
  obtain ⟨T, hz, -, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere
    Knot.hopfLink.toSphere isOpen_univ (Set.subset_univ _)
  exact ⟨T, hz⟩

/-- **The cabled `gl₂` homology of a 0-framed Hopf link is zero.** -/
theorem subsingleton_cabledHomology_hopf {A : Theory.{0} ℚ 2} (hA : A.IsKhRTwo)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hL : L.UnorientedEquivalent Knot.hopfLink.toSphere) {T : Knot.Tube L} (hT : T.IsZeroFramed)
    (α : Fin 2 → ℤ) : Subsingleton (CabledHomology A T α) := by
  obtain ⟨W, iT, iH, iC, iA, iM, o, ι, φ, hι, hinj, hor, hrange, hdata⟩ :=
    SphereSquare.Handlebody.exists_handlebody
  obtain ⟨g, η, hgη⟩ := hdata L hL T hT
  obtain ⟨-, κ, -, hκ⟩ :=
    ((StatementNotions.exists_classPiece_equiv_cabledHomology ℚ).2 A hA L T).2 W o g η hgη
  have := SphereSquare.subsingleton_skeinModule_puncture (A := A) o ι φ hι hinj hor hrange
    (SphereSquare.subsingleton_skeinModule_sphereProduct hA _)
  exact (hκ α).choose.toEquiv.subsingleton

end Lasagna

end
