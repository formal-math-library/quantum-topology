/-
The complement of the figure-eight knot as the orbit space of the figure-eight group.
-/
import Canon.Other.Proofs.Knot.Families.FigureEight
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Covolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.GluingTable
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot
import Canon.Bridge.Proofs.Hyperbolic.FigureEightTable
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Knot.FigureEight

/-!
# The complement of the figure-eight knot as an orbit space

The table of two ideal tetrahedra of the standard figure eight is the gluing of
`Canon.UpperHalfSpace3.FigureEight`, so the complement is the orbit space of its group.

## Main results

* `Hyperbolic.nonempty_eightKnot_compl_homeomorph_orbitSpace`
* `Hyperbolic.nonempty_compl_carrier_homeomorph_orbitSpace`
-/

noncomputable section

namespace Hyperbolic

open Canon Canon.UpperHalfSpace3.FigureEight

/-- The complement of the standard figure eight is the orbit space of the figure-eight group. -/
theorem nonempty_eightKnot_compl_homeomorph_orbitSpace :
    Nonempty (↥(KnotExample.eightKnot.sphereImage)ᶜ ≃ₜ OrbitSpace) := by
  obtain ⟨e⟩ := nonempty_eightKnot_compl_homeomorph_space
  obtain ⟨t⟩ := nonempty_homeomorph_tileTable
  exact ⟨e.trans t⟩

open Set
open scoped Manifold

/-- The complement in the 3-sphere of a knot isotopic to the figure-eight knot is the orbit space
of the figure-eight group. -/
theorem nonempty_compl_carrier_homeomorph_orbitSpace
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    Nonempty (↥(K.carrier)ᶜ ≃ₜ OrbitSpace) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨h, himg⟩ := hK.coarseEquivalent_carrier_sphere
  have him : KnotExample.eightKnot.image = Knot.figureEight.toPeriodOne.image := by
    refine iUnion_congr fun i => congrArg range (funext fun t => ?_)
    show KnotExample.eightCurve t = Knot.figureEightCurve (2 * Real.pi * t)
    simp only [KnotExample.eightCurve, KnotExample.eightRadius, Knot.figureEightCurve]
    ring_nf
  have hsph : Knot.figureEight.toSphere.carrier = KnotExample.eightKnot.sphereImage := by
    rw [← Knot.Link.sphereImage_toPeriodOne, Canon.Link.sphereImage, Canon.Link.sphereImage, him]
  obtain ⟨e⟩ := nonempty_eightKnot_compl_homeomorph_orbitSpace
  exact ⟨(h.subtype fun x => by
    rw [← hsph, ← himg, mem_compl_iff, mem_compl_iff, h.injective.mem_set_image]).trans e⟩

end Hyperbolic

end
