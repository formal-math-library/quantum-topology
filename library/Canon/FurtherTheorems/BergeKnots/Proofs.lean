/-
Greene's theorem on doubly primitive knots: proof.
-/
import Canon.Lemmas.FurtherTheorems.BergeKnots.Proofs.DoublyPrimitive
import Canon.Lemmas.FurtherTheorems.BergeKnots.Unknot
import Canon.FurtherTheorems.BergeKnots.Statements
import Canon.Surgery.ZeroSurgery.Proofs.PropertyR

/-!
# Doubly primitive knots are Berge knots: proof

* `FurtherTheorems.BergeKnots.isBergeKnot_of_isDoublyPrimitive_proved`: the theorem.
-/

open Set Manifold3 FloerLinks.Greene
open scoped Manifold

namespace FurtherTheorems.BergeKnots

/-- **Every doubly primitive knot is a Berge knot**, proved.

Route: Greene's proof, applied to the surgery with the framing of the surface.  Each of the two
handlebodies with a two-handle along the knot is a solid torus, so the surgery is a lens space or
`S² × S¹` (`FurtherTheorems.BergeKnots.lensSpace_or_product_of_isPrimitiveCurve`).  In the first case
the class of the dual knot satisfies Greene's equations, whose solutions are the classes of the list
(`FurtherTheorems.BergeKnots.exists_isBergeClass`, from
`FurtherProofs.LensSpaceIntegral.exists_isBergeParameter_of_shape`).  Departures: the list is
given by the classes of the dual knots, so the last step of the source, that homologous simple knots
are isotopic, is not needed; a negative slope is mirrored
(`FurtherTheorems.BergeKnots.exists_isBergeClass_of_lensSpace`); if the slope is zero the knot is
trivial, by Property R (`Knot.isotopic_unknot_of_isDehnSurgery_proved`), and the unknot also lies on
a surface of genus two with slope `1` (`FurtherTheorems.BergeKnots.isBergeKnot_unknot`). -/
theorem isBergeKnot_of_isDoublyPrimitive_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsDoublyPrimitive K) : IsBergeKnot K := by
  obtain ⟨H₁, H₂, k, hs, hk, h₁, h₂⟩ := hK
  suffices h : IsBergeKnot k by
    obtain ⟨H₁, H₂, k', T, hs, hk', h⟩ := h
    exact ⟨H₁, H₂, k', T, hs, hk.trans hk', h⟩
  obtain ⟨U, hUs, hU, -⟩ := exists_isSurfaceTube
    (M := ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩)
    hs k h₁.choose h₂.choose isOpen_univ fun t => mem_univ _
  by_cases hz : U.IsZeroFramed
  · obtain ⟨M, i₁, -, -, i₂, i₃, oM, hM⟩ := FloerAnalysis.Surgery.exists_isOrientedDehnSurgery_int
      hU 0
    have e : ∀ x : ℤ, (fun _ : Fin 1 => x) = ![x] := fun x => funext fun k => by fin_cases k; rfl
    have hM' := TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hM
    rw [e, e] at hM
    obtain ⟨p, r, hp, hr, ⟨φ⟩⟩ | ⟨⟨φ⟩⟩ :=
      lensSpace_or_product_of_isPrimitiveCurve hs h₁ h₂ hUs hM
    · obtain ⟨q, hL⟩ := FarFloer.LensSpace.exists_isOrientedLensSpace_of_homeomorph (by omega) hr
        oM φ
      have := FurtherProofs.LensSpaceIntegral.natAbs_eq_of_surgery hz hM hL (.refl M)
      omega
    · have hu := Knot.isotopic_unknot_of_isDehnSurgery_proved k U hz M hM'
        ⟨φ.trans (Homeomorph.prodComm _ _)⟩
      obtain ⟨H₁, H₂, k', T, hs, hk', h⟩ := isBergeKnot_unknot
      exact ⟨H₁, H₂, k', T, hs, hu.equivalent.unorientedEquivalent.trans hk', h⟩
  · exact isBergeKnot_of_not_isZeroFramed hs h₁ h₂ hU hUs hz

end FurtherTheorems.BergeKnots
