/-
Knots with adequate diagrams are realised in every tube.
-/
import Canon.Bridge.Proofs.Slope.Realized.Cable
import Canon.Bridge.Proofs.Slope.Realized.Double
import Canon.Bridge.Proofs.Slope.Realized.InjectiveTorus
import Canon.Bridge.Proofs.Slope.Realized.Transport
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateKnotSlopes
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.MixedStates

/-!
# Realised branches of adequate knots

For a diagram adequate on both sides the degrees of the coloured Jones polynomials are quadratic
with the slopes and Euler characteristics of the two state surfaces, and these surfaces, doubled
where one-sided, are injective straight surfaces in every preferred tube.

## Main results

* `Canon.LinkDiagram.stateCircles_le_of_isAdequate`
* `Canon.Knot.isRealizedEverywhere_of_isAdequate`
-/

noncomputable section

open Set Topology LaurentPolynomial Filter

namespace Canon

open CableSurface

/-- A connected diagram adequate on both sides has at most as many circles as crossings in either
of the two extreme states. -/
theorem LinkDiagram.stateCircles_le_of_isAdequate {D : LinkDiagram} (hA : D.IsAAdequate)
    (hB : D.IsBAdequate) (hconn : D.toUnorientedDiagram.IsConnected) (hc : 0 < D.numCrossings) :
    D.stateCircles ∅ ≤ D.numCrossings ∧ D.stateCircles Finset.univ ≤ D.numCrossings := by
  let U := D.toUnorientedDiagram
  have h := UnorientedDiagram.stateCircles_empty_add_univ_le U
  have hk : U.numPieces = 1 := hconn
  let i : Fin U.numCrossings := ⟨0, hc⟩
  have h2 := UnorientedDiagram.IsBAdequate.stateCircles_compl_singleton_add_one (D := U) hB i
  have h3 := UnorientedDiagram.IsAAdequate.stateCircles_singleton_add_one (D := U) hA i
  have h1 := UnorientedDiagram.one_le_stateCircles (D := U) (.inl hc.ne')
  have := h1 {i}
  have := h1 (Finset.univ.erase i)
  show U.stateCircles ∅ ≤ U.numCrossings ∧ U.stateCircles Finset.univ ≤ U.numCrossings
  omega

/-- The state surface of an `A`-adequate diagram in any preferred tube. -/
theorem LinkDiagram.IsAAdequate.hasInjectiveSurface {D : LinkDiagram} {K : Knot}
    (hD : D.Represents K.1) (hA : D.IsAAdequate) (hc : 0 < D.numCrossings)
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (ho : IsOrientationPreservingTube τ)
    (hn : IsSeifertFramed τ) (hcore : AreAmbientIsotopic K.1.sphereImage (tubeCore τ)) :
    HasInjectiveSurface hτ (-2 * (D.numNegative : ℚ))
      ((D.stateCircles ∅ : ℚ) - D.numCrossings) := by
  obtain ⟨K', hiso, ⟨X⟩⟩ := StateSurface.exists_straightExterior hD hA hc
  have h := X.hasInjectiveSurface.of_areAmbientIsotopic X.isOrientationPreserving X.isSeifertFramed
    (hτ' := hτ) ho hn (X.tubeCore_eq ▸ hiso.areAmbientIsotopic_sphereImage.symm.trans hcore)
  exact_mod_cast h

/-- The state surface of a `B`-adequate diagram in any preferred tube. -/
theorem LinkDiagram.IsBAdequate.hasInjectiveSurface {D : LinkDiagram} {K : Knot}
    (hD : D.Represents K.1) (hB : D.IsBAdequate) (hc : 0 < D.numCrossings)
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (ho : IsOrientationPreservingTube τ)
    (hn : IsSeifertFramed τ) (hcore : tubeCore τ = K.1.sphereImage) :
    HasInjectiveSurface hτ (2 * (D.numPositive : ℚ))
      ((D.stateCircles Finset.univ : ℚ) - D.numCrossings) := by
  obtain ⟨ψ, hψ, hψn, hψc⟩ := Knot.exists_seifertTubeLift ⟨K.1.mirror, K.2⟩
  have hψo := hψ.isOrientationPreservingTube
  have h := (LinkDiagram.IsAAdequate.hasInjectiveSurface (K := ⟨K.1.mirror, K.2⟩) hD.mirror
    (LinkDiagram.isAAdequate_mirror_iff.2 hB) hc hψ.isTube hψo hψn
    (hψc ▸ AreAmbientIsotopic.refl _)).mirror
  have h' := h.of_areAmbientIsotopic (isOrientationPreservingTube_mirrorTube hψo)
    (isSeifertFramed_mirrorTube hψn) (hτ' := hτ) ho hn (by
      rw [tubeCore_mirrorTube, hψc, ← Link.sphereImage_mirror, Link.mirror_mirror, hcore]
      exact AreAmbientIsotopic.refl _)
  rw [LinkDiagram.numNegative_mirror, LinkDiagram.stateCircles_mirror_empty] at h'
  simpa [show D.mirror.numCrossings = D.numCrossings from rfl] using h'

/-- The branch of the lowest degree of an `A`-adequate diagram. -/
theorem LinkDiagram.IsAAdequate.hasIntegralBranches {D : LinkDiagram} (hA : D.IsAAdequate)
    (hle : D.stateCircles ∅ ≤ D.numCrossings) {R : ℤ → ℚ → Prop}
    (hR : R (2 * D.numNegative) (2 * ((D.stateCircles ∅ : ℚ) - D.numCrossings))) :
    CableDegree.HasIntegralBranches R fun n => D.coloredJones n := by
  have hle' : (D.stateCircles ∅ : ℚ) ≤ D.numCrossings := by exact_mod_cast hle
  refine ⟨fun _ => 2 * D.numNegative, fun _ => 2 * ((D.stateCircles ∅ : ℚ) - D.numCrossings),
    fun _ => -2 * ((D.stateCircles ∅ : ℚ) - D.numPositive),
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨by linarith, hR⟩,
    eventually_atTop.2 ⟨1, fun n hn => ⟨LinkDiagram.coloredJones_ne_zero_of_isAAdequate hA hn, ?_⟩⟩⟩
  have h := LinkDiagram.minQDegree_coloredJones_of_isAAdequate hA hn
  rw [minQDegree] at h
  push_cast
  linarith

/-- A knot with a diagram adequate on both sides is realised in every tube. -/
theorem Knot.isRealizedEverywhere_of_isAdequate {K : Knot} {D : LinkDiagram}
    (hD : D.Represents K.1) (hA : D.IsAAdequate) (hB : D.IsBAdequate) :
    K.IsRealizedEverywhere := by
  intro τ hτ ho hn hs hcore D' hD'
  by_cases hK : K.1.IsUnknot
  · exact .inl ⟨isUnknottedTube_of_isUnknot hK hτ ho hn hs hcore,
      Knot.coloredJones_eq_of_isUnknot hK hD'⟩
  rw [show D'.coloredJones = D.coloredJones from funext
    (Knot.coloredJones_eq_of_isIsotopicUnoriented hD' hD (Link.isIsotopicUnoriented_refl _))]
  have hc : 0 < D.numCrossings := hD.numCrossings_pos K.2 hK
  have hconn : D.toUnorientedDiagram.IsConnected := (hD.isKnotDiagram_iff.2 K.2).isConnected
  obtain ⟨hleA, hleB⟩ := LinkDiagram.stateCircles_le_of_isAdequate hA hB hconn hc
  refine .inr ⟨Knot.isPi1Injective_boundaryTorus hK hτ hcore, ?_, ?_⟩
  · simp only [← LinkDiagram.coloredJones_mirror]
    refine LinkDiagram.IsAAdequate.hasIntegralBranches (LinkDiagram.isAAdequate_mirror_iff.2 hB)
      ((LinkDiagram.stateCircles_mirror_empty D).trans_le hleB) ?_
    have h := LinkDiagram.IsBAdequate.hasInjectiveSurface hD hB hc hτ ho hn hcore
    rw [LinkDiagram.numNegative_mirror, LinkDiagram.stateCircles_mirror_empty,
      show D.mirror.numCrossings = D.numCrossings from rfl, mul_div_cancel_left₀ _ two_ne_zero]
    exact_mod_cast h
  · refine LinkDiagram.IsAAdequate.hasIntegralBranches hA hleA ?_
    have h := LinkDiagram.IsAAdequate.hasInjectiveSurface hD hA hc hτ ho hn
      (hcore ▸ AreAmbientIsotopic.refl _)
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    convert h using 1
    push_cast
    ring

end Canon

end
