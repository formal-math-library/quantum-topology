import Canon.Bridge.Proofs.Knot.Cable
import Canon.Bridge.Proofs.Slope.Realized.InjectiveTorus
import Canon.Bridge.Proofs.Slope.Realized.Transport
import Canon.Bridge.Proofs.Slope.RealizedConjectures

/-!
# The cabling annulus

The exterior of a non-trivial cable of a knot that is not trivial contains the cabling annulus, an
injective surface of slope `p q` and Euler characteristic zero. A non-trivial cable of a trivial
knot is an iterated torus knot, all whose branches are realised.

## Main results

* `Knot.IsCable.exists_injectiveSurface_annulus`.
* `Knot.IsCable.hasJonesSurface_annulus`, `Knot.IsCable.exists_isBoundarySlope_annulus`.
* `Knot.IsCable.slopeConjectures_of_trivial`.
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Knot

variable {K C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p q : ℤ}

/-- A non-trivial cable of a knot that is not trivial has a preferred tube with an injective
surface of slope `p q` and ratio `0` in its exterior. -/
theorem IsCable.exists_injectiveSurface_annulus (hC : IsCable p q K C) (hq : 1 < |q|)
    (hK : ¬ K.IsotopicB unknot.toSphere) :
    ∃ (τ : Canon.SolidTorus → Canon.SphereThree) (hτ : Canon.IsTube τ),
      Canon.IsOrientationPreservingTube τ ∧ Canon.IsSeifertFramed τ ∧
      Canon.tubeCore τ = C.carrier ∧
      Canon.CableSurface.HasInjectiveSurface hτ ((p : ℚ) * q) 0 := by
  obtain ⟨k, hk⟩ := Link.exists_isotopic_toSphere K
  obtain ⟨c, hc⟩ := Link.exists_isotopic_toSphere C
  obtain ⟨P, Q, hQ, hPQ, hcab⟩ : ∃ (P : ℤ) (Q : ℕ), 2 ≤ Q ∧ P * Q = p * q ∧
      Canon.Knot.IsCable P Q k.toPeriodOneKnot c.toPeriodOneKnot := by
    obtain ⟨hco, τ, L, h1, h2, h3, h4, h5, h6⟩ := hC.toOther hk hc
    rcases abs_cases q with ⟨e, -⟩ | ⟨e, -⟩
    · refine ⟨p, q.toNat, by omega, by rw [Int.toNat_of_nonneg (by omega)], ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      exact ⟨hco, τ, L, h1, h2, h3, h4, h5, h6⟩
    · refine ⟨-p, (-q).toNat, by omega,
        by rw [Int.toNat_of_nonneg (by omega), neg_mul_neg], ?_⟩
      rw [Int.toNat_of_nonneg (by omega)]
      exact ⟨hco.neg_neg, τ, L, h1, h2, h3, h4, Canon.cablePattern_neg_neg p q ▸ h5, h6⟩
  obtain ⟨hco, σ, L, ho, hn, hs, hcore, hL, hiso⟩ := hcab
  have hσ := ho.isTube
  have hknot : ¬ k.toPeriodOneKnot.1.IsUnknot := fun h =>
    hK (hk.trans (Link.isotopic_toSphere_iff.2 (Link.isUnknot_toPeriodOne_iff.1 h)))
  obtain ⟨f, hf, hfσ⟩ := id hσ
  have hcT := Canon.CableSurface.isTube_cableTube (one_le_two.trans hQ) hf hfσ hco
  obtain ⟨-, hann, -⟩ := Canon.CableSurface.isPi1Injective_and_surfaces (hτ := hσ) hQ hco hcT
    (Canon.Knot.isPi1Injective_boundaryTorus hknot hσ hcore)
  have hA : Canon.AreAmbientIsotopic L.1.sphereImage C.carrier := by
    have h1 := hiso.symm.areAmbientIsotopic_sphereImage
    have h2 := hc.areAmbientIsotopic_carrier.symm
    rw [← Link.sphereImage_toPeriodOne] at h2
    exact h1.trans h2
  obtain ⟨g, hg, hgC⟩ := hA
  have ho' := Canon.CableSurface.isOrientationPreservingTube_cableTube (one_le_two.trans hQ) ho hco
  have hn' := Canon.CableSurface.isSeifertFramed_cableTube (one_le_two.trans hQ) k.toPeriodOneKnot
    ho hn hcore hco
  refine ⟨g ∘ Canon.CableSurface.cableTube σ P Q (one_le_two.trans hQ), hcT.homeomorph_comp g,
    ho'.homeomorph_comp hg.isOrientationPreservingEmbedding, hn'.homeomorph_comp g,
    ?_, ?_⟩
  · rw [Canon.tubeCore_homeomorph_comp, (Canon.CableSurface.tubeCore_cableTube _ σ).trans hL.symm,
      hgC]
  · have hpq : (p : ℚ) * q = P * (Q : ℤ) := by exact_mod_cast hPQ.symm
    rw [hpq]
    exact hann.map (Canon.knotExteriorHomeomorph g _) (one_mul 1)
      fun u => Subtype.ext (by rw [zpow_one]; rfl)

/-- The cabling annulus realises the slope `p q` with ratio `0`. -/
theorem IsCable.hasJonesSurface_annulus (hC : IsCable p q K C) (hq : 1 < |q|)
    (hK : ¬ K.IsotopicB unknot.toSphere) : HasJonesSurface C ((p : ℚ) * q) 0 := by
  obtain ⟨τ, hτ, ho, hn, hc, h⟩ := hC.exists_injectiveSurface_annulus hq hK
  exact h.hasJonesSurface ho hn hc

/-- The slope `p q` of the cabling annulus is a boundary slope of the cable. -/
theorem IsCable.exists_isBoundarySlope_annulus (hC : IsCable p q K C) (hq : 1 < |q|)
    (hK : ¬ K.IsotopicB unknot.toSphere) :
    ∃ a b : ℤ, b ≠ 0 ∧ (p : ℚ) * q = a / b ∧
      IsBoundarySlope (Manifold.sphereOrientation 3) C a b := by
  obtain ⟨τ, hτ, ho, hn, hc, h⟩ := hC.exists_injectiveSurface_annulus hq hK
  exact h.exists_isBoundarySlope ho hn hc

/-- A non-trivial cable of a trivial knot satisfies the slope conjecture and has surfaces for
every branch of both extreme degrees. -/
theorem IsCable.slopeConjectures_of_trivial (hC : IsCable p q K C) (hq : 1 < |q|)
    (hK : K.IsotopicB unknot.toSphere) :
    SatisfiesSlopeConjecture C ∧ HasMaxDegreeSurfaces C ∧ HasMinDegreeSurfaces C := by
  obtain ⟨c, hc⟩ := Link.exists_isotopic_toSphere C
  have h : IsIteratedTorusKnot C :=
    ⟨[(p, q)], K, hK, List.cons_ne_nil _ _, by simpa using hq, C, hC, rfl⟩
  exact Canon.Knot.IsRealizedEverywhere.slopeConjectures (h.toOther hc).isRealizedEverywhere hc

end Knot

end
