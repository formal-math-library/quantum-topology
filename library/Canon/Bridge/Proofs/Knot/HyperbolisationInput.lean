import Canon.Bridge.Proofs.Knot.EssentialTorus
import Canon.Bridge.Proofs.Knot.ExteriorInjective
import Canon.Bridge.Proofs.Knot.Menasco.BoundaryTori
import Canon.Bridge.Proofs.Knot.Menasco.LinkComplement
import Canon.Bridge.Proofs.Knot.Satellite
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Manifold3.EssentialTorus
import Canon.Bridge.Proofs.Manifold3.SeifertLinks.TorusKnotValues
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.ExteriorDouble
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Surface.Circle
import Canon.Manifold3.GromovNorm.Proofs.KnotExterior
import Canon.Manifold3.SeifertFibred.Proofs
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Assembly.SmoothKnot

/-!
# The exterior of a knot that is neither a torus knot nor a satellite knot

The exterior of such a knot is what the hyperbolisation theorem is applied to: a compact,
connected, orientable, irreducible smooth manifold bounded by one torus that is injective on
fundamental groups, without an essential torus, and with the knot complement as its interior.

## Main results

* `Knot.not_isUnknotInSphere_of_not_isTorusKnot`
* `Knot.exists_exterior_of_not_isTorusKnot_of_not_isSatellite`
* `Knot.exists_completeStructure_compl_of_exterior_hyperbolisation`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Knot

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A knot that is not a torus knot is not trivial. -/
theorem not_isUnknotInSphere_of_not_isTorusKnot {K : Set S3} (hT : ¬ IsTorusKnot K) :
    ¬ Canon.IsUnknotInSphere K := fun h => by
  have h2 := ambientIsotopic_tilt_image (Real.pi / 4)
    {x : S3 | x.1 2 = 0 ∧ x.1 3 = 0}
  rw [tilt_image_greatCircle] at h2
  exact hT (isTorusKnot_of_ambientIsotopic_cliffordCurve isCoprime_one_left
    ((isUnknotInSphere_iff.1 h).symm.trans h2))

/-- A tame knot of the 3-sphere that is neither a torus knot nor a satellite knot has an
exterior that is a compact, connected, orientable, irreducible smooth 3-manifold bounded by one
torus, injective on fundamental groups, without essential tori, with infinite cyclic abelianised
group; its interior is the complement of the knot, which is not Seifert fibred. -/
theorem exists_exterior_of_not_isTorusKnot_of_not_isSatellite {K : Set S3} (hK : IsTame K)
    (hT : ¬ IsTorusKnot K) (hS : ¬ IsSatellite K) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M),
      Manifold.IsOrientableB (𝓡∂ 3) M ∧ Manifold3.IsIrreducible M ∧
      Nonempty (↥(TopManifold.boundary 3 M) ≃ₜ Circle × Circle) ∧
      Manifold3.IsPi1Injective (TopManifold.boundary 3 M) ∧
      (∀ S : Set M, ¬ Manifold3.IsEssentialTorus S) ∧
      (∀ x : M, Nonempty (Abelianization (FundamentalGroup M x) ≃* Multiplicative ℤ)) ∧
      Nonempty (↥Kᶜ ≃ₜ ↥(TopManifold.boundary 3 M)ᶜ) ∧
      IsEmpty (Manifold3.SeifertFibration ↥Kᶜ) := by
  obtain ⟨L₀, h, hiso, hh⟩ := (isTame_iff_isTameKnot.1 hK).exists_knot_areAmbientIsotopic
  rw [Link.sphereImage_eq_carrier_toSphere L₀.1 (finCongr L₀.2.symm)] at hh
  set L := (Link.ofPeriodOne L₀.1 (finCongr L₀.2.symm)).toSphere
  have hKL : K = h.symm '' L.carrier := by
    rw [← hh, Homeomorph.image_symm, Homeomorph.preimage_image]
  obtain ⟨T⟩ := Tube.nonempty_sphere L
  have hU : ¬ Canon.IsUnknotInSphere L.carrier := fun hu =>
    not_isUnknotInSphere_of_not_isTorusKnot hT
      (hu.trans (Canon.AreAmbientIsotopic.symm ⟨h, hiso, hh⟩))
  obtain ⟨cs, hM, hor⟩ := Manifold3.GromovThurston.exists_orientable_smoothStructure_exterior T
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := T.connectedSpace_exterior_link
  refine ⟨↥T.exterior, inferInstance, inferInstance, inferInstance,
    isCompact_iff_compactSpace.1 T.isCompact_exterior,
    T.connectedSpace_exterior_link, cs, hM, hor, T.isIrreducible_exterior_other.toManifold3,
    T.nonempty_homeomorph_boundary_exterior, T.isPi1Injective_boundary_exterior_of_not_isUnknot hU,
    ?_, fun x => ?_, ?_, ?_⟩
  · intro S hS'
    -- carry the tube to the knot itself
    let τ : Canon.SolidTorus → S3 := fun p => h.symm (T.solidTorus p)
    have hτ : Canon.IsTube τ := by
      obtain ⟨f, hf, hfT⟩ := T.isTube_solidTorus
      exact ⟨h.symm ∘ f, h.symm.isOpenEmbedding.comp hf, fun p => congrArg h.symm (hfT p)⟩
    have hcore : Canon.tubeCore τ = K := by
      rw [hKL, ← T.tubeCore_solidTorus, Canon.tubeCore, Canon.tubeCore, ← range_comp]
      rfl
    let e : ↥T.exterior ≃ₜ ↥(Canon.knotExterior τ) := h.symm.subtype fun x => by
      rw [← T.knotExterior_solidTorus]
      simp only [Canon.knotExterior, Canon.tubeExterior, iUnion_const, mem_compl_iff, τ]
      rw [← Function.comp_def h.symm T.solidTorus, image_comp, h.symm.injective.mem_set_image]
    have := hτ.compactSpace_knotExterior
    have hMB := T.isTube_solidTorus.isTopologicalManifoldWithBoundary_knotExterior
      Canon.manifoldInterior_sphereThree
    rw [T.knotExterior_solidTorus] at hMB
    exact hS (isSatellite_iff_isSatelliteKnot.2
      ((Canon.exists_essentialTorus_iff_isSatelliteKnot_proved hτ hcore).1
        ⟨_, ((Manifold3.isEssentialTorus_iff_isEssentialTorus
          (TopManifold.IsTopologicalManifold.ofOther hMB)).1 hS').image e⟩))
  · obtain ⟨φ⟩ := L.nonempty_abelianization_addEquiv_sphere (T.exteriorHomotopyEquiv x)
    let f := FundamentalGroup.mulEquivOfHomotopyEquiv T.exteriorHomotopyEquiv x
    exact ⟨f.abelianizationCongr.trans
      (AddEquiv.toMultiplicativeRight (φ.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).toAddEquiv))⟩
  · obtain ⟨f⟩ := T.nonempty_complement_homeomorph_interior_exterior
    exact ⟨((Knot.complHomeomorph h.symm hKL).symm.trans f).trans
      ((Homeomorph.setCongr (T.interior_exterior.trans T.range_interior_exterior.symm)).trans
        T.isOpenEmbedding_interior_exterior.isEmbedding.toHomeomorph.symm)⟩
  · exact not_nonempty_iff.1 fun hs =>
      hT ((Manifold3.nonempty_seifertFibration_compl_iff_isTorusKnot_proved.1 K hK).1 hs)

/-- Both forms of Thurston's theorem for knot complements follow from hyperbolisation of compact,
connected, orientable, irreducible 3-manifolds bounded by one torus injective on fundamental
groups that have no essential torus, no Seifert fibred interior and an infinite cyclic
abelianised group,
which is the torus theorem followed by the hyperbolisation of Haken manifolds. -/
theorem exists_completeStructure_compl_of_exterior_hyperbolisation
    (hyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
      [IsManifold (𝓡∂ 3) ∞ M], Manifold.IsOrientableB (𝓡∂ 3) M → Manifold3.IsIrreducible M →
      Nonempty (↥(TopManifold.boundary 3 M) ≃ₜ Circle × Circle) →
      Manifold3.IsPi1Injective (TopManifold.boundary 3 M) →
      (∀ S : Set M, ¬ Manifold3.IsEssentialTorus S) →
      (∀ x : M, Nonempty (Abelianization (FundamentalGroup M x) ≃* Multiplicative ℤ)) →
      IsEmpty (Manifold3.SeifertFibration ↥(TopManifold.boundary 3 M)ᶜ) →
      ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 M)ᶜ, S.volume < ⊤)
    {K : Set S3} (hK : IsTame K) (hT : ¬ IsTorusKnot K) (hS : ¬ IsSatellite K) :
    ∃ S : Hyperbolic.CompleteStructure ↥Kᶜ, S.volume < ⊤ := by
  obtain ⟨M, _, _, _, _, _, _, _, hor, hirr, hbd, hinj, hat, hab, ⟨e⟩, hsf⟩ :=
    exists_exterior_of_not_isTorusKnot_of_not_isSatellite hK hT hS
  obtain ⟨S, hv⟩ := hyp M hor hirr hbd hinj hat hab ⟨fun F => hsf.false (F.map e.symm)⟩
  exact ⟨S.transport e, hv⟩

end Knot
