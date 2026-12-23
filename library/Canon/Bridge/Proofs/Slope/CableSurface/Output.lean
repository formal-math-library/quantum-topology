/-
Injective surfaces of the exterior of a tube give Jones surfaces of ambient isotopic knots.
-/
import Canon.Bridge.Proofs.Knot.SlopeCurve
import Canon.Bridge.Proofs.Manifold3.DoubleCount
import Canon.Bridge.Proofs.Manifold3.EssentialSurface
import Canon.Bridge.Proofs.Slope.SurfaceRatio
import Canon.Lemmas.Manifold3.EssentialSurfaceImage
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Other.Proofs.Lemmas.Knot.Tube.Image
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Lemmas.Slope.JonesSurface

/-!
# Injective surfaces give Jones surfaces

A flat injective and boundary injective surface in the exterior of a preferred tube is carried by
an orientation preserving homeomorphism of the sphere that takes the core to a knot to an
essential surface of that knot, with the same slope and ratio.

## Main results

* `Canon.CableSurface.hasJonesSurface_of_injective`
* `Knot.HasJonesSurface.isBoundarySlope_num_den`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon.CableSurface

/-- A flat injective surface without spherical components in the exterior of a preferred tube
gives a Jones surface, of the same slope and ratio, of the knots onto which orientation preserving
homeomorphisms of the sphere carry the core. -/
theorem hasJonesSurface_of_injective
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (ho : IsOrientationPreservingTube τ)
    (hn : IsSeifertFramed τ) (g : SphereThree ≃ₜ SphereThree)
    (hg : IsOrientationPreservingEmbedding fun x : (Set.univ : Set SphereThree) => g x)
    (hK : g '' tubeCore τ = K.carrier) {F : Set (knotExterior τ)}
    (hF : IsProperlyEmbeddedSurface F) (hinj : IsPi1Injective F)
    (hb : IsBoundaryPi1Injective F)
    (hflat : ∀ x ∈ F, ∃ e : OpenPartialHomeomorph (knotExterior τ) (EuclideanHalfSpace 3),
      x ∈ e.source ∧ ∀ w ∈ e.source, w ∈ F ↔ (e w).1 2 = 0)
    (hne : (hτ.isTubeFamily.boundaryTorus () ⁻¹' F).Nonempty) {s : ℚ}
    (hrep : ∀ x ∈ hτ.isTubeFamily.boundaryTorus () ⁻¹' F,
      (Slope.ofRat (s : OnePoint ℚ)).IsRepresentedBy
        (connectedComponentIn (hτ.isTubeFamily.boundaryTorus () ⁻¹' F) x))
    (hsph : ∀ y : F, IsEmpty
      (_root_.connectedComponent y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {χ : ℤ} (hχ : HasEulerChar F χ) :
    _root_.Knot.HasJonesSurface K s
      ((χ : ℚ) / ((numBoundaryCircles hτ F : ℚ) * s.den)) := by
  -- the image surface
  let e₁ : knotExterior τ ≃ₜ knotExterior (g ∘ τ) := knotExteriorHomeomorph g τ
  have hτ' := hτ.homeomorph_comp g
  obtain ⟨T, h0, hT, ε, e₂, hε, he₂⟩ :=
    Knot.Tube.exists_exteriorHomeomorph_preferred (K := K) hτ' (ho.homeomorph_comp hg)
      (hn.homeomorph_comp g) ((tubeCore_homeomorph_comp τ g).trans hK)
  have := hτ.compactSpace_knotExterior
  have := hτ'.compactSpace_knotExterior
  have hM := TopManifold.IsTopologicalManifold.ofOther
    (hτ.isTopologicalManifoldWithBoundary_knotExterior manifoldInterior_sphereThree)
  have hfl : ∀ x ∈ F, ∃ e, Manifold3.IsSideChart F e ∧ x ∈ e.source := fun x hx => by
    obtain ⟨e, hxe, he⟩ := hflat x hx
    exact ⟨e, he, hxe⟩
  have hFne : F.Nonempty := hne.imp' _ fun _ h => h
  have hFp := Manifold3.isProperSubmanifold_of_sideCharts hF.isClosed hfl
  have hess₀ : Manifold3.IsEssentialSurface F :=
    Manifold3.isEssentialSurface_of_isPi1Injective hM hF.isClosed hFne hfl hinj
      (Manifold3.isBoundaryIncompressibleRel_of_isBoundaryPi1Injective hM hFp hb)
  let b := hτ.isTubeFamily.boundaryTorus ()
  let b' := hτ'.isTubeFamily.boundaryTorus ()
  have hbb : ∀ t, b' t = e₁ (b t) := fun t => Subtype.ext rfl
  have hpre : b' ⁻¹' (e₁ '' F) = b ⁻¹' F := by
    ext t
    rw [mem_preimage, hbb, e₁.injective.mem_set_image]
    rfl
  have hess : Manifold3.IsEssentialSurface (e₂ '' (e₁ '' F)) := (hess₀.image e₁).image e₂
  -- slope, spherical components, ratio
  refine ⟨T, e₂ '' (e₁ '' F), h0, hT, ⟨by exact_mod_cast s.den_pos,
    Int.isCoprime_iff_gcd_eq_one.1 (Rat.isCoprime_num_den s), hess, ?h, h0, hT, hess.1,
      T.hasSlopeCurves_image hτ' hε e₂ he₂ (h := Rat.isCoprime_num_den s) (hpre ▸ hne)
        (hpre ▸ hrep)⟩, ?h, ?_⟩
  · let i : F ≃ₜ ↥(e₂ '' (e₁ '' F)) := (e₁.image F).trans (e₂.image _)
    refine i.surjective.forall.2 fun x => ⟨fun h => (hsph x).false
      ((i.image _).trans ((Homeomorph.setCongr ?_).trans h))⟩
    rw [← connectedComponentIn_univ, i.image_connectedComponentIn (mem_univ _), image_univ,
      i.surjective.range_eq, connectedComponentIn_univ]
  · have hbe : IsEmbedding b := StateSurface.isEmbedding_boundaryTorus hτ
    have hbr : range b = TopManifold.boundary 3 (knotExterior τ) := by
      rw [hM.boundary_eq_other, hτ.manifoldBoundary_knotExterior manifoldInterior_sphereThree]
    rw [eulerSlopeRatio,
      ← Surface.numBoundaryComponents_congr ((e₁.image F).trans (e₂.image (e₁ '' F))),
      ← AlgebraicTopology.eulerCharacteristic_congr ((e₁.image F).trans (e₂.image (e₁ '' F))),
      AlgebraicTopology.eulerCharacteristic_eq_other, hχ.eulerCharacteristic_eq,
      Manifold3.numBoundaryComponents_eq_natCard hFp hbe hbr, Int.cast_natCast]
    rfl

end Canon.CableSurface

namespace Knot

/-- The slope of a Jones surface is a boundary slope. -/
theorem HasJonesSurface.isBoundarySlope_num_den
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {s x : ℚ}
    (h : HasJonesSurface K s x) :
    IsBoundarySlope (Manifold.sphereOrientation 3) K s.num s.den := by
  obtain ⟨T, S, -, -, ⟨hd, hco, hS, -, hsl⟩, -, -⟩ := h
  exact ⟨Or.inr hd.ne', s.num, s.den, Int.isCoprime_iff_gcd_eq_one.2 hco, mul_comm _ _, T, S, hS,
    hsl⟩

end Knot

end
