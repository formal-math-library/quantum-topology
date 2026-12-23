/-
Jones surfaces may be taken injective on fundamental groups.
-/
import Canon.Bridge.Proofs.Slope.CableSurface.Input
import Canon.Bridge.Proofs.Slope.CableSurface.Output
import Canon.Lemmas.Manifold3.EssentialSurfaceImage
import Canon.Lemmas.Manifold3.Pi1Injective

/-!
# Injective Jones surfaces

An essential surface of a given slope, or its double, is two-sided, essential, injective on
fundamental groups and of the same slope and ratio.

## Main results

* `Export.exists_pi1Injective_of_hasJonesSurface`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Export

/-- Where a knot has a Jones surface it has one of the same slope and ratio that is injective on
fundamental groups. -/
theorem exists_pi1Injective_of_hasJonesSurface
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {s x : ℚ}
    (h : Knot.HasJonesSurface K s x) :
    ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
      IsEssentialSurfaceOfSlope T S s.num s.den ∧ Manifold3.IsPi1Injective S ∧
      (∀ y : ↥S, IsEmpty
        (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
      eulerSlopeRatio ↥S s.den = x := by
  obtain ⟨T, S, -, -, ⟨hd, hco, hess, hsph, h0, hor, -, hcurves⟩, -, rfl⟩ := h
  obtain ⟨D, hD, h2, hinj, hb, hne, hrep, hsphD, χ, hχ, hratio⟩ :=
    T.exists_twoSided_injective hess (Int.isCoprime_iff_gcd_eq_one.2 hco) hd.ne' hcurves
      (r := s) (by rw [Int.cast_natCast, Rat.num_div_den])
  have hτ := T.isTube_solidTorus
  have := hτ.compactSpace_knotExterior
  have hM := TopManifold.IsTopologicalManifold.ofOther
    (hτ.isTopologicalManifoldWithBoundary_knotExterior Canon.manifoldInterior_sphereThree)
  have hDp := hD.isProperSubmanifold
  have hDne : D.Nonempty := hne.imp' _ fun _ ha => ha
  have hess₀ : Manifold3.IsEssentialSurface D :=
    ⟨hDp, hDne, fun _ => ⟨Manifold3.isLoopIncompressible_of_isPi1Injective
      (hDp.isTopologicalManifold hM) hinj,
      (Manifold3.isBoundaryIncompressibleRel_of_isBoundaryPi1Injective hM hDp
        hb).isBoundaryIncompressible_of_isProperSubmanifold hDp rfl⟩,
      fun hn => absurd h2.toManifold3 hn, hM⟩
  let e : Canon.knotExterior T.solidTorus ≃ₜ ↥T.exterior :=
    Homeomorph.setCongr T.knotExterior_solidTorus
  have he : ∀ p : Canon.Torus, (e (hτ.isTubeFamily.boundaryTorus () p) : Metric.sphere _ _) =
      T 0 (Complex.arg ((p.1 ^ (1 : ℤ) : Circle) : ℂ), ((p.2 ^ (1 : ℤ) : Circle) : ℂ)) :=
    fun p => (T.solidTorus_boundaryMap p).trans (by simp)
  refine ⟨T, e '' D, ⟨hd, hco, hess₀.image e, ?h, h0, hor, (hess₀.image e).1,
    T.hasSlopeCurves_image hτ (.inl rfl) e he (h := Rat.isCoprime_num_den s) hne hrep⟩,
    Manifold3.IsPi1Injective.image e hinj, ?h, ?_⟩
  · refine (e.image D).surjective.forall.2 fun x => ⟨fun g => (hsphD hsph x).false
      (((e.image D).image _).trans ((Homeomorph.setCongr ?_).trans g))⟩
    rw [← connectedComponentIn_univ, (e.image D).image_connectedComponentIn (mem_univ _),
      image_univ, (e.image D).surjective.range_eq, connectedComponentIn_univ]
  · have hbe : IsEmbedding (hτ.isTubeFamily.boundaryTorus ()) :=
      Canon.StateSurface.isEmbedding_boundaryTorus hτ
    have hbr : range (hτ.isTubeFamily.boundaryTorus ()) =
        TopManifold.boundary 3 (Canon.knotExterior T.solidTorus) := by
      rw [hM.boundary_eq_other,
        hτ.manifoldBoundary_knotExterior Canon.manifoldInterior_sphereThree]
    rw [← hratio, eulerSlopeRatio, ← Surface.numBoundaryComponents_congr (e.image D),
      ← AlgebraicTopology.eulerCharacteristic_congr (e.image D),
      AlgebraicTopology.eulerCharacteristic_eq_other, hχ.eulerCharacteristic_eq,
      Manifold3.numBoundaryComponents_eq_natCard hDp hbe hbr, Int.cast_natCast]
    rfl

end Export
