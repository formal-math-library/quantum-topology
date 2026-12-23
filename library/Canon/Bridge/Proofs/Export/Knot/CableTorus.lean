/-
The boundary torus of a cable of a knot with injective boundary torus.
-/
import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Slope.CableSurface.Transfer
import Canon.Lemmas.Export.Knot.UnknotBoundaryTorus
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Realized

/-!
# The boundary torus of a cable

The theorem on the surfaces of a cable, read on a cable tube about the cable, gives
π₁-injectivity of the boundary torus of every tube of a cable of a non-trivial knot.

## Main results

* `Export.isPi1Injective_boundary_exterior_cable`
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Export

variable {K C : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p q : ℤ}

/-- The boundary torus of every tube of a non-trivial cable is π₁-injective in its exterior when
the companion is not trivial. -/
theorem isPi1Injective_boundary_exterior_cable (hC : Knot.IsCable p q K C) (hq : 1 < |q|)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube C) :
    Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥T.exterior) := by
  obtain ⟨P, Q, k, c, hQ, -, -, hcab, hk, hc, hu⟩ := hC.exists_natCast hq hK
  obtain ⟨σ, hσ, -, -, -, hT, hoc, hnc, g, hg, hgC⟩ := hcab.exists_adaptedTube hQ hk hc hu
  obtain ⟨f, hf, hfσ⟩ := id hσ
  have hcT := Canon.CableSurface.isTube_cableTube (one_le_two.trans hQ) hf hfσ hcab.1
  have htor := (Canon.CableSurface.isPi1Injective_and_surfaces (hτ := hσ) hQ hcab.1 hcT hT).1
  obtain ⟨T₀, -, -, -, e, -, -⟩ := Knot.Tube.exists_exteriorHomeomorph_preferred (K := C)
    (hcT.homeomorph_comp g) (hoc.homeomorph_comp hg) (hnc.homeomorph_comp g)
    ((Canon.tubeCore_homeomorph_comp _ g).trans hgC)
  have hM := TopManifold.IsTopologicalManifold.ofOther
    (hcT.isTopologicalManifoldWithBoundary_knotExterior Canon.manifoldInterior_sphereThree)
  have h0 : Manifold3.IsPi1Injective (TopManifold.boundary 3 ↥(Canon.knotExterior
      (Canon.CableSurface.cableTube σ P Q (one_le_two.trans hQ)))) := by
    rw [hM.boundary_eq_other,
      hcT.manifoldBoundary_knotExterior Canon.manifoldInterior_sphereThree]
    exact htor
  obtain ⟨d⟩ := T₀.nonempty_homeomorph_exterior T
  have h1 := h0.image (((Canon.knotExteriorHomeomorph g _).trans e).trans d)
  rwa [TopManifold.image_boundary (n := 3)] at h1

end Export
