import Canon.Bridge.Proofs.Knot.SlopeCurve
import Canon.Bridge.Proofs.Manifold3.EssentialSurface
import Canon.Bridge.Proofs.Slope.SurfaceRatio
import Canon.Lemmas.Manifold3.EssentialSurfaceImage
import Canon.Manifold.Orientation.Sphere
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Realized

/-!
# Injective straight surfaces give slope surfaces

An injective straight surface in the exterior of a preferred tame tube about a smooth knot of the
3-sphere is carried to an essential surface in the exterior of a zero-framed smooth tube, with the
same slope, Euler characteristic and number of boundary circles.

## Main results

* `Canon.CableSurface.StraightSurface.isBoundaryPi1Injective`.
* `Canon.CableSurface.HasInjectiveSurface.exists_essentialSurface`.
* `Canon.CableSurface.HasInjectiveSurface.exists_isBoundarySlope`.
-/

noncomputable section

open Set Topology
open scoped Manifold

namespace Canon.CableSurface

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {τ : SolidTorus → SphereThree} {hτ : IsTube τ}

/-- A boundary injective straight surface is boundary π₁-injective. -/
theorem StraightSurface.isBoundaryPi1Injective {a : ℤ} (S : StraightSurface hτ a)
    (hbd : S.IsBoundaryInjective) : IsBoundaryPi1Injective S.carrier := by
  rintro x y - - α ⟨β, hβ, hαβ⟩
  obtain ⟨γ, hγ, hαγ⟩ := hbd x y α β
    (fun t => hτ.manifoldBoundary_knotExterior manifoldInterior_sphereThree ▸ hβ t) hαβ
  exact ⟨γ, fun t => (S.mem_manifoldBoundary_iff manifoldInterior_sphereThree _).2 (hγ t), hαγ⟩

/-- An injective surface of slope `r` and ratio `x` gives, for `r = α / β` in lowest terms, an
essential surface of slope `α / β` without spherical components and with `χ / (|∂S| β) = x`. -/
theorem HasInjectiveSurface.exists_essentialSurface {r x : ℚ} (h : HasInjectiveSurface hτ r x)
    (ho : IsOrientationPreservingTube τ) (hn : IsSeifertFramed τ)
    (hK : tubeCore τ = K.carrier) {α β : ℤ} (hαβ : IsCoprime α β) (hβ : 0 < β)
    (hr : r = α / β) :
    ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
      Manifold3.IsEssentialSurface S ∧
      T.HasBoundarySlope (Manifold.sphereOrientation 3) S α β ∧
      (∀ y : ↥S, IsEmpty
        (↥(_root_.connectedComponent y) ≃ₜ
          ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
      (AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
        ((Surface.numBoundaryComponents ↥S : ℚ) * β) = x := by
  obtain ⟨a, S, hinj, hbd, rfl, rfl⟩ := h
  obtain ⟨_, _⟩ := connectivity_sphereThree
  obtain ⟨T, h0, hT, s, e, hs, he⟩ :=
    Knot.Tube.exists_exteriorHomeomorph_preferred (K := K) hτ ho hn hK
  obtain ⟨rfl, rfl⟩ : α = a ∧ β = 1 := by
    have hq := Rat.num_div_eq_of_coprime hβ (Int.isCoprime_iff_nat_coprime.1 hαβ)
    have hd := Rat.den_div_eq_of_coprime hβ (Int.isCoprime_iff_nat_coprime.1 hαβ)
    rw [← hr] at hq hd
    simpa [Rat.num_intCast, eq_comm] using And.intro hq hd
  have hM := TopManifold.IsTopologicalManifold.ofOther
    (hτ.isTopologicalManifoldWithBoundary_knotExterior manifoldInterior_sphereThree)
  have := hτ.compactSpace_knotExterior
  have hS := S.hasBoundarySlope manifoldInterior_sphereThree hinj hbd
  have hess : Manifold3.IsEssentialSurface (e '' S.carrier) :=
    (Manifold3.IsEssentialSurface.of_other hM hS.isEssentialSurface
      (S.isBoundaryPi1Injective hbd) hS.isLocallyFlat).image e
  refine ⟨T, e '' S.carrier, hess, ⟨h0, hT, hess.1, ?_⟩,
    hS.isEssentialSurface.isEmpty_component_homeomorph_sphere hτ e hess, ?_⟩
  · have hrep := hS.isRepresentedBy
    have := Knot.Tube.hasSlopeCurves_image T hτ hs e he (p := (α : ℚ).num) (q := (α : ℚ).den)
      (h := Rat.isCoprime_num_den _) hS.meets_torus hrep
    simpa using this
  · rw [Canon.eulerCharacteristic_image_homeomorph,
      hS.isEssentialSurface.numBoundaryComponents_image hτ e hess,
      S.eulerCharacteristic_eq, S.numBoundaryCircles_eq, Int.cast_one, mul_one]

/-- The slope of an injective surface is a boundary slope of the knot. -/
theorem HasInjectiveSurface.exists_isBoundarySlope {r x : ℚ} (h : HasInjectiveSurface hτ r x)
    (ho : IsOrientationPreservingTube τ) (hn : IsSeifertFramed τ)
    (hK : tubeCore τ = K.carrier) :
    ∃ a b : ℤ, b ≠ 0 ∧ r = a / b ∧
      Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b := by
  have hr : r = r.num / (r.den : ℤ) := by exact_mod_cast r.num_div_den.symm
  obtain ⟨T, S, hS, hsl, -, -⟩ := h.exists_essentialSurface ho hn hK
    (Rat.isCoprime_num_den r) (by exact_mod_cast r.den_pos) hr
  have hd : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_nz
  exact ⟨r.num, r.den, hd, hr, Or.inr hd, r.num, r.den, Rat.isCoprime_num_den r, mul_comm _ _,
    T, S, hS, hsl⟩

end Canon.CableSurface

end
