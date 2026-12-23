/-
The coloured cores of a splitting along the torus as colours of the longitude.
-/
import Canon.Export.TQFT.ColouredCore
import Canon.Lemmas.Export.TQFT.CliffordTorus
import Canon.Lemmas.Skein.BandFamilyMap
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.TorusSlopeBand

/-!
# Coloured cores are colours of the longitude

The collar of a splitting of the sphere along the torus carries the parallel copies of the
vertical band over the curve of slope `(1, 0)` to the parallel copies of the band of the core, so
the operator of a polynomial in the longitude sends the vector of the empty link to the vector of
the core threaded by that polynomial.

## Main results

* `Export.CliffordTorus.skeinOperator_cable_longitude`: the copies of the core.
* `Export.CliffordTorus.colouredCoreVector_eq_colour`: the coloured cores are the colours.
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial Skein Set WRT

namespace Export.CliffordTorus

variable (s : HeegaardSplitting Surface.torusOrientation 1) {K : Type*} [Field K] (A : Kˣ)

/-- The vertical band over the longitude is a band. -/
theorem isBandFamily_longitudeBand : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    fun _ : Fin 1 => verticalBand (Torus.slopeParam 1 0) (fun _ => 0) 1 :=
  (isBandFamily_verticalBand_standard (Torus.contMDiff_slopeParam 1 0)
    (Torus.periodic_slopeParam 1 0) (Torus.mfderiv_slopeParam_ne_zero (Or.inl one_ne_zero))
    (fun _ _ e => (Torus.slopeParam_eq_iff isCoprime_one_left).1 e)
    fun _ => BoundarylessManifold.isInteriorPoint).1

/-- Parallel copies of the longitude act on the vector of the empty link as parallel copies of the
core. -/
theorem skeinOperator_cable_longitude (k : Fin 1 → ℕ) :
    skeinOperator s K A (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) K A
        (cable (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
          (fun _ : Fin 1 => verticalBand (Torus.slopeParam 1 0) (fun _ => 0) 1) k))
        (BHMVSpace.ofLink s K A ∅) =
      BHMVSpace.mk s K A (SkeinModule.mk s.lowerOrientation K A (cable (𝓡 3)
        (fun (_ : Fin 1) (p : ℝ × ℝ) => s.collar ((Circle.exp (2 * Real.pi * p.1), 1), p.2)) k)) := by
  have hband : (fun (_ : Fin 1) (p : ℝ × ℝ) =>
      s.collar ((Circle.exp (2 * Real.pi * p.1), 1), p.2)) =
      fun j p => s.collar ((fun _ : Fin 1 => verticalBand (Torus.slopeParam 1 0) (fun _ => 0) 1)
        j p) := by
    funext j p
    simp [Skein.verticalBand_apply, Torus.slopeParam]
  have himage := (isBandFamily_longitudeBand).comp_of_injOn
    (s.isSplittingCollar.contMDiff_collar s.coe_collar)
    (s.isSplittingCollar.injective_collar s.coe_collar).injOn
    (fun x _ => by
      obtain ⟨B, hB, -⟩ := s.isSplittingCollar.preserves_collar s.preserves_lower s.coe_collar x
      exact fun v w e => B.injective ((hB v).trans (e.trans (hB w).symm)))
    fun _ _ => BoundarylessManifold.isInteriorPoint
  rw [hband]
  refine congrArg (BHMVSpace.mk s K A) (s.isCollarAction_collarAction K A _ ∅ _
    (by rw [FramedLink.coe_empty]; exact disjoint_empty _) ?_)
  rw [FramedLink.coe_empty, union_empty, coe_cable himage, coe_cable isBandFamily_longitudeBand]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨j, a, b, hab, rfl⟩
    exact ⟨_, ⟨j, a, b, hab, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨j, a, b, hab, rfl⟩, rfl⟩
    exact ⟨j, a, b, hab, rfl⟩

/-- The core coloured `i` gives the colour `i` of the longitude. -/
theorem colouredCoreVector_eq_colour {s : HeegaardSplitting Surface.torusOrientation 1}
    (hs : IsCliffordSplitting s) {K : Type*} [Field K] (A : Kˣ) (i : ℕ) :
    colouredCoreVector hs K A i = colour s A (i : ℤ) := by
  have h := threadSum_mk_cable_verticalBand Surface.torusOrientation K A
    (Torus.contMDiff_slopeParam 1 0) (Torus.periodic_slopeParam 1 0)
    (Torus.mfderiv_slopeParam_ne_zero (Or.inl one_ne_zero))
    (fun _ _ e => (Torus.slopeParam_eq_iff isCoprime_one_left).1 e)
    (fun _ => BoundarylessManifold.isInteriorPoint) (Chebyshev.S K (i : ℤ))
  rw [range_slopeParam_eq_torusCurve] at h
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator K A
  rw [colour, ← hρ, ← h, colouredCoreVector, coloredKnot, thread, thread_eq_threadSum]
  simp only [threadSum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  rw [hρ]
  exact (skeinOperator_cable_longitude s A k).symm

end Export.CliffordTorus

end
