/-
Systems of meridians of the first handlebody of a Heegaard splitting of the 3-sphere.
-/
import Canon.Bridge.Proofs.BHMV.SplittingSide
import Canon.Bridge.Proofs.Surface.SmoothLoop
import Canon.WRT.SkeinHermitianForm

/-!
# Existence of systems of meridians

The curves beside the holes of the standard handlebody bound discs, and a diffeomorphism of its
surface onto the Heegaard surface carries them to curves that bound discs in the first handlebody.

## Main result

* `WRT.HeegaardSplitting.exists_isMeridianSystem`: every splitting has a system of meridians.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace WRT.HeegaardSplitting

open Canon Canon.HandlebodyProfile Canon.StandardSurface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : HeegaardSplitting oF g)

/-- **Every splitting has a system of meridians** of the first handlebody. -/
theorem exists_isMeridianSystem : ∃ γ, s.IsMeridianSystem γ := by
  have : ConnectedSpace (HandlebodyProfile.Surface g) :=
    (StandardSurface.isSurfaceOfType g).connectedSpace
  obtain ⟨x, -, hx⟩ := exists_arcVertex g
  obtain ⟨φ, hφ⟩ := s.exists_surfaceDiffeomorph x hx
  have hcut := x.isCutSystem.mapDiffeomorph φ
  refine ⟨fun i => ((x.curve i).mapDiffeomorph φ).range,
    fun i => Skein.isSmoothLoop_range_curve _, hcut.1, hcut.2, fun i => ?_⟩
  obtain ⟨D, hD, hin, hrim⟩ := hφ i
  have hexp : ∀ w ∈ sphere (0 : ℂ) 1, ∃ t : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * t) = w := fun w hw => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨w, hw⟩
    refine ⟨s / (2 * Real.pi), Eq.trans ?_ (congrArg Subtype.val hs)⟩
    rw [Circle.coe_exp]
    congr 1
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  refine ⟨D, hD, fun w hw hu => s.closure_lower.subset (hin w hw) hu, fun a ha b hb e => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := hexp a ha
    obtain ⟨u, rfl⟩ := hexp b hb
    rw [hrim, hrim] at e
    obtain ⟨n, hn⟩ :=
      (x.curve i).injective_mod _ _ (φ.injective (congrArg Prod.fst (s.injective e)))
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
    rw [hn]
    push_cast
    ring
  · show D '' sphere 0 1 = (fun x => s.bicollar (x, 0)) '' ((x.curve i).mapDiffeomorph φ).range
    rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range, ← range_comp,
      ← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨t, rfl⟩ := hexp w hw
      exact ⟨t, (hrim t).symm⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨_, ?_, hrim t⟩
      rw [mem_sphere_zero_iff_norm, show (2 * Real.pi * Complex.I * t : ℂ) =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

end WRT.HeegaardSplitting

end
