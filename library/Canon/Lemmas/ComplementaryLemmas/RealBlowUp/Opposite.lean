/-
The points of polar coordinates over the zero section, with the opposite rays.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.SphereBundle

/-!
# Polar coordinates with the opposite rays

A continuous map of the polar coordinates `Y × [0, ∞) × Sᵏ` to themselves over `Y × ℝᵏ⁺¹` is the
identity.  So no such map sends a point over `Y × 0` to the point with the opposite ray.

## Main results

* `ComplementaryLemmas.RealBlowUp.eq_of_polar_eq`: such a map is the identity.
* `ComplementaryLemmas.RealBlowUp.oppositeEquiv`: the points over `Y × 0`, each with the opposite ray.
* `ComplementaryLemmas.RealBlowUp.not_exists_continuous_oppositeEquiv`: no such map gives these rays.
-/

open Set Metric Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.RealBlowUp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (K : ModelWithCorners ℝ F G) {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {k : ℕ}

/-- A continuous map of the polar coordinates over `Y × ℝᵏ⁺¹` is the identity. -/
theorem eq_of_polar_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : Y × EuclideanHalfSpace 1 × 𝕊 k → Y × EuclideanHalfSpace 1 × 𝕊 k} (hf : Continuous f)
    (h : ∀ b, polar (f b) = polar b) (b : Y × EuclideanHalfSpace 1 × 𝕊 k) : f b = b := by
  have : T2Space (EuclideanHalfSpace 1) :=
    .of_injective_continuous (fun _ _ => halfLine_ext) continuous_halfLineCoord
  have hc : Continuous fun t : ℝ => (b.1, halfLineMk t, b.2.2) :=
    continuous_const.prodMk (continuous_halfLineMk.prodMk continuous_const)
  have h1 : EqOn (fun t : ℝ => f (b.1, halfLineMk t, b.2.2)) (fun t => (b.1, halfLineMk t, b.2.2))
      (Ioi 0) := by
    intro t ht
    have h2 : (polar (b.1, halfLineMk t, b.2.2)).2 ≠ 0 := by
      rw [Ne, polar_snd_eq_zero_iff, halfLineCoord_mk_of_nonneg (le_of_lt ht)]
      exact ne_of_gt ht
    exact bijOn_polar.injOn ((congrArg (fun p => p.2 ≠ 0) (h _)).mpr h2) h2 (h _)
  have h3 := h1.closure (hf.comp hc) hc
  rw [closure_Ioi] at h3
  simpa only [halfLineMk_coord] using h3 (halfLineCoord_nonneg b.2.1)

variable [IsManifold K ∞ Y]

/-- The points over the zero section, each with the opposite of its ray in the normal space. -/
def oppositeEquiv : polar ⁻¹' range (zeroSection (Y := Y) (k + 1)) ≃ₜ
    NormalSphereBundle (normalModel K (k + 1)) K (zeroSection (Y := Y) (k + 1)) :=
  (radiusZeroHomeomorph fun _ => polar_mem_range_iff).trans
    (((Homeomorph.refl Y).prodCongr (Homeomorph.neg _)).trans (sphereBundleHomeomorph K))

/-- No continuous map over `Y × ℝᵏ⁺¹` sends each point over the zero section to the one with the
opposite ray. -/
theorem not_exists_continuous_oppositeEquiv [Nonempty Y] [T2Space Y] :
    ¬ ∃ f : Y × EuclideanHalfSpace 1 × 𝕊 k → Y × EuclideanHalfSpace 1 × 𝕊 k, Continuous f ∧
      (∀ b, polar (f b) = polar b) ∧ ∀ (b : polar ⁻¹' range (zeroSection (Y := Y) (k + 1)))
        (hb : f b.1 ∈ polar ⁻¹' range (zeroSection (k + 1))),
          oppositeEquiv K ⟨f b.1, hb⟩ = sphereEquiv K b := by
  rintro ⟨f, hf, h, h'⟩
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨b, hb⟩ : ∃ b : Y × EuclideanHalfSpace 1 × 𝕊 k, polar b ∈ range (zeroSection (k + 1)) :=
    ⟨(y, halfLineMk 0, ⟨EuclideanSpace.single 0 1, by simp⟩),
      polar_mem_range_iff.2 (halfLineCoord_mk_of_nonneg le_rfl)⟩
  have h1 := h' ⟨b, hb⟩ (by rwa [eq_of_polar_eq hf h b])
  simp only [eq_of_polar_eq hf h b] at h1
  have h2 : -b.2.2 = b.2.2 := congrArg Prod.snd ((sphereBundleHomeomorph K).injective h1)
  exact ne_neg_of_mem_unit_sphere ℝ b.2.2 h2.symm

end ComplementaryLemmas.RealBlowUp
