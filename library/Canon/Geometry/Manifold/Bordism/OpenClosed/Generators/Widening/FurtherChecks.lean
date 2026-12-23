import Canon.Geometry.Manifold.Bordism.OpenClosed.Generators

noncomputable section

namespace OpenClosedObject

open Set Manifold
open scoped ContDiff

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

universe u v

variable {S : Type v} {x y : OpenClosedObject S}

/-- A smooth function `f` on an open-closed cobordism with values in `[0, 1]` has a cone-critical
point at every point `Φ(q)` of the black boundary where it takes the value `0` or `1`: there `f`
is extremal, so by Fermat's rule `df` is `≥ 0` (at `0`) or `≤ 0` (at `1`) on the inward tangent
cone and misses `-1` or `1`. This is the remark of `HomRep.IsSpecialMorseFunction` that a point
of `C_n⃗` is always cone-critical.
Catalogue: qt-def-special-morse-function-for-an-open-closed-cobordism. -/
theorem HomRep.isConeCriticalPoint_chart_of_extremal (P : HomRep.{u} x y) (f : P.cob.carrier → ℝ)
    (hs : ContMDiff (𝓠 2) 𝓘(ℝ, ℝ) ∞ f) (h01 : ∀ p, f p ∈ Icc (0 : ℝ) 1) (q : x.blackBoundary y)
    (hq : f (P.chart q) = 0 ∨ f (P.chart q) = 1) : IsConeCriticalPoint (𝓠 2) f (P.chart q) := by
  set p := P.chart q with hp
  have hfp : MDifferentiableAt (𝓠 2) 𝓘(ℝ, ℝ) f p := hs.mdifferentiableAt (by simp)
  have key : ∀ v ∈ inwardTangentCone (𝓠 2) p,
      (f p = 0 → LE.le (α := ℝ) 0 (mfderiv (𝓠 2) 𝓘(ℝ, ℝ) f p v)) ∧
        (f p = 1 → LE.le (α := ℝ) (mfderiv (𝓠 2) 𝓘(ℝ, ℝ) f p v) 0) := by
    rintro v ⟨ε, hε, γ, hγ0, hγ, rfl⟩
    have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
    have hγd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓠 2) γ (Icc 0 ε) 0 :=
      (hγ 0 h0).mdifferentiableWithinAt (by simp)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc 0 ε) 0 :=
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).2 (uniqueDiffOn_Icc hε 0 h0)
    have hchain := mfderiv_comp_mfderivWithin_of_eq hfp hγd hu hγ0
    rw [mfderivWithin_eq_fderivWithin] at hchain
    have hcone : ε ∈ posTangentConeAt (Icc 0 ε) (0 : ℝ) := by
      simpa using sub_mem_posTangentConeAt_of_segment_subset
        (segment_eq_Icc hε.le ▸ subset_rfl : segment ℝ (0 : ℝ) ε ⊆ Icc 0 ε)
    have hlin : fderivWithin ℝ (f ∘ γ) (Icc 0 ε) 0 ε =
        ε * fderivWithin ℝ (f ∘ γ) (Icc 0 ε) 0 1 := by
      rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    have hval : (mfderiv (𝓠 2) 𝓘(ℝ, ℝ) f p
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓠 2) γ (Icc 0 ε) 0 (1 : ℝ)) : ℝ) =
        fderivWithin ℝ (f ∘ γ) (Icc 0 ε) 0 1 := by
      rw [hchain]; rfl
    rw [hval]
    refine ⟨fun hf0 => ?_, fun hf1 => ?_⟩
    · have hmin : IsLocalMinOn (f ∘ γ) (Icc 0 ε) 0 :=
        Filter.Eventually.of_forall fun t => by
          simp only [Function.comp_apply, hγ0, hf0]; exact (h01 _).1
      have := hmin.fderivWithin_nonneg hcone
      rw [hlin] at this
      exact nonneg_of_mul_nonneg_right (by linarith) hε
    · have hmax : IsLocalMaxOn (f ∘ γ) (Icc 0 ε) 0 :=
        Filter.Eventually.of_forall fun t => by
          simp only [Function.comp_apply, hγ0, hf1]; exact (h01 _).2
      have := hmax.fderivWithin_nonpos hcone
      rw [hlin] at this
      by_contra hc
      linarith [mul_pos hε (not_le.1 hc)]
  rcases hq with h0 | h1
  · intro hsurj
    obtain ⟨v, hv, hvr⟩ := hsurj (-1)
    have := (key v hv).1 h0
    rw [hvr] at this
    norm_num at this
  · intro hsurj
    obtain ⟨v, hv, hvr⟩ := hsurj 1
    have := (key v hv).2 h1
    rw [hvr] at this
    norm_num at this

end OpenClosedObject
