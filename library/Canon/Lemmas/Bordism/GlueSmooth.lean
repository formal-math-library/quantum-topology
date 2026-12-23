/-
The inclusions of two bordisms into a gluing of them are smooth.
-/
import Canon.Bordism.Unoriented.Glue
import Canon.Lemmas.Manifold.HalfLine

/-!
# Smoothness of the inclusions into a glued bordism

Away from the common boundary the maps from two composable bordisms into a gluing of them are
local diffeomorphisms.  At a point of the common boundary the map from the first bordism is, in
the out-collar, the bicollar of the gluing on the side `s ≤ 0`, and the map from the second is
the bicollar on the side `0 ≤ s`; the bicollar is a local diffeomorphism there.  So both maps
are smooth everywhere.

## Main results

* `IsLocalDiffeomorphAt.contMDiffAt_of_comp`: a map is smooth at the image of a point under a
  local diffeomorphism when its composite with the local diffeomorphism is smooth at the point.
* `Unoriented.BordismB.IsGluing.contMDiff_left`, `Unoriented.BordismB.IsGluing.contMDiff_right`:
  the two maps into a gluing are smooth.
* `Unoriented.BordismB.contMDiff_glueInl`, `Unoriented.BordismB.contMDiff_glueInr`: the two maps
  into the glued bordism are smooth.
-/

open scoped Manifold ContDiff
open Set Function Manifold

/-- A map out of a manifold is of class `C^n` at the image of a point under a local
diffeomorphism as soon as its composite with the local diffeomorphism is of class `C^n` at the
point. -/
theorem IsLocalDiffeomorphAt.contMDiffAt_of_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H H' H'' : Type*}
    [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
    {I'' : ModelWithCorners 𝕜 E'' H''} {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H' B] [TopologicalSpace C] [ChartedSpace H'' C]
    {n : WithTop ℕ∞} {c : A → B} {f : B → C} {a : A} (hc : IsLocalDiffeomorphAt I I' n c a)
    (hf : ContMDiffAt I I'' n (f ∘ c) a) : ContMDiffAt I' I'' n f (c a) := by
  have h₁ : ContMDiffAt I' I'' n ((f ∘ c) ∘ hc.localInverse) (c a) := by
    refine ContMDiffAt.comp (c a) ?_ hc.localInverse_contMDiffAt
    rw [hc.localInverse_left_inv hc.localInverse_mem_target]
    exact hf
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [hc.localInverse_eventuallyEq_right] with b hb
  exact (congrArg f hb).symm

namespace Unoriented

namespace BordismB

variable {m : ℕ} {M N P : ClosedManifold m}

namespace IsGluing

variable {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The map from the first bordism into a gluing is smooth. -/
theorem contMDiff_left (h : IsGluing W₁ W₂ X j₁ j₂) :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ := by
  intro w
  by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨p, hp, rfl⟩ := hw
    refine (W₁.isLocalDiffeomorph_outCollar p).contMDiffAt_of_comp ?_
    have hφ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (fun q : EuclideanHalfSpace 1 × N.carrier => (-halfLineCoord q.1, q.2)) :=
      (contDiff_neg.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk
        contMDiff_snd
    have hj : j₁ ∘ W₁.outCollar = bicollar W₁ W₂ j₁ j₂ ∘
        fun q : EuclideanHalfSpace 1 × N.carrier => (-halfLineCoord q.1, q.2) := by
      funext q
      simp only [comp_apply, bicollar, neg_neg, halfLineMk_coord, Left.neg_nonpos_iff,
        halfLineCoord_nonneg, if_true]
    have hp' : (-halfLineCoord p.1, p.2) = ((0 : ℝ), p.2) := by
      have : halfLineCoord p.1 = 0 := hp
      rw [this, neg_zero]
    rw [hj]
    refine ContMDiffAt.comp p ?_ hφ.contMDiffAt
    rw [hp']
    exact (h.isLocalDiffeomorphAt_bicollar p.2).contMDiffAt
  · exact (h.isLocalDiffeomorphAt_left w hw).contMDiffAt

/-- The map from the second bordism into a gluing is smooth. -/
theorem contMDiff_right (h : IsGluing W₁ W₂ X j₁ j₂) :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ := by
  intro w
  by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨p, hp, rfl⟩ := hw
    refine (W₂.isLocalDiffeomorph_inCollar p).contMDiffAt_of_comp ?_
    have hφ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (fun q : EuclideanHalfSpace 1 × N.carrier => (halfLineCoord q.1, q.2)) :=
      (contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
    have hj : j₂ ∘ W₂.inCollar = bicollar W₁ W₂ j₁ j₂ ∘
        fun q : EuclideanHalfSpace 1 × N.carrier => (halfLineCoord q.1, q.2) := by
      funext q
      rcases (halfLineCoord_nonneg q.1).eq_or_lt with h0 | h0
      · have hq : q = (halfLineMk 0, q.2) := by
          rw [h0, halfLineMk_coord]
        simp only [comp_apply, bicollar, ← h0, le_refl, if_true, neg_zero]
        rw [hq]
        exact ((h.eq_iff _ _).2 ⟨q.2, rfl, rfl⟩).symm
      · simp only [comp_apply, bicollar, not_le.2 h0, if_false, halfLineMk_coord]
    have hp' : (halfLineCoord p.1, p.2) = ((0 : ℝ), p.2) := by
      have : halfLineCoord p.1 = 0 := hp
      rw [this]
    rw [hj]
    refine ContMDiffAt.comp p ?_ hφ.contMDiffAt
    rw [hp']
    exact (h.isLocalDiffeomorphAt_bicollar p.2).contMDiffAt
  · exact (h.isLocalDiffeomorphAt_right w hw).contMDiffAt

end IsGluing

variable (W₁ : BordismB M N) (W₂ : BordismB N P)

/-- The map from the first of two composable bordisms into their glue is smooth. -/
theorem contMDiff_glueInl : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (glueInl W₁ W₂) :=
  (isGluing_glue W₁ W₂).contMDiff_left

/-- The map from the second of two composable bordisms into their glue is smooth. -/
theorem contMDiff_glueInr : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (glueInr W₁ W₂) :=
  (isGluing_glue W₁ W₂).contMDiff_right

end BordismB

end Unoriented
