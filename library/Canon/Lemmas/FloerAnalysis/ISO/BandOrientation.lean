/-
The orientation of band coordinates on the whole strip, and the band with both coordinates reversed.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandLens

/-!
# Oriented bands

Band coordinates that are positive at one point of the core are positive on the whole strip.
Reversing both coordinates keeps the orientation.

## Main results

* `FloerAnalysis.Isotopy.IsBand.bandArea_pos_iff`, `bandArea_pos`: positivity on the strip.
* `FloerAnalysis.Isotopy.IsBand.reverseBand`, `IsBand.isPositive_reverseBand`: the reversed band.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {S : Type*} {G : ℝ × ℝ → S}

/-- The band with both coordinates reversed. -/
def reverseBand (G : ℝ × ℝ → S) (p : ℝ × ℝ) : S :=
  G (-p)

variable [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

namespace IsBand

variable (hG : IsBand G)
include hG

/-- **The orientation is the same on the whole strip.** -/
theorem bandArea_pos_iff {p : ℝ × ℝ} (hp : |p.2| < 1) :
    0 < HS.bandArea G (G p) p ↔ IsPositiveAt G 0 := by
  set T : Set (ℝ × ℝ) := univ ×ˢ Ioo (-1) 1
  have key : ContinuousOn (fun q => decide (0 < HS.bandArea G (G q) q)) T := by
    intro q₀ hq₀
    have hne : HS.bandArea G (G q₀) q₀ ≠ 0 := by
      have e : fderiv ℝ (fun r => chartAt ℂ (G q₀) (G r)) q₀ = bandDeriv G q₀ := by
        rw [bandDeriv, (hG.contMDiff.mdifferentiableAt (by simp)).mfderiv]
        simp [mfld_simps, Function.comp_def]
        rfl
      rw [HS.bandArea, e]
      exact signedArea_unit_ne_zero (hG.bandDeriv_injective (abs_lt.2 hq₀.2))
    have hcont : ContinuousAt (HS.bandArea G (G q₀)) q₀ := by
      have h := (HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G q₀))).continuousAt_fderiv
        one_ne_zero
      unfold HS.bandArea signedArea
      fun_prop
    have hev : ∀ᶠ q in 𝓝 q₀,
        decide (0 < HS.bandArea G (G q₀) q₀) = decide (0 < HS.bandArea G (G q) q) := by
      filter_upwards [hG.contMDiff.continuous.continuousAt.preimage_mem_nhds
          ((chartAt ℂ (G q₀)).open_source.mem_nhds (mem_chart_source ℂ _)),
        (hcont.mul continuousAt_const).eventually (lt_mem_nhds (mul_self_pos.2 hne))] with q hq hsq
      obtain ⟨a, ha⟩ := hG.bandArea_chart hq
      simp only [Pi.mul_apply] at hsq
      rw [ha, mul_assoc] at hsq
      have hsq' := pos_of_mul_pos_right hsq (Complex.normSq_nonneg a)
      rw [decide_eq_decide]
      rcases mul_pos_iff.1 hsq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_true h2 h1
      · exact iff_of_false h2.not_gt h1.not_gt
    exact (continuousAt_const.congr hev).continuousWithinAt
  have h0 : decide (0 < HS.bandArea G (G p) p) = decide (0 < HS.bandArea G (G (0, 0)) (0, 0)) :=
    (isPreconnected_univ.prod isPreconnected_Ioo).constant key
      ⟨mem_univ _, abs_lt.1 hp⟩ ⟨mem_univ _, by norm_num⟩
  exact decide_eq_decide.1 h0

/-- A positive band is positive on the whole strip. -/
theorem bandArea_pos (hpos : IsPositiveAt G 0) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    0 < HS.bandArea G (G p) p :=
  (hG.bandArea_pos_iff hp).2 hpos

omit [RiemannSurface S] in
/-- The reversed band is a band. -/
theorem reverseBand : IsBand (Isotopy.reverseBand G) where
  contMDiff := hG.contMDiff.comp contDiff_neg.contMDiff
  periodic s t := by
    show G (-(s + 2 * π, t)) = G (-(s, t))
    simpa [sub_eq_add_neg, neg_add_rev, add_comm] using hG.periodic_int (-1) (-s) (-t)
  isLocalDiffeomorphAt p hp :=
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S
      ((ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ).toDiffeomorph.isLocalDiffeomorph p)
      (hG.isLocalDiffeomorphAt (-p) (by simpa using hp))
  injective p q hp hq h := by
    obtain ⟨h2, k, hk⟩ := hG.injective (-p) (-q) (by simpa using hp) (by simpa using hq) h
    refine ⟨by simpa using h2, -k, ?_⟩
    simp only [Prod.fst_neg] at hk
    push_cast
    linarith

/-- Reversing both coordinates keeps the orientation. -/
theorem isPositive_reverseBand : IsPositiveAt (Isotopy.reverseBand G) 0 ↔ IsPositiveAt G 0 := by
  set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ (G (0, 0)) (G r)
  have hd : DifferentiableAt ℝ Γ (0, 0) :=
    (HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G (0, 0)))).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun r => Γ (-r)) ((fderiv ℝ Γ (0, 0)).comp
      (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) (0, 0) :=
    HasFDerivAt.comp (g := Γ) (0, 0) (by simpa using hd.hasFDerivAt) (hasFDerivAt_id _).neg
  have e : HS.bandArea (Isotopy.reverseBand G) (Isotopy.reverseBand G (0, 0)) (0, 0) =
      HS.bandArea G (G (0, 0)) (0, 0) := by
    simp only [HS.bandArea, Isotopy.reverseBand, Prod.neg_mk, neg_zero]
    rw [show (fun r => chartAt ℂ (G (0, 0)) (G (-r))) = fun r => Γ (-r) from rfl, h1.fderiv]
    simp [signedArea, Γ]
  simp only [IsPositiveAt, e]

end IsBand

end FloerAnalysis.Isotopy

end
