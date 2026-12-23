/-
Bounds of the excess in the ray frame.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.FrameExcess

/-!
# The bounds of the core

A bound of the excess weakens along implications.  Where the level is lifted it is as small as
wanted, uniformly from a height over one half on.

## Main results

* `FurtherProofs.Orbifold.HasExcess.mono`: a weaker bound of the excess.
* `FurtherProofs.Orbifold.eventually_lifted_lt`: a lifted level is small.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open BordismB (collarProfile collarProfileInv)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ}

/-- A weaker bound of the excess. -/
theorem HasExcess.mono {R : ℝ × ℝ → ℝ × ℝ} {y : ℝ × ℝ × ℝ} {P Q : ℝ → Prop}
    (h : HasExcess R g N y P) (hPQ : ∀ v, P v → Q v) : HasExcess R g N y Q := by
  obtain ⟨w, hw, e, hP⟩ := h
  exact ⟨w, hw, e, hPQ _ hP⟩

/-- **A lifted level is as small as wanted**, from a height over one half on. -/
theorem eventually_lifted_lt {μ₀ : ℝ} {cl₀ : ℝ → ℝ} (hc₀ : IsBandLevel g μ₀ cl₀) {h₁ : ℝ}
    (hh₁ : 1 / 2 < h₁) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ h ∈ Icc h₁ 1,
      cl₀ (1 - collarProfile (e * collarProfileInv (1 - h))) < η := by
  set M := collarProfileInv (1 - h₁)
  have ht : Tendsto (fun e : ℝ => 1 - e * M) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_id.mul_const M).const_sub 1).mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  have hev : ∀ᶠ x in 𝓝 (1 : ℝ), cl₀ x < η :=
    (hc₀.contDiffAt 1 (right_mem_Icc.2 zero_le_one)).continuousAt.eventually_lt
      continuousAt_const (by rw [hc₀.one]; exact hη)
  filter_upwards [ht.eventually hev, ht.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    self_mem_nhdsWithin] with e he hpos he0 h hh
  rw [mem_Ioi] at he0
  have hs : collarProfileInv (1 - h) ≤ M := by
    simp only [M, collarProfileInv]
    rw [div_le_div_iff₀ (by linarith [hh.1]) (by linarith)]
    nlinarith [hh.1]
  have h0 : 0 ≤ collarProfileInv (1 - h) :=
    BordismB.collarProfileInv_nonneg (by linarith [hh.2]) (by linarith [hh.1])
  have hprof : 0 ≤ collarProfile (e * collarProfileInv (1 - h)) ∧
      collarProfile (e * collarProfileInv (1 - h)) ≤ e * M := by
    have h' : 0 ≤ e * collarProfileInv (1 - h) := mul_nonneg he0.le h0
    refine ⟨BordismB.collarProfile_nonneg h', (div_le_self h' (by linarith)).trans ?_⟩
    exact mul_le_mul_of_nonneg_left hs he0.le
  refine lt_of_le_of_lt (hc₀.strictAntiOn.antitoneOn ⟨hpos.le, ?_⟩
    ⟨by linarith [hprof.2], by linarith [hprof.1]⟩ (by linarith [hprof.2])) he
  linarith [hprof.1, hprof.2]

end FurtherProofs.Orbifold

end
