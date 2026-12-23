/-
Means over the points of a sheet near a given one.
-/
import Canon.Lemmas.BareCurves.Sheets.KernelMeans
import Canon.Lemmas.BareCurves.Sheets.MapKernel

/-!
# Local means

Functions on the domain of a bare map are made smooth by means over the points that are close in the
sense of Green's functions.

## Main definitions

* `BareCurves.Sheets.localMean a κ v ν f p`: the mean of `f` over the points close to `p`.
* `BareCurves.Sheets.IsLabelled b r s v m`: over a ball one of finitely many functions is large, the
  others are small.

## Main results

* `BareCurves.Sheets.contMDiff_localMean`: local means are smooth.
* `BareCurves.Sheets.IsLabelled.exists_forall_isLabelled`: labelled maps are an open set.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {X : Type} [TopologicalSpace X] {L : Set X}

/-- The mean of `f` over the points close to `p`. -/
def localMean (a κ : X → ℝ) (v : BareMap L) (ν : Measure v.carrier) (f : v.carrier → ℝ)
    (p : v.carrier) : ℝ :=
  ∫ y, kernel a κ (fun _ => cutoff) v p y * f y ∂ν

/-- Local means are smooth. -/
theorem contMDiff_localMean {a κ : X → ℝ} (ha : IsWeight a κ) (v : BareMap L)
    (ν : Measure v.carrier) [IsFiniteMeasure ν] {f : v.carrier → ℝ} (hf : Continuous f) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (localMean a κ v ν f) := by
  by_cases hv : IsWindow (a ∘ v.toFun)
  · have h1 : localMean a κ v ν f = fun p =>
        ∫ y, closeness (a ∘ v.toFun) y p • (κ (v.toFun y) * f y) ∂ν := by
      ext p
      simp only [localMean, kernel, hv, if_true, closeness, smul_eq_mul]
      exact integral_congr_ae (.of_forall fun y => by ring)
    rw [h1]
    exact contMDiff_integral_closeness hv (((ha.continuous.comp v.continuous_toFun).mul
      hf).integrable_of_hasCompactSupport (.of_compactSpace _)) fun y hy =>
        ha.le _ (left_ne_zero_of_mul hy)
  · have h1 : localMean a κ v ν f = fun _ => 0 := by
      ext p
      simp [localMean, kernel, hv]
    exact h1 ▸ contMDiff_const

variable {n : ℕ} {b : X → ℝ} {r s : ℝ}

/-- At each point over the ball `b ≤ r` one of the functions `m k` is large and the others are
small. -/
def IsLabelled (b : X → ℝ) (r s : ℝ) (v : BareMap L) (m : Fin n → v.carrier → ℝ) : Prop :=
  ∀ p, b (v.toFun p) ≤ r → ∃ k, 3 * s < m k p ∧ ∀ k' ≠ k, m k' p < s

/-- Maps close to a labelled one, with close functions on their domains, are labelled. -/
theorem IsLabelled.exists_forall_isLabelled (hb : Continuous b) {v : BareMap L}
    {m : Fin n → v.carrier → ℝ} (hm : ∀ k, Continuous (m k)) (h : IsLabelled b r s v m) :
    ∃ δ > 0, ∀ (v' : BareMap L) (m' : Fin n → v'.carrier → ℝ) (θ : v.carrier ≃ₜ v'.carrier)
      (π : Equiv.Perm (Fin n)), (∀ p, |b (v'.toFun (θ p)) - b (v.toFun p)| ≤ δ) →
        (∀ k p, |m' (π k) (θ p) - m k p| ≤ δ) → IsLabelled b r s v' m' ∧
          ∀ k p, b (v.toFun p) ≤ r → (3 * s < m' (π k) (θ p) ∧ 3 * s < m k p) ∨
            (m' (π k) (θ p) < s ∧ m k p < s) := by
  have hbv : Continuous fun p => b (v.toFun p) := hb.comp v.continuous_toFun
  have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ (univ : Set v.carrier), b (v.toFun p) ≤ r + δ →
      ∃ k, 3 * s + δ < m k p ∧ ∀ k' ≠ k, m k' p + δ < s := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    rcases lt_or_ge r (b (v.toFun p)) with hp | hp
    · filter_upwards [(isOpen_lt (continuous_const.add continuous_fst)
        (hbv.comp continuous_snd)).mem_nhds (show r + (0, p).1 < b (v.toFun (0, p).2) by simpa)]
        with z hz hz'
      exact (hz'.not_gt hz).elim
    · obtain ⟨k, hk, hk'⟩ := h p hp
      have h2 : ∀ᶠ z : ℝ × v.carrier in 𝓝 (0, p), 3 * s + z.1 < m k z.2 :=
        (isOpen_lt (continuous_const.add continuous_fst) ((hm k).comp continuous_snd)).mem_nhds
          (show 3 * s + (0, p).1 < m k (0, p).2 by simpa)
      have h3 : ∀ k' ≠ k, ∀ᶠ z : ℝ × v.carrier in 𝓝 (0, p), m k' z.2 + z.1 < s := fun k' hk'' =>
        (isOpen_lt (((hm k').comp continuous_snd).add continuous_fst) continuous_const).mem_nhds
          (show m k' (0, p).2 + (0, p).1 < s by simpa using hk' k' hk'')
      filter_upwards [h2, eventually_all.2 fun k' => eventually_all.2 (h3 k')] with z hz hz' _
      exact ⟨k, hz, hz'⟩
  obtain ⟨δ, h1, hδ⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨δ, hδ, fun v' m' θ π h2 h3 => ⟨fun p' hp' => ?_, fun k p hp => ?_⟩⟩
  · obtain ⟨p, rfl⟩ := θ.surjective p'
    obtain ⟨k, hk, hk'⟩ := h1 p (mem_univ _) (by linarith [(abs_le.1 (h2 p)).1])
    refine ⟨π k, by linarith [(abs_le.1 (h3 k p)).1], fun k' hk'' => ?_⟩
    obtain ⟨k', rfl⟩ := π.surjective k'
    linarith [hk' k' fun h => hk'' (h ▸ rfl), (abs_le.1 (h3 k' p)).2]
  · obtain ⟨k₀, hk, hk'⟩ := h1 p (mem_univ _) (hp.trans (le_add_of_nonneg_right hδ.le))
    have h4 := abs_le.1 (h3 k p)
    have hδ' : 0 < δ := hδ
    rcases eq_or_ne k k₀ with rfl | h5
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith [hk' k h5], by linarith [hk' k h5]⟩

end BareCurves.Sheets
