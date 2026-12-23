/-
A change of the field on swept points keeps the trajectories that meet the set.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Exit

/-!
# Changing the field on swept points

When the field is changed on a closed set of swept points only, the new and the old field have
the same curves ending on the crossed set and the same curves ending below the level, hence the
same trajectory points on that set.

## Main results

* `Sutured.Nice.Crossed.isMIntegralCurveOn_change_iff`: curves ending on the set.
* `Sutured.Nice.Crossed.mem_path_change_iff`: points of trajectories on the set.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {X : Type*}
  {w u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {ι : X → M} {C : Set M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A curve that avoids the changed set is a curve of both fields. -/
theorem isMIntegralCurveOn_congr_of_notMem (huw : ∀ q ∉ C, u q = w q) {c : ℝ → M} {T : Set ℝ}
    (hT : ∀ s ∈ T, c s ∉ C) : IsMIntegralCurveOn c u T ↔ IsMIntegralCurveOn c w T :=
  ⟨fun h s hs => by have := h s hs; rwa [huw _ (hT s hs)] at this,
    fun h s hs => by have := h s hs; rwa [← huw _ (hT s hs)] at this⟩

variable [TopologicalSpace X] [T2Space M] {K : Set M} {P O : Set X}

namespace Crossed

variable (H : Crossed w f ι K P O) (hC : IsClosed C) (hCs : ∀ z ∈ C, IsSwept w f ι O z)
  (huw : ∀ q ∉ C, u q = w q)

include H hC hCs huw

/-- **The two fields have the same curves ending on the set.** -/
theorem isMIntegralCurveOn_change_iff {c : ℝ → M} {a b : ℝ} (hb : c b ∈ K) :
    IsMIntegralCurveOn c u (Icc a b) ↔ IsMIntegralCurveOn c w (Icc a b) := by
  refine ⟨fun h => (isMIntegralCurveOn_congr_of_notMem huw
    (H.notMem_change hC hCs huw h hb)).1 h, fun h => ?_⟩
  refine (isMIntegralCurveOn_congr_of_notMem huw fun s hs hsC => ?_).2 h
  rcases hs.2.eq_or_lt with rfl | hlt
  · exact H.notMem_of_isSwept (hCs _ hsC) hb
  · exact H.notMem_of_curve (h.mono (Icc_subset_Icc_left hs.1)) hlt (hCs _ hsC) hb

omit [T2Space M] in
/-- The two fields have the same curves ending at or below the level. -/
theorem isMIntegralCurveOn_change_iff_of_le {c : ℝ → M} {a b : ℝ} (hb : f (c b) ≤ 0) :
    IsMIntegralCurveOn c u (Icc a b) ↔ IsMIntegralCurveOn c w (Icc a b) := by
  have hfc := H.field.contMDiff_height.continuous
  refine ⟨fun h => (isMIntegralCurveOn_congr_of_notMem huw fun s hs hsC => ?_).1 h,
    fun h => (isMIntegralCurveOn_congr_of_notMem huw fun s hs hsC => ?_).2 h⟩
  · -- after the last time in the changed set the curve rises
    have hTc : IsClosed (Icc a b ∩ c ⁻¹' C) :=
      h.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hC
    obtain ⟨s', hs', hmax⟩ := (isCompact_Icc.of_isClosed_subset hTc
      inter_subset_left).exists_isMaxOn ⟨s, hs, hsC⟩ continuousOn_id
    have hpos : 0 < f (c s') := (hCs _ hs'.2).2.1
    rcases hs'.1.2.eq_or_lt with he | hlt
    · exact (he ▸ hb).not_gt hpos
    have hev : ∀ᶠ r in 𝓝[Icc a b] s', 0 < f (c r) :=
      (h.continuousOn s' hs'.1).eventually ((isOpen_lt continuous_const hfc).mem_nhds hpos)
    have hle : 𝓝[>] s' ≤ 𝓝[Icc a b] s' := nhdsWithin_le_of_mem
      (mem_of_superset (Ioc_mem_nhdsGT hlt) fun r hr => ⟨hs'.1.1.trans hr.1.le, hr.2⟩)
    obtain ⟨r, hr, hrs', hrb⟩ := ((hev.filter_mono hle).and (Ioo_mem_nhdsGT hlt)).exists
    have hw : IsMIntegralCurveOn c w (Icc r b) :=
      (isMIntegralCurveOn_congr_of_notMem huw fun x hx hxC => by
        have : x ≤ s' := hmax ⟨⟨hs'.1.1.trans (hrs'.le.trans hx.1), hx.2⟩, hxC⟩
        linarith [hx.1]).1 (h.mono (Icc_subset_Icc_left (hs'.1.1.trans hrs'.le)))
    exact (hr.trans_le (H.field.monotoneOn hw (left_mem_Icc.2 hrb.le) (right_mem_Icc.2 hrb.le)
      hrb.le)).not_ge hb
  · have h1 : f (c s) ≤ f (c b) := H.field.monotoneOn h hs (right_mem_Icc.2 (hs.1.trans hs.2)) hs.2
    exact (h1.trans hb).not_gt (hCs _ hsC).2.1

/-- **The two fields have the same trajectory points on the set.** -/
theorem mem_path_change_iff {p : X} {t : ℝ} {q : M} (hq : q ∈ K) :
    (t, q) ∈ path u ι p ↔ (t, q) ∈ path w ι p := by
  have key : ∀ c : ℝ → M, c 0 = ι p → c t = q →
      (IsMIntegralCurveOn c u (uIcc 0 t) ↔ IsMIntegralCurveOn c w (uIcc 0 t)) := fun c h0 h1 => by
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht]
      exact H.isMIntegralCurveOn_change_iff hC hCs huw (h1 ▸ hq)
    · rw [uIcc_of_ge ht]
      exact H.isMIntegralCurveOn_change_iff_of_le hC hCs huw (by rw [h0, H.level.height_eq])
  exact ⟨fun ⟨c, hc, h0, h1⟩ => ⟨c, (key c h0 h1).1 hc, h0, h1⟩,
    fun ⟨c, hc, h0, h1⟩ => ⟨c, (key c h0 h1).2 hc, h0, h1⟩⟩

end Crossed

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
/-- The curves of two fields with both ends on a set agree when those of the opposite fields
do. -/
theorem isMIntegralCurveOn_iff_of_neg {c : ℝ → M} {a b : ℝ}
    (h : ∀ d : ℝ → M, ∀ a' b', d b' = c a → d a' = c b →
      (IsMIntegralCurveOn d (fun q => -u q) (Icc a' b') ↔
        IsMIntegralCurveOn d (fun q => -w q) (Icc a' b'))) :
    IsMIntegralCurveOn c u (Icc a b) ↔ IsMIntegralCurveOn c w (Icc a b) := by
  have key : ∀ {v v' : ∀ q : M, TangentSpace (𝓡∂ 3) q},
      (∀ d : ℝ → M, ∀ a' b', d b' = c a → d a' = c b →
        IsMIntegralCurveOn d (fun q => -v q) (Icc a' b') →
          IsMIntegralCurveOn d (fun q => -v' q) (Icc a' b')) →
      IsMIntegralCurveOn c v (Icc a b) → IsMIntegralCurveOn c v' (Icc a b) := fun {v v'} hv hc => by
    have h1 := IsHeightField.isMIntegralCurveOn_neg (hv (c ∘ (· * (-1))) (-b) (-a) (by simp)
      (by simp) (IsHeightField.isMIntegralCurveOn_neg hc))
    simp only [comp_def, neg_neg] at h1
    simpa using h1
  exact ⟨key fun d a' b' h1 h2 => (h d a' b' h1 h2).1, key fun d a' b' h1 h2 => (h d a' b' h1 h2).2⟩

end Sutured.Nice
