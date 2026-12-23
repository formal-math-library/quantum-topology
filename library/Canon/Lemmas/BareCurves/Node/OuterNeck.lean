/-
Lemmas only: curves near a curve with a node that have a neck.
-/
import Canon.Lemmas.BareCurves.Node.NeckChart
import Canon.Lemmas.BareCurves.Node.OuterPart

/-!
# Curves with a neck

If a curve near a curve with a node has a neck near the node, then it is clean, and it is the union
of the neck and the sheets.

## Main results

* `BareCurves.IsOuterPart.isClean`: the curve is clean.
* `BareCurves.IsOuterPart.mem_range_iff`: the image of the curve.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.IsOuterPart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {i : M → X} {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ}
  {κ : Fin n → ℂ → S} {J' : ℝ → EndoField E X} {t₀ t r : ℝ} {u : S → X} {v : BareMap (range i)}
  {e : S → v.carrier} {w : S → X} {ε : Fin n → ℂ} {m ρ : ℝ} {A V : Fin 3 → ℂ → ℂ}

variable [CompactSpace S] [T2Space S] (ho : IsOuterPart E φ U Ω κ r t v e w)
  (h : HasSheets J' i t₀ u φ U Ω κ) (hv : v.IsHolomorphic (fun _ => J' t)) (hr : 0 < r)
  (hr1 : r ≤ 1 / 16)
  (hn : HasNeck (fun y => φ t (v.toFun y)) (innerPart Ω κ e) (2 * r) (15 / 8) Ω ε
    (fun k a => e (κ k a)) m ρ A V)
include ho h hv hr hr1 hn

/-- **Curves with a neck are clean**, if they are so off the node. -/
theorem isClean (hw1 : InjOn w (offNode Ω κ (1 / 2)))
    (hw2 : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) w p))
    (hw3 : ∀ p ∈ offNode Ω κ 1, w p ∈ range i → p ∈ (𝓡∂ 2).boundary S) {V₁ V₂ : Set X}
    (hV : Disjoint V₁ V₂) (h1 : ∀ y ∉ e '' offNode Ω κ r, v.toFun y ∈ V₁)
    (h2 : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 1 / 2 → w (κ k a) ∈ V₁) (h3 : MapsTo w (offNode Ω κ 1) V₂) :
    IsClean E v := by
  have hrr : r < 15 / 8 := by linarith
  have hp := ho.isSheetedPart h hv hr (by linarith)
  have hin {y : v.carrier} (hy : y ∈ innerPart Ω κ e) {c : ℝ} (hc : 2 * r ≤ c)
      (hy1 : c < ‖φ t (v.toFun y) 0‖) :
      ∃ k, ∃ a ∈ Ω, φ t (v.toFun y) 0 = a ∧ κ k a ∈ offNode Ω κ c ∧ e (κ k a) = y := by
    obtain ⟨h4, k, h5⟩ := hp.exists_eq y hy (hc.trans_lt hy1)
    exact ⟨k, _, h4, rfl, h.apply_mem_offNode k h4 hy1, h5.symm⟩
  have hcase (y : v.carrier) : (y ∈ innerPart Ω κ e ∧ ‖φ t (v.toFun y) 0‖ ≤ 1) ∨
      ∃ p ∈ offNode Ω κ 1, e p = y := by
    by_cases hy : y ∈ innerPart Ω κ e
    · refine (le_or_gt ‖φ t (v.toFun y) 0‖ 1).imp (fun h4 => ⟨hy, h4⟩) fun h4 => ?_
      obtain ⟨k, a, -, -, h5, h6⟩ := hin hy (by linarith) h4
      exact ⟨_, h5, h6⟩
    · obtain ⟨p, hp', rfl⟩ := not_not.1 hy
      exact .inr ⟨p, compl_subset_offNode (by norm_num) hp', rfl⟩
  have h1r : offNode Ω κ 1 ⊆ offNode Ω κ r := offNode_subset (by linarith)
  have h12 : offNode Ω κ 1 ⊆ offNode Ω κ (1 / 2) := offNode_subset (by norm_num)
  have hA {y : v.carrier} (hy : y ∈ innerPart Ω κ e) {p : S} (hp' : p ∈ offNode Ω κ 1)
      (he : v.toFun y = v.toFun (e p)) : y = e p := by
    rw [ho.apply_eq p (h1r hp')] at he
    rcases le_or_gt ‖φ t (v.toFun y) 0‖ (1 / 2) with h4 | h4
    · refine absurd (h3 hp') (disjoint_left.1 hV (he ▸ ?_))
      by_cases h5 : y ∈ e '' offNode Ω κ r
      · obtain ⟨q, hq, rfl⟩ := h5
        obtain ⟨k, a, ha, har, ha1, rfl⟩ := (ho.mem_innerPart_iff hrr hq).1 hy
        rw [ho.apply_eq _ hq] at h4 ⊢
        exact h2 k a ha ((ho.apply_zero k a ha ha1).2 ▸ h4)
      · exact h1 y h5
    · obtain ⟨k, a, ha, -, h5, rfl⟩ := hin hy (by linarith) h4
      rw [ho.apply_eq _ (offNode_subset (by linarith) h5)] at he
      rw [hw1 h5 (h12 hp') he]
  refine ⟨hv.1, fun y y' hyy => ?_, fun y => ?_, fun y hy hyi => ?_⟩
  · rcases hcase y with hy | ⟨p, hp', rfl⟩
    · rcases hcase y' with hy' | ⟨p, hp', rfl⟩
      · exact hn.eq_of_eq y hy.1 y' hy'.1 hy.2 (by rw [hyy]) (by rw [hyy])
      · exact hA hy.1 hp' hyy
    · rcases hcase y' with hy' | ⟨q, hq, rfl⟩
      · exact (hA hy'.1 hp' hyy.symm).symm
      · rw [ho.apply_eq p (h1r hp'), ho.apply_eq q (h1r hq)] at hyy
        rw [hw1 (h12 hp') (h12 hq) hyy]
  · rcases hcase y with hy | ⟨p, hp', rfl⟩
    · exact injective_mfderiv_of_flat h (hv.1.mdifferentiable (by simp))
        (ho.mem_and_norm_lt_or_exists hrr hy.1).1 (hn.mvfderiv_eq_zero y hy.1 hy.2)
    · exact ho.injective_mfderiv_toFun (h.isOpen_off (by linarith))
        (hv.1.mdifferentiable (by simp)) (h1r hp') (hw2 p)
  · rw [← (𝓡∂ 2).compl_boundary] at hy
    rcases hcase y with hy' | ⟨p, hp', rfl⟩
    · exact hy (hn.mem_boundary y hy'.1 hy'.2 ((h.isFlatChart.mem_range_iff _
        (ho.mem_and_norm_lt_or_exists hrr hy'.1).1).1 hyi))
    · rw [ho.apply_eq p (h1r hp')] at hyi
      exact hy ((ho.mem_boundary_iff (h.isOpen_off (by linarith)) (h1r hp')).2 (hw3 p hp' hyi))

/-- **The image of a curve with a neck**: the neck, the sheets with their tails, and the surface off
the node. -/
theorem mem_range_iff {T x : Series × Series} {V' B : Series} {w' : S → X}
    (h1 : ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → w' p = w p)
    (h2 : ∀ k, ∀ a ∈ Ω, 1 / 2 ≤ ‖a‖ → ‖a‖ < 15 / 8 →
      φ t (w' (κ k a)) + cutTail (ε k) T a = φ t (w (κ k a)))
    (hx : ∀ s, ‖s‖ ≤ 1 → x.1.inner s = A 1 s ∧ x.2.inner s = A 2 s ∧ V'.inner s = V 1 s ∧
      B.inner s * V 1 s = V 2 s) (z : X) :
    z ∈ range v.toFun ↔ (∃ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) ∧ z = w' p) ∨
      (∃ k, ∃ a ∈ Ω, 1 / 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 7 / 4 ∧ (t, z) ∈ U ∧
        φ t z = φ t (w' (κ k a)) + cutTail (ε k) T a) ∨
      ∃ k, ∃ a ∈ Ω, |ρ| ≤ ‖a‖ ^ 2 ∧ ‖a‖ ≤ 3 / 4 ∧ (t, z) ∈ U ∧ ‖φ t z 0‖ < 1 ∧
        neckChart m x.1 x.2 V' B (φ t z) = ![a - ρ / a, ε k * (a + ρ / a), 0] := by
  have hrr : r < 15 / 8 := by linarith
  have hp := ho.isSheetedPart h hv hr (by linarith)
  -- the points of the neck in its coordinates
  have hnc {f : Fin 3 → ℂ} {k : Fin n} {b : ℂ} (hf0 : ‖f 0‖ ≤ 1)
      (hf : ∀ j, f j = A j (f 0) + ε k * V j (f 0) * b) :
      neckChart m x.1 x.2 V' B f = ![f 0 - m, ε k * b, 0] := by
    obtain ⟨h3, h4, h5, h6⟩ := hx _ hf0
    have h7 : f 1 - A 1 (f 0) = ε k * V 1 (f 0) * b := by rw [hf 1, add_sub_cancel_left]
    have h8 : f 2 - A 2 (f 0) = ε k * V 2 (f 0) * b := by rw [hf 2, add_sub_cancel_left]
    have h9 := hn.ne_zero _ hf0
    rw [neckChart, h3, h4, h5, h7, h8, ← h6]
    congr 2
    · field_simp
    · congr 1
      ring
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hy : y ∈ innerPart Ω κ e
    · have hU := (ho.mem_and_norm_lt_or_exists hrr hy).1
      rcases lt_or_ge ‖φ t (v.toFun y) 0‖ (1 / 2) with h3 | h3
      · obtain ⟨k, a, ha, haρ, h4, h5⟩ := hn.exists_eq y hy (by linarith)
        refine .inr (.inr ⟨k, a, ha, haρ, ?_, hU, by linarith, ?_⟩)
        · have h6 := norm_lt_of_neck hn.abs_le hn.abs_le' (c := 1 / 2) (by rw [← h4]; exact h3.le)
            haρ
          linarith
        · rw [hnc (by linarith) h5, h4]
          congr 1
          ring
      · obtain ⟨h4, k, h5⟩ := hp.exists_eq y hy (by linarith)
        have h6 := h.apply_mem_offNode k h4 (r := r) (by linarith)
        have h7 : v.toFun y = w (κ k (φ t (v.toFun y) 0)) :=
          (congrArg v.toFun h5).trans (ho.apply_eq _ h6)
        rcases le_or_gt ‖φ t (v.toFun y) 0‖ (7 / 4) with h8 | h8
        · refine .inr (.inl ⟨k, _, h4, h3, h8, hU, ?_⟩)
          rw [h2 k _ h4 h3 (by linarith), ← h7]
        · have h9 := h.apply_mem_offNode k h4 h8
          exact .inl ⟨_, h9, h7.trans (h1 _ h9).symm⟩
    · obtain ⟨p, hp', rfl⟩ := not_not.1 hy
      have h3 := compl_subset_offNode hrr hp'
      exact .inl ⟨p, compl_subset_offNode (by norm_num) hp', by
        rw [ho.apply_eq p h3, h1 p (compl_subset_offNode (by norm_num) hp')]⟩
  · rintro (⟨p, hp', rfl⟩ | ⟨k, a, ha, ha1, ha2, hz, h3⟩ | ⟨k, a, ha, ha1, ha2, hz, hz0, h3⟩)
    · exact ⟨e p, (ho.apply_eq p (offNode_subset (by linarith) hp')).trans (h1 p hp').symm⟩
    · have h4 := h.apply_mem_offNode k ha (r := r) (by linarith)
      rw [h2 k a ha ha1 (by linarith)] at h3
      exact ⟨e (κ k a), (ho.apply_eq _ h4).trans
        (h.isFlatChart.injOn t (ho.apply_zero k a ha (by linarith)).1 hz h3.symm)⟩
    · have h4 : φ t z 0 - m = a - ρ / a := congrFun h3 0
      have h5 : φ t z 0 = m + a - ρ / a := by linear_combination h4
      obtain ⟨y, hy, h6, h7⟩ := hn.exists_mem k a ha ha1 (by rw [← h5]; exact hz0.le)
      have h8 : ‖φ t (v.toFun y) 0‖ ≤ 1 := by rw [h6, ← h5]; exact hz0.le
      refine ⟨y, h.isFlatChart.injOn t (ho.mem_and_norm_lt_or_exists hrr hy).1 hz ?_⟩
      refine eq_of_neckChart_eq (m := m) (A := x.1) (C := x.2) (V := V') (B := B) ?_ ?_ ?_
      · rw [(hx _ h8).2.2.1]
        exact hn.ne_zero _ h8
      · rw [(hx _ hz0.le).2.2.1]
        exact hn.ne_zero _ hz0.le
      · rw [h3, hnc h8 h7, h6, ← h5, h4]

end BareCurves.IsOuterPart
