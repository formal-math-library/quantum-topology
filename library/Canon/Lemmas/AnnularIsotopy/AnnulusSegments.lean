/-
Short segments between points of a curve in the annulus.
-/
import Canon.Lemmas.AnnularIsotopy.AnnulusMarks
import Canon.Lemmas.AnnularIsotopy.InscribedPolygon

/-!
# Short segments in the annulus

The annulus is convex near its inner points and near its marked points.  So the short segments
between points of a curve that meets the boundary in marked points only stay in the annulus and
meet its boundary in marked end points only.

## Main results

* `ComparisonTheorems.AnnularIsotopy.exists_ball_annulus`: the annulus near a point.
* `ComparisonTheorems.AnnularIsotopy.exists_forall_segment_annulus`: the segments along a moving curve.
-/

open Set Filter Topology Metric Complex PlanarAlgebra

namespace ComparisonTheorems.AnnularIsotopy

variable {j k : ℕ}

/-- The marked points lie on the boundary of the annulus. -/
theorem annulusMarks_subset_frontier : annulusMarks j k ⊆ frontier (annulus j k) := by
  intro z hz
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [mem_frontier_annulus]
  rcases mem_annulusMarks.1 hz with ⟨⟨i, h1, h2, h3⟩, h⟩ | ⟨⟨i, h1, h2, h3⟩, h⟩
  · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ j := by exact_mod_cast h2
    refine Or.inr ⟨⟨by linarith, by linarith⟩, ?_, by tauto⟩
    rcases h with h | h <;> rw [h] <;> norm_num
  · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ k := by exact_mod_cast h2
    refine Or.inl ⟨⟨by nlinarith, by nlinarith⟩, ?_, by tauto⟩
    rcases h with h | h <;> rw [h] <;> constructor <;> linarith

/-- The marked points lie in the annulus. -/
theorem annulusMarks_subset : annulusMarks j k ⊆ annulus j k :=
  annulusMarks_subset_frontier.trans (isClosed_annulus j k).frontier_subset

/-- There are finitely many marked points. -/
theorem finite_annulusMarks (j k : ℕ) : (annulusMarks j k).Finite :=
  (finite_range _).union (finite_range _)

/-- Near an inner point and near a marked point the annulus is convex, and short segments between
its points meet the boundary in end points only. -/
theorem exists_ball_annulus {p : ℂ} (hp : p ∈ annulus j k)
    (hp' : p ∈ frontier (annulus j k) → p ∈ annulusMarks j k) :
    ∃ r > 0, Convex ℝ (annulus j k ∩ ball p r) ∧ (interior (annulus j k ∩ ball p r)).Nonempty ∧
      ∀ z ∈ annulus j k ∩ ball p r, ∀ w ∈ annulus j k ∩ ball p r, ∀ x ∈ segment ℝ z w,
        x ∈ frontier (annulus j k) → x = z ∨ x = w ∨
          (z ∈ frontier (annulus j k) ∧ w ∈ frontier (annulus j k)) := by
  by_cases hpf : p ∈ frontier (annulus j k)
  · obtain ⟨L, hL, hA⟩ := eventually_mem_annulus_iff (hp' hpf)
    obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1 hA
    have e : annulus j k ∩ ball p r = {q | L p ≤ L q} ∩ ball p r := by
      ext q
      exact and_congr_left fun hq => hrA hq
    have hconv : Convex ℝ ({q | L p ≤ L q} ∩ ball p r) :=
      ((convex_Ici (L p)).is_linear_preimage (L : ℂ →ₗ[ℝ] ℝ).isLinear).inter (convex_ball p r)
    have hopen : IsOpen ({q | L p < L q} ∩ ball p r) :=
      (isOpen_Ioi.preimage L.continuous).inter isOpen_ball
    have hint : {q | L p < L q} ∩ ball p r ⊆ interior (annulus j k ∩ ball p r) :=
      interior_maximal (by
        rw [e]
        exact inter_subset_inter_left _ fun q (hq : L p < L q) => hq.le) hopen
    obtain ⟨v, hv, hv1⟩ : ∃ v : ℂ, L v = 1 ∧ ‖v‖ = 1 := by
      rcases hL with rfl | rfl
      · exact ⟨I, by simp, by simp⟩
      · exact ⟨-I, by simp, by simp⟩
    refine ⟨r, hr, by rw [e]; exact hconv, ⟨p + (r / 2) • v, hint ⟨?_, ?_⟩⟩, ?_⟩
    · show L p < L (p + (r / 2) • v)
      rw [map_add, map_smul, hv, smul_eq_mul, mul_one]
      linarith
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv1, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    · intro z hz w hw x hx hxf
      have hfr : ∀ q ∈ annulus j k ∩ ball p r, L q = L p → q ∈ frontier (annulus j k) := by
        intro q hq hqL
        refine ⟨subset_closure hq.1, fun hqi => ?_⟩
        have h1 : Tendsto (fun s : ℝ => q - s • v) (𝓝[>] 0) (𝓝 q) := by
          have h2 : Continuous fun s : ℝ => q - s • v := by fun_prop
          have h3 := h2.tendsto 0
          rw [zero_smul, sub_zero] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        have h4 := h1.eventually (Filter.inter_mem (mem_interior_iff_mem_nhds.1 hqi)
          (isOpen_ball.mem_nhds hq.2))
        obtain ⟨s, hs, hs0⟩ := (h4.and self_mem_nhdsWithin).exists
        have h5 : L p ≤ L (q - s • v) := (e.subset hs).1
        rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, hqL] at h5
        have h6 : 0 < s := hs0
        linarith
      have hz' : L p ≤ L z := (e.subset hz).1
      have hw' : L p ≤ L w := (e.subset hw).1
      have hxb : x ∈ ball p r := (convex_ball p r).segment_subset hz.2 hw.2 hx
      have hx' : L x ≤ L p := by
        by_contra h
        exact hxf.2 (interior_mono inter_subset_left (hint ⟨not_le.1 h, hxb⟩))
      have hxL := apply_mem_uIcc_of_mem_segment L hx
      rcases hz'.eq_or_lt with h1 | h1 <;> rcases hw'.eq_or_lt with h2 | h2
      · exact Or.inr (Or.inr ⟨hfr z hz h1.symm, hfr w hw h2.symm⟩)
      · rw [← h1, uIcc_of_le hw'] at hxL
        exact Or.inl (eq_left_of_mem_segment L hx (by rw [← h1]; exact h2.ne)
          (by rw [← h1]; exact le_antisymm hx' hxL.1))
      · rw [← h2, uIcc_of_ge hz'] at hxL
        exact Or.inr (Or.inl (eq_left_of_mem_segment L (segment_symm ℝ z w ▸ hx)
          (by rw [← h2]; exact h1.ne) (by rw [← h2]; exact le_antisymm hx' hxL.1)))
      · have h3 := (lt_min h1 h2).trans_le hxL.1
        exact absurd hx' h3.not_ge
  · have hpi : p ∈ interior (annulus j k) := by
      rw [(isClosed_annulus j k).frontier_eq] at hpf
      by_contra h
      exact hpf ⟨hp, h⟩
    obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hpi)
    have e : annulus j k ∩ ball p r = ball p r :=
      inter_eq_right.2 (hrA.trans interior_subset)
    refine ⟨r, hr, by rw [e]; exact convex_ball p r, ?_, ?_⟩
    · rw [e, isOpen_ball.interior_eq]
      exact ⟨p, mem_ball_self hr⟩
    · intro z hz w hw x hx hxf
      have h1 := hrA ((convex_ball p r).segment_subset hz.2 hw.2 hx)
      exact absurd h1 hxf.2

/-- The short segments between points of a curve that moves in the annulus and meets its boundary in
marked points only stay in the annulus and meet its boundary in end points only. -/
theorem exists_forall_segment_annulus {J K : Type*} [TopologicalSpace J] [TopologicalSpace K]
    [CompactSpace J] [CompactSpace K] {h : J → K → ℂ} (hh : Continuous (Function.uncurry h))
    (hA : ∀ t p, h t p ∈ annulus j k)
    (hf : ∀ t p, h t p ∈ frontier (annulus j k) → h t p ∈ annulusMarks j k) :
    ∃ ρ > 0, ∀ t p q, dist (h t q) (h t p) < ρ → ∀ x ∈ segment ℝ (h t p) (h t q),
      x ∈ annulus j k ∧ (x ∈ frontier (annulus j k) → x = h t p ∨ x = h t q) := by
  have hQ : IsCompact (range (Function.uncurry h)) := isCompact_range hh
  have hloc : ∀ z ∈ range (Function.uncurry h), ∃ r > 0, ∀ z' ∈ annulus j k ∩ ball z r,
      ∀ w ∈ annulus j k ∩ ball z r,
      (z' ∈ frontier (annulus j k) → z' ∈ annulusMarks j k) →
      (w ∈ frontier (annulus j k) → w ∈ annulusMarks j k) → ∀ x ∈ segment ℝ z' w,
        x ∈ annulus j k ∧ (x ∈ frontier (annulus j k) → x = z' ∨ x = w) := by
    rintro _ ⟨⟨t, p⟩, rfl⟩
    obtain ⟨r, hr, hc, -, h1⟩ := exists_ball_annulus (hA t p) (hf t p)
    have h2 : ((annulusMarks j k) \ {h t p})ᶜ ∈ 𝓝 (h t p) :=
      ((finite_annulusMarks j k).sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
    obtain ⟨r', hr', h3⟩ := Metric.mem_nhds_iff.1 h2
    have h4 : ∀ z ∈ annulusMarks j k, z ∈ ball (h t p) r' → z = h t p := fun z hz hzb => by
      by_contra hne
      exact h3 hzb ⟨hz, hne⟩
    refine ⟨min r r', lt_min hr hr', fun z hz w hw hzf hwf x hx => ?_⟩
    have hz' : z ∈ annulus j k ∩ ball (h t p) r :=
      ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩
    have hw' : w ∈ annulus j k ∩ ball (h t p) r :=
      ⟨hw.1, ball_subset_ball (min_le_left _ _) hw.2⟩
    refine ⟨(hc.segment_subset hz' hw' hx).1, fun hxf => ?_⟩
    rcases h1 z hz' w hw' x hx hxf with h5 | h5 | ⟨h5, h6⟩
    · exact Or.inl h5
    · exact Or.inr h5
    · have e1 := h4 z (hzf h5) (ball_subset_ball (min_le_right _ _) hz.2)
      have e2 := h4 w (hwf h6) (ball_subset_ball (min_le_right _ _) hw.2)
      rw [e1, e2, segment_same] at hx
      exact Or.inl (hx.trans e1.symm)
  choose! r hr hr' using hloc
  obtain ⟨ρ, hρ, hρ'⟩ := lebesgue_number_lemma_of_metric hQ
    (c := fun z : range (Function.uncurry h) => ball (z : ℂ) (r z)) (fun _ => isOpen_ball)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr z hz)⟩
  refine ⟨ρ, hρ, fun t p q hpq x hx => ?_⟩
  obtain ⟨z, hz⟩ := hρ' (h t p) ⟨(t, p), rfl⟩
  exact hr' z z.2 (h t p) ⟨hA t p, hz (mem_ball_self hρ)⟩ (h t q) ⟨hA t q, hz hpq⟩ (hf t p) (hf t q)
    x hx

end ComparisonTheorems.AnnularIsotopy
