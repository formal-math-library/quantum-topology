/-
Families of operators in which an eigenvalue jumps at zero have no spectral flow.
-/
import Canon.Lemmas.SpectralFlow.Flow

/-!
# Jumping eigenvalues and the spectral flow

If a family of operators has a spectral flow, its eigenvalues near zero move continuously: every
parameter has a window around zero such that the number of eigenvalues in a part of the window,
between two numbers that are not eigenvalues, is constant for the parameters nearby.  So a family
in which an eigenvalue jumps away from zero has no spectral flow.  A jump over a whole window, from
one side of zero to the other, does no harm, and it is not counted.

## Main results

* `Checks.SpectralJumps.exists_window`: eigenvalues near zero move continuously.
* `Checks.SpectralJumps.not_isSpectralFlow_jump`: a family in which the eigenvalue `0` jumps away.
* `Checks.SpectralJumps.isSpectralFlow_jump_over_iff`: a jump over a window is not counted.
-/

open Module Filter Topology SpectralFlow

namespace Checks.SpectralJumps

section Family

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  {D : ℝ → (V →ₗ.[𝕜] V)} {α β t : ℝ} {n : ℤ}

/-- Before the final parameter the eigenvalues near zero move continuously. -/
theorem exists_window_right (h : IsSpectralFlow D α β n) :
    ∃ δ > 0, ∀ x ∈ Set.Icc (-δ) δ, ∀ y ∈ Set.Icc (-δ) δ, eigenspace (D β) x = ⊥ →
      eigenspace (D β) y = ⊥ → ∀ᶠ s in 𝓝[Set.Icc α β] β,
        eigenCount (D s) (Set.Icc x y) = eigenCount (D β) (Set.Icc x y) := by
  obtain rfl | hlt := h.left_le.eq_or_lt
  · exact ⟨1, one_pos, fun x _ y _ _ _ => by simp⟩
  · obtain ⟨a, σ, -, hσ, ha⟩ := h.exists_isGapLevel_right hlt
    refine ⟨a, ha.1, fun x hx y hy h1 h2 => ?_⟩
    refine (((ha.2 β ⟨hσ.le, le_rfl⟩).2.2.2 x hx y hy h1 h2)).filter_mono ?_
    exact nhdsWithin_le_iff.2 (mem_nhdsWithin.2 ⟨Set.Ioi σ, isOpen_Ioi, hσ,
      fun s hs => ⟨le_of_lt hs.1, hs.2.2⟩⟩)

/-- **The eigenvalues near zero of a family with a spectral flow move continuously.** -/
theorem exists_window (h : IsSpectralFlow D α β n) (ht : t ∈ Set.Icc α β) :
    ∃ δ > 0, ∀ x ∈ Set.Icc (-δ) δ, ∀ y ∈ Set.Icc (-δ) δ, eigenspace (D t) x = ⊥ →
      eigenspace (D t) y = ⊥ → ∀ᶠ s in 𝓝[Set.Icc α β] t,
        eigenCount (D s) (Set.Icc x y) = eigenCount (D t) (Set.Icc x y) := by
  obtain ⟨n₁, n₂, h₁, h₂, -⟩ := h.split ht.1 ht.2
  obtain ⟨a, ha, H₁⟩ := exists_window_right h₁
  obtain ⟨b, hb, H₂⟩ := exists_window_right h₂.neg
  have hsub {c : ℝ} (hc : min a b ≤ c) : Set.Icc (-min a b) (min a b) ⊆ Set.Icc (-c) c :=
    Set.Icc_subset_Icc (neg_le_neg hc) hc
  refine ⟨min a b, lt_min ha hb, fun x hx y hy h1 h2 => ?_⟩
  rw [← Set.Icc_union_Icc_eq_Icc ht.1 ht.2, nhdsWithin_union, eventually_sup]
  refine ⟨H₁ x (hsub (min_le_left _ _) hx) y (hsub (min_le_left _ _) hy) h1 h2, ?_⟩
  have key := H₂ x (hsub (min_le_right _ _) hx) y (hsub (min_le_right _ _) hy)
    (by rwa [neg_neg]) (by rwa [neg_neg])
  have htend : Tendsto (fun s : ℝ => -s) (𝓝[Set.Icc t β] t) (𝓝[Set.Icc (-β) (-t)] (-t)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun s hs => ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩)
  exact (htend.eventually key).mono fun s hs => by simpa using hs

end Family

/-- Multiplication on the real line by `0` before the time `1` and by `2` from then on: the
eigenvalue jumps away from zero, and the family has no spectral flow. -/
theorem not_isSpectralFlow_jump (n : ℤ) : ¬ IsSpectralFlow
    (fun t : ℝ => ((if t < 1 then (0 : ℝ) else 2) • (1 : End ℝ ℝ)).toPMap ⊤) 0 2 n := by
  intro h
  obtain ⟨δ, hδ, H⟩ := exists_window h (t := 1) ⟨zero_le_one, one_le_two⟩
  have h0 : 0 < min δ 1 := lt_min hδ one_pos
  have h1 : min δ 1 ≤ 1 := min_le_right _ _
  have h2 : min δ 1 ≤ δ := min_le_left _ _
  have key := H (-min δ 1) ⟨by linarith, by linarith⟩ (min δ 1) ⟨by linarith, h2⟩
    ((eigenspace_scalar_eq_bot_iff _ _).2 (by norm_num; linarith))
    ((eigenspace_scalar_eq_bot_iff _ _).2 (by norm_num; linarith))
  have : (𝓝[Set.Ioo (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ioo_neBot one_pos
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc 0 2 := fun s hs => ⟨hs.1.le, by linarith [hs.2]⟩
  obtain ⟨s, hs, hs1⟩ :=
    ((key.filter_mono (nhdsWithin_mono 1 hsub)).and eventually_mem_nhdsWithin).exists
  have hmem : (0 : ℝ) ∈ Set.Icc (-min δ 1) (min δ 1) := ⟨by linarith, h0.le⟩
  have hnot : (2 : ℝ) ∉ Set.Icc (-min δ 1) (min δ 1) := fun h => by linarith [h.2]
  rw [eigenCount_scalar, eigenCount_scalar, if_pos hs1.2, if_neg (lt_irrefl _),
    Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot] at hs
  exact one_ne_zero hs

/-- Multiplication on the real line by `-2` before the time `1` and by `2` from then on: the
eigenvalue passes from one side of zero to the other, over the window `[-1, 1]`, and is not
counted. -/
theorem isSpectralFlow_jump_over_iff (n : ℤ) : IsSpectralFlow
    (fun t : ℝ => ((if t < 1 then (-2 : ℝ) else 2) • (1 : End ℝ ℝ)).toPMap ⊤) 0 2 n ↔ n = 0 := by
  have hnot (t : ℝ) {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
      (if t < 1 then (-2 : ℝ) else 2) ∉ Set.Icc x y := fun h => by
    split_ifs at h
    · linarith [h.1, hx.1]
    · linarith [h.2, hy.2]
  have hcount (t : ℝ) {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
      eigenCount (((if t < 1 then (-2 : ℝ) else 2) • (1 : End ℝ ℝ)).toPMap ⊤)
        (Set.Icc x y) = 0 := by
    rw [eigenCount_scalar, Set.indicator_of_notMem (hnot t hx hy)]
  have hgap : IsGapLevel
      (fun t : ℝ => ((if t < 1 then (-2 : ℝ) else 2) • (1 : End ℝ ℝ)).toPMap ⊤) 0 2 1 :=
    ⟨one_pos, fun t _ => ⟨(eigenspace_scalar_eq_bot_iff _ _).2 (by split_ifs <;> norm_num),
      (eigenspace_scalar_eq_bot_iff _ _).2 (by split_ifs <;> norm_num), inferInstance,
      fun x hx y hy _ _ => .of_forall fun s => (hcount s hx hy).trans (hcount t hx hy).symm⟩⟩
  have h0 := hgap.isSpectralFlow zero_le_two
  rw [hcount _ ⟨by norm_num, zero_le_one⟩ ⟨by norm_num, le_rfl⟩,
    hcount _ ⟨by norm_num, zero_le_one⟩ ⟨by norm_num, le_rfl⟩, sub_self] at h0
  exact ⟨fun h => h.unique h0, fun h => h ▸ h0⟩

end Checks.SpectralJumps
