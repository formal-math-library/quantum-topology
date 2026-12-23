import Canon.Lemmas.Analysis.TrajectoryFlow

/-!
# Trajectories in a compact set exist for all times

Let a smooth field on an open set have short trajectories in a subset from each of its points.  If
the trajectories from a point stay in a compact part of the subset up to some time, then there is a
trajectory in the subset up to this time.

## Main results

* `SmoothFlow.exists_isTrajectory_of_isCompact`
-/

open Set Filter Topology DiracSystem
open scoped ContDiff

noncomputable section

namespace SmoothFlow

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {X : A → A}
  {K M O : Set A} {T : ℝ} {x : A}

/-- **Trajectories that stay in a compact set exist.** -/
theorem exists_isTrajectory_of_isCompact (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (hMO : M ⊆ O)
    (hM : ∀ y ∈ M, ∃ ε > 0, ∃ γ : ℝ → A, γ 0 = y ∧ IsTrajectory O X ε γ ∧ ∀ t ∈ Icc 0 ε, γ t ∈ M)
    (hx : x ∈ M) (hT : 0 < T) (hK : IsCompact K) (hKM : K ⊆ M)
    (hxK : ∀ τ ≤ T, ∀ γ : ℝ → A, γ 0 = x →
      (∀ t ∈ Ico 0 τ, γ t ∈ M ∧ HasDerivAt γ (X (γ t)) t) → ∀ t ∈ Ico 0 τ, γ t ∈ K) :
    ∃ γ : ℝ → A, γ 0 = x ∧ IsTrajectory O X T γ ∧ ∀ t ∈ Icc 0 T, γ t ∈ K := by
  obtain ⟨χ, hχ, hc, hs, -, W, hW, hKW, h1⟩ := exists_cutoff hK hO (hKM.trans hMO)
  have hv : ContDiff ℝ ∞ fun x => χ x • X x := contDiff_smul_of_contDiffOn hO hχ hs hX
  obtain ⟨Θ, -, h0, hd, -⟩ := exists_contDiff_flow hv hc.smul_right
  have hWO : W ⊆ O := fun y hy => hs (subset_tsupport _ (by
    rw [Function.mem_support, h1 y hy]
    exact one_ne_zero))
  have hdW : ∀ t, Θ t x ∈ W → HasDerivAt (fun t => Θ t x) (X (Θ t x)) t := fun t ht =>
    (hd t x).congr_deriv (by rw [h1 _ ht, one_smul])
  have hΘ : Continuous fun t => Θ t x :=
    continuous_iff_continuousAt.2 fun t => (hd t x).continuousAt
  have hxK' : x ∈ K := by
    obtain ⟨ε, hε, γ, hγ0, hγ, hγM⟩ := hM x hx
    have hτ : 0 < min ε T := lt_min hε hT
    have h := hxK (min ε T) (min_le_right _ _) γ hγ0 (fun t ht => ?_) 0 ⟨le_rfl, hτ⟩
    · exact hγ0 ▸ h
    · have ht' : t ∈ Icc 0 ε := ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
      exact ⟨hγM t ht', (hγ t (Icc_subset_uIcc ht')).2⟩
  have key : Icc 0 T ⊆ {t | ∀ c ∈ Icc (0 : ℝ) 1, Θ (c * t) x ∈ K} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt (IsClosed.inter ?_ isClosed_Icc) (fun c _ => ?_)
      fun t ht y hy => ?_
    · simp only [ofPred_forall]
      exact isClosed_biInter fun c _ => hK.isClosed.preimage (hΘ.comp' (continuous_const_mul c))
    · rwa [mul_zero, h0]
    · have htK : ∀ r ∈ Icc 0 t, Θ r x ∈ K := fun r hr => by
        obtain ⟨c, hc, rfl⟩ := mem_uIcc_zero_iff.1 (Icc_subset_uIcc hr)
        exact ht.1 c hc
      obtain ⟨ε, hε, γ, hγ0, hγ, hγM⟩ := hM _ (hKM (htK t ⟨ht.2.1, le_rfl⟩))
      have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ c ∈ Icc (0 : ℝ) 1, Θ (t + c * r) x ∈ W := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun c _ => ?_
        have hc : Continuous fun q : ℝ × ℝ => Θ (t + q.2 * q.1) x := hΘ.comp' (by fun_prop)
        refine hc.continuousAt.eventually_mem (hW.mem_nhds ?_)
        rw [mul_zero, add_zero]
        exact hKW (htK t ⟨ht.2.1, le_rfl⟩)
      have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (min ε (min (T - t) (y - t))) :=
        Ioo_mem_nhdsGT (lt_min hε (lt_min (sub_pos.2 ht.2.2) (sub_pos.2 hy)))
      obtain ⟨r, hrW, hr0, hr⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and hpos).exists
      obtain ⟨hrε, hrT, hry⟩ : r < ε ∧ r < T - t ∧ r < y - t := by simpa using hr
      have hr' : ∀ s ∈ Icc 0 r, Θ (t + s) x ∈ W := fun s hs => by
        obtain ⟨c, hc, rfl⟩ := mem_uIcc_zero_iff.1 (Icc_subset_uIcc hs)
        exact hrW c hc
      have heq : EqOn (fun s => Θ (t + s) x) γ (uIcc 0 r) := by
        refine IsTrajectory.eqOn hO hX (fun s hs => ?_)
          (hγ.mono (Icc_subset_uIcc ⟨hr0.le, hrε.le⟩)) ?_
        · have hs := hr' s (uIcc_of_le hr0.le ▸ hs)
          exact ⟨hWO hs, (hdW _ hs).comp_const_add t s⟩
        · simp only [add_zero, hγ0]
      have hall : ∀ s ∈ Ico 0 (t + r), Θ s x ∈ K := by
        refine hxK (t + r) (by linarith) (fun s => Θ s x) (h0 x) fun s hs => ?_
        rcases le_total s t with hst | hst
        · have h := htK s ⟨hs.1, hst⟩
          exact ⟨hKM h, hdW s (hKW h)⟩
        · have hs' : s - t ∈ Icc 0 r := ⟨sub_nonneg.2 hst, by linarith [hs.2]⟩
          have h := hr' _ hs'
          have h' := heq (Icc_subset_uIcc hs')
          simp only [add_sub_cancel] at h h'
          exact ⟨h' ▸ hγM _ ⟨hs'.1, hs'.2.trans hrε.le⟩, hdW s h⟩
      refine ⟨t + r / 2, fun c hc => hall _ ⟨?_, ?_⟩, by simp [hr0], by linarith⟩
      · exact mul_nonneg hc.1 (by linarith [ht.2.1])
      · nlinarith [hc.1, hc.2, ht.2.1]
  refine ⟨fun t => Θ t x, h0 x, fun t ht => ?_, fun t ht => ?_⟩
  · have h := key (uIcc_of_le hT.le ▸ ht) 1 ⟨zero_le_one, le_rfl⟩
    rw [one_mul] at h
    exact ⟨hMO (hKM h), hdW t (hKW h)⟩
  · simpa only [one_mul] using key ht 1 ⟨zero_le_one, le_rfl⟩

end SmoothFlow

end
