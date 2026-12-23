/-
The spectral flow is the flow across a level just below zero.
-/
import Canon.Lemmas.SpectralFlow.CompactResolvent.Invariance

/-!
# Crossings of a level just below zero

An eigenvalue zero at an end of the path counts as non-negative.  So the spectral flow of a path
`T` of self-adjoint operators with compact resolvent is that of the path `T + δ`, for every
positive `δ` so small that `T + δ'` has no kernel at the ends for `0 < δ' ≤ δ`.

## Main results

* `Checks.CrossingSum.add_smul`: the operators `T + δ` have compact resolvent.
* `Checks.CrossingSum.isSpectralFlow_of_add_smul`: the two flows agree.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace Checks.CrossingSum

open SpectralFlow SpectralFlow.CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j S : X →L[ℝ] 𝓗}

/-- A shifted operator has compact resolvent. -/
theorem add_smul (h : CompactResolvent j S) (δ : ℝ) : CompactResolvent j (S + δ • j) :=
  h.add (h.isCompactOperator.smul δ) fun a b => by
    rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right]

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The eigenvalues of the shifted operator are the shifted eigenvalues. -/
theorem eigenspace_add_smul (hj : Function.Injective j) (δ μ : ℝ) :
    eigenspace (toPMap j (S + δ • j)) μ = eigenspace (toPMap j S) (μ - δ) := by
  rw [eigenspace_toPMap hj, eigenspace_toPMap hj]
  congr 2
  ext v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    _root_.add_apply, _root_.smul_apply, sub_smul]
  abel

/-- A small positive shift does not change the number of eigenvalues in `[0, c]` if `c` is no
eigenvalue. -/
theorem eventually_eigenCount_add_smul (h : CompactResolvent j S) {c : ℝ}
    (hc : Function.Injective (S - c • j)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), eigenCount (toPMap j (S + δ • j)) (Icc 0 c) =
      eigenCount (toPMap j S) (Icc 0 c) := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ μ ∈ {μ : ℝ | μ ∈ Icc (-1) c ∧ ¬ Function.Injective (S - μ • j)},
        ¬ (-δ ≤ μ ∧ μ < 0) ∧ ¬ (c - δ < μ ∧ μ ≤ c) := by
    refine (h.finite_eigenvalues (-1) c).eventually_all.2 fun μ hμ => ?_
    have hμc : μ ≠ c := fun h0 => hμ.2 (h0 ▸ hc)
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), μ < 0 → δ < -μ := by
      rcases lt_or_ge μ 0 with h0 | h0
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (neg_pos.2 h0))] with δ hδ _ using hδ
      · exact Eventually.of_forall fun δ h => absurd h (not_lt.2 h0)
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < |c - μ| :=
      nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 hμc.symm)))
    filter_upwards [h1, h2] with δ h3 h4
    refine ⟨fun h5 => by linarith [h3 h5.2], fun h5 => ?_⟩
    rw [abs_of_nonneg (by linarith [h5.2])] at h4
    linarith [h5.1]
  filter_upwards [hev, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))]
    with δ hδ hδ0 hδ1
  replace hδ0 : 0 < δ := hδ0
  replace hδ1 : δ < 1 := hδ1
  have hbot : ∀ μ ∈ Icc (-1) c, ((-δ ≤ μ ∧ μ < 0) ∨ (c - δ < μ ∧ μ ≤ c)) →
      eigenspace (toPMap j S) μ = ⊥ := fun μ hμ h0 => by
    rw [eigenspace_toPMap_eq_bot_iff h.injective]
    by_contra hinj
    have h1 := hδ μ ⟨hμ, hinj⟩
    tauto
  refine congrArg (fun W : Submodule ℝ 𝓗 => finrank ℝ W) (le_antisymm ?_ ?_)
  · refine iSup₂_le fun μ hμ => ?_
    rw [eigenspace_add_smul h.injective]
    rcases lt_or_ge (μ - δ) 0 with h0 | h0
    · rw [hbot _ ⟨by linarith [hμ.1], by linarith [hμ.2]⟩ (Or.inl ⟨by linarith [hμ.1], h0⟩)]
      exact bot_le
    · exact eigenspace_le_spectralSubspace _ ⟨h0, by linarith [hμ.2]⟩
  · refine iSup₂_le fun μ hμ => ?_
    rcases lt_or_ge (c - δ) μ with h0 | h0
    · rw [hbot _ ⟨by linarith [hμ.1], hμ.2⟩ (Or.inr ⟨h0, hμ.2⟩)]
      exact bot_le
    · have h1 : eigenspace (toPMap j S) μ = eigenspace (toPMap j (S + δ • j)) (μ + δ) := by
        rw [eigenspace_add_smul h.injective, add_sub_cancel_right]
      rw [h1]
      exact eigenspace_le_spectralSubspace _ ⟨by linarith [hμ.1], by linarith⟩

variable {T : ℝ → X →L[ℝ] 𝓗} {a b : ℝ}

/-- For small positive `δ` the paths `T` and `T + δ` have the same spectral flow. -/
theorem exists_eventually_isSpectralFlow (hab : a ≤ b) (hcont : ContinuousOn T (Icc a b))
    (hreg : ∀ t ∈ Icc a b, CompactResolvent j (T t)) :
    ∃ n, IsSpectralFlow (fun t => toPMap j (T t)) a b n ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsSpectralFlow (fun t => toPMap j (T t + δ • j)) a b n := by
  obtain ⟨k, t, c, h0, hk, htI, hstep⟩ := exists_partition hab hcont hreg
  have hsub : ∀ i : ℕ, Icc (t i) (t (i + 1)) ⊆ Icc a b := fun i =>
    Icc_subset_Icc (htI i).1 (htI (i + 1)).2
  refine ⟨_, ⟨k, t, c, h0, hk, fun i _ => ⟨(hstep i).1, isGapLevel (hstep i).2.1
    (hcont.mono (hsub i)) (fun s hs => hreg s (hsub i hs)) (hstep i).2.2⟩, rfl⟩, ?_⟩
  have hgap : ∀ i : ℕ, ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (t i) (t (i + 1)),
      Function.Injective (T s + δ • j - c i • j) ∧
        Function.Injective (T s + δ • j - (-c i) • j) := fun i => by
    have htube := isCompact_Icc.eventually_forall_of_forall_eventually
      (K := Icc (t i) (t (i + 1)))
      (P := fun (δ : ℝ) s => s ∈ Icc a b → Function.Injective (T s + δ • j - c i • j) ∧
        Function.Injective (T s + δ • j - (-c i) • j)) (x₀ := 0) fun s hs => by
          have hlim : Tendsto (fun p : ℝ × ℝ => T p.2 + p.1 • j)
              (𝓝[univ ×ˢ Icc a b] ((0 : ℝ), s)) (𝓝 (T s)) := by
            have h1 : Tendsto (fun p : ℝ × ℝ => T p.2) (𝓝[univ ×ˢ Icc a b] ((0 : ℝ), s))
                (𝓝 (T s)) :=
              (hcont s (hsub i hs)).tendsto.comp (tendsto_nhdsWithin_iff.2
                ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds,
                  eventually_mem_nhdsWithin.mono fun p hp => hp.2⟩)
            have h2 : Tendsto (fun p : ℝ × ℝ => p.1 • j) (𝓝[univ ×ˢ Icc a b] ((0 : ℝ), s))
                (𝓝 ((0 : ℝ) • j)) :=
              ((continuous_fst.smul continuous_const).tendsto ((0 : ℝ), s)).mono_left
                nhdsWithin_le_nhds
            simpa using h1.add h2
          have h3 := ((hreg s (hsub i hs)).eventually_injective hlim ((hstep i).2.2 s hs).1).and
            ((hreg s (hsub i hs)).eventually_injective hlim ((hstep i).2.2 s hs).2)
          filter_upwards [eventually_nhdsWithin_iff.1 h3] with p hp hpI using hp ⟨mem_univ _, hpI⟩
    filter_upwards [nhdsWithin_le_nhds htube] with δ hδ s hs using hδ s hs (hsub i hs)
  have hnode : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range k,
      eigenCount (toPMap j (T (t (i + 1)) + δ • j)) (Icc 0 (c i)) =
          eigenCount (toPMap j (T (t (i + 1)))) (Icc 0 (c i)) ∧
        eigenCount (toPMap j (T (t i) + δ • j)) (Icc 0 (c i)) =
          eigenCount (toPMap j (T (t i))) (Icc 0 (c i)) :=
    (eventually_all_finset _).2 fun i _ =>
      (eventually_eigenCount_add_smul (hreg _ (htI (i + 1)))
        ((hstep i).2.2 _ ⟨(hstep i).1, le_rfl⟩).1).and
      (eventually_eigenCount_add_smul (hreg _ (htI i)) ((hstep i).2.2 _ ⟨le_rfl, (hstep i).1⟩).1)
  filter_upwards [hnode, (eventually_all_finset (Finset.range k)).2 fun i _ => hgap i]
    with δ hn hg
  refine ⟨k, t, c, h0, hk, fun i hi => ⟨(hstep i).1, isGapLevel (hstep i).2.1
    ((hcont.mono (hsub i)).add continuousOn_const) (fun s hs => add_smul (hreg s (hsub i hs)) δ)
    (hg i (Finset.mem_range.2 hi))⟩, Finset.sum_congr rfl fun i hi => ?_⟩
  rw [(hn i hi).1, (hn i hi).2]

/-- **The flow across a level just below zero.**  If `T + δ` has no kernel at the ends for
`0 < δ ≤ ε`, the spectral flow of `T` is that of `T + ε`. -/
theorem isSpectralFlow_of_add_smul (hab : a ≤ b) (hcont : ContinuousOn T (Icc a b))
    (hreg : ∀ t ∈ Icc a b, CompactResolvent j (T t)) {ε : ℝ} (hε : 0 < ε)
    (ha : ∀ δ ∈ Ioc 0 ε, Function.Injective (T a + δ • j))
    (hb : ∀ δ ∈ Ioc 0 ε, Function.Injective (T b + δ • j)) {n : ℤ}
    (h : IsSpectralFlow (fun t => toPMap j (T t + ε • j)) a b n) :
    IsSpectralFlow (fun t => toPMap j (T t)) a b n := by
  obtain ⟨m, hm, hev⟩ := exists_eventually_isSpectralFlow hab hcont hreg
  obtain ⟨δ, hδ, hδI⟩ := (hev.and (Ioc_mem_nhdsGT hε)).exists
  have hzero : ∀ t ∈ ({a, b} : Set ℝ), ∀ u ∈ Icc δ ε,
      eigenCount (toPMap j (T t + u • j)) {0} = 0 := fun t ht u hu => by
    have htI : t ∈ Icc a b := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, hab⟩
      · exact ⟨hab, le_rfl⟩
    have hinj : Function.Injective (T t + u • j) := by
      rcases ht with rfl | rfl
      · exact ha u ⟨hδI.1.trans_le hu.1, hu.2⟩
      · exact hb u ⟨hδI.1.trans_le hu.1, hu.2⟩
    rw [eigenCount, ← Icc_self, spectralSubspace_Icc_self,
      (eigenspace_toPMap_eq_bot_iff (hreg t htI).injective).2 (by simpa using hinj), finrank_bot]
  have h1 := isSpectralFlow_of_homotopy (G := fun u t => T t + u • j)
    (D := fun u t => toPMap j (T t + u • j)) hab LinearMap.id Function.injective_id
    (fun u _ t _ μ => (Submodule.map_id _).symm) (fun u _ t ht => add_smul (hreg t ht) u)
    ((hcont.comp continuousOn_snd fun p hp => hp.2).add
      ((continuous_fst.smul continuous_const).continuousOn))
    (fun u hu t ht => (hzero t ht u hu).trans (hzero t ht δ ⟨le_rfl, hδI.2⟩).symm)
    (u := δ) (u' := ε) ⟨le_rfl, hδI.2⟩ ⟨hδI.2, le_rfl⟩ hδ
  rw [h.unique h1]
  exact hm

end Checks.CrossingSum
