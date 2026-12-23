/-
Closed sets with smooth boundary are sublevel sets.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# An equation of a smooth boundary

A closed set that near each point of its boundary is one side of a smooth hypersurface is the set
`u ≤ 0` of one smooth function `u`, regular at its zeros: a partition of unity glues the local
equations, and at a point of the boundary the derivative of the sum is positive in every direction
in which one of them increases.

* `exists_contDiff_preimage_Iic_eq`
* `closure_interior_preimage_Iic`: such a set is the closure of its interior.
-/

open Set Filter
open scoped ContDiff Topology Manifold

/-- **A smooth boundary has an equation.** -/
theorem exists_contDiff_preimage_Iic_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsClosed U)
    (h : ∀ p ∈ frontier U, ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, z ∈ U ↔ g z ≤ 0) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ u ⁻¹' Iic 0 = U ∧ ∀ z, u z = 0 → fderiv ℝ u z ≠ 0 := by
  -- an equation near every point
  have hloc : ∀ p, ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      ∀ᶠ z in 𝓝 p, (z ∈ U ↔ g z ≤ 0) ∧ (g z = 0 → fderiv ℝ g z ≠ 0) := fun p => by
    by_cases hp : p ∈ frontier U
    · obtain ⟨g, hg, hgp, hgU⟩ := h p hp
      exact ⟨g, hg, hgU.and (((hg.continuous_fderiv (by simp)).continuousAt.eventually_ne hgp).mono
        fun z hz _ => hz)⟩
    · by_cases hpU : p ∈ U
      · refine ⟨fun _ => -1, contDiff_const, ?_⟩
        filter_upwards [mem_interior_iff_mem_nhds.1
          (by_contra fun h' => hp ⟨subset_closure hpU, h'⟩)] with z hz using ⟨by simp [hz], by simp⟩
      · refine ⟨fun _ => 1, contDiff_const, ?_⟩
        filter_upwards [hU.isOpen_compl.mem_nhds hpU] with z hz
          using ⟨iff_of_false hz (by norm_num), by simp⟩
  choose g hg hgU using hloc
  choose W hW hWo hpW using fun p => eventually_nhds_iff.1 (hgU p)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ W hWo
    fun p _ => mem_iUnion.2 ⟨p, hpW p⟩
  have hW' : ∀ {i z}, ρ i z ≠ 0 → (z ∈ U ↔ g i z ≤ 0) ∧ (g i z = 0 → fderiv ℝ (g i) z ≠ 0) :=
    fun {i z} hi => hW i z (hρ i (subset_tsupport _ hi))
  set u : E → ℝ := fun z => ∑ᶠ i, ρ i z * g i z with hu
  have hfin : ∀ z, (Function.support fun i => ρ i z * g i z).Finite := fun z =>
    (ρ.locallyFinite.point_finite z).subset fun i hi => left_ne_zero_of_mul hi
  have hus : ContDiff ℝ ∞ u :=
    (ρ.contMDiff_finsum_smul (g := g) fun i z _ => (hg i).contMDiff.contMDiffAt).contDiff
  have hin : ∀ z ∈ U, ∀ i, ρ i z * g i z ≤ 0 := fun z hz i => by
    by_cases hi : ρ i z = 0
    · simp [hi]
    · exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg i z) ((hW' hi).1.1 hz)
  have hpos : ∀ z ∉ U, ∀ i, ρ i z ≠ 0 → 0 < ρ i z * g i z := fun z hz i hi =>
    mul_pos ((ρ.nonneg i z).lt_of_ne' hi) (not_le.1 fun h => hz ((hW' hi).1.2 h))
  have hle : ∀ z ∉ U, ∀ i, ρ i z * g i z ≤ u z := fun z hz i =>
    single_le_finsum i (hfin z) fun j => by
      by_cases hj : ρ j z = 0
      · simp [hj]
      · exact (hpos z hz j hj).le
  have hiff : ∀ z, u z ≤ 0 ↔ z ∈ U := fun z => by
    refine ⟨fun hz => by_contra fun hzU => ?_, fun hz => ?_⟩
    · obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ z)
      exact hz.not_gt ((hpos z hzU i hi.ne').trans_le (hle z hzU i))
    · rw [hu]
      simp only
      rw [finsum_eq_sum _ (hfin z)]
      exact Finset.sum_nonpos fun i _ => hin z hz i
  refine ⟨u, hus, ext hiff, fun z hz h' => ?_⟩
  -- a local equation vanishes at `z` and increases in some direction `v`
  obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ z)
  have hgi : g i z = 0 := by
    have hzU := (hiff z).1 hz.le
    rw [hu] at hz
    simp only [finsum_eq_sum _ (hfin z)] at hz
    by_contra hgi
    have hne := mul_ne_zero hi.ne' hgi
    exact hne
      ((Finset.sum_eq_zero_iff_of_nonpos fun j _ => hin z hzU j).1 hz i (by simpa using hne))
  obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ (g i) z v := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 ((hW' hi.ne').2 hgi)
    rcases lt_or_gt_of_ne hv with h | h
    exacts [⟨-v, by simpa using h⟩, ⟨v, h⟩]
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hd : ∀ f : E → ℝ, ContDiff ℝ ∞ f →
      HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := fun f hf => by
    have h := (hf.differentiable (by simp) (z + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl
    rwa [zero_smul, add_zero] at h
  -- outside `U` the sum exceeds this term, whose derivative in the direction `v` is positive
  have h1 := ((hd _ hus).sub
    ((hd _ (ρ i).contMDiff.contDiff).mul (hd _ (hg i)))).tendsto_slope_zero_right
  have h2 := (hd _ (hg i)).tendsto_slope_zero_right.eventually_const_lt hv
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ρ i (z + t • v) ≠ 0 :=
    ((((ρ i).contMDiff.continuous.comp (by fun_prop : Continuous fun t : ℝ => z + t • v)
      ).continuousAt.eventually_ne (by simpa using hi.ne')).filter_mono nhdsWithin_le_nhds)
  simp only [Pi.sub_apply, Pi.mul_apply, zero_smul, add_zero, hz, hgi, h', mul_zero, zero_add,
    sub_zero, smul_eq_mul, zero_sub, zero_apply] at h1 h2
  obtain ⟨t, ht1, ht2, ht3, ht⟩ := ((h1.eventually_lt_const (neg_neg_of_pos (mul_pos hi hv))).and
    (h2.and (h3.and self_mem_nhdsWithin))).exists
  have ht' : 0 < t⁻¹ := inv_pos.2 ht
  have hU' : z + t • v ∉ U := fun h => (pos_of_mul_pos_right ht2 ht'.le).not_ge ((hW' ht3).1.1 h)
  exact (mul_nonneg ht'.le (sub_nonneg.2 (hle _ hU' i))).not_gt ht1

/-- The set `u ≤ 0` of a function that is regular at its zeros is the closure of its interior. -/
theorem closure_interior_preimage_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : Continuous u) (h : ∀ z, u z = 0 → fderiv ℝ u z ≠ 0) :
    closure (interior (u ⁻¹' Iic 0)) = u ⁻¹' Iic 0 := by
  refine (closure_minimal interior_subset (isClosed_Iic.preimage hu)).antisymm fun p hp => ?_
  by_contra hpi
  have h1 : ∀ᶠ z in 𝓝 p, 0 ≤ u z := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hpi] with z hz
    by_contra! h0
    exact hz (subset_closure (interior_maximal (fun y (hy : u y < 0) => hy.le)
      (isOpen_lt hu continuous_const) h0))
  have h2 : u p = 0 := le_antisymm hp h1.self_of_nhds
  exact h p h2 (IsLocalMin.fderiv_eq_zero (h1.mono fun z hz => h2.trans_le hz))
