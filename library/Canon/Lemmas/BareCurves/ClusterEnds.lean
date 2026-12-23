/-
The ends of the plane in the coordinates of clusters of moving points.
-/
import Canon.Lemmas.BareCurves.Degeneration
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Clusters

/-!
# The ends of the plane for a cluster of points

Finitely many points of the plane move along an ultrafilter.  A cluster of them gives a coordinate
of the plane in which the mean of the cluster is at zero and its diameter is one.  There the points
tend to finitely many points of the sphere, the ends.  Off the ends different clusters see different
parts of the plane.  Complex conjugation of the points acts on the clusters and on their ends.

## Main definitions

* `BareCurves.Cluster.mean`: the mean of a cluster.
* `BareCurves.Cluster.ends`: the ends.

## Main results

* `BareCurves.Cluster.eventually_mean_add_ne`: there are no points off the ends.
* `BareCurves.Cluster.eventually_ne_of_ne`: different clusters see different parts of the plane.
-/

open Filter Function Metric Set Topology
open StableMappingClass.Moduli.Cluster
open scoped ComplexConjugate OnePoint

noncomputable section

namespace BareCurves.Cluster

variable {α : Type*} {l : Ultrafilter α} {n : ℕ} {z : Fin n → α → ℂ} {S T : Finset (Fin n)}
  {i k : Fin n} {a : α}

/-- The mean of the points with labels in `S`. -/
def mean (z : Fin n → α → ℂ) (S : Finset (Fin n)) (a : α) : ℂ := (∑ i ∈ S, z i a) / S.card

/-- The limit of the `i`-th point in the coordinate of `S` in which the mean is at zero. -/
def endPoint (l : Ultrafilter α) (z : Fin n → α → ℂ) (S : Finset (Fin n)) (i : Fin n) : ℂ :=
  limUnder (l : Filter α) fun a => (z i a - mean z S a) / radius z S a

theorem norm_sub_mean_le (hi : i ∈ S) (a : α) : ‖z i a - mean z S a‖ ≤ radius z S a := by
  have hS : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
  have h1 : z i a - mean z S a = (∑ j ∈ S, (z i a - z j a)) / S.card := by
    have : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    rw [mean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [h1, norm_div, Complex.norm_natCast, div_le_iff₀ hS]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj =>
    norm_sub_le_radius hi hj a).trans_eq ?_)
  rw [nsmul_eq_mul, mul_comm]

/-- The ends of the plane in the coordinate of `S`: the limits of the points of `S` and the point at
infinity. -/
def ends (l : Ultrafilter α) (z : Fin n → α → ℂ) (S : Finset (Fin n)) : Finset (OnePoint ℂ) := by
  classical exact insert ∞ (S.image fun i => ((endPoint l z S i : ℂ) : OnePoint ℂ))

theorem infty_mem_ends : ∞ ∈ ends l z S := by simp [ends]

theorem coe_mem_ends {v : ℂ} : (v : OnePoint ℂ) ∈ ends l z S ↔ ∃ i ∈ S, endPoint l z S i = v := by
  simp [ends]

section Conj

variable {π : Fin n → Fin n} (hπ : Involutive π)
include hπ

theorem mean_image (ha : ∀ i, z (π i) a = conj (z i a)) :
    mean z (S.image π) a = conj (mean z S a) := by
  simp [mean, Finset.sum_image hπ.injective.injOn, Finset.card_image_of_injective S hπ.injective,
    ha]

omit hπ in
theorem radius_image (ha : ∀ i, z (π i) a = conj (z i a)) :
    radius z (S.image π) a = radius z S a := by
  have h : (fun i => z i a) '' ↑(S.image π) = conj '' ((fun i => z i a) '' S) := by
    simp only [Finset.coe_image, image_image, ha]
  rw [radius, h, Complex.isometry_conj.diam_image, radius]

/-- Complex conjugation acts on the clusters. -/
theorem isCluster_image (ha : ∀ᶠ a in l, ∀ i, z (π i) a = conj (z i a)) (hS : IsCluster l z S) :
    IsCluster l z (S.image π) := by
  refine ⟨hS.1.image π, fun i' hi' j' hj' k' hk => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
  obtain ⟨k, rfl⟩ := hπ.surjective k'
  refine (hS.2 i hi j hj k fun h => hk (Finset.mem_image_of_mem π h)).congr' ?_
  filter_upwards [ha] with a ha
  rw [ha, ha, ha, ← map_sub, ← map_sub, RCLike.norm_conj, RCLike.norm_conj]

end Conj

variable (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a)
include hz

theorem tendsto_endPoint (hS : 1 < S.card) (hi : i ∈ S) :
    Tendsto (fun a => (z i a - mean z S a) / radius z S a) l (𝓝 (endPoint l z S i)) := by
  refine tendsto_nhds_limUnder ?_
  have hb : (l.map fun a => (z i a - mean z S a) / radius z S a) ≤ 𝓟 (closedBall (0 : ℂ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [eventually_radius_pos hz hS] with a ha
    rw [mem_preimage, mem_closedBall_zero_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ha.le, div_le_one ha]
    exact norm_sub_mean_le hi a
  obtain ⟨q, -, hq⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds _ hb
  exact ⟨q, hq⟩

theorem norm_endPoint_le (hS : 1 < S.card) (hi : i ∈ S) : ‖endPoint l z S i‖ ≤ 1 := by
  refine le_of_tendsto (tendsto_endPoint hz hS hi).norm ?_
  filter_upwards [eventually_radius_pos hz hS] with a ha
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, div_le_one ha]
  exact norm_sub_mean_le hi a

/-- The differences of the limits do not depend on the centre. -/
theorem endPoint_sub_endPoint (hS : 1 < S.card) (hi : i ∈ S) (hk : k ∈ S) :
    endPoint l z S i - endPoint l z S k = point l z S i - point l z S k := by
  refine tendsto_nhds_unique ((tendsto_endPoint hz hS hi).sub (tendsto_endPoint hz hS hk))
    (((tendsto_point hz hS hi).sub (tendsto_point hz hS hk)).congr fun a => ?_)
  rw [coord_sub, ← sub_div]
  ring

/-- The other points are infinitely far in the coordinate of a cluster. -/
theorem tendsto_norm_sub_mean_div_atTop (hS : IsCluster l z S) (hc : 1 < S.card) (hk : k ∉ S) :
    Tendsto (fun a => ‖z k a - mean z S a‖ / radius z S a) l atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1)
    (hS.tendsto_norm_coord_atTop hz hc hk))
  filter_upwards [eventually_radius_pos hz hc] with a ha
  obtain ⟨i, hi, h1⟩ := exists_mem_eq_center (z := z) hS.1 a
  rw [coord, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, h1, ← sub_eq_add_neg,
    sub_le_iff_le_add, div_add_one ha.ne']
  gcongr
  have h2 := norm_sub_mean_le (z := z) hi a
  have h3 := norm_sub_le_norm_sub_add_norm_sub (z k a) (mean z S a) (z i a)
  rw [norm_sub_rev (mean z S a)] at h3
  linarith

/-- A smaller cluster sits at its limit point. -/
theorem tendsto_mean_sub_mean (hS : 1 < S.card) (hT : IsCluster l z T) (hTS : T ⊂ S) (hi : i ∈ T) :
    Tendsto (fun a => (mean z T a - mean z S a) / radius z S a) l (𝓝 (endPoint l z S i)) := by
  have h1 : Tendsto (fun a => (mean z T a - z i a) / radius z S a) l (𝓝 0) := by
    refine squeeze_zero_norm (fun a => ?_) (hT.tendsto_radius_div_radius hz hTS)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (radius_nonneg S a), norm_sub_rev]
    exact div_le_div_of_nonneg_right (norm_sub_mean_le hi a) (radius_nonneg S a)
  have h2 := h1.add (tendsto_endPoint hz hS (hTS.1 hi))
  rw [zero_add] at h2
  refine h2.congr fun a => ?_
  rw [← add_div]
  ring

/-- Complex conjugation acts on the ends. -/
theorem endPoint_image {π : Fin n → Fin n} (hπ : Involutive π)
    (ha : ∀ᶠ a in l, ∀ i, z (π i) a = conj (z i a)) (hS : 1 < S.card) (hi : i ∈ S) :
    endPoint l z (S.image π) (π i) = conj (endPoint l z S i) := by
  refine tendsto_nhds_unique (tendsto_endPoint hz ?_ (Finset.mem_image_of_mem π hi))
    (((Complex.continuous_conj.tendsto _).comp (tendsto_endPoint hz hS hi)).congr' ?_)
  · rwa [Finset.card_image_of_injective S hπ.injective]
  · filter_upwards [ha] with a ha
    simp only [comp_apply]
    rw [ha, mean_image hπ ha, radius_image ha, map_div₀, map_sub, Complex.conj_ofReal]

/-- The points are not in a compact set that misses the ends. -/
theorem eventually_mean_add_ne (hS : IsCluster l z S) (hc : 1 < S.card) {K : Set ℂ}
    (hK : IsCompactOff (ends l z S) K) :
    ∀ᶠ a in l, ∀ v ∈ K, ∀ k, mean z S a + radius z S a * v ≠ z k a := by
  have h (k : Fin n) : ∀ᶠ a in l, (z k a - mean z S a) / radius z S a ∉ K := by
    by_cases hk : k ∈ S
    · exact (tendsto_endPoint hz hc hk).eventually (hK.1.isClosed.isOpen_compl.mem_nhds fun h =>
        hK.2 _ h (coe_mem_ends.2 ⟨k, hk, rfl⟩))
    · obtain ⟨B, hB⟩ := hK.1.isBounded.exists_norm_le
      filter_upwards [(tendsto_norm_sub_mean_div_atTop hz hS hc hk).eventually_gt_atTop B]
        with a ha h
      have h1 := hB _ h
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (radius_nonneg S a)] at h1
      exact h1.not_gt ha
  filter_upwards [eventually_all.2 h, eventually_radius_pos hz hc] with a h1 h2 v hv k hk
  refine h1 k ?_
  have : (radius z S a : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  rwa [← hk, add_sub_cancel_left, mul_div_cancel_left₀ _ this]

/-- Compact sets that miss the ends are disjoint for a cluster and a smaller one. -/
theorem eventually_ne_of_ssubset (hS : 1 < S.card) (hT : IsCluster l z T) (hTS : T ⊂ S)
    {K K' : Set ℂ} (hK : IsCompactOff (ends l z S) K) (hK' : IsCompact K') :
    ∀ᶠ a in l, ∀ v ∈ K, ∀ v' ∈ K',
      mean z S a + radius z S a * v ≠ mean z T a + radius z T a * v' := by
  obtain ⟨i, hi⟩ := hT.1
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hK.1.isClosed.isOpen_compl (endPoint l z S i) fun h =>
    hK.2 _ h (coe_mem_ends.2 ⟨i, hTS.1 hi, rfl⟩)
  obtain ⟨B, hB⟩ := hK'.isBounded.exists_norm_le
  have h2 : Tendsto (fun a => ‖(mean z T a - mean z S a) / radius z S a - endPoint l z S i‖ +
      radius z T a / radius z S a * |B|) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_mean_sub_mean hz hS hT hTS hi)).add
      ((hT.tendsto_radius_div_radius hz hTS).mul_const |B|)
  filter_upwards [h2.eventually_lt_const hε, eventually_radius_pos hz hS]
    with a h3 h4 v hv v' hv' h5
  refine h1 ?_ hv
  have h6 : (radius z S a : ℂ) ≠ 0 := by exact_mod_cast h4.ne'
  have h7 : v - endPoint l z S i = ((mean z T a - mean z S a) / radius z S a - endPoint l z S i) +
      (radius z T a / radius z S a : ℝ) * v' := by
    have : v = (mean z T a + radius z T a * v' - mean z S a) / radius z S a := by
      rw [← h5, add_sub_cancel_left, mul_div_cancel_left₀ _ h6]
    rw [this]
    push_cast
    ring
  rw [mem_ball, dist_eq_norm, h7]
  refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ h3)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (radius_nonneg T a) (radius_nonneg S a))]
  gcongr
  · exact div_nonneg (radius_nonneg T a) (radius_nonneg S a)
  · exact (hB v' hv').trans (le_abs_self B)

/-- **Different clusters see different parts of the plane.** -/
theorem eventually_ne_of_ne (hS : IsCluster l z S) (hSc : 1 < S.card) (hT : IsCluster l z T)
    (hTc : 1 < T.card) (hne : S ≠ T) {K K' : Set ℂ} (hK : IsCompactOff (ends l z S) K)
    (hK' : IsCompactOff (ends l z T) K') :
    ∀ᶠ a in l, ∀ v ∈ K, ∀ v' ∈ K',
      mean z S a + radius z S a * v ≠ mean z T a + radius z T a * v' := by
  rcases hS.subset_or_subset_or_disjoint hz hT with h | h | h
  · filter_upwards [eventually_ne_of_ssubset hz hTc hS (h.ssubset_of_ne hne) hK' hK.1]
      with a ha v hv v' hv' h1
    exact ha v' hv' v hv h1.symm
  · exact eventually_ne_of_ssubset hz hSc hT (h.ssubset_of_ne hne.symm) hK hK'.1
  · obtain ⟨i, hi⟩ := hS.1
    obtain ⟨k, hk⟩ := hT.1
    have hkS : k ∉ S := fun h' => Finset.disjoint_left.1 h h' hk
    have hiT : i ∉ T := Finset.disjoint_left.1 h hi
    obtain ⟨B, hB⟩ := hK.1.isBounded.exists_norm_le
    obtain ⟨B', hB'⟩ := hK'.1.isBounded.exists_norm_le
    have h1 : Tendsto (fun a => (1 + |B|) * (radius z S a / ‖z i a - z k a‖) +
        (1 + |B'|) * (radius z T a / ‖z k a - z i a‖)) l (𝓝 0) := by
      simpa using ((hS.tendsto_radius_div hi hkS).const_mul (1 + |B|)).add
        ((hT.tendsto_radius_div hk hiT).const_mul (1 + |B'|))
    filter_upwards [h1.eventually_lt_const one_pos,
      hz (show i ≠ k by rintro rfl; exact hiT hk)] with a h2 h3 v hv v' hv' h4
    refine h2.not_ge ?_
    have h5 : 0 < ‖z i a - z k a‖ := norm_pos_iff.2 (sub_ne_zero.2 h3)
    rw [norm_sub_rev (z k a), ← mul_div_assoc, ← mul_div_assoc, ← add_div, one_le_div h5]
    have h6 : z i a - z k a = (z i a - mean z S a) - radius z S a * v +
        (radius z T a * v' - (z k a - mean z T a)) := by linear_combination h4
    rw [h6]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (radius_nonneg S a), add_mul, one_mul,
        mul_comm |B|]
      exact add_le_add (norm_sub_mean_le hi a) (mul_le_mul_of_nonneg_left
        ((hB v hv).trans (le_abs_self B)) (radius_nonneg S a))
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (radius_nonneg T a), add_mul, one_mul,
        mul_comm |B'|, add_comm]
      exact add_le_add (norm_sub_mean_le hk a) (mul_le_mul_of_nonneg_left
        ((hB' v' hv').trans (le_abs_self B')) (radius_nonneg T a))

end BareCurves.Cluster
