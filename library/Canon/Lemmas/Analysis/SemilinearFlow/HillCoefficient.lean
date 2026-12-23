/-
The term of a hill along paths which come down to the boundary.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyMaps
import Canon.Lemmas.Analysis.SemilinearFlow.RadiusEstimates

/-!
# The term of a hill along paths

Let the solutions of an equation have a radius.  Near a path with a limit off the boundary, or with
an attracting limit on it, the term of a low hill is a small function of the time.  It is given by
the rates along the path, and it depends on the path in a Lipschitz way with a small constant.

## Main results

* `SemilinearFlow.exists_hillCoefficient`: the term of a hill.
-/

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace SemilinearFlow

private theorem hill_eq_zero {k : ℝ → ℝ} (h1 : ∀ x, 1 ≤ x → k x = 0) {δ r : ℝ} (hδ : 0 < δ)
    (hr : δ ≤ r) : k (r ^ 2 / δ ^ 2) = 0 :=
  h1 _ ((one_le_div (by positivity)).2 (pow_le_pow_left₀ hδ.le hr 2))

variable {H P : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- The term of a hill along the paths near one which comes down to the boundary. -/
private theorem exists_coefficient_of_attracted {U : Set H} (hU : IsOpen U) {Λ : P → H → ℝ}
    {ρ : H → ℝ} (hΛ : ContDiffOn ℝ ∞ (fun p : P × H => Λ p.1 p.2) (univ ×ˢ U))
    (hρ : ContDiffOn ℝ ∞ ρ U) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (h1 : ∀ x, 1 ≤ x → k x = 0)
    {y : ℝ →ᵇ H} {S : Set H} (hS : IsCompact S) (hSU : S ⊆ U) (hy : ∀ t, y t ∈ S)
    (h0 : ∀ t, 0 < ρ (y t)) {x : H} (hx : x ∈ U) (hlim : Tendsto y atTop (𝓝 x)) {s ν : ℝ}
    (hν : 0 < ν) (hs : s ∈ Ioo 0 1) (hl : 0 < Λ 0 x) (hks : k s = -Λ 0 x) (hd : 0 < deriv k s)
    (hgt : ∀ v, s < v → -Λ 0 x < k v) :
    ∃ r > 0, ∃ κ : P × ℝ → (ℝ →ᵇ H) → ℝ → ℝ,
      (∀ η > 0, ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ), ∀ z ∈ closedBall y r, Continuous (κ p z) ∧
        (∀ t ≤ 0, κ p z t = 0) ∧ ∀ z' ∈ closedBall y r, ∀ t, |κ p z t| ≤ η ∧
          |κ p z t - κ p z' t| ≤ η * ‖z - z'‖) ∧
      ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ), ∀ z ∈ closedBall y r, 0 < ρ (z 0) ∧
        ((∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => ρ (z t))
          (-(Λ p.1 (z t) * ρ (z t) + κ p z t)) (Ici 0) t) →
            ∀ t ∈ Ici (0 : ℝ), κ p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t)) ∧
        (IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) (Ici 0) (fun t => ρ (z t)) →
          (∀ t ∈ Ici (0 : ℝ), κ p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t)) ∧
          ∀ᶠ t in atTop, |ρ (z t) ^ 2 / p.2 ^ 2 - s| < ν) := by
  obtain ⟨η, hη, hest⟩ := exists_forall_isRadiusOn_Ici hk h1 hs hl hks hd hgt hν
  obtain ⟨C₁, hC₁, hnear₁⟩ := exists_forall_abs_sub_le hU hΛ hS hSU hy
  obtain ⟨C₂, hC₂, hnear₂⟩ := exists_forall_abs_sub_le (P := P) hU (f := fun _ => ρ)
    (hρ.comp contDiffOn_snd fun p hp => hp.2) hS hSU hy
  -- the time from which the rate is near its limit
  obtain ⟨T, hT0, hT⟩ : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → |Λ 0 (y t) - Λ 0 x| ≤ η / 2 := by
    have h2 : ContinuousAt (Λ 0) x := ((hΛ.continuousOn.comp (f := fun a => ((0 : P), a))
      (by fun_prop) fun a ha => ⟨mem_univ _, ha⟩) : ContinuousOn (Λ 0) U).continuousAt
        (hU.mem_nhds hx)
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((h2.tendsto.comp hlim).eventually
      (Metric.closedBall_mem_nhds _ (half_pos hη)))
    exact ⟨max T 0, le_max_right _ _, fun t ht => hT t ((le_max_left _ _).trans ht)⟩
  -- the radius before this time
  obtain ⟨c, hc, hc'⟩ : ∃ c, 0 < c ∧ ∀ t ∈ Icc 0 T, c ≤ ρ (y t) :=
    isCompact_Icc.exists_forall_le' ((hρ.continuousOn.comp_continuous y.continuous
      fun t => hSU (hy t)).continuousOn) fun t _ => h0 t
  obtain ⟨r₁, hr₁, hr₁'⟩ := hnear₁ (η / 2) (half_pos hη)
  obtain ⟨r₂, hr₂, hr₂'⟩ := hnear₂ (c / 2) (half_pos hc)
  -- the radii from this time on
  obtain ⟨R, hR⟩ : ∃ R : P × ℝ → (ℝ →ᵇ H) → ℝ → ℝ, ∀ p z,
      (∃ r, IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ r ∧ r T = ρ (z T)) →
      IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ (R p z) ∧ R p z T = ρ (z T) :=
    ⟨fun p z => Classical.epsilon fun r => IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ r ∧
      r T = ρ (z T), fun _ _ => Classical.epsilon_spec⟩
  set κ : P × ℝ → (ℝ →ᵇ H) → ℝ → ℝ := fun p z t =>
    if t ≤ T then 0 else k (R p z t ^ 2 / p.2 ^ 2) * R p z t with hκ
  set r₀ := min r₁ r₂ with hr₀
  have hgood : ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ), ‖p.1‖ ≤ r₀ ∧ 0 < p.2 ∧ p.2 < c / 2 :=
    (tendsto_fst.eventually ((continuous_norm.tendsto' (0 : P) 0 norm_zero).eventually_le_const
      (lt_min hr₁ hr₂))).and (tendsto_snd.eventually (Ioo_mem_nhdsGT (half_pos hc)))
  have hz {p : P × ℝ} (hp : ‖p.1‖ ≤ r₀ ∧ 0 < p.2 ∧ p.2 < c / 2) {z : ℝ →ᵇ H}
      (hz : z ∈ closedBall y r₀) : Continuous (fun t => Λ p.1 (z t)) ∧
        (∀ t, T ≤ t → |Λ p.1 (z t) - Λ 0 x| ≤ η) ∧ (∀ t ∈ Icc 0 T, p.2 ≤ ρ (z t)) ∧
        ρ (z T) ∈ Icc (c / 2) C₂ ∧
        IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) univ (R p z) ∧ R p z T = ρ (z T) := by
    obtain ⟨h2, h3⟩ := hr₁' p.1 (hp.1.trans (min_le_left _ _)) z
      (closedBall_subset_closedBall (min_le_left _ _) hz)
    have h4 := (hr₂' p.1 (hp.1.trans (min_le_right _ _)) z
      (closedBall_subset_closedBall (min_le_right _ _) hz)).2
    have h5 (t) (ht : t ∈ Icc 0 T) : c / 2 ≤ ρ (z t) := by
      linarith [(abs_le.1 (h4 t).2.2.1).1, hc' t ht]
    have h6 := h5 T ⟨hT0, le_rfl⟩
    refine ⟨h2, fun t ht => ?_, fun t ht => hp.2.2.le.trans (h5 t ht),
      ⟨h6, (le_abs_self _).trans (h4 T).2.1⟩, hR p z (exists_isRadiusOn hk h1 hp.2.1 h2 T
        ((half_pos hc).trans_le h6))⟩
    have h7 := abs_sub_le (Λ p.1 (z t)) (Λ 0 (y t)) (Λ 0 x)
    linarith [(h3 t).2.2.1, hT t ht]
  refine ⟨r₀, lt_min hr₁ hr₂, κ, fun η' hη' => ?_, ?_⟩
  · set m := max C₁ C₂ with hm
    have hm0 : 0 < m := lt_max_of_lt_left hC₁
    filter_upwards [hgood, tendsto_snd.eventually (hest (c / 2) (half_pos hc) C₂ (η' / max m 1)
      (by positivity))] with p hp hest z hzb
    obtain ⟨h2, h3, -, h4, h5, h6⟩ := hz hp hzb
    have h7 : Continuous (R p z) := continuous_iff_continuousAt.2 fun t =>
      ((h5.hasDerivWithinAt t (mem_univ t)).hasDerivAt univ_mem).continuousAt
    refine ⟨Continuous.if_le continuous_const ((hk.continuous.comp ((h7.pow 2).div_const _)).mul h7)
      continuous_id continuous_const fun t ht => ?_, fun t ht => if_pos (ht.trans hT0),
      fun z' hzb' t => ?_⟩
    · obtain rfl : t = T := ht
      rw [h6, hill_eq_zero h1 hp.2.1 (hp.2.2.le.trans h4.1), zero_mul]
    rcases le_or_gt t T with ht | ht
    · simp only [hκ, if_pos ht, abs_zero, sub_self]
      exact ⟨hη'.le, by positivity⟩
    · obtain ⟨h2', h3', -, h4', h5', h6'⟩ := hz hp hzb'
      have h8 := (hest ((h5.comp_const_add T).mono (subset_univ _))
        ((h5'.comp_const_add T).mono (subset_univ _)) (m := m * ‖z - z'‖)
        (by simpa only [add_zero, h6] using h4) (by simpa only [add_zero, h6'] using h4') ?_
        (fun t ht => ⟨h3 _ (le_add_of_nonneg_right ht), h3' _ (le_add_of_nonneg_right ht), ?_⟩)).2
        (t - T) (sub_nonneg.2 ht.le)
      · rw [add_sub_cancel] at h8
        have h9 : η' / max m 1 * max m 1 = η' := div_mul_cancel₀ _ (by positivity)
        simp only [hκ, if_neg ht.not_ge]
        refine ⟨h8.1.trans (div_le_self hη'.le (le_max_right _ _)), h8.2.trans ?_⟩
        nth_rw 2 [← h9]
        rw [mul_assoc]
        gcongr
        exact le_max_left _ _
      · simp only [add_zero, h6, h6']
        exact (((hr₂' p.1 (hp.1.trans (min_le_right _ _)) z (closedBall_subset_closedBall
          (min_le_right _ _) hzb)).2 T).2.2.2 z' (closedBall_subset_closedBall (min_le_right _ _)
            hzb')).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      · exact (((hr₁' p.1 (hp.1.trans (min_le_left _ _)) z (closedBall_subset_closedBall
          (min_le_left _ _) hzb)).2 (T + t)).2.2.2 z' (closedBall_subset_closedBall
            (min_le_left _ _) hzb')).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (norm_nonneg _))
  filter_upwards [hgood, tendsto_snd.eventually (hest (c / 2) (half_pos hc) C₂ 1 one_pos)]
    with p hp hest z hzb
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hz hp hzb
  have hκT (t) (ht : t ∈ Icc 0 T) : κ p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t) := by
    rw [hill_eq_zero h1 hp.2.1 (h4 t ht), zero_mul]
    exact if_pos ht.2
  have hκR (t) (ht : T ≤ t) : κ p z t = k (R p z t ^ 2 / p.2 ^ 2) * R p z t := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [h7, hκT _ ⟨hT0, le_rfl⟩]
    · exact if_neg ht.not_ge
  have hend (h8 : ∀ t, T ≤ t → ρ (z t) = R p z t) (t) (ht : t ∈ Ici (0 : ℝ)) :
      κ p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t) := by
    rcases le_total t T with h9 | h9
    · exact hκT t ⟨ht, h9⟩
    · rw [hκR t h9, h8 t h9]
  refine ⟨hp.2.1.trans_le (h4 0 ⟨le_rfl, hT0⟩), fun h8 => hend fun t ht => ?_, fun h8 => ?_⟩
  · have h9 (s) (hs : s ∈ Icc T t) : HasDerivWithinAt (fun s => ρ (z s) - R p z s)
        (-(Λ p.1 (z s) * (ρ (z s) - R p z s))) (Ici T) s := by
      refine (((h8 s (hT0.trans hs.1)).mono (Ici_subset_Ici.2 hT0)).sub ((h6.hasDerivWithinAt s
        (mem_univ s)).mono (subset_univ _))).congr_deriv ?_
      rw [hκR s hs.1]
      ring
    refine sub_eq_zero.1 (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := C₁)
      (f := fun s => ρ (z s) - R p z s)
      (fun s hs => (h9 s hs).continuousWithinAt.mono fun _ h => h.1)
      (fun s hs => (h9 s (Ico_subset_Icc_self hs)).mono (Ici_subset_Ici.2 hs.1))
      (by rw [h7, sub_self]) (fun s hs => ?_) t ⟨ht, le_rfl⟩)
    rw [norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hr₁' p.1 (hp.1.trans (min_le_left _ _)) z
      (closedBall_subset_closedBall (min_le_left _ _) hzb)).2 s).2.1 (norm_nonneg _)
  · have h9 := (h8.mono (Ici_subset_Ici.2 hT0)).eqOn hk ordConnected_Ici (h6.mono (subset_univ _))
      self_mem_Ici h7.symm
    refine ⟨hend fun t ht => h9 ht, ?_⟩
    have h10 := (h6.comp_const_add T).mono (subset_univ (Ici 0))
    have h11 := (hest h10 h10 (m := 0) (by simpa only [add_zero, h7] using h5)
      (by simpa only [add_zero, h7] using h5) (by simp) fun t ht =>
        ⟨h3 _ (le_add_of_nonneg_right ht), h3 _ (le_add_of_nonneg_right ht), by simp⟩).1
    filter_upwards [(tendsto_atTop_add_const_left atTop (-T) tendsto_id).eventually h11,
      Ici_mem_atTop T] with t ht ht'
    rw [show ρ (z t) = R p z t from h9 ht']
    simpa using ht

/-- **The term of a hill** along the paths near one with a limit off the boundary, or with an
attracting limit on it. -/
theorem exists_hillCoefficient {U : Set H} (hU : IsOpen U) {Λ : P → H → ℝ} {ρ : H → ℝ}
    (hΛ : ContDiffOn ℝ ∞ (fun p : P × H => Λ p.1 p.2) (univ ×ˢ U)) (hρ : ContDiffOn ℝ ∞ ρ U)
    {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (h1 : ∀ x, 1 ≤ x → k x = 0)
    {y : ℝ →ᵇ H} {S : Set H} (hS : IsCompact S) (hSU : S ⊆ U) (hy : ∀ t, y t ∈ S)
    (h0 : ∀ t, 0 < ρ (y t)) {x : H} (hx : x ∈ U) (hlim : Tendsto y atTop (𝓝 x)) {s ν : ℝ}
    (hν : 0 < ν) (hend : 0 < ρ x ∨ s ∈ Ioo 0 1 ∧ 0 < Λ 0 x ∧ k s = -Λ 0 x ∧ 0 < deriv k s ∧
      ∀ v, s < v → -Λ 0 x < k v) :
    ∃ r > 0, ∃ κ : P × ℝ → (ℝ →ᵇ H) → ℝ → ℝ,
      (∀ η > 0, ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ), ∀ z ∈ closedBall y r, Continuous (κ p z) ∧
        (∀ t ≤ 0, κ p z t = 0) ∧ ∀ z' ∈ closedBall y r, ∀ t, |κ p z t| ≤ η ∧
          |κ p z t - κ p z' t| ≤ η * ‖z - z'‖) ∧
      ∀ᶠ p in 𝓝 (0 : P) ×ˢ 𝓝[>] (0 : ℝ), ∀ z ∈ closedBall y r, 0 < ρ (z 0) ∧
        ((∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => ρ (z t))
          (-(Λ p.1 (z t) * ρ (z t) + κ p z t)) (Ici 0) t) →
            ∀ t ∈ Ici (0 : ℝ), κ p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t)) ∧
        (IsRadiusOn k p.2 (fun t => Λ p.1 (z t)) (Ici 0) (fun t => ρ (z t)) →
          (∀ t ∈ Ici (0 : ℝ), κ p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t)) ∧
          (ρ x = 0 → ∀ᶠ t in atTop, |ρ (z t) ^ 2 / p.2 ^ 2 - s| < ν)) := by
  rcases hend with hend | ⟨hs, hl, hks, hd, hgt⟩
  · -- the radius stays away from zero
    obtain ⟨c, hc, hc'⟩ : ∃ c, 0 < c ∧ ∀ t, 0 ≤ t → c ≤ ρ (y t) := by
      obtain ⟨S', hSU', hS', hy'⟩ := exists_isCompact_subset_of_tendsto
        (U := {a | a ∈ U ∧ 0 < ρ a}) (y := fun t => y |t|) (y.continuous.comp continuous_abs)
        (hlim.comp tendsto_abs_atBot_atTop) (hlim.comp tendsto_abs_atTop_atTop)
        (fun t => ⟨hSU (hy _), h0 _⟩) ⟨hx, hend⟩ ⟨hx, hend⟩
      obtain ⟨c, hc, hc'⟩ := hS'.exists_forall_le' (hρ.continuousOn.mono fun a ha => (hSU' ha).1)
        fun a ha => (hSU' ha).2
      exact ⟨c, hc, fun t ht => by simpa only [abs_of_nonneg ht] using hc' _ (hy' t)⟩
    obtain ⟨C, -, hnear⟩ := exists_forall_abs_sub_le (P := P) hU (f := fun _ => ρ)
      (hρ.comp contDiffOn_snd fun p hp => hp.2) hS hSU hy
    obtain ⟨r, hr, hr'⟩ := hnear (c / 2) (half_pos hc)
    refine ⟨r, hr, 0, fun η hη => .of_forall fun p z _ => ⟨continuous_const, fun _ _ => rfl,
      fun z' _ t => ⟨by simpa using hη.le, by
        simp only [Pi.zero_apply, sub_self, abs_zero]
        positivity⟩⟩, ?_⟩
    filter_upwards [tendsto_snd.eventually (Ioo_mem_nhdsGT (half_pos hc))] with p hp z hz
    have h2 (t) (ht : 0 ≤ t) : p.2 ≤ ρ (z t) := by
      have h3 := (abs_le.1 (((hr' 0 (norm_zero.trans_le hr.le) z hz).2 t).2.2.1)).1
      linarith [hc' t ht, hp.2]
    have h3 (t) (ht : t ∈ Ici (0 : ℝ)) :
        (0 : P × ℝ → (ℝ →ᵇ H) → ℝ → ℝ) p z t = k (ρ (z t) ^ 2 / p.2 ^ 2) * ρ (z t) := by
      rw [hill_eq_zero h1 hp.1 (h2 t ht), zero_mul]
      rfl
    exact ⟨hp.1.trans_le (h2 0 le_rfl), fun _ => h3, fun _ => ⟨h3, fun h4 => (hend.ne' h4).elim⟩⟩
  · obtain ⟨r, hr, κ, hκ, hκ'⟩ := exists_coefficient_of_attracted hU hΛ hρ hk h1 hS hSU hy h0 hx
      hlim hν hs hl hks hd hgt
    exact ⟨r, hr, κ, hκ, hκ'.mono fun p hp z hz => ⟨(hp z hz).1, (hp z hz).2.1, fun h2 =>
      ⟨((hp z hz).2.2 h2).1, fun _ => ((hp z hz).2.2 h2).2⟩⟩⟩

end SemilinearFlow
