/-
Clusters in the domains of bare maps.
-/
import Canon.Lemmas.BareCurves.Sheets.Clusters
import Canon.Lemmas.BareCurves.Sheets.Unordered

/-!
# Clusters in the domains of bare maps

## Main result

* `BareCurves.exists_isUnordered`: the clusters for a stable function of two points depend
  continuously on the map, up to their order.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

namespace Sheets

variable {Y : Type*} {n : ℕ} {s : Y → ℝ} {θ : ℝ} {c : Y → Fin n} {k : Fin n} {y : Y}

theorem cluster_mem_Icc : cluster s θ c k y ∈ Icc (0 : ℝ) 1 := by
  rw [cluster]
  split_ifs
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem eq_and_lt_of_cluster_ne_zero (hθ : 0 < θ) (h : cluster s θ c k y ≠ 0) :
    c y = k ∧ θ < s y := by
  rw [cluster, ite_ne_right_iff] at h
  refine ⟨h.1, not_le.1 fun h1 => h.2 (max_eq_left (min_le_of_right_le ?_))⟩
  linarith [(div_le_one hθ).2 h1]

theorem cluster_eq_single (hθ : 0 < θ) (h : 2 * θ ≤ s y) :
    (fun k => cluster s θ c k y) = Pi.single (c y) 1 := by
  ext k
  have h1 := (le_div_iff₀ hθ).2 h
  rw [cluster, min_eq_left (by linarith), max_eq_right zero_le_one, Pi.single_apply]
  simp only [eq_comm]

theorem continuous_cluster [TopologicalSpace Y] {d : Y → Y → ℝ} (hθ : 0 < θ) (hs : Continuous s)
    (hd : ∀ y, Continuous (d y)) (h0 : ∀ y, d y y = 0)
    (h : ∀ y z, θ ≤ s y → θ ≤ s z → (c y = c z ↔ d y z < 1 / 2)) :
    Continuous (cluster s θ c k) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have h1 {z : Y} (hz : s z ≤ θ) : max 0 (min 1 (s z / θ - 1)) = 0 :=
    max_eq_left (min_le_of_right_le (by linarith [(div_le_one hθ).2 hz]))
  have h2 : Continuous fun z => if c y = k then max 0 (min 1 (s z / θ - 1)) else 0 := by
    split_ifs <;> fun_prop
  refine h2.continuousAt.congr ?_
  rcases lt_or_ge (s y) θ with hy | hy
  · filter_upwards [hs.continuousAt.eventually_lt_const hy] with z hz
    simp only [cluster, h1 hz.le, ite_self]
  · filter_upwards [(hd y).continuousAt.eventually_lt_const
      (show d y y < 1 / 2 by rw [h0]; norm_num)] with z hz
    rcases le_total θ (s z) with h3 | h3
    · rw [cluster, (h y z hy h3).2 hz]
    · simp only [cluster, h1 h3, ite_self]

end Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {ν : ℝ → ∀ u : BareMap L, Measure u.carrier}

/-- The clusters of the domains of bare maps, for a stable distance `d`, depend continuously on the
map, up to their order. -/
theorem exists_isUnordered_of_isStable (hν : HasLimits σ J ν) (hν' : ∀ t v, (ν t v).real univ ≤ 1)
    {d : ℝ → ∀ v : BareMap L, v.carrier → v.carrier → ℝ} (hd : IsStable σ J d)
    (h0 : ∀ t v y, d t v y y = 0) (hs : ∀ t v y z, d t v y z = d t v z y)
    (ht : ∀ t v x y z, d t v x z ≤ d t v x y + d t v y z) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (n : ℕ) (φ : ℝ → ∀ v : BareMap L, Fin n → v.carrier → ℝ), IsUnordered σ J φ ∧ ∀ t v,
      (∀ k y y', φ t v k y ≠ 0 → φ t v k y' ≠ 0 →
        θ ≤ Sheets.score (ν t v) (d t v) n y ∧ d t v y y' < 1 / 2) ∧
      ∀ y, 2 * θ ≤ Sheets.score (ν t v) (d t v) n y →
        ∃ k, ∀ y', d t v y' = d t v y → (fun k' => φ t v k' y') = Pi.single k 1 := by
  have hfin := hν.1
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / θ)
  rw [div_lt_iff₀ hθ] at hn
  have hsc : IsStable σ J fun t v y _ => Sheets.score (ν t v) (d t v) n y :=
    IsStable.integral hν hd hd (G := fun x _ => Sheets.penalty n x)
      ((Sheets.continuous_penalty n).comp continuous_fst)
  have hdc (t v y) : Continuous (d t v y) := (hd.continuous t v).comp (.prodMk_right y)
  choose c hc using fun t v => Sheets.exists_clusters (h0 t v) (hs t v) (ht t v)
    (fun y => (hdc t v y).measurable) hθ ((hν' t v).trans_lt hn) le_rfl
  refine ⟨n, fun t v => Sheets.cluster (Sheets.score (ν t v) (d t v) n) θ (c t v),
    ⟨fun t v k y => Sheets.cluster_mem_Icc, fun t v k => Sheets.continuous_cluster hθ
      ((hsc.continuous t v).comp (continuous_id.prodMk continuous_id)) (hdc t v) (h0 t v)
        fun y z hy hz => (hc t v y z hy hz).1, fun t u P O hO hP ε hε => ?_⟩,
    fun t v => ⟨fun k y y' hy hy' => ?_, fun y hy => ⟨c t v y, fun y' hy' => ?_⟩⟩⟩
  · filter_upwards [hsc.tendsto t u P O hO hP (ε * θ) (by positivity),
      hd.tendsto t u P O hO hP (1 / 4) (by norm_num)] with q h1 h2
    obtain ⟨π, hπ⟩ := Sheets.exists_perm_forall_abs_cluster_sub_le hθ (hc t u) (hc q.1 q.2.1)
      (Z := Oᶜ) (ψ := q.2.2) (fun y hy => h1 y hy y hy) fun y hy z hz => h2 y hy z hz
    exact ⟨π, fun k p hp => (hπ k p hp).trans_eq (mul_div_cancel_right₀ _ hθ.ne')⟩
  · obtain ⟨h1, h2⟩ := Sheets.eq_and_lt_of_cluster_ne_zero hθ hy
    obtain ⟨h3, h4⟩ := Sheets.eq_and_lt_of_cluster_ne_zero hθ hy'
    exact ⟨h2.le, (hc t v y y' h2.le h4.le).1.1 (h1.trans h3.symm)⟩
  · have h1 : Sheets.score (ν t v) (d t v) n y' = Sheets.score (ν t v) (d t v) n y := by
      simp only [Sheets.score, hy']
    have h2 : θ ≤ Sheets.score (ν t v) (d t v) n y := by linarith
    rw [Sheets.cluster_eq_single hθ (h1.symm ▸ hy), (hc t v y y' h2 (h1.symm ▸ h2)).1.2 ?_]
    rw [← hy', h0]
    norm_num

/-- **The clusters of the domains of bare maps**, for a stable function `H`, depend continuously on
the map, up to their order. -/
theorem exists_isUnordered (hν : HasLimits σ J ν) (hν' : ∀ t v, (ν t v).real univ ≤ 1)
    {H : ℝ → ∀ v : BareMap L, v.carrier → v.carrier → ℝ} (hH : IsStable σ J H) {c θ : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) :
    ∃ (n : ℕ) (φ : ℝ → ∀ v : BareMap L, Fin n → v.carrier → ℝ), IsUnordered σ J φ ∧ ∀ t v,
      (∀ k y y', φ t v k y ≠ 0 → φ t v k y' ≠ 0 →
        θ ≤ Sheets.score (ν t v) (fun y y' => c * ∫ z, |H t v y z - H t v y' z| ∂ν t v) n y ∧
          c * ∫ z, |H t v y z - H t v y' z| ∂ν t v < 1 / 2) ∧
      ∀ y, 2 * θ ≤
          Sheets.score (ν t v) (fun y y' => c * ∫ z, |H t v y z - H t v y' z| ∂ν t v) n y →
        ∃ k, ∀ y', (∀ z, H t v y' z = H t v y z) →
          (fun k' => φ t v k' y') = Pi.single k 1 := by
  have hfin := hν.1
  have h1 (t v x y) : Integrable (fun z => |H t v x z - H t v y z|) (ν t v) :=
    (((hH.continuous t v).comp (.prodMk_right x)).sub ((hH.continuous t v).comp
      (.prodMk_right y))).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd : IsStable σ J fun t v y y' => c * ∫ z, |H t v y z - H t v y' z| ∂ν t v := by
    have h1 := IsStable.integral hν hH hH (G := fun x y => c * |x - y|) (by fun_prop)
    simpa only [integral_const_mul] using h1
  obtain ⟨n, φ, hφ, h⟩ := exists_isUnordered_of_isStable hν hν' hd (fun t v y => by simp)
    (fun t v y z => by simp only [abs_sub_comm]) (fun t v x y z => by
      rw [← mul_add, ← integral_add (h1 t v x y) (h1 t v y z)]
      exact mul_le_mul_of_nonneg_left (integral_mono (h1 t v x z) ((h1 t v x y).add (h1 t v y z))
        fun _ => abs_sub_le _ _ _) hc.le) hθ
  exact ⟨n, φ, hφ, fun t v => ⟨(h t v).1, fun y hy => ((h t v).2 y hy).imp fun k hk y' hy' =>
    hk y' (by simp only [hy'])⟩⟩

end BareCurves
