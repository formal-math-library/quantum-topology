/-
Scales of finite sets of points of the plane along an ultrafilter.
-/
import Canon.Lemmas.BareCurves.ClusterEnds

/-!
# Scales of finite sets of points

Finite sets of points of the plane of bounded size have scales along an ultrafilter: the coordinates
given by the clusters with at least two points.  What these do not see of the sphere is the outside
of the largest cluster, and a disc or an annulus round the points of a cluster with one limit.
These sets are free of other points with a margin, so they are small for measures that the points
resolve.

## Main results

* `BareCurves.exists_isScaling`
-/

open Filter Function MeasureTheory Metric Set Topology
open StableMappingClass.Moduli.Cluster
open scoped ComplexConjugate OnePoint

noncomputable section

namespace BareCurves

/-- The frontier of a round annulus in the sphere. -/
theorem exists_eq_of_mem_frontier_ring {c : ℂ} {r R : ℝ} {w' : OnePoint ℂ}
    (h : w' ∈ frontier ((↑) '' {w : ℂ | r < ‖w - c‖ ∧ ‖w - c‖ < R} : Set (OnePoint ℂ))) :
    ∃ w : ℂ, w' = w ∧ (‖w - c‖ = r ∨ ‖w - c‖ = R) := by
  have hc : Continuous fun w : ℂ => ‖w - c‖ := by fun_prop
  have h1 : IsOpen {w : ℂ | r < ‖w - c‖ ∧ ‖w - c‖ < R} := isOpen_Ioo.preimage hc
  have h2 : IsCompact {w : ℂ | r ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ R} :=
    (isCompact_closedBall c R).of_isClosed_subset (isClosed_Icc.preimage hc) fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      exact hw.2
  rw [(OnePoint.isOpen_image_coe.2 h1).frontier_eq] at h
  have h3 : {w : ℂ | r < ‖w - c‖ ∧ ‖w - c‖ < R} ⊆ {w : ℂ | r ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ R} :=
    fun w hw => ⟨hw.1.le, hw.2.le⟩
  obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono h3)
    (h2.image OnePoint.continuous_coe).isClosed h.1
  refine ⟨w, rfl, ?_⟩
  by_contra! hne
  exact h.2 ⟨w, ⟨hw.1.lt_of_ne' hne.1, hw.2.lt_of_ne hne.2⟩, rfl⟩

/-- The frontier of the outside of a disc in the sphere. -/
theorem exists_eq_of_mem_frontier_compl {c : ℂ} {R : ℝ} {w' : OnePoint ℂ}
    (h : w' ∈ frontier ((↑) '' closedBall c R : Set (OnePoint ℂ))ᶜ) :
    ∃ w : ℂ, w' = w ∧ ‖w - c‖ = R := by
  have h0 := ((isCompact_closedBall c R).image (OnePoint.continuous_coe (X := ℂ))).isClosed
  rw [frontier_compl, h0.frontier_eq] at h
  obtain ⟨⟨w, hw, rfl⟩, h1⟩ := h
  rw [mem_closedBall, dist_eq_norm] at hw
  refine ⟨w, rfl, hw.eq_of_not_lt fun h2 => h1 ?_⟩
  exact interior_maximal (image_mono ball_subset_closedBall)
    (OnePoint.isOpen_image_coe.2 isOpen_ball) ⟨w, by rwa [mem_ball, dist_eq_norm], rfl⟩

/-- The outside of a disc that contains all points with a margin has small mass. -/
theorem IsResolved.measure_le {ħ : ℝ} {Z : Finset ℂ} {ν : Measure ℂ} (h : IsResolved ħ Z ν) {c : ℂ}
    {R : ℝ} (hZ : ∀ z ∈ Z, ‖z - c‖ ≤ R / 4) : ν {w | R < ‖w - c‖} ≤ ENNReal.ofReal ħ := by
  have h1 : {w | R < ‖w - c‖} = ⋃ k : ℕ, {w | R < ‖w - c‖ ∧ ‖w - c‖ < k} := by
    ext w
    simp only [mem_ofPred, mem_iUnion, exists_and_left]
    exact ⟨fun hw => ⟨hw, exists_nat_gt _⟩, fun hw => hw.1⟩
  have h2 : Monotone fun k : ℕ => {w | R < ‖w - c‖ ∧ ‖w - c‖ < k} := fun k m hkm w hw =>
    ⟨hw.1, hw.2.trans_le (by exact_mod_cast hkm)⟩
  rw [h1, h2.measure_iUnion]
  exact iSup_le fun k => h c R k fun z hz => Or.inl (hZ z hz)

/-- An annulus free of points of `Z`, with a margin, as a cell. For `r < 0` it is a disc, and its
centre is in `Z`. -/
theorem exists_isOpen_ring {Z : Finset ℂ} {c x : ℂ} {r R : ℝ} (hx : r < ‖x - c‖ ∧ ‖x - c‖ < R)
    (hZ : ∀ z ∈ Z, ‖z - c‖ ≤ max r 0 / 4 ∨ 4 * R ≤ ‖z - c‖) (hc : r < 0 → c ∈ Z) :
    ∃ N : Set (OnePoint ℂ), IsOpen N ∧ ↑x ∈ N ∧ N ≠ univ ∧ (∀ ħ ν, IsResolved ħ Z ν →
      ν ((↑) ⁻¹' N \ ↑Z) ≤ ENNReal.ofReal ħ) ∧
        ∀ w' ∈ frontier N, ∃ w : ℂ, w' = w ∧ (‖w - c‖ = r ∨ ‖w - c‖ = R) := by
  have h1 : Continuous fun w : ℂ => ‖w - c‖ := by fun_prop
  refine ⟨(↑) '' {w : ℂ | r < ‖w - c‖ ∧ ‖w - c‖ < R},
    OnePoint.isOpen_image_coe.2 (isOpen_Ioo.preimage h1), ⟨x, hx, rfl⟩, fun h => ?_,
    fun ħ ν hν => (measure_mono fun w hw => ?_).trans (hν c (max r 0) R hZ),
    fun w' hw' => exists_eq_of_mem_frontier_ring hw'⟩
  · obtain ⟨w, -, hw⟩ := h.symm ▸ mem_univ ∞
    exact OnePoint.coe_ne_infty w hw
  · obtain ⟨⟨w', hw', h⟩, hwZ⟩ := hw
    obtain rfl := OnePoint.coe_injective h
    refine ⟨max_lt hw'.1 (norm_pos_iff.2 (sub_ne_zero.2 ?_)), hw'.2⟩
    rintro rfl
    exact hwZ (hc (by simpa using hw'.1))

variable {α : Type*} {l : Ultrafilter α}

/-- A function with finitely many values is constant along an ultrafilter. -/
theorem exists_eventually_eq {β : Type*} (f : α → β) {B : Set β} (hB : B.Finite)
    (h : ∀ a, f a ∈ B) : ∃ b, ∀ᶠ a in l, f a = b := by
  obtain ⟨b, -, hb⟩ := (Ultrafilter.eventually_exists_mem_iff (f := l) hB
    (P := fun b a => f a = b)).1 (Eventually.of_forall fun a => ⟨f a, h a, rfl⟩)
  exact ⟨b, hb⟩

/-- Finite sets of points of bounded size have **labels** along an ultrafilter, on which complex
conjugation acts. -/
theorem exists_labels {Z : α → Finset ℂ} {N : ℕ} (hN : ∀ a, (Z a).card ≤ N)
    (hZ : ∀ a, ∀ z ∈ Z a, conj z ∈ Z a) :
    ∃ (n : ℕ) (z : Fin n → α → ℂ) (π : Fin n → Fin n), ∀ᶠ a in l, (Z a).card = n ∧
      Injective (fun i => z i a) ∧ (∀ w, w ∈ Z a ↔ ∃ i, z i a = w) ∧
        ∀ i, z (π i) a = conj (z i a) := by
  obtain ⟨n, hn⟩ := exists_eventually_eq (l := l) (fun a => (Z a).card) (finite_Iic N) hN
  have h1 (a : α) : ∃ z : Fin n → ℂ, (Z a).card = n →
      Injective z ∧ ∀ w, w ∈ Z a ↔ ∃ i, z i = w := by
    by_cases h : (Z a).card = n
    · let e := Finset.equivFinOfCardEq h
      refine ⟨fun i => e.symm i, fun _ => ⟨Subtype.val_injective.comp e.symm.injective, fun w =>
        ⟨fun hw => ⟨e ⟨w, hw⟩, by simp⟩, ?_⟩⟩⟩
      rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z hz using h1
  have h2 (a : α) : ∃ π : Fin n → Fin n, (Z a).card = n → ∀ i, z a (π i) = conj (z a i) := by
    by_cases h : (Z a).card = n
    · choose π hπ using fun i => ((hz a h).2 _).1 (hZ a _ (((hz a h).2 _).2 ⟨i, rfl⟩))
      exact ⟨π, fun _ => hπ⟩
    · exact ⟨id, fun h' => absurd h' h⟩
  choose π hπ using h2
  obtain ⟨p, hp⟩ := exists_eventually_eq (l := l) π finite_univ fun a => mem_univ _
  exact ⟨n, fun i a => z a i, p, hn.and hp |>.mono fun a h => ⟨h.1, (hz a h.1).1, (hz a h.1).2,
    fun i => h.2 ▸ hπ a h.1 i⟩⟩

namespace Cluster

variable {n : ℕ} {z : Fin n → α → ℂ} {δ : ℝ} {S : Finset (Fin n)} {i : Fin n} {a : α}

/-- The plane in the coordinate of `S` without neighbourhoods of the ends. -/
def core (l : Ultrafilter α) (z : Fin n → α → ℂ) (δ : ℝ) (S : Finset (Fin n)) : Set ℂ :=
  {v | ‖v‖ ≤ 1 / δ ∧ ∀ i ∈ S, δ / 2 ≤ ‖v - endPoint l z S i‖}

theorem isCompactOff_core (hδ : 0 < δ) : IsCompactOff (ends l z S) (core l z δ S) := by
  constructor
  · refine (isCompact_closedBall (0 : ℂ) (1 / δ)).of_isClosed_subset ?_ fun v hv =>
      mem_closedBall_zero_iff.2 hv.1
    have h : core l z δ S = {v | ‖v‖ ≤ 1 / δ} ∩ ⋂ i ∈ S, {v | δ / 2 ≤ ‖v - endPoint l z S i‖} := by
      ext v
      simp [core]
    rw [h]
    exact (isClosed_le continuous_norm continuous_const).inter (isClosed_biInter fun i _ =>
      isClosed_le continuous_const (by fun_prop))
  · rintro v hv h
    obtain ⟨i, hi, rfl⟩ := coe_mem_ends.1 h
    have := hv.2 i hi
    rw [sub_self, norm_zero] at this
    linarith

/-- Small neighbourhoods of the ends lie in given ones. -/
theorem exists_margin {m : ℕ} {S : Fin m → Finset (Fin n)}
    {U : Fin m → OnePoint ℂ → Set (OnePoint ℂ)} (hU : ∀ i, ∀ e ∈ ends l z (S i), U i e ∈ 𝓝 e) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ (∀ (S : Finset (Fin n)) (i j : Fin n),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖) ∧
      ∀ i, (∀ v : ℂ, 1 / δ ≤ ‖v‖ → (v : OnePoint ℂ) ∈ U i ∞) ∧ ∀ k ∈ S i, ∀ v : ℂ,
        ‖v - endPoint l z (S i) k‖ < 2 * δ → (v : OnePoint ℂ) ∈ U i (endPoint l z (S i) k : ℂ) := by
  obtain ⟨δ₀, h0, h1, h2⟩ := exists_separation (l := l) (z := z)
  have h3 (i : Fin m) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v : ℂ, 1 / δ ≤ ‖v‖ → (v : OnePoint ℂ) ∈ U i ∞ := by
    have h := OnePoint.tendsto_coe_infty.eventually (hU i ∞ infty_mem_ends)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop,
      eventually_comap] at h
    obtain ⟨R, hR⟩ := eventually_atTop.1 h
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually_ge_atTop R] with δ hδ v hv
    rw [one_div] at hv
    exact hR _ (hδ.trans hv) v rfl
  have h4 (i : Fin m) (k : Fin n) (hk : k ∈ S i) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v : ℂ,
      ‖v - endPoint l z (S i) k‖ < 2 * δ → (v : OnePoint ℂ) ∈ U i (endPoint l z (S i) k : ℂ) := by
    have h := OnePoint.continuous_coe.continuousAt.eventually
      (hU i _ (coe_mem_ends.2 ⟨k, hk, rfl⟩))
    obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 h
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hε))] with δ hδ v hv
    refine h5 (lt_of_lt_of_le (by rwa [dist_eq_norm]) ?_)
    linarith [mem_Iio.1 hδ]
  have h5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < δ₀ := nhdsWithin_le_nhds (Iio_mem_nhds h0)
  obtain ⟨δ, ⟨⟨h6, h7⟩, h8⟩, h9⟩ := (((eventually_all.2 h3).and (eventually_all.2 fun i =>
    eventually_all.2 fun k => eventually_all.2 (h4 i k))).and h5).and self_mem_nhdsWithin |>.exists
  exact ⟨δ, h9, h8.trans h1, fun S i j h => by linarith [h2 S i j h], fun i => ⟨h6 i, h7 i⟩⟩

variable (hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a)
include hz

/-- The children of a cluster sit near their limits, and far from the other points. -/
theorem eventually_margins (hδ : 0 < δ) (hsep : ∀ (S : Finset (Fin n)) (i j : Fin n),
    point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖) :
    ∀ᶠ a in l, ∀ S, IsCluster l z S → 1 < S.card → 0 < radius z S a ∧ ∀ i ∈ S,
      ‖(mean z (child l z S i) a - mean z S a) / radius z S a - endPoint l z S i‖ < δ / 2 ∧
        ∀ k ∉ child l z S i, 4 * (δ * radius z S a) ≤ ‖z k a - mean z (child l z S i) a‖ := by
  simp only [eventually_all]
  intro S hS hc
  have h0 := eventually_radius_pos hz hc
  refine h0.and (eventually_all.2 fun i => eventually_all.2 fun hi => ?_)
  have h1 := tendsto_mean_sub_mean hz hc (hS.isCluster_child hz hc hi) (child_ssubset hz hc i)
    (mem_child hi)
  refine ((tendsto_iff_norm_sub_tendsto_zero.1 h1).eventually_lt_const (half_pos hδ)).and
    (eventually_all.2 fun k => eventually_all.2 fun hk => ?_)
  have h2 : ∀ᶠ a in l, 4 * δ ≤ ‖(z k a - mean z S a) / radius z S a -
      (mean z (child l z S i) a - mean z S a) / radius z S a‖ := by
    by_cases hkS : k ∈ S
    · refine (((tendsto_endPoint hz hc hkS).sub h1).norm.eventually_const_lt ?_).mono
        fun a => le_of_lt
      rw [endPoint_sub_endPoint hz hc hkS hi]
      exact hsep S k i fun h => hk (Finset.mem_filter.2 ⟨hkS, h⟩)
    · filter_upwards [(tendsto_norm_sub_mean_div_atTop hz hS hc hkS).eventually_ge_atTop
        (4 * δ + (‖endPoint l z S i‖ + 1)), h1.norm.eventually_lt_const (lt_add_one _)] with a h3 h4
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (radius_nonneg S a)]
      linarith
  filter_upwards [h0, h2] with a h3 h4
  rw [← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_real, Real.norm_of_nonneg h3.le,
    le_div_iff₀ h3] at h4
  linarith

/-- The circle round a cluster is near infinity in its coordinate. -/
theorem exists_mem_core_of_norm_eq_div (hδ : 0 < δ) (hδ' : δ < 1 / 4) (hc : 1 < S.card)
    (ha : 0 < radius z S a) {w : ℂ} (hw : ‖w - mean z S a‖ = radius z S a / δ) :
    ∃ v ∈ core l z δ S, ‖v‖ = 1 / δ ∧ w = mean z S a + radius z S a * v := by
  have h1 : (radius z S a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h2 : ‖(w - mean z S a) / radius z S a‖ = 1 / δ := by
    rw [norm_div, hw, Complex.norm_real, Real.norm_of_nonneg ha.le]
    field_simp
  have h3 : 4 < 1 / δ := by rw [lt_div_iff₀ hδ]; linarith
  refine ⟨(w - mean z S a) / radius z S a, ⟨h2.le, fun i hi => ?_⟩, h2, ?_⟩
  · have h4 := norm_sub_norm_le ((w - mean z S a) / radius z S a) (endPoint l z S i)
    have h5 := norm_endPoint_le hz hc hi
    linarith
  · rw [mul_div_cancel₀ _ h1]
    ring

/-- The circle round a child of a cluster is near its limit in the coordinate of the cluster. -/
theorem exists_mem_core_of_norm_eq_mul (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hsep : ∀ (S : Finset (Fin n)) (i j : Fin n),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖) (hc : 1 < S.card)
    (hi : i ∈ S) (ha : 0 < radius z S a)
    (h : ‖(mean z (child l z S i) a - mean z S a) / radius z S a - endPoint l z S i‖ < δ / 2)
    {w : ℂ} (hw : ‖w - mean z (child l z S i) a‖ = δ * radius z S a) :
    ∃ v ∈ core l z δ S, ‖v - endPoint l z S i‖ < 2 * δ ∧ w = mean z S a + radius z S a * v := by
  have h1 : (radius z S a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set v := (w - mean z S a) / radius z S a
  have h2 : ‖(w - mean z (child l z S i) a) / radius z S a‖ = δ := by
    rw [norm_div, hw, Complex.norm_real, Real.norm_of_nonneg ha.le]
    field_simp
  have h3 : v - endPoint l z S i = (w - mean z (child l z S i) a) / radius z S a +
      ((mean z (child l z S i) a - mean z S a) / radius z S a - endPoint l z S i) := by
    simp only [v]
    ring
  have h4 : ‖v - endPoint l z S i‖ < 3 / 2 * δ := by
    rw [h3]
    linarith [norm_add_le ((w - mean z (child l z S i) a) / radius z S a)
      ((mean z (child l z S i) a - mean z S a) / radius z S a - endPoint l z S i)]
  have h5 : δ / 2 ≤ ‖v - endPoint l z S i‖ := by
    rw [h3]
    linarith [norm_sub_le_norm_add ((w - mean z (child l z S i) a) / radius z S a)
      ((mean z (child l z S i) a - mean z S a) / radius z S a - endPoint l z S i)]
  have h6 : 4 < 1 / δ := by rw [lt_div_iff₀ hδ]; linarith
  refine ⟨v, ⟨?_, fun j hj => ?_⟩, by linarith, ?_⟩
  · linarith [norm_le_norm_add_norm_sub' v (endPoint l z S i), norm_endPoint_le hz hc hi]
  · have h7 := endPoint_sub_endPoint hz hc hi hj
    by_cases h8 : point l z S i = point l z S j
    · rw [h8, sub_self, sub_eq_zero] at h7
      rwa [← h7]
    · have h9 := hsep S i j h8
      rw [← h7] at h9
      have h10 := norm_sub_le_norm_sub_add_norm_sub (endPoint l z S i) v (endPoint l z S j)
      rw [norm_sub_rev (endPoint l z S i) v] at h10
      linarith
  · simp only [v]
    rw [mul_div_cancel₀ _ h1]
    ring

/-- **The cells.** Each point is in the core of a cluster, in the annulus or disc round a child, or
outside all clusters. -/
theorem exists_cell {m : ℕ} {S : Fin m → Finset (Fin n)}
    (hS : ∀ i, IsCluster l z (S i) ∧ 1 < (S i).card)
    (hS' : ∀ T, IsCluster l z T → 1 < T.card → ∃ i, S i = T) (hn : 1 < n)
    {U : Fin m → OnePoint ℂ → Set (OnePoint ℂ)} (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (hsep : ∀ (S : Finset (Fin n)) (i j : Fin n),
      point l z S i ≠ point l z S j → 4 * δ < ‖point l z S i - point l z S j‖)
    (hU : ∀ i, (∀ v : ℂ, 1 / δ ≤ ‖v‖ → (v : OnePoint ℂ) ∈ U i ∞) ∧ ∀ k ∈ S i, ∀ v : ℂ,
      ‖v - endPoint l z (S i) k‖ < 2 * δ → (v : OnePoint ℂ) ∈ U i (endPoint l z (S i) k : ℂ))
    {Z : Finset ℂ} (hZ : ∀ w, w ∈ Z ↔ ∃ i, z i a = w)
    (ha : ∀ S, IsCluster l z S → 1 < S.card → 0 < radius z S a ∧ ∀ i ∈ S,
      ‖(mean z (child l z S i) a - mean z S a) / radius z S a - endPoint l z S i‖ < δ / 2 ∧
        ∀ k ∉ child l z S i, 4 * (δ * radius z S a) ≤ ‖z k a - mean z (child l z S i) a‖)
    (w : OnePoint ℂ) : (∃ i, ∃ v ∈ core l z δ (S i),
        w = ((mean z (S i) a + radius z (S i) a * v : ℂ) : OnePoint ℂ)) ∨
      ∃ N, IsOpen N ∧ w ∈ N ∧ N ≠ univ ∧
        (∀ ħ ν, IsResolved ħ Z ν → ν ((↑) ⁻¹' N \ ↑Z) ≤ ENNReal.ofReal ħ) ∧
        ∃ i, ∃ e ∈ ends l z (S i), ∃ j, ∃ e' ∈ ends l z (S j), ∀ w' ∈ frontier N,
          (∃ v ∈ core l z δ (S i), (v : OnePoint ℂ) ∈ U i e ∧
            w' = ((mean z (S i) a + radius z (S i) a * v : ℂ) : OnePoint ℂ)) ∨
          ∃ v ∈ core l z δ (S j), (v : OnePoint ℂ) ∈ U j e' ∧
            w' = ((mean z (S j) a + radius z (S j) a * v : ℂ) : OnePoint ℂ) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hr (T : Finset (Fin n)) : radius z T a ≤ radius z T a / δ / 4 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (radius_nonneg T a) (by linarith)
  -- the circle round a cluster
  have hin (i : Fin m) {x : ℂ} (hx : ‖x - mean z (S i) a‖ = radius z (S i) a / δ) :
      ∃ v ∈ core l z δ (S i), (v : OnePoint ℂ) ∈ U i ∞ ∧
        (x : OnePoint ℂ) = ((mean z (S i) a + radius z (S i) a * v : ℂ) : OnePoint ℂ) := by
    obtain ⟨v, hv, h1, rfl⟩ := exists_mem_core_of_norm_eq_div hz hδ hδ' (hS i).2
      (ha _ (hS i).1 (hS i).2).1 hx
    exact ⟨v, hv, (hU i).1 v h1.ge, rfl⟩
  -- the circle round a child
  have hout (i : Fin m) {k : Fin n} (hk : k ∈ S i) {x : ℂ}
      (hx : ‖x - mean z (child l z (S i) k) a‖ = δ * radius z (S i) a) :
      ∃ v ∈ core l z δ (S i), (v : OnePoint ℂ) ∈ U i (endPoint l z (S i) k : ℂ) ∧
        (x : OnePoint ℂ) = ((mean z (S i) a + radius z (S i) a * v : ℂ) : OnePoint ℂ) := by
    obtain ⟨v, hv, h1, rfl⟩ := exists_mem_core_of_norm_eq_mul hz hδ hδ' hsep (hS i).2 hk
      (ha _ (hS i).1 (hS i).2).1 ((ha _ (hS i).1 (hS i).2).2 k hk).1 hx
    exact ⟨v, hv, (hU i).2 k hk v h1, rfl⟩
  obtain ⟨i₀, hi₀⟩ := hS' Finset.univ isCluster_univ (by simpa using hn)
  by_cases hw : w ∈ ((↑) '' closedBall (mean z (S i₀) a) (radius z (S i₀) a / δ) : Set (OnePoint ℂ))
  · obtain ⟨x, hx, rfl⟩ := hw
    obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun T => IsCluster l z T ∧ 1 < T.card ∧
        ‖x - mean z T a‖ ≤ radius z T a / δ) Finset.card ⟨S i₀, Finset.mem_filter.2
          ⟨Finset.mem_univ _, (hS i₀).1, (hS i₀).2, by rwa [mem_closedBall, dist_eq_norm] at hx⟩⟩
    obtain ⟨-, hT, hc, hxT⟩ := Finset.mem_filter.1 hT
    obtain ⟨i, rfl⟩ := hS' T hT hc
    obtain ⟨h0, h1⟩ := ha _ hT hc
    have h2 : (radius z (S i) a : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have h3 : x = mean z (S i) a +
        radius z (S i) a * ((x - mean z (S i) a) / radius z (S i) a) := by
      rw [mul_div_cancel₀ _ h2]
      ring
    by_cases h4 : ∀ k ∈ S i,
        δ / 2 ≤ ‖(x - mean z (S i) a) / radius z (S i) a - endPoint l z (S i) k‖
    · refine Or.inl ⟨i, _, ⟨?_, h4⟩, congrArg _ h3⟩
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_le_iff₀ h0]
      exact hxT.trans_eq (by ring)
    push Not at h4
    obtain ⟨k, hk, h4⟩ := h4
    have h5 : ‖x - mean z (child l z (S i) k) a‖ < δ * radius z (S i) a := by
      have h6 : (x - mean z (child l z (S i) k) a) / radius z (S i) a =
          ((x - mean z (S i) a) / radius z (S i) a - endPoint l z (S i) k) -
            ((mean z (child l z (S i) k) a - mean z (S i) a) / radius z (S i) a -
              endPoint l z (S i) k) := by ring
      have h7 := (norm_sub_le _ _).trans_lt (add_lt_add h4 (h1 k hk).1)
      rwa [← h6, add_halves, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le,
        div_lt_iff₀ h0] at h7
    have hT' := hT.isCluster_child hz hc hk
    by_cases hc' : 1 < (child l z (S i) k).card
    · have h6 : radius z (child l z (S i) k) a / δ < ‖x - mean z (child l z (S i) k) a‖ := by
        by_contra! h
        exact (Finset.card_lt_card (child_ssubset hz hc k)).not_ge (hmin _ (Finset.mem_filter.2
          ⟨Finset.mem_univ _, hT', hc', h⟩))
      obtain ⟨j, hj⟩ := hS' _ hT' hc'
      have h7 (w : ℂ) (hw : w ∈ Z) : ‖w - mean z (child l z (S i) k) a‖ ≤
          max (radius z (child l z (S i) k) a / δ) 0 / 4 ∨
            4 * (δ * radius z (S i) a) ≤ ‖w - mean z (child l z (S i) k) a‖ := by
        obtain ⟨b, rfl⟩ := (hZ w).1 hw
        by_cases hb : b ∈ child l z (S i) k
        · exact Or.inl ((norm_sub_mean_le hb a).trans ((hr _).trans
            (div_le_div_of_nonneg_right (le_max_left _ _) zero_le_four)))
        · exact Or.inr ((h1 k hk).2 b hb)
      obtain ⟨N, hN, hxN, hNu, hν, hf⟩ := exists_isOpen_ring ⟨h6, h5⟩ h7
        fun h => absurd h (div_nonneg (radius_nonneg _ a) hδ.le).not_gt
      refine Or.inr ⟨N, hN, hxN, hNu, hν, j, ∞, infty_mem_ends, i, (endPoint l z (S i) k : ℂ),
        coe_mem_ends.2 ⟨k, hk, rfl⟩, fun w' hw' => ?_⟩
      obtain ⟨y, rfl, hy | hy⟩ := hf w' hw'
      · exact Or.inl (hin j (by rwa [hj]))
      · exact Or.inr (hout i hk hy)
    · have h6 : child l z (S i) k = {k} := Finset.eq_singleton_iff_unique_mem.2 ⟨mem_child hk,
        fun b hb => Finset.card_le_one.1 (not_lt.1 hc') b hb k (mem_child hk)⟩
      have h7 : mean z {k} a = z k a := by simp [mean]
      have h8 (w : ℂ) (hw : w ∈ Z) : ‖w - mean z (child l z (S i) k) a‖ ≤ max (-1) 0 / 4 ∨
            4 * (δ * radius z (S i) a) ≤ ‖w - mean z (child l z (S i) k) a‖ := by
        obtain ⟨b, rfl⟩ := (hZ w).1 hw
        by_cases hb : b ∈ child l z (S i) k
        · refine Or.inl ?_
          rw [h6, Finset.mem_singleton] at hb
          rw [h6, h7, hb]
          simp
        · exact Or.inr ((h1 k hk).2 b hb)
      obtain ⟨N, hN, hxN, hNu, hν, hf⟩ := exists_isOpen_ring
        ⟨by linarith [norm_nonneg (x - mean z (child l z (S i) k) a)], h5⟩ h8
        fun _ => (hZ _).2 ⟨k, by rw [h6, h7]⟩
      refine Or.inr ⟨N, hN, hxN, hNu, hν, i, (endPoint l z (S i) k : ℂ),
        coe_mem_ends.2 ⟨k, hk, rfl⟩, i, (endPoint l z (S i) k : ℂ),
        coe_mem_ends.2 ⟨k, hk, rfl⟩, fun w' hw' => ?_⟩
      obtain ⟨y, rfl, hy | hy⟩ := hf w' hw'
      · linarith [norm_nonneg (y - mean z (child l z (S i) k) a)]
      · exact Or.inr (hout i hk hy)
  · have h0 := ((isCompact_closedBall (mean z (S i₀) a) (radius z (S i₀) a / δ)).image
      (OnePoint.continuous_coe (X := ℂ))).isClosed
    refine Or.inr ⟨_, h0.isOpen_compl, hw, fun h => ?_,
      fun ħ ν hν => (measure_mono fun x hx => ?_).trans
        (hν.measure_le (c := mean z (S i₀) a) (R := radius z (S i₀) a / δ) fun w hw => ?_),
      i₀, ∞, infty_mem_ends, i₀, ∞, infty_mem_ends, fun w' hw' => ?_⟩
    · have h1 : ((mean z (S i₀) a : ℂ) : OnePoint ℂ) ∈ _ := h.symm ▸ mem_univ _
      exact h1 ⟨_, mem_closedBall_self (div_nonneg (radius_nonneg _ a) hδ.le), rfl⟩
    · by_contra h
      refine hx.1 ⟨x, ?_, rfl⟩
      rw [mem_closedBall, dist_eq_norm]
      exact not_lt.1 h
    · obtain ⟨b, rfl⟩ := (hZ w).1 hw
      exact (norm_sub_mean_le (by rw [hi₀]; exact Finset.mem_univ b) a).trans (hr _)
    · obtain ⟨y, rfl, hy⟩ := exists_eq_of_mem_frontier_compl hw'
      exact Or.inl (hin i₀ hy)

end Cluster

open Cluster in
/-- **Finite sets of points of the plane have scales.** -/
theorem exists_isScaling (l : Ultrafilter α) {Z : α → Finset ℂ} {N : ℕ}
    (hN : ∀ a, (Z a).card ≤ N) (h1 : ∀ a, 1 < (Z a).card) (hZ : ∀ a, ∀ z ∈ Z a, conj z ∈ Z a) :
    ∃ (m : ℕ) (s : Fin m → Fin m) (c : Fin m → α → ℂ) (r : Fin m → α → ℝ)
      (E : Fin m → Finset (OnePoint ℂ)), IsScaling (l : Filter α) Z s c r E := by
  classical
  obtain ⟨n, z, π, h⟩ := exists_labels (l := l) hN hZ
  have hn : 1 < n := by
    obtain ⟨a, ha⟩ := h.exists
    exact (h1 a).trans_eq ha.1
  have hz : Pairwise fun i j => ∀ᶠ a in l, z i a ≠ z j a := fun i j hij =>
    h.mono fun a ha h' => hij (ha.2.1 h')
  have hc : ∀ᶠ a in l, ∀ i, z (π i) a = conj (z i a) := h.mono fun a ha => ha.2.2.2
  have hπ : Involutive π := fun i => by
    obtain ⟨a, ha⟩ := h.exists
    refine ha.2.1 ?_
    simp only [ha.2.2.2, Complex.conj_conj]
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {S : Finset (Fin n) // IsCluster l z S ∧ 1 < S.card}
  let σ (S : {S : Finset (Fin n) // IsCluster l z S ∧ 1 < S.card}) :
      {S : Finset (Fin n) // IsCluster l z S ∧ 1 < S.card} :=
    ⟨S.1.image π, isCluster_image hπ hc S.2.1,
      S.2.2.trans_eq (Finset.card_image_of_injective _ hπ.injective).symm⟩
  let S (i : Fin m) : Finset (Fin n) := (e.symm i).1
  have hS (i : Fin m) : IsCluster l z (S i) ∧ 1 < (S i).card := (e.symm i).2
  have hS' (T : Finset (Fin n)) (hT : IsCluster l z T) (hT' : 1 < T.card) : ∃ i, S i = T :=
    ⟨e ⟨T, hT, hT'⟩, by simp [S]⟩
  have hs (i : Fin m) : S (e (σ (e.symm i))) = (S i).image π := by simp [S, σ]
  refine ⟨m, fun i => e (σ (e.symm i)), fun i => mean z (S i), fun i => radius z (S i),
    fun i => ends l z (S i), ?_⟩
  constructor
  · intro i
    refine e.symm.injective (Subtype.ext ?_)
    simp [σ, Finset.image_image, hπ.comp_self]
  · filter_upwards [hc, eventually_all.2 fun i => eventually_radius_pos hz (hS i).2] with a ha h2 i
    rw [hs]
    exact ⟨h2 i, mean_image hπ ha, radius_image ha⟩
  · exact fun i => infty_mem_ends
  · intro i v hv
    obtain ⟨k, hk, rfl⟩ := coe_mem_ends.1 hv
    rw [hs]
    exact coe_mem_ends.2 ⟨π k, Finset.mem_image_of_mem π hk, endPoint_image hz hπ hc (hS i).2 hk⟩
  · intro i K hK
    filter_upwards [h, eventually_mean_add_ne hz (hS i).1 (hS i).2 hK] with a h2 h3 v hv h4
    obtain ⟨k, hk⟩ := (h2.2.2.1 _).1 h4
    exact h3 v hv k hk.symm
  · intro i j K K' hij hK hK'
    exact eventually_ne_of_ne hz (hS i).1 (hS i).2 (hS j).1 (hS j).2
      (fun h' => hij (e.symm.injective (Subtype.ext h'))) hK hK'
  · intro U hU
    obtain ⟨δ, hδ, hδ', hsep, hδU⟩ := exists_margin hU
    refine ⟨fun i => core l z δ (S i), fun i => isCompactOff_core hδ, ?_⟩
    filter_upwards [h, eventually_margins hz hδ hsep] with a h2 h3 w
    exact exists_cell hz hS hS' hn hδ hδ' hsep hδU h2.2.2.1 h3 w

end BareCurves
