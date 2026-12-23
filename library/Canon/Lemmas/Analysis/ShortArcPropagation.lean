/-
Propagating small displacements along an arc, and the diameter of a covered connected set.
-/
import Canon.Lemmas.Analysis.ShortArc
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UnitInterval

/-!
# Propagation along an arc

If locally along an interval the points over nearby parameters can be matched at a distance given
by the integral of a density, then so they are over the whole interval.  A preconnected set covered
by `n` balls of radius `r` has diameter at most `2 n r`.  A periodic density integrates over an
interval of at most two periods to at most twice its integral over one.

## Main results

* `Analysis.ShortArc.edist_fibres_le`: the propagation.
* `Analysis.ShortArc.dist_le_of_subset_biUnion`: the diameter.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Real

noncomputable section

namespace Analysis.ShortArc

variable {G : Type*} [PseudoMetricSpace G]

/-- A preconnected set covered by `n` closed balls of radius `r` has diameter at most `2 n r`. -/
theorem dist_le_of_subset_biUnion {s : Set G} (hs : IsPreconnected s) {n : ℕ} {c : Fin n → G}
    {r : ℝ} (hr : 0 ≤ r) (hcov : ∀ x ∈ s, ∃ i, dist x (c i) ≤ r) {a b : G} (ha : a ∈ s)
    (hb : b ∈ s) : dist a b ≤ 2 * n * r := by
  have hI : Icc (0 : ℝ) (dist a b) ⊆ ⋃ i, Metric.closedBall (dist (c i) a) r := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := (hs.image (fun x => dist x a) (by fun_prop)).Icc_subset
      ⟨a, ha, dist_self a⟩ ⟨b, hb, dist_comm b a⟩ ht
    obtain ⟨i, hi⟩ := hcov x hx
    refine mem_iUnion.2 ⟨i, Metric.mem_closedBall.2 ?_⟩
    rw [Real.dist_eq]
    exact (abs_dist_sub_le x (c i) a).trans hi
  have h := (measure_mono hI).trans (measure_iUnion_fintype_le volume _)
  simp only [Real.volume_Icc, Real.volume_closedBall, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  linarith

/-- A periodic density integrates over a shifted interval of one period at most twice as much. -/
theorem setLIntegral_Ioo_le_of_periodic {h : ℝ → ℝ≥0∞} (hper : Function.Periodic h (2 * π))
    {a b : ℝ} (ha : -π ≤ a) (hb : b ≤ 3 * π) :
    ∫⁻ t in Ioo a b, h t ≤ 2 * ∫⁻ t in Ioo (-π) π, h t := by
  have hsub : Ioo a b ⊆ Ioo (-π) π ∪ ({π} ∪ Ioo π (3 * π)) := fun t ht => by
    rcases lt_trichotomy t π with h | h | h
    · exact .inl ⟨ha.trans_lt ht.1, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h, ht.2.trans_le hb⟩)
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [two_mul]
  refine add_le_add le_rfl ((lintegral_union_le _ _ _).trans (le_of_eq ?_))
  rw [setLIntegral_measure_zero _ _ Real.volume_singleton, zero_add]
  have h' := (measurePreserving_add_right volume (2 * π)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight _) h (Ioo π (3 * π))
  rw [preimage_add_const_Ioo] at h'
  rw [← h', show π - 2 * π = -π by ring, show 3 * π - 2 * π = π by ring]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t _ => hper t

/-- **Propagation.** Over the parameters of an interval, if the points over the parameters of
every short subinterval are matched, at a distance bounded by the integral of `h` over it, then
those over any two parameters are. -/
theorem edist_fibres_le {α : Type*} {F : ℝ → Set α} {f : α → G} {h : ℝ → ℝ≥0∞} {I : Set ℝ}
    (hI : I.OrdConnected)
    (hloc : ∀ t₀ ∈ I, ∀ᶠ p in 𝓝[I ×ˢ I] (t₀, t₀), p.1 ≤ p.2 →
      (∀ q ∈ F p.1, ∃ q' ∈ F p.2, edist (f q) (f q') ≤ ∫⁻ t in Ioo p.1 p.2, h t) ∧
        ∀ q ∈ F p.2, ∃ q' ∈ F p.1, edist (f q) (f q') ≤ ∫⁻ t in Ioo p.1 p.2, h t)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ∀ q ∈ F a, ∃ q' ∈ F b, edist (f q) (f q') ≤ ∫⁻ t in Ioo (min a b) (max a b), h t := by
  set R : ℝ → ℝ → Prop := fun a b =>
    (∀ q ∈ F a, ∃ q' ∈ F b, edist (f q) (f q') ≤ ∫⁻ t in Ioo a b, h t) ∧
      ∀ q ∈ F b, ∃ q' ∈ F a, edist (f q) (f q') ≤ ∫⁻ t in Ioo a b, h t
  have hadd : ∀ a b c : ℝ, a ≤ b → b ≤ c →
      (∫⁻ t in Ioo a b, h t) + ∫⁻ t in Ioo b c, h t ≤ ∫⁻ t in Ioo a c, h t := fun a b c hab hbc => by
    rw [← lintegral_union measurableSet_Ioo (disjoint_left.2 fun t h1 h2 => (h1.2.trans h2.1).false)]
    exact lintegral_mono_set (union_subset (Ioo_subset_Ioo_right hbc) (Ioo_subset_Ioo_left hab))
  suffices key : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → R a b by
    intro q hq
    rcases le_total a b with hab | hab
    · simpa [hab] using (key a ha b hb hab).1 q hq
    · simpa [hab] using (key b hb a ha hab).2 q hq
  intro a ha b hb hab
  have hJ : Icc a b ⊆ I := hI.out ha hb
  have hU : ∀ t₀ : Icc a b, ∃ U : Set ℝ, IsOpen U ∧ (t₀ : ℝ) ∈ U ∧
      ∀ s ∈ U ∩ I, ∀ t ∈ U ∩ I, s ≤ t → R s t := fun t₀ => by
    obtain ⟨W, hW, hW'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hloc t₀ (hJ t₀.2))
    rw [nhds_prod_eq, mem_prod_self_iff] at hW
    obtain ⟨U, hU, hUW⟩ := hW
    obtain ⟨U', hU'U, hU', htU'⟩ := mem_nhds_iff.1 hU
    exact ⟨U', hU', htU', fun s hs t ht hst =>
      hW' ⟨hUW (mk_mem_prod (hU'U hs.1) (hU'U ht.1)), hs.2, ht.2⟩ hst⟩
  choose U hUo hUt hUR using hU
  obtain ⟨τ, hτ0, hτm, ⟨m, hm⟩, hτ⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun i : Icc a b => Subtype.val ⁻¹' U i)
    (fun i => (hUo i).preimage continuous_subtype_val) fun x _ => mem_iUnion.2 ⟨x, hUt x⟩
  have hind : ∀ n, R a (τ n) := by
    intro n
    induction n with
    | zero =>
      simp only [R, show ((τ 0 : Icc a b) : ℝ) = a by rw [hτ0]]
      exact ⟨fun q hq => ⟨q, hq, by simp⟩, fun q hq => ⟨q, hq, by simp⟩⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := hτ n
      have hle : (τ n : ℝ) ≤ τ (n + 1) := hτm n.le_succ
      have hs : R (τ n) (τ (n + 1)) := hUR i _ ⟨hi ⟨le_rfl, hle⟩, hJ (τ n).2⟩ _
        ⟨hi ⟨hle, le_rfl⟩, hJ (τ (n + 1)).2⟩ hle
      have hsum := hadd a _ _ (τ n).2.1 hle
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · obtain ⟨q₁, hq₁, h1⟩ := ih.1 q hq
        obtain ⟨q₂, hq₂, h2⟩ := hs.1 q₁ hq₁
        exact ⟨q₂, hq₂, (edist_triangle _ (f q₁) _).trans ((add_le_add h1 h2).trans hsum)⟩
      · obtain ⟨q₁, hq₁, h1⟩ := hs.2 q hq
        obtain ⟨q₂, hq₂, h2⟩ := ih.2 q₁ hq₁
        exact ⟨q₂, hq₂, (edist_triangle _ (f q₁) _).trans
          ((add_le_add h1 h2).trans (by rw [add_comm]; exact hsum))⟩
  simpa [hm m le_rfl] using hind m

end Analysis.ShortArc
