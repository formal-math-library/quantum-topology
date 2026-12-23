/-
Neighbourhoods of unordered tuples of points.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.SymmetricProduct
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Neighbourhoods of unordered tuples

Tuples with the right number of points near each point of a tuple are near this tuple. Tuples that
agree off a small disc are near each other.

## Main results

* `FloerAnalysis.exists_forall_exists_points_eq`: neighbourhoods of a tuple.
* `FloerAnalysis.exists_forall_mem_of_count_eq`: tuples that agree off a small disc.
-/

open Filter Metric Set SymmetricProductSpace Topology

noncomputable section

namespace FloerAnalysis

open Classical in
/-- **Neighbourhoods of a tuple**: tuples with the right number of points near each of its points
lie near it. -/
theorem exists_forall_exists_points_eq {S : Type*} [TopologicalSpace S] {g : ℕ}
    {w : SymmetricProductSpace S g} {U : Set (SymmetricProductSpace S g)} (hU : U ∈ 𝓝 w) :
    ∃ V : S → Set S, (∀ p, V p ∈ 𝓝 p) ∧ ∀ m : S → Multiset S, (∀ p ∈ points w,
      (m p).card = (points w).count p ∧ ∀ q ∈ m p, q ∈ V p) →
        ∃ w' ∈ U, points w' = ∑ p ∈ (points w).toFinset, m p := by
  obtain ⟨f, rfl⟩ := mk_surjective w
  have h1 := SymmetricProductSpace.mk.continuous.tendsto f hU
  rw [nhds_pi, Filter.mem_map] at h1
  obtain ⟨I, hI, V, hV, h2⟩ := Filter.mem_pi.1 h1
  refine ⟨fun p => ⋂ i ∈ {i | f i = p}, V i, fun p => (biInter_mem (toFinite _)).2 fun i hi =>
    hi ▸ hV i, fun m hm => ?_⟩
  -- pairs of a point of the tuple and a point near it
  let L : Multiset (S × S) :=
    ∑ p ∈ (points (SymmetricProductSpace.mk f)).toFinset, (m p).map (Prod.mk p)
  have hL1 : L.map Prod.fst = points (SymmetricProductSpace.mk f) := by
    refine (map_sum (Multiset.mapAddMonoidHom Prod.fst) _ _).trans ?_
    refine (Finset.sum_congr rfl fun p hp => ?_).trans
      (Multiset.toFinset_sum_count_nsmul_eq (points (SymmetricProductSpace.mk f)))
    rw [← (hm p (Multiset.mem_toFinset.1 hp)).1]
    simp [Multiset.nsmul_singleton]
  have hL2 : L.map Prod.snd = ∑ p ∈ (points (SymmetricProductSpace.mk f)).toFinset, m p := by
    refine (map_sum (Multiset.mapAddMonoidHom Prod.snd) _ _).trans
      (Finset.sum_congr rfl fun p _ => ?_)
    simp
  obtain ⟨l, hl⟩ := mk_surjective (⟨L, by
    rw [← Multiset.card_map Prod.fst, hL1, card_points]⟩ : SymmetricProductSpace (S × S) g)
  have hl' : points (SymmetricProductSpace.mk l) = L := congrArg points hl
  have h3 (k : S × S → S) : points (SymmetricProductSpace.mk (k ∘ l)) = L.map k := by
    rw [← hl', points_mk, points_mk, Multiset.map_coe, List.map_ofFn]
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff (Prod.fst ∘ l) f).1
    (SymmetricProductSpace.ext ((h3 _).trans hL1))
  refine ⟨SymmetricProductSpace.mk (Prod.snd ∘ l ∘ σ), h2 fun i _ => ?_, ?_⟩
  · have h4 : l (σ i) ∈ L := by
      rw [← hl']
      exact mem_points_mk.2 ⟨σ i, rfl⟩
    obtain ⟨p, hp, h5⟩ := Multiset.mem_sum.1 h4
    obtain ⟨q, hq, h6⟩ := Multiset.mem_map.1 h5
    have h7 := (hm p (Multiset.mem_toFinset.1 hp)).2 q hq
    have h8 : f i = p := (congrFun hσ i).trans (congrArg Prod.fst h6).symm
    have h9 : (Prod.snd ∘ l ∘ σ) i = q := (congrArg Prod.snd h6).symm
    rw [h9]
    exact mem_iInter₂.1 h7 i h8
  · rw [← hL2, ← h3]
    exact congrArg points
      ((SymmetricProductSpace.mk_eq_mk_iff (Prod.snd ∘ l) (Prod.snd ∘ l ∘ σ)).2 ⟨σ, rfl⟩).symm

open Classical in
/-- Tuples that agree off the set `Δ` are given by families that agree off `Δ`. -/
theorem exists_forall_eq_or_mem {S : Type*} [TopologicalSpace S] {g : ℕ}
    {w w' : SymmetricProductSpace S g} {Δ : Set S}
    (h : ∀ p ∉ Δ, (points w).count p = (points w').count p) :
    ∃ f f' : Fin g → S, SymmetricProductSpace.mk f = w ∧ SymmetricProductSpace.mk f' = w' ∧
      ∀ i, f i = f' i ∨ f i ∈ Δ ∧ f' i ∈ Δ := by
  have h1 : (points w).filter (· ∉ Δ) = (points w').filter (· ∉ Δ) := Multiset.ext.2 fun p => by
    by_cases hp : p ∈ Δ
    · simp [hp]
    · simp [hp, h p hp]
  have h2 : Multiset.Rel (fun p q => p = q ∨ p ∈ Δ ∧ q ∈ Δ) (points w) (points w') := by
    rw [← Multiset.filter_add_not (· ∈ Δ) (points w), ← Multiset.filter_add_not (· ∈ Δ) (points w'),
      h1]
    refine .add (Multiset.rel_of_forall (fun p q hp hq => .inr ⟨(Multiset.mem_filter.1 hp).2,
      (Multiset.mem_filter.1 hq).2⟩) ?_) (Multiset.rel_refl_of_refl_on fun p _ => .inl rfl)
    have h3 := congrArg Multiset.card (Multiset.filter_add_not (· ∈ Δ) (points w))
    have h4 := congrArg Multiset.card (Multiset.filter_add_not (· ∈ Δ) (points w'))
    rw [Multiset.card_add, card_points] at h3 h4
    rw [h1] at h3
    omega
  obtain ⟨L, hL1, hL2, hL⟩ : ∃ L : Multiset (S × S), L.map Prod.fst = points w ∧
      L.map Prod.snd = points w' ∧ ∀ p ∈ L, p.1 = p.2 ∨ p.1 ∈ Δ ∧ p.2 ∈ Δ := by
    revert h2
    generalize points w = s
    generalize points w' = t
    intro h2
    induction h2 with
    | zero => exact ⟨0, by simp⟩
    | @cons p q s t hpq _ ih =>
      obtain ⟨L, h3, h4, h5⟩ := ih
      exact ⟨(p, q) ::ₘ L, by simp [h3], by simp [h4], by simpa using ⟨hpq, by simpa using h5⟩⟩
  obtain ⟨l, hl⟩ := mk_surjective (⟨L, by
    rw [← Multiset.card_map Prod.fst, hL1, card_points]⟩ : SymmetricProductSpace (S × S) g)
  have hl' : points (SymmetricProductSpace.mk l) = L := congrArg points hl
  have h3 (k : S × S → S) : points (SymmetricProductSpace.mk (k ∘ l)) = L.map k := by
    rw [← hl', points_mk, points_mk, Multiset.map_coe, List.map_ofFn]
  exact ⟨Prod.fst ∘ l, Prod.snd ∘ l, SymmetricProductSpace.ext ((h3 _).trans hL1),
    SymmetricProductSpace.ext ((h3 _).trans hL2), fun i =>
      hL (l i) (hl' ▸ mem_points_mk.2 ⟨i, rfl⟩)⟩

open Classical in
/-- **Points near the basepoint** do not matter: tuples that agree off a small disc are near each
other. -/
theorem exists_forall_mem_of_count_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {c : OpenPartialHomeomorph S ℂ} {g : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : 0 ∈ c.target)
    {O : Set (SymmetricProductSpace S g × SymmetricProductSpace S g)} (hO : ∀ w, O ∈ 𝓝 (w, w)) :
    ∃ R ∈ Ioc 0 ρ, ∃ O' : Set (SymmetricProductSpace S g × SymmetricProductSpace S g),
      (∀ w, O' ∈ 𝓝 (w, w)) ∧ ∀ w w' v, (∀ p ∉ c.symm '' closedBall 0 R,
        (points w).count p = (points w').count p) → (w', v) ∈ O' → (w, v) ∈ O := by
  have : CompactSpace (SymmetricProductSpace S g) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Nonempty S := ⟨c.symm 0⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  have := ChartedSpace.secondCountable_of_sigmaCompact (Fin g → ℂ) (SymmetricProductSpace S g)
  let _ := TopologicalSpace.metrizableSpaceMetric (SymmetricProductSpace S g)
  by_contra! h
  have h0 (k : ℕ) := h (ρ / (k + 1)) ⟨by positivity, div_le_self hρ.le (by simp)⟩
    {z | dist z.1 z.2 < 1 / (k + 1)} fun w =>
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
        rw [mem_ofPred_eq, dist_self]
        positivity)
  choose w w' v h1 h2 h3 using h0
  choose f f' hf hf' hff using fun k => exists_forall_eq_or_mem (h1 k)
  obtain ⟨x, -, φ, hφ, hx⟩ := isCompact_univ.tendsto_subseq (x := f) fun _ => mem_univ _
  -- the discs are small
  have h4 {B : Set S} (hB : B ∈ 𝓝 (c.symm 0)) :
      ∀ᶠ k in atTop, c.symm '' closedBall 0 (ρ / (φ k + 1)) ⊆ B := by
    obtain ⟨δ, hδ, h4⟩ := nhds_basis_closedBall.mem_iff.1 (c.continuousAt_symm hc hB)
    have h5 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ).comp hφ.tendsto_atTop
    rw [mul_zero] at h5
    filter_upwards [h5.eventually_le_const hδ] with k hk
    refine image_subset_iff.2 ((closedBall_subset_closedBall ?_).trans h4)
    simpa [div_eq_mul_inv] using hk
  have hx' : Tendsto (f' ∘ φ) atTop (𝓝 x) := tendsto_pi_nhds.2 fun i V hV => by
    have h5 := tendsto_pi_nhds.1 hx i
    change ∀ᶠ k in atTop, f' (φ k) i ∈ V
    obtain h6 | h6 := eq_or_ne (x i) (c.symm 0)
    · filter_upwards [h5 hV, h4 (h6 ▸ hV)] with k h7 h8
      obtain h9 | h9 := hff (φ k) i
      · exact h9 ▸ h7
      · exact h8 h9.2
    · obtain ⟨A, B, hA, hB, hxA, hzB, hAB⟩ := t2_separation h6
      filter_upwards [h5 hV, h5 (hA.mem_nhds hxA), h4 (hB.mem_nhds hzB)] with k h7 h8 h9
      obtain h10 | h10 := hff (φ k) i
      · exact h10 ▸ h7
      · exact absurd (h9 h10.1) (disjoint_left.1 hAB h8)
  have h5 : Tendsto (fun k => w (φ k)) atTop (𝓝 (SymmetricProductSpace.mk x)) :=
    ((SymmetricProductSpace.mk.continuous.tendsto x).comp hx).congr fun k => hf _
  have h6 : Tendsto (fun k => w' (φ k)) atTop (𝓝 (SymmetricProductSpace.mk x)) :=
    ((SymmetricProductSpace.mk.continuous.tendsto x).comp hx').congr fun k => hf' _
  have h7 := h6.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => (h2 (φ k)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
  obtain ⟨k, hk⟩ := ((h5.prodMk_nhds h7).eventually_mem (hO _)).exists
  exact h3 _ hk

end FloerAnalysis
