/-
The sides of a two-sided hypersurface which bounds a closed set.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sides of a collared hypersurface

Let `e : S × ℝ → X` be an open embedding with `S` connected. A closed proper subset of the
connected space `X` with interior points and frontier on the level `S × {0}` holds exactly one
half of the collar. A connected closed set that also holds one half lies inside it or meets it
only in the level, according to the halves.

## Main results

* `Manifold3.CompressibleTorus.side_or_side`
* `Manifold3.CompressibleTorus.subset_of_sides`, `Manifold3.CompressibleTorus.inter_subset_of_sides`
* `Manifold3.CompressibleTorus.exists_shrink`
-/

noncomputable section

open Set Topology Function

namespace Manifold3.CompressibleTorus

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {e : S × ℝ → X}

/-- The half of a collar of the sign of `ε` has every point of the level in its closure. -/
theorem level_mem_closure_half (he : Continuous e) {ε : ℝ} (hε : ε ≠ 0) (x : S) :
    e (x, 0) ∈ closure (e '' (univ ×ˢ {t | 0 < ε * t})) := by
  have hc : Continuous fun s : ℝ => e (x, ε * s) := he.comp (by fun_prop)
  have h := mem_closure_image (x := (0 : ℝ)) hc.continuousAt
    (s := Ioi 0) (by rw [closure_Ioi]; exact self_mem_Ici)
  simp only [mul_zero] at h
  refine closure_mono ?_ h
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨(x, ε * s), ⟨trivial, ?_⟩, rfl⟩
  show 0 < ε * (ε * s)
  rw [← mul_assoc]
  exact mul_pos (mul_self_pos.2 hε) hs

/-- A point of the level is not inside a set which holds only the upper half of the collar. -/
theorem level_notMem_interior (he : Continuous e) {V : Set X}
    (hVs : ∀ p, e p ∈ V → 0 ≤ p.2) (x : S) : e (x, 0) ∉ interior V := by
  intro h
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1
    ((isOpen_interior (s := V)).preimage (he.comp (by fun_prop :
      Continuous fun t : ℝ => (x, t)))) 0 h
  have h2 := hVs (x, -(δ / 2)) (interior_subset (hsub (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)))
  simp only at h2
  linarith

variable [PreconnectedSpace S]

/-- A closed set with frontier on the level holds each half of the collar in its interior or
misses it. -/
theorem half_subset_or (he : IsOpenEmbedding e) {V : Set X} (hV : IsClosed V)
    (hfr : frontier V ⊆ range fun x => e (x, 0)) (ε : ℝ) :
    e '' (univ ×ˢ {t | 0 < ε * t}) ⊆ interior V ∨ e '' (univ ×ˢ {t | 0 < ε * t}) ⊆ Vᶜ := by
  have hord : IsPreconnected {t : ℝ | 0 < ε * t} := OrdConnected.isPreconnected
    ⟨fun a ha b hb t ht => by
      rcases le_total 0 ε with h | h
      · exact lt_of_lt_of_le ha (mul_le_mul_of_nonneg_left ht.1 h)
      · exact lt_of_lt_of_le hb (mul_le_mul_of_nonpos_left ht.2 h)⟩
  refine ((isPreconnected_univ.prod hord).image e he.continuous.continuousOn).subset_or_subset
    isOpen_interior hV.isOpen_compl
    (disjoint_left.2 fun y hy hy' => hy' (interior_subset hy)) ?_
  rintro _ ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
  rcases em (e (x, t) ∈ V) with h | h
  · refine Or.inl (by_contra fun hi => ?_)
    obtain ⟨y, hy⟩ := hfr (⟨subset_closure h, hi⟩ : e (x, t) ∈ frontier V)
    have h0 : t = 0 := (congrArg Prod.snd (he.injective hy)).symm
    simp [h0] at ht
  · exact Or.inr h

/-- A closed proper subset with interior points and frontier on the level of a collar in a
connected space holds exactly one closed half of the collar. -/
theorem side_or_side [PreconnectedSpace X] (he : IsOpenEmbedding e) {V : Set X} (hV : IsClosed V)
    (hfr : frontier V ⊆ range fun x => e (x, 0)) (hne : (interior V).Nonempty) (huniv : V ≠ univ) :
    (∀ p, e p ∈ V ↔ p.2 ≤ 0) ∨ ∀ p, e p ∈ V ↔ 0 ≤ p.2 := by
  have hin : ∀ ε : ℝ, ε ≠ 0 → e '' (univ ×ˢ {t | 0 < ε * t}) ⊆ interior V → ∀ x, e (x, 0) ∈ V :=
    fun ε hε h x =>
      closure_minimal (h.trans interior_subset) hV (level_mem_closure_half he.continuous hε x)
  rcases half_subset_or he hV hfr 1 with hp | hp <;>
    rcases half_subset_or he hV hfr (-1) with hm | hm
  · -- both halves inside
    exfalso
    have hsub : range e ⊆ V := by
      rintro _ ⟨⟨x, t⟩, rfl⟩
      rcases lt_trichotomy t 0 with h | h | h
      · exact interior_subset (hm ⟨(x, t), ⟨trivial, by simpa using h⟩, rfl⟩)
      · exact h ▸ hin 1 one_ne_zero hp x
      · exact interior_subset (hp ⟨(x, t), ⟨trivial, by simpa using h⟩, rfl⟩)
    have hclopen : IsClopen V := isClopen_iff_frontier_eq_empty.2
      (eq_empty_iff_forall_notMem.2 fun y hy => by
        obtain ⟨x, rfl⟩ := hfr hy
        exact hy.2 (interior_maximal hsub he.isOpen_range (mem_range_self _)))
    rcases isClopen_iff.1 hclopen with h | h
    · simp [h] at hne
    · exact huniv h
  · refine Or.inr fun ⟨x, t⟩ => ⟨fun h => le_of_not_gt fun ht => ?_, fun ht => ?_⟩
    · exact hm ⟨(x, t), ⟨trivial, by simpa using ht⟩, rfl⟩ h
    · rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with h | h
      · exact h ▸ hin 1 one_ne_zero hp x
      · exact interior_subset (hp ⟨(x, t), ⟨trivial, by simpa using h⟩, rfl⟩)
  · refine Or.inl fun ⟨x, t⟩ => ⟨fun h => le_of_not_gt fun ht => ?_, fun ht => ?_⟩
    · exact hp ⟨(x, t), ⟨trivial, by simpa using ht⟩, rfl⟩ h
    · rcases (show t ≤ (0 : ℝ) from ht).eq_or_lt with h | h
      · exact h.symm ▸ hin (-1) (by norm_num) hm x
      · exact interior_subset (hm ⟨(x, t), ⟨trivial, by simpa using h⟩, rfl⟩)
  · -- both halves outside
    exfalso
    have hno : ∀ y ∈ interior V, y ∉ range e := by
      rintro y hy ⟨⟨x, t⟩, rfl⟩
      rcases lt_trichotomy t 0 with h | h | h
      · exact hm ⟨(x, t), ⟨trivial, by simpa using h⟩, rfl⟩ (interior_subset hy)
      · subst h
        obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1
          (level_mem_closure_half he.continuous one_ne_zero x) _ isOpen_interior hy
        exact hp hz' (interior_subset hz)
      · exact hp ⟨(x, t), ⟨trivial, by simpa using h⟩, rfl⟩ (interior_subset hy)
    have hclopen : IsClopen (interior V) := by
      refine ⟨isClosed_of_closure_subset fun y hy => by_contra fun hi => ?_, isOpen_interior⟩
      obtain ⟨x, rfl⟩ := hfr (⟨closure_mono interior_subset hy, hi⟩ : y ∈ frontier V)
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hy _ he.isOpen_range (mem_range_self _)
      exact hno z hz' hz
    exact huniv (eq_univ_of_univ_subset ((hclopen.eq_univ hne).ge.trans interior_subset))

variable [Nonempty S]

omit [PreconnectedSpace S] in
/-- A connected closed set lies in a set with frontier on the level which holds the same half of
the collar. -/
theorem subset_of_sides (he : IsOpenEmbedding e) {C V : Set X} (hC : IsClosed C)
    (hCc : IsPreconnected C) (hV : IsClosed V) (hfr : frontier V ⊆ range fun x => e (x, 0))
    (hCs : ∀ p, e p ∈ C ↔ p.2 ≤ 0) (hVs : ∀ p, e p ∈ V ↔ p.2 ≤ 0) : C ⊆ V := by
  intro y hy
  by_contra hyV
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have h0 : e (x₀, 0) ∈ C ∧ e (x₀, 0) ∈ V := ⟨(hCs _).2 le_rfl, (hVs _).2 le_rfl⟩
  obtain ⟨z, hzC, hzV, hz⟩ := isPreconnected_closed_iff.1 hCc (C ∩ V) (closure (C \ V))
    (hC.inter hV) isClosed_closure
    (fun z hz => (em (z ∈ V)).imp (fun h => ⟨hz, h⟩) fun h => subset_closure ⟨hz, h⟩)
    ⟨_, h0.1, h0⟩ ⟨y, hy, subset_closure ⟨hy, hyV⟩⟩
  obtain ⟨x, rfl⟩ := hfr (⟨subset_closure hzV.2,
    fun hi => (mem_closure_iff.1 hz _ isOpen_interior hi).elim
      fun w hw => hw.2.2 (interior_subset hw.1)⟩ : z ∈ frontier V)
  obtain ⟨_, ⟨p, rfl⟩, hpC, hpV⟩ := mem_closure_iff.1 hz _ he.isOpen_range (mem_range_self _)
  exact hpV ((hVs p).2 ((hCs p).1 hpC))

omit [PreconnectedSpace S] in
/-- A connected closed set meets a set with frontier on the level which holds the other half of
the collar only in that level. -/
theorem inter_subset_of_sides (he : IsOpenEmbedding e) {C V : Set X} (hC : IsClosed C)
    (hCc : IsPreconnected C) (hfr : frontier V ⊆ range fun x => e (x, 0))
    (hCs : ∀ p, e p ∈ C ↔ p.2 ≤ 0) (hVs : ∀ p, e p ∈ V ↔ 0 ≤ p.2) :
    C ∩ V ⊆ range fun x => e (x, 0) := by
  rintro y ⟨hy, hyV⟩
  by_cases hyi : y ∈ interior V
  · exfalso
    obtain ⟨x₀⟩ := ‹Nonempty S›
    obtain ⟨z, -, hz, -, hzi⟩ := isPreconnected_closed_iff.1 hCc (closure (C ∩ interior V))
      (C \ interior V) isClosed_closure (hC.sdiff isOpen_interior)
      (fun z hz => (em (z ∈ interior V)).imp (fun h => subset_closure ⟨hz, h⟩) fun h => ⟨hz, h⟩)
      ⟨y, hy, subset_closure ⟨hy, hyi⟩⟩
      ⟨e (x₀, 0), (hCs _).2 le_rfl, (hCs _).2 le_rfl,
        level_notMem_interior he.continuous (fun p hp => (hVs p).1 hp) x₀⟩
    obtain ⟨x, rfl⟩ := hfr (⟨closure_mono (inter_subset_right.trans interior_subset) hz, hzi⟩ :
      z ∈ frontier V)
    obtain ⟨_, ⟨⟨a, t⟩, rfl⟩, hpC, hpV⟩ :=
      mem_closure_iff.1 hz _ he.isOpen_range (mem_range_self _)
    have ht : t = 0 := le_antisymm ((hCs (a, t)).1 hpC) ((hVs (a, t)).1 (interior_subset hpV))
    exact level_notMem_interior he.continuous (fun p hp => (hVs p).1 hp) a (ht ▸ hpV)
  · exact hfr ⟨subset_closure hyV, hyi⟩

omit [PreconnectedSpace S] [Nonempty S] in
/-- A collar can be shrunk into any open set that holds its level, keeping the signs. -/
theorem exists_shrink [CompactSpace S] (he : IsOpenEmbedding e) {U : Set X} (hU : IsOpen U)
    (hlev : ∀ x, e (x, 0) ∈ U) :
    ∃ h : ℝ → ℝ, IsOpenEmbedding (fun p : S × ℝ => e (p.1, h p.2)) ∧ h 0 = 0 ∧
      (∀ t, h t ≤ 0 ↔ t ≤ 0) ∧ (∀ t, 0 ≤ h t ↔ 0 ≤ t) ∧ ∀ p : S × ℝ, e (p.1, h p.2) ∈ U := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage he.continuous) (by
      rintro ⟨x, t⟩ ⟨-, rfl : t = 0⟩
      exact hlev x)
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv _ (hv0 rfl)
  let h : ℝ → ℝ := fun t => δ * (orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1)
  have hh : IsOpenEmbedding h := (Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  have h0 : h 0 = 0 := by simp [h, orderIsoIooNegOneOne, Set.codRestrict]
  have hm : StrictMono h := fun a b hab =>
    mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono hab :) hδ
  refine ⟨h, he.comp (IsOpenEmbedding.id.prodMap hh), h0, fun t => ?_, fun t => ?_,
    fun p => huv ⟨hu (mem_univ _), hδv ?_⟩⟩
  · simpa only [h0] using hm.le_iff_le (a := t) (b := 0)
  · simpa only [h0] using hm.le_iff_le (a := 0) (b := t)
  · rw [mem_ball_zero_iff, Real.norm_eq_abs]
    simp only [h, abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (abs_lt.2 (orderIsoIooNegOneOne ℝ p.2).2)

omit [PreconnectedSpace S] [Nonempty S] in
/-- The closed complement of a set which holds the lower half of a collar holds the upper half. -/
theorem compl_interior_of_sides (he : IsOpenEmbedding e) {W : Set X}
    (hfr : frontier W ⊆ range fun x => e (x, 0)) (hWs : ∀ p, e p ∈ W ↔ p.2 ≤ 0) :
    IsClosed (interior W)ᶜ ∧ frontier (interior W)ᶜ ⊆ range (fun x => e (x, 0)) ∧
      (∀ p, e p ∈ (interior W)ᶜ ↔ 0 ≤ p.2) ∧
      (interior W)ᶜ ∩ W = range fun x => e (x, 0) := by
  have hint : ∀ p, e p ∈ interior W ↔ p.2 < 0 := by
    intro p
    constructor
    · intro h
      refine lt_of_le_of_ne ((hWs p).1 (interior_subset h)) fun h0 => ?_
      obtain ⟨x, t⟩ := p
      simp only at h0
      subst h0
      obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1
        (level_mem_closure_half he.continuous one_ne_zero x) _ isOpen_interior h
      obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hz'
      exact absurd ((hWs q).1 (interior_subset hz)) (not_le.2 (by simpa using hq))
    · intro h
      exact interior_maximal (image_subset_iff.2 fun q hq => (hWs q).2 (le_of_lt hq.2))
        (he.isOpenMap _ (isOpen_univ.prod isOpen_Iio)) ⟨p, ⟨trivial, h⟩, rfl⟩
  refine ⟨isOpen_interior.isClosed_compl, ?_, fun p => by rw [mem_compl_iff, hint, not_lt], ?_⟩
  · rw [frontier_compl]
    exact frontier_interior_subset.trans hfr
  · refine Subset.antisymm (fun y hy => hfr ⟨subset_closure hy.2, hy.1⟩)
      (range_subset_iff.2 fun x => ⟨fun h => lt_irrefl (0 : ℝ) ((hint (x, 0)).1 h),
        (hWs (x, 0)).2 le_rfl⟩)

omit [PreconnectedSpace S] in
/-- A set with frontier on the level of a collar in a connected space is determined by the half of
the collar it holds. -/
theorem subset_of_same_sides [PreconnectedSpace X] (he : IsOpenEmbedding e) {V W : Set X}
    (hW : IsClosed W) (hVfr : frontier V ⊆ range fun x => e (x, 0))
    (hWfr : frontier W ⊆ range fun x => e (x, 0)) (hVs : ∀ p, e p ∈ V ↔ 0 ≤ p.2)
    (hWs : ∀ p, e p ∈ W ↔ 0 ≤ p.2) : V ⊆ W := by
  let A := interior V ∩ Wᶜ
  have hA : IsClopen A := by
    refine ⟨isClosed_of_closure_subset fun y hy => ?_, isOpen_interior.inter hW.isOpen_compl⟩
    have hoff : y ∉ range fun x => e (x, 0) := by
      rintro ⟨x, rfl⟩
      obtain ⟨_, ⟨p, rfl⟩, hpV, hpW⟩ := mem_closure_iff.1 hy _ he.isOpen_range (mem_range_self _)
      exact hpW ((hWs p).2 ((hVs p).1 (interior_subset hpV)))
    refine ⟨by_contra fun hi => hoff (hVfr ⟨closure_mono (fun z hz => interior_subset hz.1) hy, hi⟩),
      fun hyW => hoff (hWfr ⟨subset_closure hyW, fun hi => ?_⟩)⟩
    obtain ⟨z, hzW, -, hz⟩ := mem_closure_iff.1 hy _ isOpen_interior hi
    exact hz (interior_subset hzW)
  intro y hy
  by_contra hyW
  rcases em (y ∈ interior V) with hi | hi
  · obtain ⟨x₀⟩ := ‹Nonempty S›
    have := (hA.eq_univ ⟨y, hi, hyW⟩).ge (mem_univ (e (x₀, 0)))
    exact this.2 ((hWs _).2 le_rfl)
  · obtain ⟨x, rfl⟩ := hVfr ⟨subset_closure hy, hi⟩
    exact hyW ((hWs _).2 le_rfl)

end Manifold3.CompressibleTorus
