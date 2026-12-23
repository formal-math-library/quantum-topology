/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.ConvexSubdivision
import Mathlib.Analysis.Convex.Topology

/-!
# The pieces of a subdivided simplex

A simplicial complex `X` that divides the simplices of a complex `K` gives chains of top simplices.

* `DefectTQFT.Linear.Divides`: the simplices of `X` subdivide those of `K`.
* `DefectTQFT.Linear.Divides.bd_pieces`: the boundary of the chain of a simplex is that of its
  facets.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

noncomputable section

variable {V : Type*} [Fintype V]

/-- The simplices of the complex `X` subdivide those of `K`. -/
structure Divides (K : Finset (Finset V)) (X : Finset (Finset (V → ℝ))) : Prop where
  isLowerSet : IsLowerSet (X : Set (Finset (V → ℝ)))
  injOn : Set.InjOn point (weights (∑ F ∈ X, simplex F))
  exists_mem : ∀ c ∈ K, ∀ z ∈ closedFace c, ∃ F ∈ X, (F : Set (V → ℝ)) ⊆ closedFace c ∧
    z ∈ convexHull ℝ (F : Set (V → ℝ))

open Classical in
/-- The simplices of top dimension in the simplex `c`. -/
def pieces (X : Finset (Finset (V → ℝ))) (c : Finset V) : Chain (V → ℝ) :=
  ∑ F ∈ X.filter fun F : Finset (V → ℝ) => F.card = c.card ∧ (F : Set (V → ℝ)) ⊆ closedFace c,
    simplex F

variable {K : Finset (Finset V)} {X : Finset (Finset (V → ℝ))} {c : Finset V} {t F : Finset (V → ℝ)}

theorem sum_simplex_apply (X : Finset (Finset (V → ℝ))) (F : Finset (V → ℝ)) :
    (∑ F ∈ X, simplex F) F = if F ∈ X then 1 else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem mem_support_sum_simplex : F ∈ (∑ F ∈ X, simplex F).support ↔ F ∈ X := by
  rw [Finsupp.mem_support_iff, sum_simplex_apply]
  simp

open Classical in
theorem pieces_apply (X : Finset (Finset (V → ℝ))) (c : Finset V) (F : Finset (V → ℝ)) :
    pieces X c F = if F ∈ X ∧ F.card = c.card ∧ (F : Set (V → ℝ)) ⊆ closedFace c then 1 else 0 := by
  rw [pieces, sum_simplex_apply]
  simp only [mem_filter]

theorem mem_support_pieces : F ∈ (pieces X c).support ↔
    F ∈ X ∧ F.card = c.card ∧ (F : Set (V → ℝ)) ⊆ closedFace c := by
  rw [Finsupp.mem_support_iff, pieces_apply]
  simp

theorem convex_closedFace (c : Finset V) : Convex ℝ (closedFace c) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
  · have := hx.1 v
    have := hy.1 v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2.1, hy.2.1,
      mul_one, hab]
  · simp [hx.2.2 v hv, hy.2.2 v hv]

variable [DecidableEq V]

theorem mem_span_corners {x : V → ℝ} (hx : ∀ v ∉ c, x v = 0) :
    x ∈ Submodule.span ℝ (corners c : Set (V → ℝ)) := by
  have : x = ∑ v ∈ c, x v • Pi.single v 1 := by
    ext u
    by_cases hu : u ∈ c
    · simp [Finset.sum_apply, Pi.single_apply, hu]
    · simp [Finset.sum_apply, Pi.single_apply, hu, hx u hu]
  rw [this]
  exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _
    (Submodule.subset_span (mem_coe.2 (mem_image_of_mem _ hv)))

theorem closedFace_subset_convexHull (c : Finset V) :
    closedFace c ⊆ convexHull ℝ (corners c : Set (V → ℝ)) := by
  intro x hx
  have h : ∑ v ∈ c, x v • (Pi.single v 1 : V → ℝ) = x := by
    ext u
    by_cases hu : u ∈ c <;> simp [Finset.sum_apply, Pi.single_apply, hu, hx.2.2]
  rw [← h]
  exact (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1 v)
    ((sum_subset (subset_univ c) fun v _ hv => hx.2.2 v hv).trans hx.2.1)
    fun v hv => subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem _ hv))

omit [DecidableEq V] in
/-- The coordinates of the points of a simplex have the sum one. -/
theorem sum_eq_one {b : (V → ℝ) → ℝ} {x : V → ℝ} (hF : (F : Set (V → ℝ)) ⊆ closedFace c)
    (hx : ∑ p ∈ F, b p • p = x) : ∑ v, x v = ∑ p ∈ F, b p := by
  simp only [← hx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p hp => by rw [← mul_sum, (hF hp).2.1, mul_one]

namespace Divides

omit [DecidableEq V] in
/-- A simplex that contains an inner point of another one contains it. -/
theorem subset_of_mem (h : Divides K X) (ht : t ∈ X) {a : (V → ℝ) → ℝ} (ha : ∀ p ∈ t, 0 < a p)
    (ha₁ : ∑ p ∈ t, a p = 1) (hF : F ∈ X)
    (hx : ∑ p ∈ t, a p • p ∈ convexHull ℝ (F : Set (V → ℝ))) : t ⊆ F := by
  obtain ⟨b, hb, hb₁, hbx⟩ := mem_convexHull'.1 hx
  have := h.injOn (weigh_mem_weights (mem_support_sum_simplex.2 ht) (fun p hp => (ha p hp).le) ha₁)
    (weigh_mem_weights (mem_support_sum_simplex.2 hF) hb hb₁)
    (by rw [point_weigh, point_weigh, hbx])
  exact fun p hp => support_weigh F b (this ▸ Finsupp.mem_support_iff.2
    ((weigh_apply_of_mem a hp).trans_ne (ha p hp).ne'))

omit [DecidableEq V] in
/-- On a side of `t` with points of `c` there is a simplex in `c`. -/
theorem exists_pos (h : Divides K X) (hc : c ∈ K) (ht : t ∈ X)
    (htc : (t : Set (V → ℝ)) ⊆ closedFace c) {f : Dual ℝ (V → ℝ)} (hf : ∀ p ∈ t, f p = 0)
    {z : V → ℝ} (hz : z ∈ closedFace c) (hfz : 0 < f z) : ∃ q, 0 < f q ∧ insert q t ∈ X ∧
      ((insert q t : Finset (V → ℝ)) : Set (V → ℝ)) ⊆ closedFace c := by
  suffices ∃ F ∈ X, t ⊆ F ∧ (F : Set (V → ℝ)) ⊆ closedFace c ∧ ∃ q ∈ F, 0 < f q by
    obtain ⟨F, hF, htF, hFc, q, hq, hfq⟩ := this
    have hqt : insert q t ⊆ F := insert_subset hq htF
    exact ⟨q, hfq, h.isLowerSet hqt hF, (coe_subset.2 hqt).trans hFc⟩
  have hpos : ∀ {F : Finset (V → ℝ)} {y}, y ∈ convexHull ℝ (F : Set (V → ℝ)) → 0 < f y →
      ∃ q ∈ F, 0 < f q := fun {F y} hy hfy => by
    by_contra! h'
    have : f y ≤ 0 := convexHull_min h' (convex_halfSpace_le f.isLinear 0) hy
    exact this.not_gt hfy
  obtain rfl | hne := t.eq_empty_or_nonempty
  · obtain ⟨F, hF, hFc, hy⟩ := h.exists_mem c hc z hz
    exact ⟨F, hF, empty_subset F, hFc, hpos hy hfz⟩
  have ht₀ : 0 < (t.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hne.card_pos)
  have ht₁ : ∑ _p ∈ t, (t.card : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 ht₀).ne']
  set x := ∑ p ∈ t, (t.card : ℝ)⁻¹ • p with hx
  have hxc : x ∈ closedFace c := (convex_closedFace c).sum_mem (fun _ _ => ht₀.le) ht₁ htc
  have hfx : f x = 0 := by
    rw [hx, map_sum]
    exact sum_eq_zero fun p hp => by rw [map_smul, hf p hp, smul_zero]
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ F ∈ X, (1 - ε) • x + ε • z ∈ convexHull ℝ (F : Set (V → ℝ)) →
      x ∈ convexHull ℝ (F : Set (V → ℝ)) := by
    refine (eventually_all_finset X).2 fun F _ => ?_
    by_cases hF : x ∈ convexHull ℝ (F : Set (V → ℝ))
    · exact .of_forall fun _ _ => hF
    · have h₁ : Continuous fun ε : ℝ => (1 - ε) • x + ε • z := by fun_prop
      have h₂ := (F.finite_toSet.isClosed_convexHull ℝ).isOpen_compl.mem_nhds hF
      filter_upwards [(h₁.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds h₂] with ε hε h'
      exact (hε h').elim
  obtain ⟨ε, hε, hε₀, hε₁⟩ := (key.and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨F, hF, hFc, hy⟩ := h.exists_mem c hc _
    (convex_closedFace c hxc hz (sub_nonneg.2 hε₁.le) hε₀.le (sub_add_cancel 1 ε))
  refine ⟨F, hF, h.subset_of_mem ht (fun _ _ => ht₀) ht₁ hF (hε F hF hy), hFc, hpos hy ?_⟩
  rw [map_add, map_smul, map_smul, hfx, smul_zero, zero_add]
  exact mul_pos hε₀ hfz

/-- A top simplex in `c` spans `c`. -/
theorem mem_span (h : Divides K X) (hF : F ∈ X) (hFc : (F : Set (V → ℝ)) ⊆ closedFace c)
    (hcard : F.card = c.card) {x : V → ℝ} (hx : ∀ v ∉ c, x v = 0) :
    x ∈ Submodule.span ℝ (F : Set (V → ℝ)) := by
  have h₁ : LinearIndependent ℝ ((↑) : F → V → ℝ) := linearIndependent_iff_weights.2 fun b hb =>
    affineIndependent_iff_weights.1
      (affineIndependent_of_injOn h.injOn (mem_support_sum_simplex.2 hF)) b
      (by rw [← sum_eq_one hFc hb]; simp) hb
  have h₂ : Submodule.span ℝ (F : Set (V → ℝ)) = Submodule.span ℝ (corners c : Set (V → ℝ)) := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 fun p hp =>
      mem_span_corners (hFc hp).2.2) ?_
    rw [finrank_span_finset_eq_card h₁, hcard]
    exact (finrank_span_finset_le_card _).trans card_image_le
  exact h₂ ▸ mem_span_corners hx

/-- On each side of `t` there is at most one simplex in `c`. -/
theorem eq_of_pos (h : Divides K X) {f : Dual ℝ (V → ℝ)} (hf : ∀ p ∈ t, f p = 0)
    (hcard : t.card + 1 = c.card) {q q' : V → ℝ} (hq : 0 < f q) (hq' : 0 < f q')
    (hqt : insert q t ∈ X) (hqt' : insert q' t ∈ X)
    (hqc : ((insert q t : Finset (V → ℝ)) : Set (V → ℝ)) ⊆ closedFace c)
    (hqc' : ((insert q' t : Finset (V → ℝ)) : Set (V → ℝ)) ⊆ closedFace c) : q = q' := by
  have hqt₀ : ∀ {q}, 0 < f q → q ∉ t := fun hq h => hq.ne' (hf _ h)
  have hqc₀ := hqc' (mem_coe.2 (mem_insert_self q' t))
  obtain ⟨b, -, hb⟩ := Submodule.mem_span_finset.1
    (h.mem_span hqt hqc ((card_insert_of_notMem (hqt₀ hq)).trans hcard) hqc₀.2.2)
  have hb₁ := (sum_eq_one hqc hb).symm.trans hqc₀.2.1
  rw [sum_insert (hqt₀ hq)] at hb hb₁
  have hbq : 0 < b q := by
    rw [← hb, map_add, map_smul, map_sum,
      sum_eq_zero fun p hp => by rw [map_smul, hf p hp, smul_zero], add_zero] at hq'
    exact (mul_pos_iff_of_pos_right hq).1 hq'
  obtain rfl | hne := t.eq_empty_or_nonempty
  · rw [sum_empty, add_zero] at hb hb₁
    rw [← hb, hb₁, one_smul]
  have ht₀ : 0 < (t.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hne.card_pos)
  have ht₁ : ∑ _p ∈ t, (t.card : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 ht₀).ne']
  obtain ⟨ε, hε₀, hε₁, hε⟩ := exists_forall_pos t b fun _ _ => ht₀
  -- a point between the barycentre of `t` and `q'`
  have key := h.injOn
    (weigh_mem_weights (mem_support_sum_simplex.2 hqt')
      (f := fun p => if p ∈ t then (1 - ε) * (t.card : ℝ)⁻¹ else ε) ?_ ?_)
    (weigh_mem_weights (mem_support_sum_simplex.2 hqt)
      (f := fun p => if p ∈ t then (1 - ε) * (t.card : ℝ)⁻¹ + ε * b p else ε * b q) ?_ ?_) ?_
  · have h₂ := DFunLike.congr_fun key q'
    rw [weigh_apply_of_mem _ (mem_insert_self q' t), if_neg (hqt₀ hq')] at h₂
    have h₃ := support_weigh _ _ (Finsupp.mem_support_iff.2 (h₂ ▸ hε₀.ne'))
    exact ((mem_insert.1 h₃).resolve_right (hqt₀ hq')).symm
  · intro p _
    split_ifs
    exacts [mul_nonneg (by linarith) ht₀.le, hε₀.le]
  · rw [sum_insert (hqt₀ hq'), if_neg (hqt₀ hq'), sum_congr rfl fun p hp => if_pos hp, ← mul_sum,
      ht₁]
    ring
  · intro p _
    split_ifs with hp
    exacts [(hε p hp).le, (mul_pos hε₀ hbq).le]
  · rw [sum_insert (hqt₀ hq), if_neg (hqt₀ hq), sum_congr rfl fun p hp => if_pos hp,
      sum_add_distrib, ← mul_sum, ← mul_sum, ht₁]
    linear_combination ε * hb₁
  · rw [point_weigh, point_weigh, sum_insert (hqt₀ hq'), sum_insert (hqt₀ hq), if_neg (hqt₀ hq'),
      if_neg (hqt₀ hq), sum_congr rfl fun p hp => by rw [if_pos hp],
      sum_congr (f := fun p => (if p ∈ t then _ else _ : ℝ) • p) rfl fun p hp => by rw [if_pos hp]]
    simp only [add_smul, mul_smul ε, sum_add_distrib, ← smul_sum]
    rw [← hb]
    module

/-- The boundary of the chain of a simplex is that of its facets. -/
theorem bd_pieces (h : Divides K X) (hc : c ∈ K) :
    bd (pieces X c) = ∑ v ∈ c, pieces X (c.erase v) := by
  classical
  ext t
  by_cases ht : t ∈ X ∧ t.card + 1 = c.card ∧ (t : Set (V → ℝ)) ⊆ closedFace c
  swap
  · have h₁ : t ∉ (bd (pieces X c)).support := fun h' => ht <| by
      obtain ⟨F, hF, q, hq, rfl⟩ := exists_of_mem_support_bd h'
      obtain ⟨hF, hFc, hFs⟩ := mem_support_pieces.1 hF
      exact ⟨h.isLowerSet (erase_subset q F) hF, (card_erase_add_one hq).trans hFc,
        fun x hx => hFs (mem_of_mem_erase hx)⟩
    have h₂ : t ∉ (∑ v ∈ c, pieces X (c.erase v)).support := fun h' => ht <| by
      obtain ⟨v, hv, h'⟩ := mem_biUnion.1 (Finsupp.support_finsetSum h')
      obtain ⟨hF, hFc, hFs⟩ := mem_support_pieces.1 h'
      exact ⟨hF, hFc ▸ card_erase_add_one hv, fun x hx => ⟨(hFs hx).1, (hFs hx).2.1, fun u hu =>
        (hFs hx).2.2 u fun h => hu (mem_of_mem_erase h)⟩⟩
    rw [Finsupp.notMem_support_iff.1 h₁, Finsupp.notMem_support_iff.1 h₂]
  obtain ⟨ht, hcard, htc⟩ := ht
  have hl : ∀ S : Finset (Finset (V → ℝ)), (∀ F, F ∈ S ↔ ∃ q ∉ t, insert q t ∈ X ∧
      ((insert q t : Finset (V → ℝ)) : Set (V → ℝ)) ⊆ closedFace c ∧ insert q t = F) →
      bd (pieces X c) t = S.card := fun S hS => by
    rw [pieces, map_sum, Finsupp.finsetSum_apply]
    simp only [bd_simplex_apply, sum_boole, filter_filter]
    congr 2
    ext F
    rw [mem_filter, hS]
    constructor
    · rintro ⟨hF, ⟨-, hFc⟩, q, hq, rfl⟩
      have := insert_erase hq
      exact ⟨q, notMem_erase q F, this.symm ▸ hF, this.symm ▸ hFc, this⟩
    · rintro ⟨q, hq, hqt, hqc, rfl⟩
      exact ⟨hqt, ⟨(card_insert_of_notMem hq).trans hcard, hqc⟩, q, mem_insert_self q t,
        erase_insert hq⟩
  have hspan : ∀ {f : Dual ℝ (V → ℝ)}, (∀ p ∈ t, f p = 0) → ∀ {q}, q ∉ t → insert q t ∈ X →
      ((insert q t : Finset (V → ℝ)) : Set (V → ℝ)) ⊆ closedFace c → f q = 0 → ∀ v ∈ c,
      f (Pi.single v 1) = 0 := fun {f} hf q hq hqt hqc hfq v hv => by
    have h₁ := h.mem_span hqt hqc ((card_insert_of_notMem hq).trans hcard) (x := Pi.single v 1)
      fun u hu => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hv hu).symm _
    have h₂ : Submodule.span ℝ ((insert q t : Finset (V → ℝ)) : Set (V → ℝ)) ≤ LinearMap.ker f :=
      Submodule.span_le.2 fun p hp => (mem_insert.1 hp).elim (fun h => h ▸ hfq) (hf p)
    exact h₂ h₁
  have hcorner : ∀ v ∈ c, (Pi.single v 1 : V → ℝ) ∈ closedFace c := fun v hv =>
    ⟨fun u => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp, fun u hu =>
      Pi.single_eq_of_ne (ne_of_mem_of_not_mem hv hu).symm _⟩
  by_cases hv : ∃ v ∈ c, ∀ p ∈ t, p v = 0
  · obtain ⟨v, hv, htv⟩ := hv
    let f : V → Dual ℝ (V → ℝ) := LinearMap.proj
    obtain ⟨q, hfq, hqt, hqc⟩ := h.exists_pos hc ht htc (f := f v) htv (hcorner v hv) (by simp [f])
    have hq : q ∉ t := fun hq => hfq.ne' (htv q hq)
    rw [hl {insert q t} fun F => ?_, card_singleton, Finsupp.finsetSum_apply,
      sum_eq_single_of_mem v hv fun u hu huv => ?_, pieces_apply, if_pos, Nat.cast_one]
    · refine ⟨ht, by rw [card_erase_of_mem hv, ← hcard, Nat.add_sub_cancel], fun p hp =>
        ⟨(htc hp).1, (htc hp).2.1, fun u hu => ?_⟩⟩
      obtain rfl | huv := eq_or_ne u v
      exacts [htv p hp, (htc hp).2.2 u fun h => hu (mem_erase.2 ⟨huv, h⟩)]
    · rw [pieces_apply, if_neg]
      rintro ⟨-, -, htu⟩
      have hu' : ∀ p ∈ t, p u = 0 := fun p hp => (htu hp).2.2 u (notMem_erase u c)
      have h₁ := hspan (f := q u • f v - q v • f u) (fun p hp => by simp [f, htv p hp, hu' p hp]) hq
        hqt hqc (by simp [f, mul_comm]) v hv
      have h₂ : q u = 0 := by simpa [f, huv] using h₁
      simpa [f] using hspan (f := f u) hu' hq hqt hqc h₂ u hu
    · rw [mem_singleton]
      refine ⟨fun hF => ⟨q, hq, hqt, hqc, hF.symm⟩, ?_⟩
      rintro ⟨r, hr, hrt, hrc, rfl⟩
      have hr₀ : 0 < f v r := lt_of_le_of_ne ((hrc (mem_insert_self r t)).1 v) fun h₀ => by
        simpa [f] using hspan (f := f v) htv hr hrt hrc h₀.symm v hv
      rw [h.eq_of_pos (f := f v) htv hcard hr₀ hfq hrt hqt hrc hqc]
  · push Not at hv
    rw [Finsupp.finsetSum_apply, sum_eq_zero fun v hvc => ?_]
    swap
    · rw [pieces_apply, if_neg]
      rintro ⟨-, -, htv⟩
      obtain ⟨p, hp, hpv⟩ := hv v hvc
      exact hpv ((htv hp).2.2 v (notMem_erase v c))
    -- an inner point of `t` is an inner point of `c`
    obtain ⟨x, hxc, hx, hxt⟩ : ∃ x ∈ closedFace c, (∀ v ∈ c, 0 < x v) ∧
        x ∈ Submodule.span ℝ (t : Set (V → ℝ)) := by
      obtain ⟨v, hvc⟩ : c.Nonempty := card_pos.1 (by omega)
      obtain ⟨p, hp, -⟩ := hv v hvc
      have ht₀ : 0 < (t.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (card_pos.2 ⟨p, hp⟩))
      refine ⟨∑ p ∈ t, (t.card : ℝ)⁻¹ • p, (convex_closedFace c).sum_mem (fun _ _ => ht₀.le) ?_ htc,
        fun v hvc => ?_, Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _
          (Submodule.subset_span hp)⟩
      · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 ht₀).ne']
      · obtain ⟨p, hp, hpv⟩ := hv v hvc
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sum_pos' (fun p hp => mul_nonneg ht₀.le ((htc hp).1 v))
          ⟨p, hp, mul_pos ht₀ (((htc hp).1 v).lt_of_ne' hpv)⟩
    obtain ⟨v, hvc, hvt⟩ : ∃ v ∈ c,
        (Pi.single v 1 : V → ℝ) ∉ Submodule.span ℝ (t : Set (V → ℝ)) := by
      by_contra! h'
      have h₁ := finrank_span_eq_card
        ((Pi.basisFun ℝ V).linearIndependent.comp ((↑) : c → V) Subtype.val_injective)
      have h₂ := Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun v : c =>
        (show ((Pi.basisFun ℝ V) ∘ ((↑) : c → V)) v ∈ Submodule.span ℝ (t : Set (V → ℝ)) by
          simpa using h' v v.2)))
      rw [h₁, Fintype.card_coe] at h₂
      have := finrank_span_finset_le_card (R := ℝ) t
      rw [Set.finrank] at this
      omega
    obtain ⟨f, hfv, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hvt inferInstance
    have hf₀ : ∀ y ∈ Submodule.span ℝ (t : Set (V → ℝ)), f y = 0 := fun y hy =>
      (Submodule.mem_bot ℝ).1 (hf ▸ Submodule.mem_map_of_mem hy)
    have hft : ∀ p ∈ t, f p = 0 := fun p hp => hf₀ p (Submodule.subset_span hp)
    -- points of `c` on both sides of `t`
    have hside : ∃ z ∈ closedFace c, ∃ z' ∈ closedFace c, 0 < f z ∧ f z' < 0 := by
      have h₁ : (1 + x v) • x - x v • Pi.single v 1 ∈ closedFace c := by
        have hv₀ := hx v hvc
        refine ⟨fun u => ?_, ?_, fun u hu => ?_⟩
        · obtain rfl | huv := eq_or_ne u v
          · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
            nlinarith
          · simpa [huv] using mul_nonneg (by linarith) (hxc.1 u)
        · simp [sum_sub_distrib, ← mul_sum, hxc.2.1]
        · simp [hxc.2.2 u hu, (ne_of_mem_of_not_mem hvc hu).symm]
      have h₂ : f ((1 + x v) • x - x v • Pi.single v 1) = - x v * f (Pi.single v 1) := by
        rw [map_sub, map_smul, map_smul, hf₀ x hxt, smul_zero, zero_sub, smul_eq_mul, neg_mul]
      obtain hfv | hfv := hfv.lt_or_gt
      · exact ⟨_, h₁, _, hcorner v hvc, h₂ ▸ mul_pos_of_neg_of_neg (neg_neg_of_pos (hx v hvc)) hfv,
          hfv⟩
      · exact ⟨_, hcorner v hvc, _, h₁, hfv,
          h₂ ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos (hx v hvc)) hfv⟩
    obtain ⟨z, hz, z', hz', hfz, hfz'⟩ := hside
    obtain ⟨q, hfq, hqt, hqc⟩ := h.exists_pos hc ht htc hft hz hfz
    obtain ⟨r, hfr, hrt, hrc⟩ := h.exists_pos hc ht htc (f := -f) (fun p hp => by simp [hft p hp])
      hz' (neg_pos.2 hfz')
    have hq : q ∉ t := fun h => hfq.ne' (hft q h)
    have hr : r ∉ t := fun h => hfr.ne' (by simp [hft r h])
    have hqr : insert q t ≠ insert r t := fun h => by
      obtain rfl := (mem_insert.1 (h ▸ mem_insert_self q t)).resolve_right hq
      exact hfq.not_gt (neg_pos.1 hfr)
    rw [hl {insert q t, insert r t} fun F => ?_, card_pair hqr]
    · rfl
    rw [mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl)
      exacts [⟨q, hq, hqt, hqc, rfl⟩, ⟨r, hr, hrt, hrc, rfl⟩]
    · rintro ⟨p, hp, hpt, hpc, rfl⟩
      obtain hfp | hfp | hfp := lt_trichotomy (f p) 0
      · right
        rw [h.eq_of_pos (f := -f) (fun p hp => by simp [hft p hp]) hcard (neg_pos.2 hfp) hfr hpt hrt
          hpc hrc]
      · exact absurd (hspan hft hp hpt hpc hfp v hvc) hfv
      · left
        rw [h.eq_of_pos hft hcard hfp hfq hpt hqt hpc hqc]

/-- The chains of the pieces form a subdivision. -/
theorem isSubdivision (h : Divides K X) (h₀ : ∅ ∈ X) : IsSubdivision K (pieces X) where
  empty := by
    ext F
    by_cases hF : F = ∅
    · rw [hF, Finsupp.single_eq_same, pieces_apply, if_pos]
      exact ⟨h₀, rfl, by simp⟩
    · rw [Finsupp.single_eq_of_ne hF]
      exact Finsupp.notMem_support_iff.1 fun h => hF (card_eq_zero.1 (mem_support_pieces.1 h).2.1)
  bd_eq _ hc := h.bd_pieces hc
  card_eq _ _ _ hF := (mem_support_pieces.1 hF).2.1
  subset _ _ _ hF := (mem_support_pieces.1 hF).2.2
  affineIndependent _ _ _ hF := affineIndependent_of_injOn h.injOn
    (mem_support_sum_simplex.2 (mem_support_pieces.1 hF).1)

/-- A simplex that belongs to the subdivision is not divided. -/
theorem pieces_eq_simplex (h : Divides K X) (hc : corners c ∈ X) :
    pieces X c = simplex (corners c) := by
  have hcc : (corners c).card = c.card ∧ (corners c : Set (V → ℝ)) ⊆ closedFace c := by
    have h₁ := isSubdivision_corners {c}
    have h₂ : corners c ∈ (simplex (corners c)).support := by simp
    exact ⟨h₁.card_eq c (mem_singleton_self c) _ h₂, h₁.subset c (mem_singleton_self c) _ h₂⟩
  ext F
  by_cases hF : F = corners c
  · rw [hF, Finsupp.single_eq_same, pieces_apply, if_pos]
    exact ⟨hc, hcc⟩
  · rw [Finsupp.single_eq_of_ne hF]
    refine Finsupp.notMem_support_iff.1 fun h' => hF ?_
    obtain ⟨hFX, hFc, hFs⟩ := mem_support_pieces.1 h'
    refine eq_of_subset_of_card_le ?_ (hcc.1.trans hFc.symm).le
    obtain rfl | hne := F.eq_empty_or_nonempty
    · exact empty_subset _
    have h₀ : 0 < (F.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hne.card_pos)
    have h₁ : ∑ _p ∈ F, (F.card : ℝ)⁻¹ = 1 := by
      rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 h₀).ne']
    exact h.subset_of_mem hFX (fun _ _ => h₀) h₁ hc
      (closedFace_subset_convexHull c ((convex_closedFace c).sum_mem (fun _ _ => h₀.le) h₁ hFs))

omit [DecidableEq V] in
/-- Convex weights on the vertices of top simplices are determined by their point. -/
theorem injOn_total (h : Divides K X) (n : ℕ) :
    Set.InjOn point (weights (total n K (pieces X))) := by
  refine h.injOn.mono ?_
  rintro x ⟨h₀, h₁, F, hF, hx⟩
  obtain ⟨c, -, hF⟩ := mem_biUnion.1 (Finsupp.support_finsetSum hF)
  exact ⟨h₀, h₁, F, mem_support_sum_simplex.2 (mem_support_pieces.1 hF).1, hx⟩

/-- A subdivision that does not divide the simplices of `B` is joined to the complex by starrings
outside `B`. -/
theorem stellar (h : Divides K X) {n : ℕ} {B : Finset (Finset V)} (hK : IsRelative n K B)
    (hB : ∀ c ∈ B, corners c ∈ X) : Stellar (polyhedron B) (total n K (pieces X))
      (total n K fun c => simplex (corners c)) :=
  stellar_subdivision hK (h.isSubdivision (by simpa [corners] using hB ∅ hK.empty_mem))
    (fun c hc => h.pieces_eq_simplex (hB c hc)) (h.injOn_total n)

end Divides

end

end DefectTQFT.Linear
