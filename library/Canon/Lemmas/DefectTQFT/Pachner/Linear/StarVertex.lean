/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Relative
import Canon.Lemmas.DefectTQFT.Pachner.Linear.StarWeights
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The vertex of a linear star

* `DefectTQFT.Linear.IsEmbedded.starAt_zero`: the vertex of a star is moved to a near point.
* `DefectTQFT.Linear.IsEmbedded.moves_filter`: moves of parts of a complex.
* `DefectTQFT.Linear.IsEmbedded.exists_starred_edge`: the vertex is moved away from another vertex,
  and the edge between them is starred.
-/

open Finset Module

namespace DefectTQFT.Linear

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {T : Chain E} {w : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The simplices of a star whose vertex `x` is moved to `w`. -/
theorem exists_of_mem_support_starAt {x : E} (hx : ∀ F ∈ T.support, x ∈ F)
    (hw : ∀ F ∈ T.support, w ∉ F) {F : Finset E} (hF : F ∈ (starAt {x} w T).support) :
    ∃ u ∈ T.support, F = insert w (u.erase x) := by
  rcases mem_support_starAt hw hF with ⟨h, h'⟩ | ⟨u, hu, -, v, hv, rfl⟩
  · exact (h' (singleton_subset_iff.2 (hx F h))).elim
  · exact ⟨u, hu, by rw [mem_singleton.1 hv]⟩

/-- **The vertex of a star** at the origin is moved to a near point `w`.  The functions `μ` are its
barycentric coordinate. -/
theorem IsEmbedded.starAt_zero (hT : IsEmbedded T) (h₀ : ∀ F ∈ T.support, 0 ∈ F) {μ : E → ℝ}
    {C : NNReal} (hμ : LipschitzWith C μ) (hμT : ∀ y ∈ weights T, μ (point y) = y 0)
    (hμ₀ : ∀ z ∉ point '' weights T, μ z = 0) (hw₀ : w ≠ 0) (hw : C * ‖w‖ < 1) :
    (∀ F ∈ T.support, w ∉ F) ∧ IsEmbedded (starAt {0} w T) ∧
      point '' weights (starAt {0} w T) = point '' weights T := by
  have hwT : ∀ F ∈ T.support, w ∉ F := fun F hF hwF => by
    have h₁ {v : E} (hv : v ∈ F) : μ v = Finsupp.single v (1 : ℝ) 0 := by
      rw [← hμT _ (single_mem_weights hF hv)]
      simp [point]
    have h₂ := hμ.dist_le_mul w 0
    rw [h₁ hwF, h₁ (h₀ F hF), Finsupp.single_eq_same, Finsupp.single_eq_of_ne hw₀.symm,
      dist_zero_right, Real.dist_eq, zero_sub, abs_neg, abs_one] at h₂
    exact h₂.not_gt hw
  -- the map that moves the vertex
  let φ : E → E := fun z => z + μ z • w
  have hφ : Function.Injective φ := fun x y hxy => by
    have h₁ : x - y = (μ y - μ x) • w := by
      rw [sub_smul]
      exact sub_eq_sub_iff_add_eq_add.2 (hxy.trans (add_comm _ _))
    have h₂ : ‖x - y‖ ≤ C * ‖w‖ * ‖x - y‖ := by
      nth_rw 1 [h₁]
      rw [norm_smul, ← dist_eq_norm, ← dist_eq_norm, mul_right_comm, dist_comm x]
      exact mul_le_mul_of_nonneg_right (hμ.dist_le_mul y x) (norm_nonneg w)
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
    nlinarith [norm_nonneg (x - y)]
  have hφ' : Function.Surjective φ := fun z => by
    have : ContractingWith (C * ‖w‖₊) fun x => z - μ x • w := by
      refine ⟨by exact_mod_cast hw, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      rw [dist_sub_left, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul,
        coe_nnnorm, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hμ.dist_le_mul x y) (norm_nonneg w)
    exact ⟨this.fixedPoint, eq_sub_iff_add_eq.1 this.fixedPoint_isFixedPt.symm⟩
  have hφT {z : E} (hz : z ∉ point '' weights T) : φ z = z := by
    simp only [φ, hμ₀ z hz, zero_smul, add_zero]
  -- the weights before the vertex is moved
  have h₁ {y : E →₀ ℝ} (hy : y ∈ weights (starAt {0} w T)) : ∃ y' ∈ weights T,
      φ (point y') = point y ∧ y = y' + y' 0 • (Finsupp.single w 1 - Finsupp.single 0 1) := by
    obtain ⟨F, hF, hyF⟩ := hy.2.2
    obtain ⟨u, -, rfl⟩ := exists_of_mem_support_starAt h₀ hwT hF
    have hy₀ : y 0 = 0 := Finsupp.notMem_support_iff.1 fun h =>
      notMem_erase 0 u ((mem_insert.1 (hyF h)).resolve_left hw₀.symm)
    have h := add_smul_mem_weights (a := Finsupp.single 0 1) hwT
      (fun v => Finsupp.single_nonneg.2 zero_le_one v) (by simp [mass])
      (by rwa [Finsupp.support_single _ one_ne_zero])
    have h' : (y + y w • (Finsupp.single 0 1 - Finsupp.single w 1) : E →₀ ℝ) 0 = y w := by
      simp [hy₀, hw₀]
    refine ⟨_, h, ?_, ?_⟩
    · simp only [φ, hμT _ h, h']
      simp [point]
    · rw [h']
      module
  refine ⟨hwT, ⟨fun F hF => card_of_mem_support_starAt hwT hT.card_eq hF,
    fun y₁ h y₂ h' hy => ?_⟩, Set.Subset.antisymm ?_ fun z hz => ?_⟩
  · obtain ⟨y₁', hy₁', h₁', h₁''⟩ := h₁ h
    obtain ⟨y₂', hy₂', h₂', h₂''⟩ := h₁ h'
    obtain rfl := hT.injOn hy₁' hy₂' (hφ (h₁'.trans (hy.trans h₂'.symm)))
    exact h₁''.trans h₂''.symm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y', hy', h, -⟩ := h₁ hy
    by_contra hz
    exact hz (hφ (h.trans (hφT hz).symm) ▸ ⟨y', hy', rfl⟩)
  · obtain ⟨x, rfl⟩ := hφ' z
    obtain ⟨y, hy, rfl⟩ : x ∈ point '' weights T := by
      by_contra hx
      exact hx (hφT hx ▸ hz)
    obtain ⟨h₀', h₁', F, hF, hyF⟩ := id hy
    set y' := y + y 0 • (Finsupp.single w 1 - Finsupp.single 0 1) with hy'
    have h₂ : y' 0 = 0 := by simp [hy', hw₀]
    have h₃ {v : E} (hv : v ≠ 0) : y' v = y v + y 0 * Finsupp.single w 1 v := by
      simp [hy', Finsupp.single_eq_of_ne hv]
    refine ⟨y', ⟨fun v => ?_, by simpa [hy', mass] using h₁', insert w (F.erase 0),
      insert_mem_support_starAt hwT hF (singleton_subset_iff.2 (h₀ F hF)) (mem_singleton_self 0),
      fun v hv => ?_⟩, ?_⟩
    · by_cases hv : v = 0
      · rw [hv, h₂]
      · rw [h₃ hv]
        exact add_nonneg (h₀' v) (mul_nonneg (h₀' 0) (Finsupp.single_nonneg.2 zero_le_one v))
    · rw [Finsupp.mem_support_iff] at hv
      have hv₀ : v ≠ 0 := fun h => hv (h ▸ h₂)
      by_cases hvw : v = w
      · exact hvw ▸ mem_insert_self _ _
      · rw [h₃ hv₀, Finsupp.single_eq_of_ne hvw, mul_zero, add_zero] at hv
        exact mem_insert_of_mem (mem_erase.2 ⟨hv₀, hyF (Finsupp.mem_support_iff.2 hv)⟩)
    · simp only [φ, hμT y hy, hy']
      simp [point]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The simplices of a chain cover a compact set. -/
theorem isCompact_image_weights (T : Chain E) : IsCompact (point '' weights T) := by
  have h : point '' weights T = ⋃ F ∈ T.support, convexHull ℝ (F : Set E) := by
    ext z
    simp only [Set.mem_iUnion, mem_convexHull_iff]
    exact ⟨fun ⟨y, ⟨h₀, h₁, F, hF, hy⟩, hz⟩ => ⟨F, hF, y, h₀, h₁, hy, hz⟩,
      fun ⟨F, hF, y, h₀, h₁, hy, hz⟩ => ⟨y, ⟨h₀, h₁, F, hF, hy⟩, hz⟩⟩
  exact h ▸ T.support.finite_toSet.isCompact_biUnion fun F _ =>
    F.finite_toSet.isCompact_convexHull ℝ

omit [FiniteDimensional ℝ E] in
/-- The parts of two complexes outside a common part cover the same set when the complexes do. -/
theorem IsEmbedded.image_weights_filter_subset (hT : IsEmbedded T) {T' : Chain E}
    {P : Finset E → Prop} [DecidablePred P] (hP : ∀ F ∈ T'.support, P F → F ∈ T.support)
    (h : point '' weights T ⊆ point '' weights T') :
    point '' weights (T.filter fun F => ¬P F) ⊆ point '' weights (T'.filter fun F => ¬P F) := by
  rintro _ ⟨y, ⟨h₀, h₁, F, hF, hyF⟩, rfl⟩
  rw [Finsupp.support_filter, mem_filter] at hF
  have hF₀ : 0 < (F.card : ℝ) := by
    rw [hT.card_eq F hF.1]
    positivity
  set b := weigh F fun _ => (F.card : ℝ)⁻¹ with hb
  have hb' : b ∈ weights T := weigh_mem_weights hF.1 (fun _ _ => (inv_pos.2 hF₀).le)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hF₀.ne'])
  have hlim : Continuous fun t : ℝ => (1 - t) • point y + t • point b := by fun_prop
  refine (isCompact_image_weights _).isClosed.mem_of_tendsto (b := nhdsWithin 0 (Set.Ioi 0))
    ((hlim.tendsto' 0 (point y) (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  have ht₁ := sub_pos.2 ht.2
  have hy' : (1 - t) • y + t • b ∈ weights T := by
    refine ⟨fun v => add_nonneg (mul_nonneg ht₁.le (h₀ v)) (mul_nonneg ht.1.le (hb'.1 v)), ?_, F,
      hF.1, ?_⟩
    · rw [map_add, map_smul, map_smul, h₁, hb'.2.1]
      simp
    · exact Finsupp.support_add.trans (union_subset (Finsupp.support_smul.trans hyF)
        (Finsupp.support_smul.trans (support_weigh F _)))
  have hpoint : (1 - t) • point y + t • point b = point ((1 - t) • y + t • b) := by simp
  rw [hpoint]
  obtain ⟨y', ⟨h₀', h₁', F', hF', hyF'⟩, h'⟩ := h ⟨_, hy', rfl⟩
  refine ⟨y', ⟨h₀', h₁', F', ?_, hyF'⟩, h'⟩
  rw [Finsupp.support_filter, mem_filter]
  refine ⟨hF', fun hPF' => hF.2 ?_⟩
  have hF'T := hP F' hF' hPF'
  obtain rfl := hT.injOn ⟨h₀', h₁', F', hF'T, hyF'⟩ hy' h'
  rwa [eq_of_subset_of_card_le (fun v hv => hyF' (Finsupp.mem_support_iff.2 ?_))
    ((hT.card_eq F' hF'T).trans (hT.card_eq F hF.1).symm).le]
  refine (add_pos_of_nonneg_of_pos (mul_nonneg ht₁.le (h₀ v)) (mul_pos ht.1 ?_)).ne'
  exact (weigh_apply_of_mem _ hv).symm ▸ inv_pos.2 hF₀

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A part of an embedded complex. -/
theorem IsEmbedded.filter (hT : IsEmbedded T) (P : Finset E → Prop) [DecidablePred P] :
    IsEmbedded (T.filter P) := by
  have h : (T.filter P).support ⊆ T.support := by
    rw [Finsupp.support_filter]
    exact filter_subset _ _
  have h' : weights (T.filter P) ⊆ weights T := fun y ⟨h₀, h₁, F, hF, hy⟩ => ⟨h₀, h₁, F, h hF, hy⟩
  exact ⟨fun F hF => hT.card_eq F (h hF), hT.injOn.mono h'⟩

/-- **The parts of two complexes outside a common part** are joined by moves when the complexes have
the same boundary and cover the same set. -/
theorem IsEmbedded.moves_filter (hT : IsEmbedded T) {T' : Chain E} (hT' : IsEmbedded T')
    (hbd : bd T = bd T') (hc : point '' weights T = point '' weights T') {P : Finset E → Prop}
    [DecidablePred P] (hP : ∀ F, P F → (F ∈ T.support ↔ F ∈ T'.support)) :
    Moves ∅ (T.filter fun F => ¬P F) (T'.filter fun F => ¬P F) := by
  refine moves_of_bd_eq (hT.filter _) (hT'.filter _) ?_ (Set.Subset.antisymm
    (hT.image_weights_filter_subset (fun F hF h => (hP F h).2 hF) hc.subset)
    (hT'.image_weights_filter_subset (fun F hF h => (hP F h).1 hF) hc.superset))
  have h₁ : T.filter P = T'.filter P := by
    rw [← sum_support (T.filter P), ← sum_support (T'.filter P), Finsupp.support_filter,
      Finsupp.support_filter]
    exact sum_congr (by ext F; simp only [mem_filter]; exact and_congr_left (hP F)) fun _ _ => rfl
  have h₂ (T : Chain E) : bd (T.filter fun F => ¬P F) = bd T - bd (T.filter P) := by
    rw [← map_sub, ← eq_sub_of_add_eq' (T.filter_add_filter_not P)]
  rw [h₂, h₂, hbd, h₁]

/-- **The edge from the moved vertex.**  The vertex of a star at the origin is moved a little, away
from another vertex `a`, and the edge from there to `a` is starred at the origin.  Moves join the
complexes, and also their parts that do not contain `a`. -/
theorem IsEmbedded.exists_starred_edge (hT : IsEmbedded T) (h₀ : ∀ F ∈ T.support, 0 ∈ F)
    (hbd : ∀ s ∈ (bd T).support, 0 ∉ s) {μ : E → ℝ} {C : NNReal} (hμ : LipschitzWith C μ)
    (hμT : ∀ y ∈ weights T, μ (point y) = y 0) (hμ₀ : ∀ z ∉ point '' weights T, μ z = 0) {a : E}
    (ha₀ : a ≠ 0) (ha : ∃ F ∈ T.support, a ∈ F) :
    ∃ (w : E) (α β : ℝ) (S S' : Chain E), 0 < α ∧ 0 < β ∧ α + β = 1 ∧ α • a + β • w = 0 ∧
      (∀ F ∈ T.support, w ∉ F) ∧ Moves ∅ T S ∧ (∀ F ∈ S.support, 0 ∉ F) ∧
      S' = starAt {a, w} 0 S ∧ (∀ F, a ∈ F → (F ∈ T.support ↔ F ∈ S'.support)) ∧
      Moves ∅ (T.filter fun F => a ∉ F) (S'.filter fun F => a ∉ F) := by
  set r : ℝ := C * ‖a‖ + 1 with hr
  have hr₀ : 0 < r := by positivity
  set w := -(r⁻¹ • a) with hw
  have hw₀ : w ≠ 0 := neg_ne_zero.2 (smul_ne_zero (inv_ne_zero hr₀.ne') ha₀)
  have hCw : C * ‖w‖ < 1 := by
    rw [hw, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr₀), mul_left_comm,
      inv_mul_lt_one₀ hr₀]
    linarith
  obtain ⟨hwT, hS, hc⟩ := hT.starAt_zero h₀ hμ hμT hμ₀ hw₀ hCw
  set S := starAt {0} w T with hSdef
  have hS₀ : ∀ F ∈ S.support, 0 ∉ F := fun F hF h => by
    obtain ⟨u, -, rfl⟩ := exists_of_mem_support_starAt h₀ hwT hF
    exact notMem_erase 0 u ((mem_insert.1 h).resolve_left hw₀.symm)
  have hbdS : bd S = bd T := by
    rw [hSdef, bd_starAt, starAt, LinearMap.add_apply, LinearMap.comp_apply,
      link_eq_zero fun s hs h => hbd s hs (singleton_subset_iff.1 h), map_zero, add_zero,
      LinearMap.id_apply]
  obtain ⟨F₀, hF₀, haF₀⟩ := ha
  have hwa : w ≠ a := fun h => hwT F₀ hF₀ (h ▸ haF₀)
  have hins {F : Finset E} (hF : F ∈ T.support) : insert w (F.erase 0) ∈ S.support :=
    insert_mem_support_starAt hwT hF (singleton_subset_iff.2 (h₀ F hF)) (mem_singleton_self 0)
  have hsum : (1 + r)⁻¹ • a + (r * (1 + r)⁻¹) • w = 0 := by
    rw [hw, smul_neg, smul_smul, mul_right_comm, mul_inv_cancel₀ hr₀.ne', one_mul, add_neg_cancel]
  have hstar : IsStarring ∅ S (starAt {a, w} 0 S) := by
    refine ⟨{a, w}, 0, ⟨fun v => if v = a then (1 + r)⁻¹ else r * (1 + r)⁻¹, fun v _ => ?_, ?_, ?_⟩,
      Set.notMem_empty _, ⟨_, hins hF₀, ?_⟩, hS₀, link_eq_zero fun s hs h => ?_, rfl⟩
    · dsimp only
      split_ifs <;> positivity
    · rw [sum_pair hwa.symm, if_pos rfl, if_neg hwa]
      field_simp
    · rw [sum_pair hwa.symm]
      dsimp only
      rw [if_pos rfl, if_neg hwa, hsum]
    · exact insert_subset_iff.2 ⟨mem_insert_of_mem (mem_erase.2 ⟨ha₀, haF₀⟩),
        singleton_subset_iff.2 (mem_insert_self _ _)⟩
    · obtain ⟨F, hF, q, -, rfl⟩ := exists_of_mem_support_bd (hbdS ▸ hs)
      exact hwT F hF (mem_of_mem_erase (h (mem_insert_of_mem (mem_singleton_self w))))
  have hS' := hstar.isEmbedded_iff.2 hS
  have hP : ∀ F, a ∈ F → (F ∈ T.support ↔ F ∈ (starAt {a, w} 0 S).support) := by
    refine fun F haF => ⟨fun hF => ?_, fun hF => ?_⟩
    · have := insert_mem_support_starAt (A := {a, w}) hS₀ (hins hF) (v := w) ?_ (by simp)
      · rwa [erase_insert fun h => hwT F hF (mem_of_mem_erase h), insert_erase (h₀ F hF)] at this
      · exact insert_subset_iff.2 ⟨mem_insert_of_mem (mem_erase.2 ⟨ha₀, haF⟩),
          singleton_subset_iff.2 (mem_insert_self _ _)⟩
    · rcases mem_support_starAt hS₀ hF with ⟨hF, h⟩ | ⟨u, hu, -, v, hv, rfl⟩
      · obtain ⟨u, -, rfl⟩ := exists_of_mem_support_starAt h₀ hwT hF
        exact (h (insert_subset_iff.2 ⟨haF, singleton_subset_iff.2 (mem_insert_self _ _)⟩)).elim
      · obtain ⟨u, hu', rfl⟩ := exists_of_mem_support_starAt h₀ hwT hu
        have hva : v ≠ a := by
          rintro rfl
          exact notMem_erase v _ ((mem_insert.1 haF).resolve_left ha₀)
        rwa [mem_singleton.1 ((mem_insert.1 hv).resolve_left hva), erase_insert fun h =>
          hwT u hu' (mem_of_mem_erase h), insert_erase (h₀ u hu')]
  exact ⟨w, (1 + r)⁻¹, r * (1 + r)⁻¹, S, _, by positivity, by positivity, by field_simp, hsum, hwT,
    moves_of_bd_eq hT hS hbdS.symm hc.symm, hS₀, rfl, hP, hT.moves_filter hS'
      (hbdS.symm.trans hstar.bd_eq.symm) (hc.symm.trans hstar.image_eq.symm) hP⟩

end

end DefectTQFT.Linear
