/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Embedded
import Canon.Lemmas.Manifold.Largest.Basic
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Barycentric coordinates as families of functions

The barycentric coordinates of a linear complex are continuous functions which change linearly in
the directions of each simplex.  Two more points than the dimension in general position span a
convex set with two triangulations, the sides of the boundary of a simplex, whose coordinates differ
by a multiple of the relation between the points.

## Main definitions

* `DefectTQFT.Linear.HasVerticesAt`: functions which are coordinates for given vertices.
* `DefectTQFT.Linear.IsCoordinates`: functions which are the coordinates of a complex.
* `DefectTQFT.Linear.IsWeighted`: convex weights on given vertices with a given sum.

## Main results

* `DefectTQFT.Linear.exists_otherSide`: coordinates on one side give coordinates on the other.
-/

open Set Filter Topology Module Manifold

noncomputable section

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- Near `z` the functions `F` are barycentric coordinates for the vertices `p`: when a point near
`z` moves by a small multiple of `∑ e i • p i`, where `e` has the sum zero and changes only
coordinates that are positive at `z`, they change by that multiple of `e`. -/
def HasVerticesAt (p : Fin N → E) (F : E → Fin N → ℝ) (z : E) : Prop :=
  ∀ e : Fin N → ℝ, ∑ i, e i = 0 → (∀ i, e i ≠ 0 → 0 < F z i) →
    ∀ᶠ q : E × ℝ in 𝓝 (z, 0), F (q.1 + q.2 • ∑ i, e i • p i) = F q.1 + q.2 • e

/-- On the complex `T` with vertices among the `p i` the functions `F` are its barycentric
coordinates, also near its boundary. -/
structure IsCoordinates (p : Fin N → E) (F : E → Fin N → ℝ) (T : Chain E) : Prop where
  eq : ∀ y ∈ weights T, ∀ i, F (point y) i = y (p i)
  hasVerticesAt : ∀ y ∈ weights T, HasVerticesAt p F (point y)
  isLipschitzAt : ∀ y ∈ weights T, IsLipschitzAt 𝓘(ℝ, E) F (point y)

/-- The values of `F` at `z` are convex weights on the vertices `p i`, `i ∈ Q`, with the sum `z`. -/
structure IsWeighted (p : Fin N → E) (Q : Finset (Fin N)) (z : E) (y : Fin N → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ y i
  sum_eq_one : ∑ i, y i = 1
  eq_zero : ∀ i ∉ Q, y i = 0
  sum_smul : ∑ i, y i • p i = z

theorem IsWeighted.mem_convexHull {p : Fin N → E} {Q : Finset (Fin N)} {z : E} {y : Fin N → ℝ}
    (h : IsWeighted p Q z y) : z ∈ convexHull ℝ (p '' Q) := by
  have h₁ : ∑ i ∈ Q, y i = 1 := by
    rw [← h.sum_eq_one]
    exact Finset.sum_subset (Finset.subset_univ Q) fun i _ hi => h.eq_zero i hi
  have h₂ : ∑ i ∈ Q, y i • p i = z := by
    rw [← h.sum_smul]
    exact Finset.sum_subset (Finset.subset_univ Q) fun i _ hi => by rw [h.eq_zero i hi, zero_smul]
  rw [← h₂]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => h.nonneg i) h₁ fun i hi =>
    subset_convexHull ℝ _ (mem_image_of_mem p hi)

/-- Positive weights may be changed a little. -/
theorem IsWeighted.add_smul {p : Fin N → E} {Q : Finset (Fin N)} {z : E} {y e : Fin N → ℝ}
    (h : IsWeighted p Q z y) (he : ∑ i, e i = 0) {t : ℝ}
    (hpos : ∀ i, e i ≠ 0 → 0 < y i ∧ 0 < y i + t * e i) :
    IsWeighted p Q (z + t • ∑ i, e i • p i) (y + t • e) where
  nonneg i := by
    by_cases hi : e i = 0
    · simpa [hi] using h.nonneg i
    · exact (hpos i hi).2.le
  sum_eq_one := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, he, h.sum_eq_one]
  eq_zero i hi := by
    have h₃ := h.eq_zero i hi
    have h₄ : e i = 0 := by_contra fun h => (hpos i h).1.ne' h₃
    rw [Pi.add_apply, h₃, Pi.smul_apply, h₄, smul_zero, add_zero]
  sum_smul := by
    simp only [Pi.add_apply, Pi.smul_apply, _root_.add_smul, Finset.sum_add_distrib, h.sum_smul,
      Finset.smul_sum, smul_eq_mul, mul_smul]

section Circuit

variable {p : Fin N → E} {Q : Finset (Fin N)} {c : Fin N → ℝ}

/-- Relations between the points of a circuit are multiples of one. -/
theorem exists_eq_smul (hQ : Q.Nonempty) (hc : ∀ i, c i ≠ 0 ↔ i ∈ Q) (hc₀ : ∑ i, c i = 0)
    (hcp : ∑ i, c i • p i = 0) (hi : ∀ i ∈ Q, AffineIndependent ℝ fun j : Q.erase i => p j)
    {e : Fin N → ℝ} (he : ∀ i ∉ Q, e i = 0) (he₀ : ∑ i, e i = 0) (hep : ∑ i, e i • p i = 0) :
    ∃ t : ℝ, e = t • c := by
  obtain ⟨i, hiQ⟩ := hQ
  have hci := (hc i).2 hiQ
  refine ⟨e i / c i, ?_⟩
  set d := e - (e i / c i) • c with hd
  have hdi : ∀ j ∉ Q.erase i, d j = 0 := fun j hj => by
    by_cases h : j = i
    · rw [h, hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hci, sub_self]
    · have hjQ : j ∉ Q := fun h' => hj (Finset.mem_erase.2 ⟨h, h'⟩)
      rw [hd, Pi.sub_apply, Pi.smul_apply, he j hjQ, not_not.1 (mt (hc j).1 hjQ), smul_zero,
        sub_zero]
  have h₀ : ∑ j, d j = 0 := by
    simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, he₀,
      ← Finset.mul_sum, hc₀, mul_zero, sub_zero]
  have h₁ : ∑ j, d j • p j = 0 := by
    simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib, hep,
      mul_smul, ← Finset.smul_sum, hcp, smul_zero, sub_zero]
  have h₂ := affineIndependent_iff.1 (hi i hiQ) Finset.univ (fun j => d j)
    (by rw [Finset.sum_coe_sort (Q.erase i) d, ← h₀]
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hdi j hj)
    (by rw [Finset.sum_coe_sort (Q.erase i) fun j => d j • p j, ← h₁]
        exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by rw [hdi j hj, zero_smul])
  refine sub_eq_zero.1 (funext fun j => ?_)
  by_cases hj : j ∈ Q.erase i
  · exact h₂ ⟨j, hj⟩ (Finset.mem_univ _)
  · exact hdi j hj

/-- Weights of a point on the side of a circuit are determined by the point. -/
theorem IsWeighted.unique (hQ : Q.Nonempty) (hc : ∀ i, c i ≠ 0 ↔ i ∈ Q) (hc₀ : ∑ i, c i = 0)
    (hcp : ∑ i, c i • p i = 0) (hi : ∀ i ∈ Q, AffineIndependent ℝ fun j : Q.erase i => p j) {z : E}
    {y y' : Fin N → ℝ} (h : IsWeighted p Q z y) (h' : IsWeighted p Q z y')
    (hy : ∃ i, c i < 0 ∧ y i = 0) (hy' : ∃ i, c i < 0 ∧ y' i = 0) : y = y' := by
  obtain ⟨t, ht⟩ := exists_eq_smul hQ hc hc₀ hcp hi (e := y - y')
    (fun i hi => by rw [Pi.sub_apply, h.eq_zero i hi, h'.eq_zero i hi, sub_zero])
    (by simp [Finset.sum_sub_distrib, h.sum_eq_one, h'.sum_eq_one])
    (by simp [sub_smul, Finset.sum_sub_distrib, h.sum_smul, h'.sum_smul])
  obtain ⟨i, hi₀, hyi⟩ := hy
  obtain ⟨j, hj₀, hyj⟩ := hy'
  have h₁ := congrFun ht i
  have h₂ := congrFun ht j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hyi, hyj] at h₁ h₂
  have h₃ := h'.nonneg i
  have h₄ := h.nonneg j
  have : t = 0 := by
    rcases lt_trichotomy t 0 with h | h | h
    · nlinarith [mul_pos_of_neg_of_neg h hi₀]
    · exact h
    · nlinarith [mul_neg_of_pos_of_neg h hj₀]
  rw [this, zero_smul, sub_eq_zero] at ht
  exact ht

/-- A point with positive weights on all points of a circuit is inside their convex hull. -/
theorem convexHull_mem_nhds [FiniteDimensional ℝ E] (hQ : Q.card = finrank ℝ E + 2)
    (hi : ∀ i ∈ Q, AffineIndependent ℝ fun j : Q.erase i => p j) {z : E} {y : Fin N → ℝ}
    (h : IsWeighted p Q z y) (hy : ∀ i ∈ Q, 0 < y i) : convexHull ℝ (p '' Q) ∈ 𝓝 z := by
  obtain ⟨i, hiQ⟩ : Q.Nonempty := Finset.card_pos.1 (by omega)
  have hspan : affineSpan ℝ (range fun j : Q.erase i => p j) = ⊤ := by
    rw [(hi i hiQ).affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_coe,
      Finset.card_erase_of_mem hiQ, hQ]
    rfl
  let b : AffineBasis (Q.erase i) ℝ E := ⟨_, hi i hiQ, hspan⟩
  -- weights of the points near `z`
  let u : E → Fin N → ℝ := fun x j =>
    if h : j ∈ Q.erase i then b.coord ⟨j, h⟩ x - b.coord ⟨j, h⟩ z else 0
  have hu (x : E) (j : Q.erase i) : u x j = b.coord j x - b.coord j z := dif_pos j.2
  have hu₀ (x : E) : ∑ j, u x j = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Q.erase i)) fun j _ hj => dif_neg hj,
      ← Finset.sum_coe_sort, Finset.sum_congr rfl fun j _ => hu x j, Finset.sum_sub_distrib,
      b.sum_coord_apply_eq_one, b.sum_coord_apply_eq_one, sub_self]
  have hu₁ (x : E) : ∑ j, u x j • p j = x - z := by
    rw [← Finset.sum_subset (Finset.subset_univ (Q.erase i)) fun j _ hj => by
        rw [show u x j = 0 from dif_neg hj, zero_smul],
      ← Finset.sum_coe_sort _ fun j => u x j • p j]
    simp only [hu, sub_smul, Finset.sum_sub_distrib]
    exact congrArg₂ _ (b.linear_combination_coord_eq_self x) (b.linear_combination_coord_eq_self z)
  have hw : ∀ᶠ x in 𝓝 z, ∀ j ∈ Q, 0 < y j + u x j := by
    refine (Finset.eventually_all Q).2 fun j hj => ?_
    have h₁ : Continuous fun x => y j + u x j := by
      by_cases h : j ∈ Q.erase i
      · simp only [u, dif_pos h]
        exact continuous_const.add ((b.coord ⟨j, h⟩).continuous_of_finiteDimensional.sub
          continuous_const)
      · simp only [u, dif_neg h]
        fun_prop
    refine (h₁.tendsto z).eventually_const_lt ?_
    simp only [u, sub_self, dite_eq_ite, ite_self, add_zero]
    exact hy j hj
  filter_upwards [hw] with x hx
  have hQ₀ : ∀ j ∉ Q, y j + u x j = 0 := fun j hj => by
    rw [h.eq_zero j hj, show u x j = 0 from dif_neg fun h => hj (Finset.mem_of_mem_erase h),
      add_zero]
  refine IsWeighted.mem_convexHull (y := fun j => y j + u x j) ⟨fun j => ?_, ?_, hQ₀, ?_⟩
  · by_cases hj : j ∈ Q
    · exact (hx j hj).le
    · exact (hQ₀ j hj).ge
  · rw [Finset.sum_add_distrib, h.sum_eq_one, hu₀, add_zero]
  · simp only [add_smul, Finset.sum_add_distrib, h.sum_smul, hu₁, add_sub_cancel]

omit [NormedSpace ℝ E] in
theorem isLipschitzAt_iff [NormedSpace ℝ E] {G : Type*} [PseudoEMetricSpace G] {F : E → G} {z : E} :
    IsLipschitzAt 𝓘(ℝ, E) F z ↔ ∃ C, ∃ s ∈ 𝓝 z, LipschitzOnWith C F s := by
  simp only [IsLipschitzAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, id_eq, Function.comp_id]

/-- **The other side of a circuit.** -/
theorem exists_otherSide [FiniteDimensional ℝ E] (hQ : Q.card = finrank ℝ E + 2)
    (hc : ∀ i, c i ≠ 0 ↔ i ∈ Q) (hc₀ : ∑ i, c i = 0) (hcp : ∑ i, c i • p i = 0)
    (hi : ∀ i ∈ Q, AffineIndependent ℝ fun j : Q.erase i => p j) {F : E → Fin N → ℝ}
    (hF : ∀ z ∈ convexHull ℝ (p '' Q), IsWeighted p Q z (F z)) :
    ∃ F' : E → Fin N → ℝ,
      (∀ z ∈ convexHull ℝ (p '' Q), IsWeighted p Q z (F' z) ∧ ∃ i, c i < 0 ∧ F' z i = 0) ∧
      (∀ z ∉ convexHull ℝ (p '' Q), F' z = F z) ∧
      ∀ z, IsLipschitzAt 𝓘(ℝ, E) F z → IsLipschitzAt 𝓘(ℝ, E) F' z ∧
        (HasVerticesAt p F z → HasVerticesAt p F' z) := by
  classical
  set C := convexHull ℝ (p '' Q) with hC
  have hCc : IsClosed C := (Q.finite_toSet.image p).isClosed_convexHull ℝ
  have hQne : Q.Nonempty := Finset.card_pos.1 (by omega)
  set R : Finset (Fin N) := Finset.univ.filter fun i => c i < 0 with hR
  have hRne : R.Nonempty := by
    obtain ⟨i, hiQ⟩ := hQne
    obtain ⟨j, -, hj⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (s := Finset.univ)
      (fun i => -c i) (by simp [hc₀]) ⟨i, Finset.mem_univ i, neg_ne_zero.2 ((hc i).2 hiQ)⟩
    exact ⟨j, by simpa [hR] using hj⟩
  have hRc : ∀ i ∈ R, 0 < -c i := fun i hi => by simpa [hR] using hi
  let r : E → ℝ := fun z => R.inf' hRne fun i => F z i / -c i
  let s : E → ℝ := C.indicator r
  have hs₀ : ∀ z ∈ C, 0 ≤ s z := fun z hz => by
    simp only [s, indicator_of_mem hz, r]
    exact (Finset.le_inf'_iff _ _).2 fun i hi => div_nonneg ((hF z hz).nonneg i) (hRc i hi).le
  have hw : ∀ z ∈ C, IsWeighted p Q z (F z + s z • c) ∧ ∃ i, c i < 0 ∧ (F z + s z • c) i = 0 := by
    intro z hz
    refine ⟨⟨fun i => ?_, ?_, fun i hi => ?_, ?_⟩, ?_⟩
    · rcases lt_or_ge (c i) 0 with h | h
      · have h₁ : s z ≤ F z i / -c i := by
          simp only [s, indicator_of_mem hz, r]
          exact Finset.inf'_le _ (by simpa [hR] using h)
        rw [le_div_iff₀ (neg_pos.2 h)] at h₁
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · exact add_nonneg ((hF z hz).nonneg i) (mul_nonneg (hs₀ z hz) h)
    · simp [Finset.sum_add_distrib, (hF z hz).sum_eq_one, ← Finset.mul_sum, hc₀]
    · simp [(hF z hz).eq_zero i hi, not_not.1 (mt (hc i).1 hi)]
    · simp [add_smul, Finset.sum_add_distrib, (hF z hz).sum_smul, mul_smul, ← Finset.smul_sum, hcp]
    · obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' hRne fun i => F z i / -c i
      have h₁ : s z = F z i / -c i := by
        simp only [s, indicator_of_mem hz, r]
        exact h
      refine ⟨i, neg_pos.1 (hRc i hi), ?_⟩
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁, div_neg, neg_mul,
        div_mul_cancel₀ _ (neg_ne_zero.1 (hRc i hi).ne'), add_neg_cancel]
  -- where the two sides differ, the point is inside
  have hint : ∀ z ∈ C, s z ≠ 0 → C ∈ 𝓝 z := by
    intro z hz h
    have h₀ := (hs₀ z hz).lt_of_ne' h
    have h₁ := hw z hz
    have h₂ : ∀ i ∈ Q, 0 < (F z + (s z / 2) • c) i := fun i hi => by
      have h₂ := (hF z hz).nonneg i
      have h₃ := h₁.1.nonneg i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₃ ⊢
      rcases ((hc i).2 hi).lt_or_gt with h | h
      · linarith [mul_neg_of_pos_of_neg h₀ h]
      · linarith [mul_pos h₀ h]
    have h₃ : ∀ i ∉ Q, (F z + (s z / 2) • c) i = 0 := fun i hi => by
      simp [(hF z hz).eq_zero i hi, not_not.1 (mt (hc i).1 hi)]
    refine convexHull_mem_nhds hQ hi (y := F z + (s z / 2) • c) ⟨fun i => ?_, ?_, h₃, ?_⟩ h₂
    · by_cases hi : i ∈ Q
      · exact (h₂ i hi).le
      · exact (h₃ i hi).ge
    · simp [Finset.sum_add_distrib, (hF z hz).sum_eq_one, ← Finset.mul_sum, hc₀]
    · simp [add_smul, Finset.sum_add_distrib, (hF z hz).sum_smul, mul_smul, ← Finset.smul_sum, hcp]
  have hLs : ∀ z, IsLipschitzAt 𝓘(ℝ, E) F z → IsLipschitzAt 𝓘(ℝ, E) (fun z => F z + s z • c) z := by
    intro z hz
    obtain ⟨K, V, hV, hK⟩ := isLipschitzAt_iff.1 hz
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    set B : ℝ := ∑ i ∈ R, (-c i)⁻¹ with hB
    have hB₀ : 0 ≤ B := Finset.sum_nonneg fun i hi => (inv_pos.2 (hRc i hi)).le
    have h₁ : ∀ x ∈ Metric.ball z ε, ∀ y ∈ Metric.ball z ε, x ∈ C → y ∈ C →
        s x ≤ s y + K * B * dist x y := by
      intro x hx y hy hxC hyC
      obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' hRne fun i => F y i / -c i
      have hy' : s y = F y i / -c i := (indicator_of_mem hyC r).trans h
      have hx' : s x ≤ F x i / -c i := (indicator_of_mem hxC r).trans_le (Finset.inf'_le _ hi)
      have h₂ : F x i - F y i ≤ K * dist x y :=
        (le_abs_self _).trans ((dist_le_pi_dist (F x) (F y) i).trans
          (hK.dist_le_mul x (hεV hx) y (hεV hy)))
      have h₃ : (-c i)⁻¹ ≤ B := Finset.single_le_sum (f := fun i => (-c i)⁻¹)
        (fun i hi => (inv_pos.2 (hRc i hi)).le) hi
      calc s x ≤ F x i / -c i := hx'
        _ = s y + (F x i - F y i) * (-c i)⁻¹ := by rw [hy']; ring
        _ ≤ s y + K * dist x y * B := by
          gcongr
          exact (inv_pos.2 (hRc i hi)).le
        _ = _ := by ring
    have h₂ : ∀ x ∈ Metric.ball z ε, ∀ y ∈ Metric.ball z ε, s x ≤ s y + K * B * dist x y := by
      intro x hx y hy
      have hKB : 0 ≤ K * B := mul_nonneg K.2 hB₀
      have hsy : 0 ≤ s y := by
        by_cases hyC : y ∈ C
        · exact hs₀ y hyC
        · exact (indicator_of_notMem hyC r).ge
      by_cases hxC : x ∈ C
      swap
      · rw [show s x = 0 from indicator_of_notMem hxC r]
        positivity
      by_cases hyC : y ∈ C
      · exact h₁ x hx y hy hxC hyC
      obtain ⟨q, hq, hqC, hqi⟩ : ∃ q ∈ segment ℝ x y, q ∈ C ∧ q ∉ interior C := by
        by_contra! h
        obtain ⟨q, -, hqi, hqC⟩ := (convex_segment (𝕜 := ℝ) x y).isPreconnected (interior C) Cᶜ
          isOpen_interior hCc.isOpen_compl (fun q hq => or_iff_not_imp_right.2 fun hqC =>
            h q hq (not_not.1 hqC)) ⟨x, left_mem_segment ℝ x y, h x (left_mem_segment ℝ x y) hxC⟩
          ⟨y, right_mem_segment ℝ x y, hyC⟩
        exact hqC (interior_subset hqi)
      have hq₀ : s q = 0 := by_contra fun h => hqi (mem_interior_iff_mem_nhds.2 (hint q hqC h))
      refine (h₁ x hx q ((convex_ball z ε).segment_subset hx hy hq) hxC hqC).trans ?_
      rw [hq₀]
      have : dist x q ≤ dist x y := by
        rw [← dist_add_dist_of_mem_segment hq]
        exact le_add_of_nonneg_right dist_nonneg
      gcongr
    refine isLipschitzAt_iff.2 ⟨K + K * B.toNNReal * ‖c‖₊, _, Metric.ball_mem_nhds z hε,
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    have h₃ : |s x - s y| ≤ K * B * dist x y := abs_sub_le_iff.2
      ⟨sub_le_iff_le_add'.2 (h₂ x hx y hy), sub_le_iff_le_add'.2 (dist_comm x y ▸ h₂ y hy x hx)⟩
    have h₄ := hK.dist_le_mul x (hεV hx) y (hεV hy)
    calc dist (F x + s x • c) (F y + s y • c) ≤ dist (F x) (F y) + |s x - s y| * ‖c‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_add_comm, ← sub_smul]
          exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ K * dist x y + K * B * dist x y * ‖c‖ := by gcongr
      _ = _ := by
        push_cast
        rw [Real.coe_toNNReal B hB₀]
        ring
  refine ⟨fun z => F z + s z • c, hw, fun z hz => ?_, fun z hz => ⟨hLs z hz, fun hv e he hez => ?_⟩⟩
  · simp [s, indicator_of_notMem hz]
  have hcont : ContinuousAt (fun z => F z + s z • c) z := by
    obtain ⟨K, V, hV, hK⟩ := isLipschitzAt_iff.1 (hLs z hz)
    exact hK.continuousOn.continuousAt hV
  set v := ∑ i, e i • p i
  have hmove : Tendsto (fun q : E × ℝ => q.1 + q.2 • v) (𝓝 (z, 0)) (𝓝 z) := by
    have : Continuous fun q : E × ℝ => q.1 + q.2 • v := by fun_prop
    simpa using this.tendsto (z, 0)
  by_cases hzC : z ∈ C
  swap
  · have hs : s z = 0 := indicator_of_notMem hzC r
    have h₁ : ∀ᶠ y in 𝓝 z, s y = 0 := by
      filter_upwards [hCc.isOpen_compl.mem_nhds hzC] with y hy using indicator_of_notMem hy r
    filter_upwards [hv e he (by simpa [hs] using hez), hmove.eventually h₁,
      (continuous_fst.tendsto (z, (0 : ℝ))).eventually h₁] with q h₁ h₂ h₃
    rw [h₁, h₂, h₃, zero_smul, add_zero, add_zero]
  -- inside the convex hull the coordinates are determined
  have hpos : ∀ᶠ q : E × ℝ in 𝓝 (z, 0), ∀ i, e i ≠ 0 →
      0 < (F q.1 + s q.1 • c) i ∧ 0 < (F q.1 + s q.1 • c) i + q.2 * e i := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : e i = 0
    · exact .of_forall fun q h => (h hi).elim
    have h₁ : Tendsto (fun q : E × ℝ => (F q.1 + s q.1 • c) i) (𝓝 (z, 0))
        (𝓝 ((F z + s z • c) i)) :=
      ((continuous_apply i).continuousAt.comp hcont).tendsto.comp (continuous_fst.tendsto _)
    have h₂ : Tendsto (fun q : E × ℝ => (F q.1 + s q.1 • c) i + q.2 * e i) (𝓝 (z, 0))
        (𝓝 ((F z + s z • c) i + 0 * e i)) :=
      h₁.add ((continuous_snd.tendsto _).mul_const _)
    filter_upwards [h₁.eventually_const_lt (hez i hi),
      h₂.eventually_const_lt (by simpa using hez i hi)] with q h₁ h₂ _ using ⟨h₁, h₂⟩
  have hin : ∀ᶠ q : E × ℝ in 𝓝 (z, 0), q.1 ∈ C → q.1 + q.2 • v ∈ C ∧
      F (q.1 + q.2 • v) + s (q.1 + q.2 • v) • c = F q.1 + s q.1 • c + q.2 • e := by
    filter_upwards [hpos] with q hq hqC
    obtain ⟨h₁, i, hi, hi₀⟩ := hw q.1 hqC
    have h₂ := h₁.add_smul he hq
    have h₃ := h₂.mem_convexHull
    refine ⟨h₃, IsWeighted.unique hQne hc hc₀ hcp ‹_› (hw _ h₃).1 h₂ (hw _ h₃).2 ⟨i, hi, ?_⟩⟩
    have h₄ : e i = 0 := by_contra fun h => (hq i h).1.ne' hi₀
    rw [Pi.add_apply, hi₀, Pi.smul_apply, h₄, smul_zero, add_zero]
  have hout : ∀ᶠ q : E × ℝ in 𝓝 (z, 0), q.1 + q.2 • v ∈ C → q.1 ∈ C := by
    have h₁ : Tendsto (fun q : E × ℝ => (q.1 + q.2 • v, -q.2)) (𝓝 (z, 0)) (𝓝 (z, 0)) := by
      have : Continuous fun q : E × ℝ => (q.1 + q.2 • v, -q.2) := by fun_prop
      simpa using this.tendsto (z, 0)
    filter_upwards [h₁.eventually hin] with q hq hqC
    simpa using (hq hqC).1
  by_cases hs : s z = 0
  · have h₁ := hv e he (by simpa [hs] using hez)
    filter_upwards [hin, hout, h₁] with q hq hq' h₁
    by_cases hqC : q.1 ∈ C
    · exact (hq hqC).2
    · have h₂ : s q.1 = 0 := indicator_of_notMem hqC r
      have h₃ : s (q.1 + q.2 • v) = 0 := indicator_of_notMem (fun h => hqC (hq' h)) r
      rw [h₁, h₂, h₃, zero_smul, add_zero, add_zero]
  · filter_upwards [hin, (continuous_fst.tendsto (z, (0 : ℝ))).eventually (hint z hzC hs)]
      with q hq hqC using (hq hqC).2

end Circuit

end DefectTQFT.Linear

end
