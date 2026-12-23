/-
The staircase triangulation of a product with an interval.
-/
import Canon.Lemmas.DefectTQFT.Bord.Product
import Canon.DefectTQFT.Bord.Bordism
import Mathlib.Algebra.BigOperators.Fin

/-!
# The prism is the product with an interval

* `DefectTQFT.isProduct_prism`: with the vertex `3 * v + t` at `v` and height proportional to `t`,
  the prism on a complex is its product with the interval, by uniqueness and existence of the
  monotone way to divide the weights of a point between two levels.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

/-- Weights at most `x` that fill up from the last vertex are determined by their sum. -/
theorem stair_unique {V : Finset ℕ} {x b b' : ℕ → ℝ} (h0 : ∀ v, 0 ≤ b v ∧ b v ≤ x v)
    (h0' : ∀ v, 0 ≤ b' v ∧ b' v ≤ x v) (hm : ∀ u v, u < v → 0 < b u → b v = x v)
    (hm' : ∀ u v, u < v → 0 < b' u → b' v = x v) (hsum : ∑ v ∈ V, b v = ∑ v ∈ V, b' v) :
    ∀ v ∈ V, b v = b' v := by
  intro v hv
  by_contra hne
  obtain ⟨p, hp, hlt⟩ : ∃ p ∈ V, b p < b' p := by
    by_contra h
    push Not at h
    exact hne ((sum_eq_sum_iff_of_le h).1 hsum.symm v hv).symm
  obtain ⟨q, hq, hlt'⟩ : ∃ q ∈ V, b' q < b q := by
    by_contra h
    push Not at h
    exact hne ((sum_eq_sum_iff_of_le h).1 hsum v hv)
  rcases lt_trichotomy p q with h | rfl | h
  · linarith [hm' p q h ((h0 p).1.trans_lt hlt), (h0 q).2]
  · exact hlt.not_gt hlt'
  · linarith [hm q p h ((h0' q).1.trans_lt hlt'), (h0' p).2]

/-- Weights at most `x` filling up from the last vertex exist with any sum up to that of `x`. -/
theorem exists_stair {V : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ v, 0 ≤ x v) (hxV : ∀ v ∉ V, x v = 0)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ ∑ v ∈ V, x v) :
    ∃ b : ℕ → ℝ, (∀ v, 0 ≤ b v ∧ b v ≤ x v) ∧ (∀ u v, u < v → 0 < b u → b v = x v) ∧
      ∑ v ∈ V, b v = τ := by
  let S : ℕ → ℝ := fun v => ∑ j ∈ V.filter (v ≤ ·), x j
  have hS : ∀ v, S v = x v + S (v + 1) := fun v => by
    simp only [S, sum_filter]
    by_cases hv : v ∈ V
    · rw [← sum_erase_add _ _ hv, ← sum_erase_add _ (fun j => if v + 1 ≤ j then x j else 0) hv,
        if_pos le_rfl, if_neg (by omega), add_zero, add_comm]
      congr 1
      exact sum_congr rfl fun j hj => by
        have := (mem_erase.1 hj).1
        exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
    · rw [hxV v hv, zero_add]
      exact sum_congr rfl fun j hj => by
        have : j ≠ v := fun h => hv (h ▸ hj)
        exact if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
  have hanti : ∀ v w, v ≤ w → S w ≤ S v := fun v w h =>
    sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun j _ hj => h.trans hj)
      fun j _ _ => hx j
  refine ⟨fun v => min τ (S v) - min τ (S (v + 1)), fun v => ⟨?_, ?_⟩, fun u v huv hu => ?_, ?_⟩
  · exact sub_nonneg.2 (min_le_min le_rfl (hanti v (v + 1) v.le_succ))
  · simp only
    rw [hS v]
    rcases le_total τ (S (v + 1)) with h | h
    · rw [min_eq_left h, min_eq_left (h.trans (le_add_of_nonneg_left (hx v))), sub_self]
      exact hx v
    · rw [min_eq_right h]
      linarith [min_le_right τ (x v + S (v + 1))]
  · have h1 : S (u + 1) < τ := by
      by_contra h
      push Not at h
      have := h.trans (hanti u (u + 1) u.le_succ)
      simp only [min_eq_left h, min_eq_left this, sub_self, lt_irrefl] at hu
    have h2 := (hanti (u + 1) v huv).trans_lt h1
    simp only
    rw [min_eq_right h2.le, min_eq_right ((hanti v (v + 1) v.le_succ).trans_lt h2).le, hS v]
    ring
  · obtain ⟨N, hN⟩ : ∃ N, V ⊆ range N := ⟨V.sup id + 1, fun v hv =>
      mem_range.2 (Nat.lt_succ_iff.2 (le_sup (f := id) hv))⟩
    have h0 : S 0 = ∑ v ∈ V, x v := by simp [S]
    have hSN : S N = 0 := sum_eq_zero fun j hj => absurd (mem_range.1 (hN (mem_filter.1 hj).1))
      (not_lt.2 (mem_filter.1 hj).2)
    rw [sum_subset hN fun v _ hv => by rw [hS v, hxV v hv, zero_add, sub_self],
      sum_range_sub' (fun v => min τ (S v)), h0, hSN, min_eq_left hτ, min_eq_right hτ0, sub_zero]

/-- The determinant of a simplex of the staircase: rows in the coordinates of the projected
simplex and the height. -/
theorem det_staircase {k : ℕ} (p : Fin k) (α h : ℝ) :
    (Matrix.of fun r j => (Fin.snoc (fun l => if p.predAbove r = l then 1 else 0)
      (α + if p.castSucc < r then h else 0) : Fin (k + 1) → ℝ) j).det =
      (-1) ^ ((k : ℕ) + p + 1) * h := by
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun r j => (Fin.snoc (fun l => if p.predAbove r = l then 1 else 0)
      (α + if p.castSucc < r then h else 0) : Fin (k + 1) → ℝ) j
  change N.det = _
  have hrow : N p.succ + (-1 : ℝ) • N p.castSucc = Pi.single (Fin.last k) h := by
    funext j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [N]
    · simp [N, (Fin.castSucc_lt_last l).ne]
  rw [← Matrix.det_updateRow_add_smul_self N p.castSucc_lt_succ.ne' (-1), hrow,
    Matrix.det_succ_row _ p.succ, sum_eq_single (Fin.last k)]
  · rw [Matrix.updateRow_self, Pi.single_eq_same]
    have hsub : (N.updateRow p.succ (Pi.single (Fin.last k) h)).submatrix p.succ.succAbove
        (Fin.last k).succAbove = 1 := by
      ext r l
      rw [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.updateRow_ne (Fin.succAbove_ne _ _)]
      have hr : p.predAbove (p.succ.succAbove r) = r := by
        rcases le_or_gt r p with hle | hlt
        · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 hle),
            Fin.predAbove_castSucc_of_le _ _ hle]
        · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 hlt),
            Fin.predAbove_succ_of_le _ _ hlt.le]
      simp [N, Matrix.one_apply, hr]
    rw [hsub, Matrix.det_one, mul_one, Fin.val_succ, Fin.val_last]
    ring_nf
  · intro j _ hj
    simp [hj]
  · simp

open StratifiedComplex Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {M : StratifiedComplex D.Label 1}

/-- Where the vertices of the prism sit. -/
def prismPlace (a b : ℝ) (p : ℕ) : (ℕ → ℝ) × ℝ :=
  (Pi.single (p / 3) 1, a + (p % 3 : ℕ) * ((b - a) / 2))

/-- The vertices of the prism. -/
theorem mem_vertices_prism {p : ℕ} : p ∈ (prism M).vertices ↔ p / 3 ∈ M.vertices := by
  change (prismLabel M {p}).isSome ↔ (M.label {p / 3}).isSome
  rw [prismLabel, if_pos ⟨by simp, by simp⟩, image_singleton]

/-- The vertices at two levels. -/
def layer (M : StratifiedComplex D.Label 1) (t : ℕ) : Finset ℕ :=
  M.vertexFinset.image (fun v => 3 * v + t) ∪ M.vertexFinset.image (fun v => 3 * v + (t + 1))

theorem layer_subset {t : ℕ} (ht : t ≤ 1) : layer M t ⊆ (prism M).vertexFinset := fun p hp => by
  rw [mem_vertexFinset, mem_vertices_prism]
  rcases mem_union.1 hp with h | h <;> obtain ⟨v, hv, rfl⟩ := mem_image.1 h
  · rw [show (3 * v + t) / 3 = v by omega]
    exact mem_vertexFinset.1 hv
  · rw [show (3 * v + (t + 1)) / 3 = v by omega]
    exact mem_vertexFinset.1 hv

theorem evalAt_layer (a b : ℝ) {t : ℕ} (ht : t ≤ 1) (w : (prism M).Space)
    (hw : (prism M).support w.1 ⊆ layer M t) :
    evalAt (prism M) (prismPlace a b) w =
      (fun v => w.1 (3 * v + t) + w.1 (3 * v + (t + 1)),
        a + (t + ∑ v ∈ M.vertexFinset, w.1 (3 * v + (t + 1))) * ((b - a) / 2)) := by
  have hd : Disjoint (M.vertexFinset.image fun v => 3 * v + t)
      (M.vertexFinset.image fun v => 3 * v + (t + 1)) := disjoint_left.2 fun p hp hp' => by
    obtain ⟨v, -, rfl⟩ := mem_image.1 hp
    obtain ⟨u, -, h⟩ := mem_image.1 hp'
    omega
  have hi : ∀ t : ℕ, Set.InjOn (fun v => 3 * v + t) (M.vertexFinset : Set ℕ) :=
    fun t u _ v _ h => by simpa using h
  have hsum := sum_eq_one (prism M) w (layer_subset ht) hw
  rw [layer, sum_union hd, sum_image (hi t), sum_image (hi _)] at hsum
  rw [evalAt_eq_sum _ _ w (layer_subset ht) hw, layer, sum_union hd, sum_image (hi t),
    sum_image (hi _)]
  have h1 : ∀ v, (3 * v + t) / 3 = v ∧ (3 * v + t) % 3 = t := fun v => ⟨by omega, by omega⟩
  have h2 : ∀ v, (3 * v + (t + 1)) / 3 = v ∧ (3 * v + (t + 1)) % 3 = t + 1 :=
    fun v => ⟨by omega, by omega⟩
  refine Prod.ext (funext fun v => ?_) ?_
  · simp only [prismPlace, h1, h2, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply,
      Prod.smul_fst, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq]
    split_ifs with hv
    · rfl
    · have hz : ∀ t' ≤ 2, w.1 (3 * v + t') = 0 := fun t' ht' => w.2.2.1 _ fun h => hv (by
        rw [mem_vertexFinset, mem_vertices_prism, show (3 * v + t') / 3 = v by omega] at h
        exact mem_vertexFinset.2 h)
      rw [hz t (by omega), hz (t + 1) (by omega), add_zero]
  · simp only [prismPlace, h1, h2, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
      ← sum_mul, Nat.cast_add, Nat.cast_one]
    linear_combination (a + (t : ℝ) * ((b - a) / 2)) * hsum

/-- A simplex of the prism lies in two neighbouring levels. -/
theorem exists_subset_layer {s : Finset ℕ} (hs : s ∈ (prism M).faces) :
    ∃ t ≤ 1, s ⊆ layer M t := by
  have h : (prismLabel M s).isSome := hs
  simp only [prismLabel] at h
  split_ifs at h with hc
  · have hv : ∀ p ∈ s, p / 3 ∈ M.vertexFinset := fun p hp =>
      subset_vertexFinset h (mem_image_of_mem _ hp)
    by_cases h0 : ∃ p ∈ s, p % 3 = 0
    · obtain ⟨p₀, hp₀, hp₀'⟩ := h0
      refine ⟨0, Nat.zero_le _, fun p hp => mem_union.2 ?_⟩
      have := hc.1 p hp p₀ hp₀
      rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with h' | h'
      · exact Or.inl (mem_image.2 ⟨_, hv p hp, by omega⟩)
      · exact Or.inr (mem_image.2 ⟨_, hv p hp, by omega⟩)
    · push Not at h0
      refine ⟨1, le_rfl, fun p hp => mem_union.2 ?_⟩
      have := h0 p hp
      rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h' | h'
      · exact Or.inl (mem_image.2 ⟨_, hv p hp, by omega⟩)
      · exact Or.inr (mem_image.2 ⟨_, hv p hp, by omega⟩)
  · simp at h

/-- A simplex of the prism is a monotone staircase over a simplex of `M`. -/
theorem label_prism {s : Finset ℕ} {x : Σ i, D.Label i} (h : (prism M).label s = some x) :
    ((∀ p ∈ s, ∀ q ∈ s, p % 3 ≤ q % 3 + 1) ∧
      ∀ p ∈ s, ∀ q ∈ s, p % 3 < q % 3 → p / 3 ≤ q / 3) ∧ M.label (s.image (· / 3)) = some x := by
  change prismLabel M s = some x at h
  unfold prismLabel at h
  split_ifs at h with hc
  exact ⟨hc, h⟩

/-- The weights of the upper level fill up from the last vertex. -/
theorem eq_zero_of_lt (w : (prism M).Space) {t u v : ℕ} (ht : t ≤ 1) (huv : u < v)
    (hu : 0 < w.1 (3 * u + (t + 1))) : w.1 (3 * v + t) = 0 := by
  by_contra hv
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 w.2.2.2.1
  have := (label_prism hx).1.2 _ ((ne_zero_iff_mem_support w _).1 hv) _
    ((ne_zero_iff_mem_support w _).1 hu.ne') (by omega)
  omega

theorem evalAt_prism_injective {a b : ℝ} (hab : a < b) :
    Function.Injective (evalAt (prism M) (prismPlace a b)) := by
  suffices key : ∀ (w w' : (prism M).Space) (t t' : ℕ), t ≤ t' → t' ≤ 1 →
      (prism M).support w.1 ⊆ layer M t → (prism M).support w'.1 ⊆ layer M t' →
      evalAt (prism M) (prismPlace a b) w = evalAt (prism M) (prismPlace a b) w' → w = w' by
    intro w w' he
    obtain ⟨t, ht, hw⟩ := exists_subset_layer w.2.2.2.1
    obtain ⟨t', ht', hw'⟩ := exists_subset_layer w'.2.2.2.1
    rcases le_total t t' with h | h
    · exact key w w' t t' h ht' hw hw' he
    · exact (key w' w t' t h ht hw' hw he.symm).symm
  intro w w' t t' htt ht' hw hw' he
  have hh : (b - a) / 2 ≠ 0 := by linarith
  have hw2 : (prism M).support w.1 ⊆ layer M t' := by
    rcases eq_or_lt_of_le htt with rfl | hlt
    · exact hw
    obtain ⟨rfl, rfl⟩ : t = 0 ∧ t' = 1 := ⟨by omega, by omega⟩
    rw [evalAt_layer a b zero_le_one w hw, evalAt_layer a b le_rfl w' hw', Prod.mk.injEq] at he
    have h2 := mul_right_cancel₀ hh (add_left_cancel he.2)
    have hnn : 0 ≤ ∑ v ∈ M.vertexFinset, w'.1 (3 * v + (1 + 1)) := sum_nonneg fun v _ => w'.2.1 _
    have hsum := sum_eq_one (prism M) w (layer_subset zero_le_one) hw
    rw [layer, sum_union, sum_image (fun u _ v _ h => by simpa using h),
      sum_image (fun u _ v _ h => by simpa using h)] at hsum
    · push_cast at h2
      have hzero : ∀ v ∈ M.vertexFinset, w.1 (3 * v + 0) = 0 :=
        (sum_eq_zero_iff_of_nonneg fun v _ => w.2.1 _).1
          (le_antisymm (by simp only [add_zero, zero_add] at h2 hnn hsum ⊢; linarith)
            (sum_nonneg fun v _ => w.2.1 _))
      intro p hp
      rcases mem_union.1 (hw hp) with h | h <;> obtain ⟨v, hv, rfl⟩ := mem_image.1 h
      · exact absurd (hzero v hv) ((ne_zero_iff_mem_support w _).2 hp)
      · exact mem_union_left _ (mem_image.2 ⟨v, hv, by omega⟩)
    · exact disjoint_left.2 fun p hp hp' => by
        obtain ⟨v, -, rfl⟩ := mem_image.1 hp
        obtain ⟨u, -, h⟩ := mem_image.1 hp'
        omega
  rw [evalAt_layer a b ht' w hw2, evalAt_layer a b ht' w' hw', Prod.mk.injEq] at he
  have hx := congrFun he.1
  have hs := add_left_cancel (mul_right_cancel₀ hh (add_left_cancel he.2))
  have hup := stair_unique (V := M.vertexFinset) (b := fun v => w.1 (3 * v + (t' + 1)))
    (b' := fun v => w'.1 (3 * v + (t' + 1)))
    (x := fun v => w.1 (3 * v + t') + w.1 (3 * v + (t' + 1)))
    (fun v => ⟨w.2.1 _, le_add_of_nonneg_left (w.2.1 _)⟩)
    (fun v => ⟨w'.2.1 _, by rw [hx]; exact le_add_of_nonneg_left (w'.2.1 _)⟩)
    (fun u v huv hu => by simp [eq_zero_of_lt w ht' huv hu])
    (fun u v huv hu => by simp [hx, eq_zero_of_lt w' ht' huv hu]) hs
  apply Subtype.ext
  funext p
  by_cases hp : p ∈ layer M t'
  · rcases mem_union.1 hp with h | h <;> obtain ⟨v, hv, rfl⟩ := mem_image.1 h
    · linarith [hx v, hup v hv]
    · exact hup v hv
  · rw [eq_zero_of_support_subset w hw2 hp, eq_zero_of_support_subset w' hw' hp]

theorem exists_evalAt_prism_eq {a b : ℝ} (hab : a < b) {y : (ℕ → ℝ) × ℝ} (hy : y.1 ∈ M.points)
    (hy2 : y.2 ∈ Set.Icc a b) : ∃ w, evalAt (prism M) (prismPlace a b) w = y := by
  classical
  have hh : 0 < (b - a) / 2 := by linarith
  obtain ⟨t, ht, hτ⟩ : ∃ t ≤ 1,
      (y.2 - a) / ((b - a) / 2) - (t : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
    rcases le_total ((y.2 - a) / ((b - a) / 2)) 1 with h | h
    · exact ⟨0, zero_le_one, by simp [div_nonneg (sub_nonneg.2 hy2.1) hh.le], by simpa using h⟩
    · refine ⟨1, le_rfl, by simpa using h, ?_⟩
      rw [Nat.cast_one, sub_le_iff_le_add, div_le_iff₀ hh]
      linarith [hy2.2]
  obtain ⟨β, hβ, hβm, hβs⟩ := exists_stair (V := M.vertexFinset) hy.1 hy.2.1 hτ.1
    (hy.2.2.2.symm ▸ hτ.2)
  let w : ℕ → ℝ := fun p =>
    if p % 3 = t then y.1 (p / 3) - β (p / 3) else if p % 3 = t + 1 then β (p / 3) else 0
  have hlow : ∀ v, w (3 * v + t) = y.1 v - β v := fun v => by
    simp [w, show (3 * v + t) / 3 = v by omega, show (3 * v + t) % 3 = t by omega]
  have hupp : ∀ v, w (3 * v + (t + 1)) = β v := fun v => by
    simp [w, show (3 * v + (t + 1)) / 3 = v by omega, show (3 * v + (t + 1)) % 3 = t + 1 by omega]
  have hout : ∀ p ∉ layer M t, w p = 0 := fun p hp => by
    simp only [w]
    by_cases hv : p / 3 ∈ M.vertexFinset
    · rw [if_neg fun h => hp (mem_union_left _ (mem_image.2 ⟨_, hv, by omega⟩)),
        if_neg fun h => hp (mem_union_right _ (mem_image.2 ⟨_, hv, by omega⟩))]
    · have hy0 := hy.2.1 _ hv
      have hβ0 : β (p / 3) = 0 := le_antisymm ((hβ _).2.trans hy0.le) (hβ _).1
      simp [hy0, hβ0]
  let s : Finset ℕ := (layer M t).filter fun p => w p ≠ 0
  have himage : s.image (· / 3) = M.support y.1 := by
    ext v
    simp only [mem_image, s, mem_filter, support]
    refine ⟨fun ⟨p, ⟨hp, hne⟩, hpv⟩ => ?_, fun ⟨hv, hne⟩ => ?_⟩
    · rcases mem_union.1 hp with h | h <;> obtain ⟨u, hu, rfl⟩ := mem_image.1 h
      · obtain rfl : u = v := by omega
        refine ⟨hu, fun h0 => hne ?_⟩
        rw [hlow]
        linarith [hβ u]
      · obtain rfl : u = v := by omega
        refine ⟨hu, fun h0 => hne ?_⟩
        rw [hupp]
        linarith [hβ u]
    · by_cases hβv : β v = 0
      · exact ⟨3 * v + t, ⟨mem_union_left _ (mem_image_of_mem _ hv),
          by rwa [hlow, hβv, sub_zero]⟩, by omega⟩
      · exact ⟨3 * v + (t + 1), ⟨mem_union_right _ (mem_image_of_mem _ hv), by rwa [hupp]⟩,
          by omega⟩
  have hface : s ∈ (prism M).faces := by
    change (prismLabel M s).isSome
    rw [prismLabel, if_pos, himage]
    · exact hy.2.2.1
    · refine ⟨fun p hp q hq => ?_, fun p hp q hq hlt => ?_⟩
      · rcases mem_union.1 (mem_filter.1 hp).1 with h | h <;>
          obtain ⟨u, -, rfl⟩ := mem_image.1 h <;>
          rcases mem_union.1 (mem_filter.1 hq).1 with h | h <;>
          obtain ⟨v, -, rfl⟩ := mem_image.1 h <;> omega
      · rcases mem_union.1 (mem_filter.1 hp).1 with h | h <;>
          obtain ⟨u, -, rfl⟩ := mem_image.1 h <;>
          rcases mem_union.1 (mem_filter.1 hq).1 with h | h <;>
          obtain ⟨v, -, rfl⟩ := mem_image.1 h <;> try omega
        by_contra hvu
        have hv0 : 0 < β v :=
          (hβ v).1.lt_of_ne (Ne.symm (hupp v ▸ (mem_filter.1 hq).2))
        exact (mem_filter.1 hp).2 (by rw [hlow, hβm v u (by omega) hv0, sub_self])
  have hout' : ∀ p ∉ s, w p = 0 := fun p hp => by
    by_contra hne
    exact hp (mem_filter.2 ⟨by_contra fun h => hne (hout p h), hne⟩)
  have hsum : ∑ p ∈ s, w p = 1 := by
    rw [sum_filter_ne_zero, layer, sum_union, sum_image (fun u _ v _ h => by simpa using h),
      sum_image (fun u _ v _ h => by simpa using h), ← sum_add_distrib]
    · simp only [hlow, hupp, sub_add_cancel]
      exact hy.2.2.2
    · exact disjoint_left.2 fun p hp hp' => by
        obtain ⟨v, -, rfl⟩ := mem_image.1 hp
        obtain ⟨u, -, h⟩ := mem_image.1 hp'
        omega
  have hnn : ∀ p, 0 ≤ w p := fun p => by
    simp only [w]
    split_ifs
    · exact sub_nonneg.2 (hβ _).2
    · exact (hβ _).1
    · exact le_rfl
  refine ⟨⟨w, mem_points_of_mem_faces hface hnn hout' hsum⟩, ?_⟩
  rw [evalAt_layer a b ht _ fun p hp => by
    by_contra h
    exact (mem_filter.1 hp).2 (hout p h)]
  refine Prod.ext (funext fun v => by simp [hlow, hupp]) ?_
  simp only [hupp, hβs, add_sub_cancel]
  rw [div_mul_cancel₀ _ hh.ne', add_sub_cancel]

/-- The prism on a complex is its product with an interval. -/
theorem isProduct_prism {a b : ℝ} (hab : a < b) :
    IsProduct M (prism M) (3 * ·) (3 * · + 2) (prismPlace a b) a b where
  injective := evalAt_prism_injective hab
  range_eq := by
    refine subset_antisymm (Set.range_subset_iff.2 fun w => ?_)
      fun y hy => exists_evalAt_prism_eq hab hy.1 hy.2
    obtain ⟨t, ht, hw⟩ := exists_subset_layer w.2.2.2.1
    rw [evalAt_layer a b ht w hw]
    have h1 := sum_eq_one (prism M) w (layer_subset ht) hw
    rw [layer, sum_union, sum_image (fun u _ v _ h => by simpa using h),
      sum_image (fun u _ v _ h => by simpa using h)] at h1
    · have hu : 0 ≤ ∑ v ∈ M.vertexFinset, w.1 (3 * v + (t + 1)) := sum_nonneg fun v _ => w.2.1 _
      have hl : 0 ≤ ∑ v ∈ M.vertexFinset, w.1 (3 * v + t) := sum_nonneg fun v _ => w.2.1 _
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 w.2.2.2.1
        refine mem_points_of_mem_faces
          (mem_faces.2 (by rw [(label_prism hx).2]; rfl)) (fun v => add_nonneg (w.2.1 _) (w.2.1 _))
          (fun v hv => ?_) ?_
        · have hz : ∀ t', t' ≤ 2 → w.1 (3 * v + t') = 0 := fun t' ht' =>
            eq_zero_of_support_subset w subset_rfl fun h =>
              hv (mem_image.2 ⟨_, h, by omega⟩)
          dsimp only
          rw [hz t (by omega), hz (t + 1) (by omega), add_zero]
        · rw [sum_subset (subset_vertexFinset (P := M) (mem_faces.2 (by
              rw [(label_prism hx).2]; rfl))) fun v _ hv => ?_, sum_add_distrib, h1]
          have hz : ∀ t', t' ≤ 2 → w.1 (3 * v + t') = 0 := fun t' ht' =>
            eq_zero_of_support_subset w subset_rfl fun h =>
              hv (mem_image.2 ⟨_, h, by omega⟩)
          dsimp only
          rw [hz t (by omega), hz (t + 1) (by omega), add_zero]
      · exact le_add_of_nonneg_right (mul_nonneg (add_nonneg t.cast_nonneg hu) (by linarith))
      · have : (t : ℝ) ≤ 1 := by exact_mod_cast ht
        change a + (t + ∑ v ∈ M.vertexFinset, w.1 (3 * v + (t + 1))) * ((b - a) / 2) ≤ b
        nlinarith
    · exact disjoint_left.2 fun p hp hp' => by
        obtain ⟨v, -, rfl⟩ := mem_image.1 hp
        obtain ⟨u, -, h⟩ := mem_image.1 hp'
        omega
  labelAt_eq w y hy := by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 w.2.2.2.1
    obtain ⟨t, ht, hw⟩ := exists_subset_layer w.2.2.2.1
    rw [evalAt_layer a b ht w hw] at hy
    have himage : ((prism M).support w.1).image (· / 3) = M.support y.1 := by
      ext v
      rw [← ne_zero_iff_mem_support y, ← congrFun hy v, mem_image]
      change _ ↔ w.1 (3 * v + t) + w.1 (3 * v + (t + 1)) ≠ 0
      refine ⟨fun ⟨p, hp, hpv⟩ => ?_, fun h => ?_⟩
      · have h0 := (w.2.1 p).lt_of_ne' ((ne_zero_iff_mem_support w p).2 hp)
        have ha := w.2.1 (3 * v + t)
        have hb := w.2.1 (3 * v + (t + 1))
        rcases mem_union.1 (hw hp) with h | h <;> obtain ⟨u, -, rfl⟩ := mem_image.1 h <;>
          obtain rfl : u = v := by omega
        · exact ne_of_gt (add_pos_of_pos_of_nonneg h0 hb)
        · exact ne_of_gt (add_pos_of_nonneg_of_pos ha h0)
      · by_cases h0 : w.1 (3 * v + t) = 0
        · exact ⟨_, (ne_zero_iff_mem_support w _).1 (fun h' => h (by rw [h0, h', add_zero])),
            show (3 * v + (t + 1)) / 3 = v by omega⟩
        · exact ⟨_, (ne_zero_iff_mem_support w _).1 h0, show (3 * v + t) / 3 = v by omega⟩
    rw [labelAt, labelAt, hx, ← himage, (label_prism hx).2]
  left_apply v hv := ⟨mem_vertices_prism.2 (by rwa [show 3 * v / 3 = v by omega]), by
    simp [prismPlace, show 3 * v / 3 = v by omega]⟩
  right_apply v hv := ⟨mem_vertices_prism.2 (by rwa [show (3 * v + 2) / 3 = v by omega]), by
    simp [prismPlace, show (3 * v + 2) / 3 = v by omega, show (3 * v + 2) % 3 = 2 by omega]
    ring⟩
  exists_left p hp hpa := by
    refine ⟨p / 3, mem_vertices_prism.1 hp, ?_⟩
    simp only [prismPlace, add_eq_left, mul_eq_zero, Nat.cast_eq_zero] at hpa
    rcases hpa with h | h
    · omega
    · linarith
  exists_right p hp hpb := by
    refine ⟨p / 3, mem_vertices_prism.1 hp, ?_⟩
    simp only [prismPlace] at hpb
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h <;>
      rw [h] at hpb <;> push_cast at hpb <;> first | omega | linarith
  frame_pos s k hs hsT := by
    obtain ⟨x, hx, hcard⟩ := hsT
    obtain ⟨hc, hMx⟩ := label_prism hx
    generalize hu : s.image (· / 3) = u at hMx
    have hlt : u.card < s.card := by
      have := M.card_le hMx
      omega
    obtain ⟨q₀, hq₀, q₁, hq₁, hne, hq⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to hlt fun p hp => hu ▸ mem_image_of_mem (· / 3) hp
    wlog hlev : q₀ % 3 < q₁ % 3 generalizing q₀ q₁
    · exact this q₁ hq₁ q₀ hq₀ hne.symm hq.symm (by omega)
    have hstep : q₁ % 3 = q₀ % 3 + 1 := by
      have := hc.1 q₁ hq₁ q₀ hq₀
      omega
    obtain ⟨l, rfl⟩ : ∃ l, u.card = l := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, u.orderEmbOfFin rfl p = q₀ / 3 :=
      Set.mem_range.1 (by rw [range_orderEmbOfFin, ← hu]; exact mem_image_of_mem (· / 3) hq₀)
    let F : Fin (u.card + 1) → ℕ := fun r =>
      3 * u.orderEmbOfFin rfl (p.predAbove r) + (q₀ % 3 + if p.castSucc < r then 1 else 0)
    have hval : ∀ r : Fin (u.card + 1),
        (p.predAbove r : ℕ) = if (p : ℕ) < r then (r : ℕ) - 1 else r := fun r => by
      simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp
    have hFmono : StrictMono F := fun r r' hr => by
      have hv := hval r
      have hv' := hval r'
      simp only [F, Fin.lt_def, Fin.val_castSucc]
      have hr' : (r : ℕ) < r' := hr
      rcases lt_trichotomy (p.predAbove r) (p.predAbove r') with h | h | h
      · have := (u.orderEmbOfFin rfl).strictMono h
        split_ifs <;> omega
      · have hrp := Fin.val_eq_of_eq h
        rw [h]
        split_ifs at hv hv' ⊢ <;> omega
      · have hrp : (p.predAbove r' : ℕ) < p.predAbove r := h
        split_ifs at hv hv' <;> omega
    have hFmem : ∀ r, F r ∈ s := fun r => by
      simp only [F]
      obtain ⟨q, hqs, hqu⟩ := mem_image.1 (hu.symm ▸ u.orderEmbOfFin_mem rfl (p.predAbove r) :
        u.orderEmbOfFin rfl (p.predAbove r) ∈ s.image (· / 3))
      have hv := hval r
      have h1 := hc.1 q hqs q₀ hq₀
      have h2 := hc.1 q₁ hq₁ q hqs
      have h3 := hc.2 q hqs q₁ hq₁
      have h4 := hc.2 q₀ hq₀ q hqs
      rcases lt_trichotomy (p.predAbove r) p with h | h | h
      · have := (u.orderEmbOfFin rfl).strictMono h
        have hlt' : (p.predAbove r : ℕ) < p := h
        rw [if_neg (by rw [Fin.lt_def, Fin.val_castSucc]; split_ifs at hv <;> omega)]
        convert hqs using 1
        omega
      · rw [h] at hqu ⊢
        split_ifs
        · convert hq₁ using 1
          omega
        · convert hq₀ using 1
          omega
      · have := (u.orderEmbOfFin rfl).strictMono h
        have hlt' : (p : ℕ) < p.predAbove r := h
        rw [if_pos (by rw [Fin.lt_def, Fin.val_castSucc]; split_ifs at hv <;> omega)]
        convert hqs using 1
        omega
    have hsF : s = univ.image F := by
      refine subset_antisymm (fun q hqs => ?_) (image_subset_iff.2 fun r _ => hFmem r)
      obtain ⟨j, hj⟩ : ∃ j, u.orderEmbOfFin rfl j = q / 3 :=
        Set.mem_range.1 (by rw [range_orderEmbOfFin, ← hu]; exact mem_image_of_mem (· / 3) hqs)
      have h1 := hc.1 q hqs q₀ hq₀
      have h2 := hc.1 q₁ hq₁ q hqs
      have h3 := hc.2 q hqs q₁ hq₁
      have h4 := hc.2 q₀ hq₀ q hqs
      refine mem_image.2 ⟨if q % 3 = q₀ % 3 then j.castSucc else j.succ, mem_univ _, ?_⟩
      simp only [F]
      rcases lt_trichotomy j p with h | rfl | h
      · have := (u.orderEmbOfFin rfl).strictMono h
        rw [if_pos (show q % 3 = q₀ % 3 by omega), Fin.predAbove_castSucc_of_le _ _ h.le,
          if_neg (by simpa using h.le)]
        omega
      · by_cases hq' : q % 3 = q₀ % 3
        · rw [if_pos hq', Fin.predAbove_castSucc_of_le _ _ le_rfl, if_neg (lt_irrefl _)]
          omega
        · rw [if_neg hq', Fin.predAbove_succ_of_le _ _ le_rfl, if_pos j.castSucc_lt_succ]
          omega
      · have := (u.orderEmbOfFin rfl).strictMono h
        rw [if_neg (show q % 3 ≠ q₀ % 3 by omega), Fin.predAbove_succ_of_le _ _ h.le,
          if_pos (Fin.castSucc_lt_succ_iff.2 h.le)]
        omega
    obtain rfl : k = u.card := by
      have := card_image_of_injective univ hFmono.injective
      rw [← hsF, hs, card_univ, Fintype.card_fin] at this
      omega
    have hord : ∀ r, s.orderEmbOfFin hs r = F r :=
      fun r => (congrFun (orderEmbOfFin_unique hs hFmem hFmono) r).symm
    have hdiv : ∀ r, F r / 3 = u.orderEmbOfFin rfl (p.predAbove r) ∧
        F r % 3 = q₀ % 3 + (if p.castSucc < r then 1 else 0) := fun r => by
      simp only [F]
      split_ifs <;> exact ⟨by omega, by omega⟩
    refine ⟨u, rfl, fun q hqs v hv => ?_, ?_⟩
    · have : v ≠ q / 3 := fun h => hv (h ▸ hu ▸ mem_image_of_mem (· / 3) hqs)
      simp [prismPlace, this]
    have hframe : productFrame (prismPlace a b) s hs u rfl =
        Matrix.of fun r j => (Fin.snoc (fun l => if p.predAbove r = l then 1 else 0)
          ((a + (q₀ % 3 : ℕ) * ((b - a) / 2)) + if p.castSucc < r then (b - a) / 2 else 0) :
            Fin (u.card + 1) → ℝ) j := by
      ext r j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp only [productFrame, prismPlace, Matrix.of_apply, Fin.snoc_last, hord, hdiv]
        split_ifs <;> push_cast <;> ring
      · simp [productFrame, prismPlace, hord, hdiv, Pi.single_apply,
          (u.orderEmbOfFin rfl).injective.eq_iff, eq_comm]
    have hfilter : (s.filter fun q => ∃ q' ∈ s, q' % 3 < q % 3) =
        (Ioi p.castSucc).image F := by
      ext q
      rw [mem_filter, mem_image]
      refine ⟨fun ⟨hqs, q', hq', hlt⟩ => ?_, fun ⟨r, hr, hrq⟩ => ?_⟩
      · obtain ⟨r, -, rfl⟩ := mem_image.1 (hsF ▸ hqs)
        obtain ⟨r', -, rfl⟩ := mem_image.1 (hsF ▸ hq')
        refine ⟨r, mem_Ioi.2 ?_, rfl⟩
        by_contra h
        rw [(hdiv r).2, (hdiv r').2, if_neg h] at hlt
        omega
      · refine hrq ▸ ⟨hFmem r, q₀, hq₀, ?_⟩
        rw [(hdiv r).2, if_pos (mem_Ioi.1 hr)]
        omega
    have horient : (prism M).orient s =
        M.orient u * (-1) ^ ((Ioi p.castSucc).card + 1) := by
      simp only [prism, topOrient]
      rw [if_pos ⟨x, hx, hcard⟩, hfilter, card_image_of_injective _ hFmono.injective, hu]
    rw [hframe, det_staircase, horient, Fin.card_Ioi, Fin.val_castSucc, Nat.add_sub_cancel]
    have hpk : (p : ℕ) < u.card := p.isLt
    have he : u.card - (p : ℕ) + 1 + (u.card + p + 1) = 2 * (u.card + 1) := by omega
    rcases Int.units_eq_one_or (M.orient u) with h1 | h1 <;> rw [h1] <;> push_cast <;>
      calc (0 : ℝ) < (b - a) / 2 := by linarith
        _ = (-1 : ℝ) ^ (2 * (u.card + 1)) * ((b - a) / 2) := by rw [pow_mul]; simp
        _ = _ := by rw [← he, pow_add]; ring

end DefectTQFT

end
