/-
The boundary of the product of a collared compact space and an interval.
-/
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The boundary of a product with an interval

Let `Y` be a compact space in a Hausdorff space `X` whose boundary there has a two-sided collar.
The boundary of `Y × [0, 1]` is then two copies of `Y` glued along their boundary: the cylinder over
the boundary of `Y` is cut in two halves, and the collars of the two copies are stretched over them.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.exists_stretch`: stretching the collar over half a cylinder.
* `ComparisonTheorems.SkeinHermitianForm.exists_isClosedEmbedding_frontier_prod`: the boundary of
  `Y × [0, 1]` as two copies of `Y`.
-/

open Function Set Topology

namespace ComparisonTheorems.SkeinHermitianForm

variable {X S Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace S] [CompactSpace S]
  [TopologicalSpace Y] {B : S × ℝ → X} {j : Y → X}

/-- The collar of the boundary is stretched over half a cylinder: a continuous injection of `Y` onto
the union of `Y × {0}` and the product of the boundary and `[0, 1 / 2]`, in which only a boundary
point reaches the height `1 / 2`, and does so over itself. -/
theorem exists_stretch (hB : IsOpenEmbedding B) (hj : Continuous j) (hi : Injective j)
    (hC : ∀ p t, B (p, t) ∈ range j ↔ t ≤ 0) :
    ∃ k : Y → X × ℝ, Continuous k ∧ Injective k ∧
      range k = range j ×ˢ {0} ∪ (B '' (univ ×ˢ {0})) ×ˢ Icc 0 (1 / 2) ∧
      ∀ y, (k y).2 = 1 / 2 → k y = (j y, 1 / 2) ∧ j y ∈ B '' (univ ×ˢ {0}) := by
  let f (q : S × ℝ) : X × ℝ := (B (q.1, min 0 (max q.2 (2 * q.2 + 1))), max 0 (q.2 + 1 / 2))
  let k (y : Y) : X × ℝ := extend B f (fun x => (x, 0)) (j y)
  have hk {y : Y} {p : S} {t : ℝ} (h : B (p, t) = j y) : k y = f (p, t) := by
    simp only [k, ← h, hB.injective.extend_apply]
  have hk' {y : Y} (h : j y ∉ range B) : k y = (j y, 0) := extend_apply' _ _ _ h
  have hf : Continuous f := by
    have := hB.continuous
    fun_prop
  have ht {y : Y} {p : S} {t : ℝ} (h : B (p, t) = j y) : t ≤ 0 := (hC p t).1 ⟨y, h.symm⟩
  refine ⟨k, continuous_iff_continuousAt.2 fun y => ?_, fun y y' h => ?_, ?_, fun y h => ?_⟩
  · by_cases hy : j y ∈ range B
    · obtain ⟨q, hq⟩ := hy
      have h1 : ContinuousAt (extend B f fun x => (x, 0)) (B q) :=
        hB.continuousAt_iff.1 (by rw [extend_comp hB.injective]; exact hf.continuousAt)
      exact (hq ▸ h1).comp hj.continuousAt
    · have h1 : IsClosed (B '' (univ ×ˢ Icc (-1) 0)) :=
        ((isCompact_univ.prod isCompact_Icc).image hB.continuous).isClosed
      refine ContinuousAt.congr (f := fun z => (j z, (0 : ℝ))) (by fun_prop) ?_
      filter_upwards [(h1.isOpen_compl.preimage hj).mem_nhds fun h => hy (image_subset_range _ _ h)]
        with z hz
      by_cases h : j z ∈ range B
      · obtain ⟨⟨p, t⟩, h⟩ := h
        have h2 : t < -1 := by
          by_contra! h3
          exact hz ⟨(p, t), ⟨mem_univ _, h3, ht h⟩, h⟩
        rw [hk h, ← h]
        simp only [f]
        rw [max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
      · exact (hk' h).symm
  · by_cases hy : j y ∈ range B <;> by_cases hy' : j y' ∈ range B
    · obtain ⟨⟨p, t⟩, hy⟩ := hy
      obtain ⟨⟨p', t'⟩, hy'⟩ := hy'
      rw [hk hy, hk hy'] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨rfl, h1⟩ := Prod.ext_iff.1 (hB.injective h1)
      have := ht hy
      have := ht hy'
      have : t = t' := by grind
      exact hi (hy.symm.trans (this ▸ hy'))
    · obtain ⟨⟨p, t⟩, hy⟩ := hy
      rw [hk hy, hk' hy'] at h
      exact (hy' ⟨_, (Prod.ext_iff.1 h).1⟩).elim
    · obtain ⟨⟨p, t⟩, hy'⟩ := hy'
      rw [hk' hy, hk hy'] at h
      exact (hy ⟨_, (Prod.ext_iff.1 h).1.symm⟩).elim
    · rw [hk' hy, hk' hy'] at h
      exact hi (Prod.ext_iff.1 h).1
  · ext ⟨x, u⟩
    constructor
    · rintro ⟨y, hy⟩
      by_cases h : j y ∈ range B
      · obtain ⟨⟨p, t⟩, h⟩ := h
        rw [hk h] at hy
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
        have := ht h
        rcases le_total t (-1 / 2) with h1 | h1
        · exact Or.inl ⟨(hC _ _).2 (min_le_left _ _), max_eq_left (by linarith)⟩
        · exact Or.inr ⟨⟨(p, 0), by simp, by grind⟩, by grind⟩
      · rw [hk' h] at hy
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
        exact Or.inl ⟨mem_range_self y, rfl⟩
    · rintro (⟨⟨y, rfl⟩, hu⟩ | ⟨⟨⟨p, _⟩, ⟨-, rfl⟩, rfl⟩, hu⟩)
      · obtain rfl : u = 0 := hu
        by_cases h : j y ∈ range B
        · obtain ⟨⟨p, t⟩, h⟩ := h
          have := ht h
          obtain ⟨z, hz⟩ := (hC p (min t ((t - 1) / 2))).2 (by grind)
          refine ⟨z, (hk hz.symm).trans ?_⟩
          rw [← h]
          simp only [f]
          congr 3 <;> grind
        · exact ⟨y, hk' h⟩
      · obtain ⟨z, hz⟩ := (hC p (u - 1 / 2)).2 (by grind)
        refine ⟨z, (hk hz.symm).trans ?_⟩
        simp only [f]
        congr 3 <;> grind
  · by_cases hy : j y ∈ range B
    · obtain ⟨⟨p, t⟩, hy⟩ := hy
      have := ht hy
      rw [hk hy] at h ⊢
      simp only [f] at h ⊢
      obtain rfl : t = 0 := by grind
      exact ⟨Prod.ext (hy ▸ by simp) h, (p, 0), by simp, hy⟩
    · rw [hk' hy] at h
      norm_num at h

/-- The boundary of `Y × [0, 1]` is two copies of `Y` glued along the boundary of `Y`. -/
theorem exists_isClosedEmbedding_frontier_prod [CompactSpace Y] (hB : IsOpenEmbedding B)
    (hj : Continuous j) (hi : Injective j) (hC : ∀ p t, B (p, t) ∈ range j ↔ t ≤ 0)
    (hf : frontier (range j) = B '' (univ ×ˢ {0})) :
    ∃ k₀ k₁ : Y → frontier (range j ×ˢ Icc (0 : ℝ) 1), IsClosedEmbedding k₀ ∧
      IsClosedEmbedding k₁ ∧ range k₀ ∪ range k₁ = univ ∧
      ∀ x y, k₀ x = k₁ y ↔ x = y ∧ j x ∈ frontier (range j) := by
  obtain ⟨k, hk, hki, hkr, hkh⟩ := exists_stretch hB hj hi hC
  have h0 : frontier (range j ×ˢ Icc (0 : ℝ) 1) =
      range j ×ˢ {0, 1} ∪ (B '' (univ ×ˢ {0})) ×ˢ Icc 0 1 := by
    rw [frontier_prod_eq, (isCompact_range hj).isClosed.closure_eq, isClosed_Icc.closure_eq,
      frontier_Icc zero_le_one, hf]
  have h3 (y : Y) : (k y).1 ∈ range j ∧ (k y).2 = 0 ∨
      (k y).1 ∈ B '' (univ ×ˢ {0}) ∧ (k y).2 ∈ Icc 0 (1 / 2) := hkr.le (mem_range_self y)
  have h1 (y : Y) : k y ∈ frontier (range j ×ˢ Icc (0 : ℝ) 1) := by
    rw [h0]
    exact (h3 y).imp (And.imp_right Or.inl) (And.imp_right (Icc_subset_Icc_right (by norm_num) ·))
  have h2 (y : Y) : ((k y).1, 1 - (k y).2) ∈ frontier (range j ×ˢ Icc (0 : ℝ) 1) := by
    rw [h0]
    exact (h3 y).imp (And.imp_right fun h => Or.inr (by simp [h]))
      (And.imp_right fun h => ⟨by linarith [h.2], by linarith [h.1]⟩)
  refine ⟨fun y => ⟨k y, h1 y⟩, fun y => ⟨((k y).1, 1 - (k y).2), h2 y⟩,
    (by fun_prop : Continuous _).isClosedEmbedding fun x y h => hki (congrArg Subtype.val h),
    (by fun_prop : Continuous _).isClosedEmbedding fun x y h => hki ?_, ?_, fun x y => ?_⟩
  · obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    exact Prod.ext h4 (sub_right_injective h5)
  · have h4 {x : X} {u : ℝ} (h : x ∈ range j ∧ u = 0 ∨ x ∈ B '' (univ ×ˢ {0}) ∧ u ∈ Icc 0 (1 / 2)) :
        ∃ y, k y = (x, u) := hkr.ge h
    refine eq_univ_of_forall fun ⟨⟨x, u⟩, h⟩ => ?_
    rcases h0.le h with ⟨hx, hu⟩ | ⟨hx, hu⟩
    · obtain ⟨y, hy⟩ := h4 (Or.inl ⟨hx, rfl⟩)
      rcases hu with hu | hu
      · exact Or.inl ⟨y, Subtype.ext (hy.trans (Prod.ext rfl hu.symm))⟩
      · exact Or.inr ⟨y, Subtype.ext (Prod.ext (by simp [hy]) (by simpa [hy] using hu.symm))⟩
    · rcases le_total u (1 / 2) with h5 | h5
      · obtain ⟨y, hy⟩ := h4 (Or.inr ⟨hx, hu.1, h5⟩)
        exact Or.inl ⟨y, Subtype.ext hy⟩
      · obtain ⟨y, hy⟩ := h4 (u := 1 - u) (Or.inr ⟨hx, by linarith [hu.2], by linarith⟩)
        exact Or.inr ⟨y, Subtype.ext (by simp [hy])⟩
  · rw [Subtype.mk_eq_mk, hf]
    constructor
    · intro h
      have h4 (y : Y) : (k y).2 ≤ 1 / 2 := (h3 y).elim (fun h => by simp [h.2]) fun h => h.2.2
      have h5 : (k x).2 = 1 - (k y).2 := congrArg Prod.snd h
      obtain ⟨hx, hx'⟩ := hkh x (by linarith [h4 x, h4 y])
      obtain ⟨hy, -⟩ := hkh y (by linarith [h4 x, h4 y])
      refine ⟨hi ?_, hx'⟩
      simpa [hx, hy] using congrArg Prod.fst h
    · rintro ⟨rfl, h⟩
      obtain ⟨y, hy⟩ : (j x, 1 / 2) ∈ range k := hkr.ge (Or.inr ⟨h, by norm_num, le_rfl⟩)
      obtain rfl : y = x := hi (by simpa [hy] using congrArg Prod.fst (hkh y (by rw [hy])).1.symm)
      rw [hy]
      norm_num

end ComparisonTheorems.SkeinHermitianForm
