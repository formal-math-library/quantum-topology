/-
The number of strings between the slices of a curve in an annulus.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.ReadMatching

/-!
# The number of strings between two slices

Let a curve in the annulus `A_{j,k}` be read as a word from top to bottom. Between the slices `u`
and the slices `v` it has, together with its vertical continuations, as many points at every height
as the word has end points there.
-/

open Set Filter PlanarAlgebra PlanarAlgebraB TangleB
open scoped Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- The number of strings at the relative height `u` to a slice, minus that far above it. -/
noncomputable def jump (g : Entry) (u : ℝ) : ℤ :=
  match g.2 with
  | .inl false => turnCount u - 2
  | .inl true => turnCount (-u)
  | .inr _ => 0

/-- Above a slice there is no change. -/
theorem jump_of_pos (g : Entry) {u : ℝ} (hu : 0 < u) : jump g u = 0 := by
  rcases g with ⟨n, (_ | _) | x⟩ <;> simp [jump, turnCount, hu.not_gt, hu.ne', hu]

/-- Below a slice the number of strings has changed by the numbers of its end points. -/
theorem jump_of_neg (g : Entry) {u : ℝ} (hu : u < 0) : jump g u = g.bot - g.top := by
  rcases g with ⟨n, (_ | _) | x⟩ <;>
    simp [jump, turnCount, hu.not_gt, hu.ne, hu, Slice.bot, Slice.top]

/-- The change is constant near every other height. -/
theorem eventually_jump_eq (g : Entry) {y h : ℝ} (hy : y ≠ h) :
    ∀ᶠ y' in 𝓝 y, jump g (y' - h) = jump g (y - h) := by
  rcases hy.lt_or_gt with hlt | hlt
  · filter_upwards [Iio_mem_nhds hlt] with y' hy'
    rw [jump_of_neg g (sub_neg.2 hy'), jump_of_neg g (sub_neg.2 hlt)]
  · filter_upwards [Ioi_mem_nhds hlt] with y' hy'
    rw [jump_of_pos g (sub_pos.2 hy'), jump_of_pos g (sub_pos.2 hlt)]

/-- At a cup or cap the number of strings changes as for a parabola. -/
theorem jump_sub_jump_zero {w : List Entry} (i : Turn w) (u : ℝ) :
    jump (w.get i.1) u - jump (w.get i.1) 0 = turnCount (u / opening w i) - 1 := by
  obtain ⟨b, hb⟩ := Sum.isLeft_iff.1 i.2
  have h0 : turnCount 0 = 1 := by simp [turnCount]
  have h1 : opening w i = if b then -1 else 1 := by
    have h2 : (w.get i.1).2.getLeft i.2 = b := by simp only [hb, Sum.getLeft_inl]
    rw [opening, h2]
  rw [h1, jump, jump, hb]
  cases b
  · simp only [h0, Bool.false_eq_true, if_false, div_one]
    ring
  · simp only [h0, neg_zero, if_true, div_neg, div_one]
    ring

/-- Above the annulus the vertical continuations have as many points in a row as there are marked
points on the upper edge of the outer rectangle. -/
theorem ncard_row_rays (j k : ℕ) : (row (rays j k) (j + 3 / 2)).ncard = k := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : row (rays j k) (j + 3 / 2) = (fun i : ℕ => ((j : ℝ) + 2) * i - 1 / 2) '' Icc 1 k := by
    ext x
    constructor
    · rintro (⟨-, h1, h2⟩ | ⟨⟨i, h1, h2, h3⟩, -⟩)
      · have h2' : (j : ℝ) + 3 / 2 ≤ 1 := h2
        linarith
      · exact ⟨i, ⟨h1, h2⟩, h3.symm⟩
    · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
      exact Or.inr ⟨⟨i, h1, h2, rfl⟩, Or.inr le_rfl⟩
  rw [h1, ncard_image_of_injective, ← Finset.coe_Icc, ncard_coe_finset, Nat.card_Icc]
  · omega
  · intro i i' hi
    have h2 : ((j : ℝ) + 2) * i = (j + 2) * i' := by
      have h3 : ((j : ℝ) + 2) * i - 1 / 2 = (j + 2) * i' - 1 / 2 := hi
      linarith
    exact_mod_cast mul_left_cancel₀ (by positivity : (j : ℝ) + 2 ≠ 0) h2

variable {j k : ℕ} {T : Set ℂ} {P : List ℂ} {w : List Entry}

/-- The number of points of the continued curve in a row, computed from the word. -/
theorem IsPlotted.ncard_row_eq (h : IsPlotted j k T P w) (y : ℝ) :
    ((row (T ∪ rays j k) y).ncard : ℤ) =
      k + ∑ i : Fin w.length, jump (w.get i) (y - (P.getD i 0).im) := by
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  let D : ℝ → ℤ := fun y => (row (T ∪ rays j k) y).ncard -
    ∑ i : Fin w.length, jump (w.get i) (y - (P.getD i 0).im)
  have hinj : ∀ i i' : Fin w.length, (P.getD i 0).im = (P.getD i' 0).im → i = i' := by
    intro i i' hi
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · exact absurd hi (h.im_getD_lt h1).ne'
    · exact h1
    · exact absurd hi (h.im_getD_lt h1).ne
  have hD : IsLocallyConstant D := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y₀
    -- away from the height `y₀` the changes are constant
    have hconst : ∀ᶠ y in 𝓝 y₀, ∀ i : Fin w.length, (P.getD i 0).im ≠ y₀ →
        jump (w.get i) (y - (P.getD i 0).im) = jump (w.get i) (y₀ - (P.getD i 0).im) := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : (P.getD i 0).im = y₀
      · exact Eventually.of_forall fun y h => absurd hi h
      · filter_upwards [eventually_jump_eq (w.get i) (Ne.symm hi)] with y hy _ using hy
    by_cases hq : ∃ i : Turn w, (P.getD i.1 0).im = y₀
    · obtain ⟨i, rfl⟩ := hq
      filter_upwards [hconst, ha.eventually_ncard_row_add_one i] with y h1 h2
      have h3 : ∑ i' : Fin w.length, (jump (w.get i') (y - (P.getD i' 0).im) -
          jump (w.get i') ((P.getD i.1 0).im - (P.getD i' 0).im)) =
          jump (w.get i.1) (y - (P.getD i.1 0).im) - jump (w.get i.1) 0 := by
        rw [Finset.sum_eq_single i.1, sub_self]
        · intro i' _ hne
          rw [h1 i' fun h4 => hne (hinj _ _ h4), sub_self]
        · exact fun h4 => absurd (Finset.mem_univ _) h4
      rw [Finset.sum_sub_distrib] at h3
      rw [jump_sub_jump_zero] at h3
      simp only [D]
      omega
    · have hno : ∀ i : Turn w, (P.getD i.1 0).im ≠ y₀ := fun i hi => hq ⟨i, hi⟩
      filter_upwards [hconst, ha.eventually_ncard_row hno] with y h1 h2
      have h3 : ∀ i : Fin w.length, jump (w.get i) (y - (P.getD i 0).im) =
          jump (w.get i) (y₀ - (P.getD i 0).im) := fun i => by
        by_cases hi : (P.getD i 0).im = y₀
        · by_cases hl : (w.get i).2.isLeft
          · exact absurd hi (hno ⟨i, hl⟩)
          · obtain ⟨x, hx⟩ := Sum.isRight_iff.1 (Sum.not_isLeft.1 hl)
            rw [jump, jump, hx]
        · exact h1 i hi
      simp only [D, h2, h3]
  have h1 : D y = D (j + 3 / 2) := hD.apply_eq_of_preconnectedSpace y _
  have h2 : ∑ i : Fin w.length, jump (w.get i) ((j : ℝ) + 3 / 2 - (P.getD i 0).im) = 0 :=
    Finset.sum_eq_zero fun i _ => jump_of_pos _ (sub_pos.2 (by
      have h3 := ((h.showsAt_getD i).mem_Ioo h.subset_annulus).2
      have h4 : 0 ≤ halfHeight (w.get i) := by
        rw [halfHeight]
        split_ifs <;> norm_num
      linarith))
  have h3 : (row (T ∪ rays j k) (j + 3 / 2)).ncard = k := by
    rw [h.row_union_rays_of_outer (Or.inr le_rfl), ncard_row_rays]
  simp only [D, h2, h3] at h1
  omega

/-- A sum over the slices of a word and their points as the sum of a list. -/
theorem sum_get_getD (F : Entry → ℂ → ℤ) : ∀ (w : List Entry) (P : List ℂ), P.length = w.length →
    ∑ i : Fin w.length, F (w.get i) (P.getD i 0) = (List.zipWith F w P).sum
  | [], _, _ => rfl
  | g :: w, [], h => by simp at h
  | g :: w, p :: P, h => by
    have h1 := sum_get_getD F w P (by simpa using h)
    rw [List.zipWith_cons_cons, List.sum_cons, ← h1]
    exact Fin.sum_univ_succ _

/-- Below all slices of a valid word the number of strings has changed to that of its last row. -/
theorem add_sum_zipWith_jump {s : Bool} {y : ℝ} : ∀ {u : List Entry} {P : List ℂ} {c c' : ℕ},
    P.length = u.length → Valid s c u c' → (∀ p ∈ P, y < p.im) →
    (c : ℤ) + (List.zipWith (fun g (p : ℂ) => jump g (y - p.im)) u P).sum = c'
  | [], P, c, c', _, hu, _ => by
    have h1 : c = c' := hu
    simp [h1]
  | g :: u, [], c, c', h, _, _ => by simp at h
  | g :: u, p :: P, c, c', h, hu, hP => by
    have h1 := add_sum_zipWith_jump (by simpa using h) hu.2
      fun p hp => hP p (List.mem_cons_of_mem _ hp)
    have h2 := hu.1.pos_add_top_le
    rw [List.zipWith_cons_cons, List.sum_cons, ← h1,
      jump_of_neg g (sub_neg.2 (hP p List.mem_cons_self))]
    push_cast [show g.top ≤ c by omega]
    ring

/-- **The number of strings between two slices.** At the heights between the slices `u` and `v` the
continued curve has as many points as the word has end points there. -/
theorem IsPlotted.ncard_row_of_valid {u v : List Entry} {P₁ P₂ : List ℂ}
    (h : IsPlotted j k T (P₁ ++ P₂) (u ++ v)) (hlen : P₁.length = u.length) {s : Bool} {c : ℕ}
    (hu : Valid s k u c) {y : ℝ} (h₁ : ∀ p ∈ P₁, y < p.im) (h₂ : ∀ p ∈ P₂, p.im < y) :
    (row (T ∪ rays j k) y).ncard = c := by
  have h1 := h.ncard_row_eq y
  rw [sum_get_getD (fun g p => jump g (y - p.im)) _ _ h.showsAt.length_eq,
    List.zipWith_append hlen.symm, List.sum_append] at h1
  have h2 := add_sum_zipWith_jump hlen hu h₁
  have h3 : (List.zipWith (fun g (p : ℂ) => jump g (y - p.im)) v P₂).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_zipWith]
    exact jump_of_pos _ (sub_pos.2 (h₂ _ (List.getElem_mem _)))
  omega

end ComparisonTheorems.AnnularIsotopy
