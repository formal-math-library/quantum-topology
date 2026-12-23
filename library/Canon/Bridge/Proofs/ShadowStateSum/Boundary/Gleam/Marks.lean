/-
Cells of simplices in weighted barycentric coordinates.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Weighted cells

For positive weights on the coordinates the simplices on the unit vectors are cut into the cells
where one weighted coordinate is largest.  In a triangle the cell of a corner consists of two small
triangles on that corner, the weighted middle of a side and the weighted middle of the triangle,
and weights in general position keep finitely many given points off the walls.

## Main definitions

* `Canon.ShadowRow.cellMark`: the weighted middle of a face.
* `Canon.ShadowRow.IsLargest`: the cells.
* `Canon.ShadowRow.cellTriangle`: the small triangles.

## Main results

* `Canon.ShadowRow.exists_cellWeights`: weights in general position.
* `Canon.ShadowRow.mem_cellTriangle_iff`: the small triangles by the order of the coordinates.
* `Canon.ShadowRow.notMem_cellTriangle`: their insides are disjoint.
-/

open Set Finset

noncomputable section

namespace Canon.ShadowRow

variable {n : ℕ} {μ : Fin n → ℝ} {x : Fin n → ℝ} {i j l : Fin n}

/-- The point with coordinates proportional to the weights on `I`. -/
def cellMark (μ : Fin n → ℝ) (I : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ I then μ i / ∑ j ∈ I, μ j else 0

/-- The `i`-th weighted coordinate is largest. -/
def IsLargest (μ : Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) : Prop :=
  ∀ j, x j * μ i ≤ x i * μ j

/-- The small triangle at `i` next to the side towards `j` in the triangle `i j l`. -/
def cellTriangle (μ : Fin n → ℝ) (i j l : Fin n) : Set (Fin n → ℝ) :=
  convexHull ℝ {Pi.single i (1 : ℝ), cellMark μ {i, j}, cellMark μ {i, j, l}}

/-- The weights are positive and no point of `Z` has two weighted coordinates equal and
positive. -/
def IsGenericWeight (μ : Fin n → ℝ) (Z : Finset (Fin n → ℝ)) : Prop :=
  (∀ i, 0 < μ i) ∧ ∀ x ∈ Z, ∀ i j, i ≠ j → 0 < x i → x i * μ j ≠ x j * μ i

/-- **Weights in general position exist.** -/
theorem exists_cellWeights (Z : Finset (Fin n → ℝ)) : ∃ μ, IsGenericWeight μ Z := by
  have hfin : ∀ (x : Fin n → ℝ) (i j : Fin n), {θ : ℝ | i ≠ j ∧ 0 < x i ∧
      x i * (1 + θ * (j : ℕ)) = x j * (1 + θ * (i : ℕ))}.Finite := by
    intro x i j
    refine Set.Subsingleton.finite ?_
    rintro θ ⟨hne, hpos, e⟩ θ' ⟨-, -, e'⟩
    by_contra hθθ
    have h0 : x i * (j : ℕ) - x j * (i : ℕ) = 0 :=
      (mul_eq_zero.1 (show (θ - θ') * (x i * (j : ℕ) - x j * (i : ℕ)) = 0 by
        linear_combination e - e')).resolve_left (sub_ne_zero.2 hθθ)
    have hxy : x i = x j := by linear_combination e - θ * h0
    rw [← hxy, ← mul_sub] at h0
    exact hne (Fin.ext (Nat.cast_injective (R := ℝ)
      (sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hpos.ne'))).symm)
  obtain ⟨θ, hθ, hn⟩ := ((Ioi_infinite (0 : ℝ)).sdiff
    (Z.finite_toSet.biUnion fun x _ =>
      Set.finite_iUnion fun i => Set.finite_iUnion fun j => hfin x i j)).nonempty
  refine ⟨fun i => 1 + θ * (i : ℕ), fun i => by have : (0 : ℝ) < θ := hθ; positivity,
    fun x hx i j hij hxi e => hn (mem_biUnion (x := x) hx
      (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, hij, hxi, e⟩⟩))⟩

variable (hμ : ∀ i, 0 < μ i)

include hμ

omit hμ in
/-- A middle vanishes off its face. -/
theorem cellMark_eq_zero {I : Finset (Fin n)} (h : i ∉ I) : cellMark μ I i = 0 :=
  if_neg h

omit hμ in
/-- A coordinate of a middle on its face. -/
theorem cellMark_apply {I : Finset (Fin n)} (h : i ∈ I) :
    cellMark μ I i = μ i / ∑ j ∈ I, μ j :=
  if_pos h

/-- Some weighted coordinate is largest. -/
theorem exists_isLargest (hx : ∑ k, x k = 1) : ∃ i, IsLargest μ i x := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hx
    exact zero_ne_one hx
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image _ (fun k => x k / μ k) hne
  refine ⟨i, fun j => ?_⟩
  have := hi j (Finset.mem_univ j)
  rwa [div_le_div_iff₀ (hμ j) (hμ i)] at this

/-- A largest coordinate is bounded below. -/
theorem le_of_isLargest (hx : ∑ k, x k = 1) (h : IsLargest μ i x) :
    μ i / ∑ k, μ k ≤ x i := by
  rw [div_le_iff₀ (Finset.sum_pos (fun k _ => hμ k) ⟨i, Finset.mem_univ i⟩), Finset.mul_sum]
  calc μ i = ∑ k, x k * μ i := by rw [← Finset.sum_mul, hx, one_mul]
    _ ≤ ∑ k, x i * μ k := Finset.sum_le_sum fun k _ => h k

omit hμ in
/-- A point in general position is in one cell only. -/
theorem IsGenericWeight.eq_of_isLargest {Z : Finset (Fin n → ℝ)} (hμ : IsGenericWeight μ Z)
    (hZ : x ∈ Z) (hx : ∑ k, x k = 1) (h : IsLargest μ i x) (h' : IsLargest μ j x) : i = j := by
  by_contra hij
  have hpos : 0 < x i := lt_of_lt_of_le
    (div_pos (hμ.1 i) (Finset.sum_pos (fun k _ => hμ.1 k) ⟨i, Finset.mem_univ i⟩))
    (le_of_isLargest hμ.1 hx h)
  exact hμ.2 x hZ i j hij hpos (le_antisymm (h' i) (h j))

section Triangle

variable (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)

include hij hil hjl

omit hμ in
/-- The coordinates of a combination of the corners of a small triangle. -/
theorem cellCombo_apply (α β γ : ℝ) (k : Fin n) :
    (α • (Pi.single i (1 : ℝ) : Fin n → ℝ) + β • cellMark μ {i, j} + γ • cellMark μ {i, j, l}) k =
      if k = i then α + β * (μ i / (μ i + μ j)) + γ * (μ i / (μ i + μ j + μ l))
      else if k = j then β * (μ j / (μ i + μ j)) + γ * (μ j / (μ i + μ j + μ l))
      else if k = l then γ * (μ l / (μ i + μ j + μ l)) else 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cellMark, Finset.sum_pair hij]
  rw [show ∑ q ∈ ({i, j, l} : Finset (Fin n)), μ q = μ i + μ j + μ l by
    rw [Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl, ← add_assoc]]
  rcases eq_or_ne k i with rfl | h1
  · simp
  rcases eq_or_ne k j with rfl | h2
  · simp [h1]
  rcases eq_or_ne k l with rfl | h3
  · simp [h1, h2]
  · simp [h1, h2, h3]

/-- **The small triangle by the order of the weighted coordinates.** -/
theorem mem_cellTriangle_iff :
    x ∈ cellTriangle μ i j l ↔ (∀ k, k ≠ i → k ≠ j → k ≠ l → x k = 0) ∧ x i + x j + x l = 1 ∧
      0 ≤ x l ∧ x l * μ j ≤ x j * μ l ∧ x j * μ i ≤ x i * μ j := by
  have h2 : μ i + μ j ≠ 0 := (add_pos (hμ i) (hμ j)).ne'
  have h3 : μ i + μ j + μ l ≠ 0 := (add_pos (add_pos (hμ i) (hμ j)) (hμ l)).ne'
  constructor
  · intro hx
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ : ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
        α + β + γ = 1 ∧
          x = α • (Pi.single i (1 : ℝ) : Fin n → ℝ) + β • cellMark μ {i, j} + γ • cellMark μ {i, j, l} := by
      refine convexHull_min (t := {x | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        x = α • (Pi.single i (1 : ℝ) : Fin n → ℝ) + β • cellMark μ {i, j} + γ • cellMark μ {i, j, l}}) ?_ ?_ hx
      · rintro z (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩
      · rintro p ⟨a, b, c, ha, hb, hc, he, rfl⟩ q ⟨a', b', c', ha', hb', hc', he', rfl⟩ s t hs ht hst
        exact ⟨s * a + t * a', s * b + t * b', s * c + t * c', by positivity, by positivity,
          by positivity, by linear_combination s * he + t * he' + hst, by module⟩
    simp only [cellCombo_apply hij hil hjl]
    simp only [if_true, hij.symm, hil.symm, hjl.symm, if_false]
    refine ⟨fun k h1 h2' h3' => by simp [h1, h2', h3'], ?_, ?_, ?_, ?_⟩
    · field_simp
      linear_combination ((μ i + μ j) * (μ i + μ j + μ l)) * hsum
    · have := hμ l; have := hμ i; have := hμ j; positivity
    · rw [add_mul]
      have : γ * (μ l / (μ i + μ j + μ l)) * μ j = γ * (μ j / (μ i + μ j + μ l)) * μ l := by ring
      rw [this]
      have := mul_nonneg (mul_nonneg hβ (div_pos (hμ j) (add_pos (hμ i) (hμ j))).le) (hμ l).le
      linarith
    · have e1 : β * (μ j / (μ i + μ j)) * μ i = β * (μ i / (μ i + μ j)) * μ j := by ring
      have e2 : γ * (μ j / (μ i + μ j + μ l)) * μ i = γ * (μ i / (μ i + μ j + μ l)) * μ j := by ring
      nlinarith [mul_nonneg hα (hμ j).le]
  · rintro ⟨h0, hsum, hl, hlj, hji⟩
    set γ := x l * ((μ i + μ j + μ l) / μ l)
    set β := (x j * μ l - x l * μ j) * ((μ i + μ j) / (μ j * μ l))
    set α := (x i * μ j - x j * μ i) / μ j
    have hi := (hμ i).ne'
    have hj := (hμ j).ne'
    have hl' := (hμ l).ne'
    have hx : x = α • (Pi.single i (1 : ℝ) : Fin n → ℝ) + β • cellMark μ {i, j} + γ • cellMark μ {i, j, l} := by
      funext k
      rw [cellCombo_apply hij hil hjl]
      split_ifs with a b c
      · subst a; simp only [α, β, γ]; field_simp; ring
      · subst b; simp only [β, γ]; field_simp; ring
      · subst c; simp only [γ]; field_simp
      · exact h0 k a b c
    have h1 : α + β + γ = 1 := by
      rw [← hsum]
      simp only [α, β, γ]
      field_simp
      ring
    rw [hx, cellTriangle]
    have := (convex_convexHull ℝ ({Pi.single i (1 : ℝ), cellMark μ {i, j}, cellMark μ {i, j, l}} :
      Set (Fin n → ℝ))).sum_mem (t := Finset.univ) (w := ![α, β, γ])
      (z := ![Pi.single i (1 : ℝ), cellMark μ {i, j}, cellMark μ {i, j, l}])
      (fun q _ => by
        have := hμ i; have := hμ j; have := hμ l
        have a0 : 0 ≤ α := div_nonneg (sub_nonneg.2 hji) (hμ j).le
        have b0 : 0 ≤ β := mul_nonneg (sub_nonneg.2 hlj) (by positivity)
        have c0 : 0 ≤ γ := mul_nonneg hl (by positivity)
        fin_cases q <;> simpa)
      (by simpa [Fin.sum_univ_three] using h1)
      fun q _ => subset_convexHull ℝ _ (by fin_cases q <;> simp)
    simpa [Fin.sum_univ_three] using this

/-- A point of a small triangle lies in the cell of its corner. -/
theorem isLargest_of_mem_cellTriangle (hx : x ∈ cellTriangle μ i j l) : IsLargest μ i x := by
  obtain ⟨h0, -, hl, hlj, hji⟩ := (mem_cellTriangle_iff hμ hij hil hjl).1 hx
  have hxi : 0 ≤ x i := by
    have hxj : 0 ≤ x j :=
      (mul_nonneg_iff_of_pos_right (hμ l)).1 ((mul_nonneg hl (hμ j).le).trans hlj)
    exact (mul_nonneg_iff_of_pos_right (hμ j)).1 ((mul_nonneg hxj (hμ i).le).trans hji)
  intro k
  rcases eq_or_ne k i with rfl | h1
  · rfl
  rcases eq_or_ne k j with rfl | h2
  · exact hji
  rcases eq_or_ne k l with rfl | h3
  · refine le_of_mul_le_mul_right ?_ (hμ j)
    nlinarith [mul_le_mul_of_nonneg_left hlj (hμ i).le, mul_le_mul_of_nonneg_left hji (hμ k).le]
  · rw [h0 k h1 h2 h3, zero_mul]
    exact mul_nonneg hxi (hμ k).le

/-- **An inner point of a small triangle is in no other.** -/
theorem notMem_cellTriangle {i' j' l' : Fin n} (hij' : i' ≠ j') (hil' : i' ≠ l') (hjl' : j' ≠ l')
    (hne : (i, j, l) ≠ (i', j', l')) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    α • (Pi.single i (1 : ℝ) : Fin n → ℝ) + β • cellMark μ {i, j} + γ • cellMark μ {i, j, l} ∉
      cellTriangle μ i' j' l' := by
  intro hmem
  set y := α • (Pi.single i (1 : ℝ) : Fin n → ℝ) + β • cellMark μ {i, j} + γ • cellMark μ {i, j, l}
  have := hμ i; have := hμ j; have := hμ l
  have hy : y l * μ j < y j * μ l ∧ y j * μ i < y i * μ j ∧ 0 < y l := by
    simp only [y, cellCombo_apply hij hil hjl, if_true, hij.symm, hil.symm, hjl.symm, if_false]
    refine ⟨?_, ?_, by positivity⟩
    · have : 0 < β * (μ j / (μ i + μ j)) * μ l := by positivity
      linear_combination this
    · have : 0 < α * μ j := by positivity
      linear_combination this
  obtain ⟨h0, -, -, hlj', -⟩ := (mem_cellTriangle_iff hμ hij' hil' hjl').1 hmem
  have hlarge := isLargest_of_mem_cellTriangle hμ hij' hil' hjl' hmem
  have hyj : 0 < y j := pos_of_mul_pos_left ((mul_pos hy.2.2 (hμ j)).trans hy.1) (hμ l).le
  have hyi : 0 < y i := pos_of_mul_pos_left ((mul_pos hyj (hμ i)).trans hy.2.1) (hμ j).le
  have hin : ∀ k, 0 < y k → k = i' ∨ k = j' ∨ k = l' := fun k hk => by
    by_contra hcon
    simp only [not_or] at hcon
    exact hk.ne' (h0 k hcon.1 hcon.2.1 hcon.2.2)
  have hstrict : y l * μ i < y i * μ l := by
    refine lt_of_mul_lt_mul_right ?_ (hμ j).le
    nlinarith [mul_lt_mul_of_pos_left hy.1 (hμ i), mul_lt_mul_of_pos_left hy.2.1 (hμ l)]
  have hi' : i' = i := by
    have hci := hlarge i
    rcases hin i hyi with e | e | e
    · exact e.symm
    all_goals
      by_contra hcon
      rcases hin j hyj with ej | ej | ej <;> rcases hin l hy.2.2 with el | el | el <;>
        subst_vars <;> first | exact absurd rfl hij | exact absurd rfl hil | exact absurd rfl hjl |
          nlinarith
  subst hi'
  rcases hin j hyj with ej | ej | ej
  · exact hij ej.symm
  · rcases hin l hy.2.2 with el | el | el
    · exact hil el.symm
    · exact hjl (ej.trans el.symm)
    · exact hne (by rw [ej, el])
  · rcases hin l hy.2.2 with el | el | el
    · exact hil el.symm
    · rw [← ej, ← el] at hlj'
      linarith [hy.1]
    · exact hjl (ej.trans el.symm)

omit hil hjl in
/-- A point between the middles of a side and of a triangle at it has two equal coordinates. -/
theorem eq_of_mem_segment_cellMark {I : Finset (Fin n)} (hi : i ∈ I) (hj : j ∈ I)
    (hx : x ∈ segment ℝ (cellMark μ {i, j}) (cellMark μ I)) :
    0 < x i ∧ x i * μ j = x j * μ i := by
  have := hμ i; have := hμ j
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have hs : 0 < ∑ q ∈ I, μ q := Finset.sum_pos (fun q _ => hμ q) ⟨i, hi⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cellMark_apply hi, cellMark_apply hj,
    cellMark_apply (Finset.mem_insert_self i {j}), cellMark_apply (show j ∈ ({i, j} : Finset _) by simp),
    Finset.sum_pair hij]
  refine ⟨?_, by ring⟩
  rcases ha.eq_or_lt with rfl | ha'
  · rw [show b = 1 by linarith]; positivity
  · positivity

end Triangle

end Canon.ShadowRow

end
