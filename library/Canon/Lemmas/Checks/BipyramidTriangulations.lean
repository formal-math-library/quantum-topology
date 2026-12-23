/-
The two triangulations of a bipyramid.
-/
import Canon.Topology.PiecewiseLinear.Spine
import Mathlib.Analysis.Convex.Combination

/-!
# The two triangulations of a bipyramid

A bipyramid is the union of the two tetrahedra on its middle triangle, which meet in that triangle,
and also the union of the three tetrahedra around the segment of its apices, two of which meet in
a triangle that contains the segment.  The 2–3 move exchanges these triangulations.

## Main results

They lie in the namespace `Checks.BipyramidTriangulations`.

* `solid_eq_two`, `two_inter`: the two tetrahedra and their common face.
* `solid_eq_three`, `three_inter`: the three tetrahedra and the common face of two of them.
-/

open Set Geometry.SimplicialComplex

namespace Checks.BipyramidTriangulations

/-- The convex hull of finitely many points consists of their combinations with non-negative
weights of sum one. -/
theorem mem_convexHull_range {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] {v : ι → E}
    {x : E} : x ∈ convexHull ℝ (range v) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  refine ⟨fun h => convexHull_min (t := {x | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∑ i, w i • v i = x}) ?_ ?_ h, fun ⟨w, h0, h1, hx⟩ =>
      mem_convexHull_of_exists_fintype w v h0 h1 (fun i => mem_range_self i) hx⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, fun j => by rw [Pi.single_apply]; split_ifs <;> simp, by simp,
      by simp [Pi.single_apply]⟩
  · rintro _ ⟨w, h0, h1, rfl⟩ _ ⟨w', h0', h1', rfl⟩ s t hs ht hst
    refine ⟨s • w + t • w', fun i => ?_, ?_, ?_⟩
    · have := h0 i
      have := h0' i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h1', hst]
    · simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

variable {b : Bipyramid} {x : Fin 3 → ℝ}

/-- The points of a bipyramid are the combinations of its five corners. -/
theorem mem_solid : x ∈ b.solid ↔ ∃ w : Fin 5 → ℝ, (∀ i, 0 ≤ w i) ∧
    w 0 + w 1 + w 2 + w 3 + w 4 = 1 ∧
      w 0 • b.a + w 1 • b.c + w 2 • b.d + w 3 • b.p + w 4 • b.q = x := by
  have : ({b.a, b.c, b.d, b.p, b.q} : Set (Fin 3 → ℝ)) = range ![b.a, b.c, b.d, b.p, b.q] := by
    ext x
    simp only [Matrix.range_cons, Matrix.range_empty, mem_insert_iff, mem_singleton_iff, mem_union,
      mem_empty_iff_false, or_false]
  rw [Bipyramid.solid, this, mem_convexHull_range]
  simp [Fin.sum_univ_five]

/-- The points of a tetrahedron are the combinations of its corners. -/
theorem mem_tetrahedron {u v w y : Fin 3 → ℝ} : x ∈ convexHull ℝ {u, v, w, y} ↔
    ∃ s : Fin 4 → ℝ, (∀ i, 0 ≤ s i) ∧ s 0 + s 1 + s 2 + s 3 = 1 ∧
      s 0 • u + s 1 • v + s 2 • w + s 3 • y = x := by
  have : ({u, v, w, y} : Set (Fin 3 → ℝ)) = range ![u, v, w, y] := by
    ext x
    simp only [Matrix.range_cons, Matrix.range_empty, mem_insert_iff, mem_singleton_iff, mem_union,
      mem_empty_iff_false, or_false]
  rw [this, mem_convexHull_range]
  simp [Fin.sum_univ_four]

/-- The points of a triangle are the combinations of its corners. -/
theorem mem_triangle {u v w : Fin 3 → ℝ} : x ∈ convexHull ℝ {u, v, w} ↔
    ∃ s : Fin 3 → ℝ, (∀ i, 0 ≤ s i) ∧ s 0 + s 1 + s 2 = 1 ∧ s 0 • u + s 1 • v + s 2 • w = x := by
  have : ({u, v, w} : Set (Fin 3 → ℝ)) = range ![u, v, w] := by
    ext x
    simp only [Matrix.range_cons, Matrix.range_empty, mem_insert_iff, mem_singleton_iff, mem_union,
      mem_empty_iff_false, or_false]
  rw [this, mem_convexHull_range]
  simp [Fin.sum_univ_three]

section Points

variable {a c d p q : Fin 3 → ℝ} {t α β γ : ℝ}

/-- A combination of the five points with relatively little weight at the apex `p` lies in the
tetrahedron on the other apex. -/
theorem mem_of_div_le (ht : 0 < t) (ht1 : 0 < 1 - t) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hs : α + β + γ = 1) (hr : (1 - t) • p + t • q = α • a + β • c + γ • d) {w : Fin 5 → ℝ}
    (h0 : ∀ i, 0 ≤ w i) (h1 : w 0 + w 1 + w 2 + w 3 + w 4 = 1) (h : w 3 / (1 - t) ≤ w 4 / t) :
    w 0 • a + w 1 • c + w 2 • d + w 3 • p + w 4 • q ∈ convexHull ℝ {q, a, c, d} := by
  have w0 := h0 0
  have w1 := h0 1
  have w2 := h0 2
  have w3 := h0 3
  obtain ⟨s, hsd⟩ : ∃ s, s = w 3 / (1 - t) := ⟨_, rfl⟩
  have hs3 : s * (1 - t) = w 3 := by rw [hsd, div_mul_cancel₀ _ ht1.ne']
  have hs0 : 0 ≤ s := by rw [hsd]; positivity
  have hs4 : s * t ≤ w 4 := (le_div_iff₀ ht).1 (hsd ▸ h)
  refine mem_tetrahedron.2 ⟨![w 4 - s * t, w 0 + s * α, w 1 + s * β, w 2 + s * γ],
    fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> first | exact hs4 | positivity
  · simp
    linear_combination h1 + s * hs + hs3
  · simp
    rw [← hs3]
    linear_combination (norm := module) (-s) • hr

/-- A combination of the five points with relatively little weight at the corner `a` of the middle
triangle lies in the tetrahedron on the apices and the other two corners. -/
theorem mem_of_div_le_of_div_le (ht : 0 < t) (ht1 : 0 < 1 - t) (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (hs : α + β + γ = 1) (hr : (1 - t) • p + t • q = α • a + β • c + γ • d)
    {w : Fin 5 → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : w 0 + w 1 + w 2 + w 3 + w 4 = 1)
    (h : w 0 / α ≤ w 1 / β) (h' : w 0 / α ≤ w 2 / γ) :
    w 0 • a + w 1 • c + w 2 • d + w 3 • p + w 4 • q ∈ convexHull ℝ {p, q, c, d} := by
  have w0 := h0 0
  have w3 := h0 3
  have w4 := h0 4
  obtain ⟨s, hsd⟩ : ∃ s, s = w 0 / α := ⟨_, rfl⟩
  have hsa : s * α = w 0 := by rw [hsd, div_mul_cancel₀ _ hα.ne']
  have hs0 : 0 ≤ s := by rw [hsd]; positivity
  have hsb : s * β ≤ w 1 := (le_div_iff₀ hβ).1 (hsd ▸ h)
  have hsc : s * γ ≤ w 2 := (le_div_iff₀ hγ).1 (hsd ▸ h')
  refine mem_tetrahedron.2 ⟨![w 3 + s * (1 - t), w 4 + s * t, w 1 - s * β, w 2 - s * γ],
    fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> first | exact hsb | exact hsc | positivity
  · simp
    linear_combination h1 - s * hs + hsa
  · simp
    rw [← hsa]
    linear_combination (norm := module) s • hr

end Points

variable (b)

/-- A bipyramid is the union of the two tetrahedra on the middle triangle. -/
theorem solid_eq_two : b.solid =
    convexHull ℝ {b.p, b.a, b.c, b.d} ∪ convexHull ℝ {b.q, b.a, b.c, b.d} := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (convexHull_mono ?_) (convexHull_mono ?_))
  · obtain ⟨w, h0, h1, rfl⟩ := mem_solid.1 hx
    obtain ⟨t, α, β, γ, ht, ht1, hα, hβ, hγ, hs, hr⟩ := b.crosses
    rcases le_total (w 3 / (1 - t)) (w 4 / t) with h | h
    · exact .inr (mem_of_div_le ht (sub_pos.2 ht1) hα hβ hγ hs hr h0 h1 h)
    · refine .inl ?_
      have := mem_of_div_le (a := b.a) (c := b.c) (d := b.d) (p := b.q) (q := b.p) (t := 1 - t)
        (w := ![w 0, w 1, w 2, w 4, w 3]) (sub_pos.2 ht1) (by simpa using ht) hα hβ hγ hs
        (by rw [← hr]; module) (fun i => by fin_cases i <;> exact h0 _) (by simp; linarith)
        (by simpa using h)
      simpa [add_right_comm _ (w 4 • b.q)] using this
  · simp [insert_subset_iff]
  · simp [insert_subset_iff]

/-- A bipyramid is the union of the three tetrahedra around the segment of its apices. -/
theorem solid_eq_three : b.solid = convexHull ℝ {b.p, b.q, b.a, b.c} ∪
    convexHull ℝ {b.p, b.q, b.c, b.d} ∪ convexHull ℝ {b.p, b.q, b.d, b.a} := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (union_subset (convexHull_mono ?_)
    (convexHull_mono ?_)) (convexHull_mono ?_))
  · obtain ⟨w, h0, h1, rfl⟩ := mem_solid.1 hx
    obtain ⟨t, α, β, γ, ht, ht1, hα, hβ, hγ, hs, hr⟩ := b.crosses
    have ht' := sub_pos.2 ht1
    have ha (h : w 0 / α ≤ w 1 / β) (h' : w 0 / α ≤ w 2 / γ) :=
      mem_of_div_le_of_div_le ht ht' hα hβ hγ hs hr h0 h1 h h'
    have hc (h : w 1 / β ≤ w 2 / γ) (h' : w 1 / β ≤ w 0 / α) :=
      mem_of_div_le_of_div_le (a := b.c) (c := b.d) (d := b.a) (w := ![w 1, w 2, w 0, w 3, w 4])
        ht ht' hβ hγ hα (by linarith) (hr.trans (by module))
        (fun i => by fin_cases i <;> exact h0 _) (by simp; linarith) (by simpa using h)
        (by simpa using h')
    have hd (h : w 2 / γ ≤ w 0 / α) (h' : w 2 / γ ≤ w 1 / β) :=
      mem_of_div_le_of_div_le (a := b.d) (c := b.a) (d := b.c) (w := ![w 2, w 0, w 1, w 3, w 4])
        ht ht' hγ hα hβ (by linarith) (hr.trans (by module))
        (fun i => by fin_cases i <;> exact h0 _) (by simp; linarith) (by simpa using h)
        (by simpa using h')
    simp only [Matrix.cons_val] at hc hd
    rcases le_total (w 0 / α) (w 1 / β) with h | h
    · rcases le_total (w 0 / α) (w 2 / γ) with h' | h'
      · exact .inl (.inr (ha h h'))
      · refine .inl (.inl ?_)
        convert hd h' (h'.trans h) using 1
        module
    · rcases le_total (w 1 / β) (w 2 / γ) with h' | h'
      · refine .inr ?_
        convert hc h' h using 1
        module
      · refine .inl (.inl ?_)
        convert hd (h'.trans h) h' using 1
        module
  · simp [insert_subset_iff]
  · simp [insert_subset_iff]
  · simp [insert_subset_iff]

/-- The weights of a point with respect to an apex and the middle triangle are unique. -/
theorem weights_eq_zero {s : Fin 4 → ℝ} (h1 : s 0 + s 1 + s 2 + s 3 = 0)
    (h : s 0 • b.p + s 1 • b.a + s 2 • b.c + s 3 • b.d = 0) (i : Fin 4) : s i = 0 := by
  have h1' : ∑ i, s i = 0 := by rw [Fin.sum_univ_four, h1]
  refine (affineIndependent_iff_of_fintype ℝ _).1 b.affineIndependent s h1' ?_ i
  rw [Finset.weightedVSub_eq_linear_combination _ h1', Fin.sum_univ_four]
  exact h

/-- The two tetrahedra on the middle triangle meet in this triangle. -/
theorem two_inter : convexHull ℝ {b.p, b.a, b.c, b.d} ∩ convexHull ℝ {b.q, b.a, b.c, b.d} =
    convexHull ℝ {b.a, b.c, b.d} := by
  refine Subset.antisymm (fun x hx => ?_) (subset_inter (convexHull_mono ?_) (convexHull_mono ?_))
  · obtain ⟨s, h0, h1, rfl⟩ := mem_tetrahedron.1 hx.1
    obtain ⟨s', h0', h1', hx'⟩ := mem_tetrahedron.1 hx.2
    obtain ⟨t, α, β, γ, ht, ht1, hα, hβ, hγ, hs, hr⟩ := b.crosses
    have := weights_eq_zero b (s := ![t * s 0 + (1 - t) * s' 0, t * s 1 - α * s' 0 - t * s' 1,
      t * s 2 - β * s' 0 - t * s' 2, t * s 3 - γ * s' 0 - t * s' 3]) (by
        simp
        linear_combination t * h1 - t * h1' - s' 0 * hs) (by
        simp
        linear_combination (norm := module) (-t) • hx' + s' 0 • hr) 0
    have h00 := h0 0
    have h00' := h0' 0
    have hz : s 0 = 0 := by
      have : t * s 0 + (1 - t) * s' 0 = 0 := this
      nlinarith [mul_nonneg (sub_pos.2 ht1).le h00', mul_nonneg ht.le h00]
    exact mem_triangle.2 ⟨![s 1, s 2, s 3], fun i => by fin_cases i <;> exact h0 _,
      by simpa [hz] using h1, by simp [hz]⟩
  · simp
  · simp

/-- Two of the three tetrahedra around the segment of the apices meet in the triangle on it. -/
theorem three_inter : convexHull ℝ {b.p, b.q, b.a, b.c} ∩ convexHull ℝ {b.p, b.q, b.c, b.d} =
    convexHull ℝ {b.p, b.q, b.c} := by
  refine Subset.antisymm (fun x hx => ?_) (subset_inter (convexHull_mono ?_) (convexHull_mono ?_))
  · obtain ⟨s, h0, h1, rfl⟩ := mem_tetrahedron.1 hx.1
    obtain ⟨s', h0', h1', hx'⟩ := mem_tetrahedron.1 hx.2
    obtain ⟨t, α, β, γ, ht, ht1, hα, hβ, hγ, hs, hr⟩ := b.crosses
    have := weights_eq_zero b (s := ![t * (s 0 - s' 0) - (1 - t) * (s 1 - s' 1),
      t * s 2 + α * (s 1 - s' 1), t * (s 3 - s' 2) + β * (s 1 - s' 1),
      γ * (s 1 - s' 1) - t * s' 3]) (by
        simp
        linear_combination t * h1 - t * h1' + (s 1 - s' 1) * hs) (by
        simp
        linear_combination (norm := module) (-t) • hx' - (s 1 - s' 1) • hr)
    have ha : t * s 2 + α * (s 1 - s' 1) = 0 := this 1
    have hd : γ * (s 1 - s' 1) - t * s' 3 = 0 := this 3
    have h2 := h0 2
    have h3 := h0' 3
    have h4 : 0 ≤ s 1 - s' 1 := by
      by_contra! h
      nlinarith [mul_pos hγ (neg_pos.2 h), mul_nonneg ht.le h3]
    have hz : s 2 = 0 := by
      have := mul_nonneg hα.le h4
      nlinarith [mul_nonneg ht.le h2]
    exact mem_triangle.2 ⟨![s 0, s 1, s 3], fun i => by fin_cases i <;> exact h0 _,
      by simpa [hz] using h1, by simp [hz]⟩
  · simp [insert_subset_iff]
  · simp [insert_subset_iff]

end Checks.BipyramidTriangulations
