import Canon.AlgebraicTopology.SingularHomology.Subdivision
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.DenselyOrdered

open Set Topology Metric

namespace Subdivision.Sanity

/-- Characterisation (Hatcher's remark): in a real normed space the diameter of a simplex is the
diameter of its vertex set, the largest distance between two vertices. This catches the distance
between two chosen vertices and any rescaled diameter.
Catalogue: ht-def-diameter-of-a-simplex. -/
theorem diam_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (s : Affine.Simplex ℝ E n) : s.diam = Metric.diam (range s.points) := by
  rw [Affine.Simplex.diam, ← Affine.Simplex.convexHull_eq_closedInterior, convexHull_diam]

/-- The 1-simplex `[0, 1]` in `ℝ`. -/
noncomputable def unitSegment : Affine.Simplex ℝ ℝ 1 :=
  ⟨![0, 1], affineIndependent_of_ne ℝ (by norm_num)⟩

/-- The segment `[0, 1] ⊂ ℝ` has diameter `1`. This catches a rescaled diameter (the
mesh bound `n/(n+1)·diam`, a radius about the barycentre).
Catalogue: ht-def-diameter-of-a-simplex. -/
theorem diam_unitSegment : unitSegment.diam = 1 := by
  rw [diam_eq]
  refine le_antisymm (diam_le_of_forall_dist_le zero_le_one ?_) ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [unitSegment, Real.dist_eq]
  · have h := dist_le_diam_of_mem (finite_range unitSegment.points).isBounded
      (mem_range_self 0) (mem_range_self 1)
    simpa [unitSegment, Real.dist_eq] using h

/-- The vertex `e₀` of the triangle `[e₀, 2e₁, 2e₂]`. -/
noncomputable def p₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]

/-- The vertex `2e₁` of the triangle `[e₀, 2e₁, 2e₂]`. -/
noncomputable def p₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 2, 0]

/-- The vertex `2e₂` of the triangle `[e₀, 2e₁, 2e₂]`. -/
noncomputable def p₂ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 2]

/-- The vertices of the triangle `[e₀, 2e₁, 2e₂]`. -/
noncomputable def triPts : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![p₀, p₁, p₂]

private lemma triPts_linearIndependent : LinearIndependent ℝ triPts := by
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
  simp [Fin.sum_univ_three, triPts, p₀, p₁, p₂] at h0 h1 h2
  intro i
  fin_cases i <;> simp [h0, h1, h2]

/-- The triangle `[e₀, 2e₁, 2e₂]` in Euclidean space `ℝ³`. -/
noncomputable def triangle : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 2 :=
  ⟨triPts, triPts_linearIndependent.affineIndependent⟩

private lemma dist_p₀_p₁ : dist p₀ p₁ = √5 := by
  norm_num [p₀, p₁, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

private lemma dist_p₀_p₂ : dist p₀ p₂ = √5 := by
  norm_num [p₀, p₂, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

private lemma dist_p₁_p₂ : dist p₁ p₂ = √8 := by
  norm_num [p₁, p₂, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- The triangle `[e₀, 2e₁, 2e₂] ⊂ ℝ³` has diameter `√8 = 2√2`, the length of its longest
edge `[2e₁, 2e₂]`; the edge `[v₀, v₂]` and the edges at `v₀` have length `√5`. This catches the
distance from the first to the last vertex, or the largest distance from `v₀`, read as the
diameter. Catalogue: ht-def-diameter-of-a-simplex. -/
theorem diam_triangle : triangle.diam = √8 := by
  have h58 : √5 ≤ √8 := Real.sqrt_le_sqrt (by norm_num)
  have h10 : dist p₁ p₀ = √5 := by rw [dist_comm, dist_p₀_p₁]
  have h20 : dist p₂ p₀ = √5 := by rw [dist_comm, dist_p₀_p₂]
  have h21 : dist p₂ p₁ = √8 := by rw [dist_comm, dist_p₁_p₂]
  rw [diam_eq]
  refine le_antisymm (diam_le_of_forall_dist_le (Real.sqrt_nonneg _) ?_) ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [triangle, triPts, dist_p₀_p₁, dist_p₀_p₂, dist_p₁_p₂, h10, h20, h21, h58]
  · have h := dist_le_diam_of_mem (finite_range triangle.points).isBounded
      (mem_range_self 1) (mem_range_self 2)
    simpa [triangle, triPts, dist_p₁_p₂] using h

/-- Degenerate case: a 0-simplex (a point) has diameter `0`.
Catalogue: ht-def-diameter-of-a-simplex. -/
theorem diam_zero_simplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Affine.Simplex ℝ E 0) : s.diam = 0 := by
  have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  rw [diam_eq, range_unique, diam_singleton]

/-- The cover of `ℝ` by the two half-lines `(-∞, 1)` and `(0, ∞)`. -/
def halfLines : Bool → Set ℝ
  | true => Iio 1
  | false => Ioi 0

/-- Degenerate case: the empty space with the empty cover has Lebesgue number `1` (there is no
nonempty subset to place). This catches a definition quantifying over all subsets, under which
`∅` must lie in a member of the empty cover and the Lebesgue number lemma fails for `∅`.
Catalogue: ht-def-lebesgue-number. -/
theorem isLebesgueNumber_empty : IsLebesgueNumber (fun i : Empty ↦ (i.elim : Set Empty)) 1 :=
  ⟨one_pos, fun _ hs _ ↦ hs.some.elim⟩

/-- Instance: `1` is a Lebesgue number of the cover of `ℝ` by `(-∞, 1)` and `(0, ∞)`. This catches
the real diameter `Metric.diam` (zero on the unbounded set `ℝ`, which lies in neither half-line),
a non-strict bound `diam ≤ ε` (the set `{0, 1}`), and balls of radius `ε` in place of sets of
diameter `< ε`. Catalogue: ht-def-lebesgue-number. -/
theorem isLebesgueNumber_halfLines : IsLebesgueNumber halfLines 1 := by
  refine ⟨one_pos, fun s _ hs ↦ ?_⟩
  by_cases h : s ⊆ Iio 1
  · exact ⟨true, h⟩
  · refine ⟨false, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hx1⟩ := not_subset.1 h
    have hxy : edist x y < ENNReal.ofReal 1 := (edist_le_ediam_of_mem hx hy).trans_lt hs
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff one_pos, Real.dist_eq] at hxy
    simp only [mem_Iio, not_lt] at hx1
    show 0 < y
    linarith [(abs_lt.1 hxy).2]

/-- Non-instance: `2` is not a Lebesgue number of the cover of `ℝ` by `(-∞, 1)` and `(0, ∞)`:
`{0, 1}` has diameter `1 < 2` and lies in neither half-line.
Catalogue: ht-def-lebesgue-number. -/
theorem not_isLebesgueNumber_halfLines_two : ¬ IsLebesgueNumber halfLines 2 := by
  rintro ⟨-, h⟩
  obtain ⟨i, hi⟩ := h {0, 1} (insert_nonempty _ _) (by
    rw [ediam_pair, edist_dist, ENNReal.ofReal_lt_ofReal_iff two_pos, Real.dist_eq]
    norm_num)
  cases i
  · exact lt_irrefl (0 : ℝ) (hi (mem_insert 0 _))
  · exact lt_irrefl (1 : ℝ) (hi (mem_insert_of_mem _ rfl))

/-- Non-instance: `0` is not a Lebesgue number (of the half-line cover of `ℝ`). This catches a
definition without `ε > 0`, under which `0` is vacuously a Lebesgue number of every cover.
Catalogue: ht-def-lebesgue-number. -/
theorem not_isLebesgueNumber_halfLines_zero : ¬ IsLebesgueNumber halfLines 0 :=
  fun h ↦ lt_irrefl _ h.1

/-- If `A` and `B` are open and `A ∪ B = X`, then `(X; A, B)` is excisive (the hypothesis
of the Mayer–Vietoris sequence). This catches `int A ∩ int B = X` and a requirement that
`A ∩ B` be nonempty (`A = X`, `B = ∅`). Catalogue: ht-def-excisive-triad. -/
theorem isExcisive_of_isOpen {X : Type*} [TopologicalSpace X] {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : A ∪ B = univ) : (⟨A, B⟩ : Triad X).IsExcisive := by
  simp only [Triad.IsExcisive, hA.interior_eq, hB.interior_eq, hAB]

/-- Degenerate case: the triad `(∅; ∅, ∅)` of the empty space is excisive.
Catalogue: ht-def-excisive-triad. -/
theorem isExcisive_empty (T : Triad Empty) : T.IsExcisive := by
  unfold Triad.IsExcisive
  exact eq_univ_of_forall fun x ↦ x.elim

/-- The triad `(ℝ; (-∞, 0], [0, ∞))`. -/
def halfLineTriad : Triad ℝ := ⟨Iic 0, Ici 0⟩

/-- Non-instance: `(ℝ; (-∞, 0], [0, ∞))` is not excisive although `A ∪ B = ℝ`: `0` is in neither
interior. This catches `A ∪ B = X` (interiors dropped) and `interior (A ∪ B) = X`.
Catalogue: ht-def-excisive-triad. -/
theorem not_isExcisive_halfLineTriad :
    halfLineTriad.left ∪ halfLineTriad.right = univ ∧ ¬ halfLineTriad.IsExcisive := by
  refine ⟨Iic_union_Ici, fun h ↦ ?_⟩
  unfold Triad.IsExcisive at h
  have h0 := congrArg (fun S : Set ℝ ↦ (0 : ℝ) ∈ S) h
  simp [halfLineTriad] at h0

/-- The identity of `ℝ` is a map of triads `(ℝ; (-∞, 0], [0, ∞)) → (ℝ; (-∞, 0], [0, ∞))`. This
catches a map sending `A` into `D` and `B` into `C` (the subspaces swapped).
Catalogue: ht-def-excisive-triad. -/
theorem exists_hom_id_halfLineTriad :
    ∃ f : halfLineTriad.Hom halfLineTriad, ⇑f.toContinuousMap = id :=
  ⟨⟨ContinuousMap.id ℝ, mapsTo_id _, mapsTo_id _⟩, rfl⟩

/-- The identity of `ℝ` is a map of triads `(ℝ; (-∞, 0], [0, ∞)) → (ℝ; ℝ, ℝ)`. This catches the
reversed condition `f⁻¹(C) ⊆ A`, `f⁻¹(D) ⊆ B`. Catalogue: ht-def-excisive-triad. -/
theorem exists_hom_id_univ :
    ∃ f : halfLineTriad.Hom (⟨univ, univ⟩ : Triad ℝ), ⇑f.toContinuousMap = id :=
  ⟨⟨ContinuousMap.id ℝ, mapsTo_univ _ _, mapsTo_univ _ _⟩, rfl⟩

/-- Non-instance: the identity of `ℝ` is not a map of triads `(ℝ; (-∞, 0], ℝ) → (ℝ; (-∞, 0],
[0, ∞))`, though it sends `A` into `C`: it does not send `B = ℝ` into `D = [0, ∞)`. This catches a
map of triads constrained on `A` only. Catalogue: ht-def-excisive-triad. -/
theorem not_exists_hom_id :
    ¬ ∃ f : (⟨Iic 0, univ⟩ : Triad ℝ).Hom halfLineTriad, ⇑f.toContinuousMap = id := by
  rintro ⟨f, hf⟩
  have h : f.toContinuousMap (-1) ∈ Ici (0 : ℝ) := f.mapsTo_right (mem_univ (-1 : ℝ))
  rw [hf] at h
  norm_num at h

/-- The excisive triad `(ℝ; (-∞, 1), (0, ∞))`. -/
def openHalfLineTriad : Triad ℝ := ⟨Iio 1, Ioi 0⟩

/-- The excisive triad `(ℝ; (-1, ∞), (-∞, 0))`, the reflection of `openHalfLineTriad`. -/
def reflectedHalfLineTriad : Triad ℝ := ⟨Ioi (-1), Iio 0⟩

/-- `(ℝ; (-∞, 1), (0, ∞))` is excisive: two open half-lines covering `ℝ`. -/
theorem isExcisive_openHalfLineTriad : openHalfLineTriad.IsExcisive :=
  isExcisive_of_isOpen isOpen_Iio isOpen_Ioi
    (eq_univ_of_forall fun x ↦ by
      by_cases h : x < 1
      · exact Or.inl h
      · exact Or.inr (show (0 : ℝ) < x by linarith))

/-- `(ℝ; (-1, ∞), (-∞, 0))` is excisive: two open half-lines covering `ℝ`. -/
theorem isExcisive_reflectedHalfLineTriad : reflectedHalfLineTriad.IsExcisive :=
  isExcisive_of_isOpen isOpen_Ioi isOpen_Iio
    (eq_univ_of_forall fun x ↦ by
      by_cases h : -1 < x
      · exact Or.inl h
      · exact Or.inr (show x < (0 : ℝ) by linarith))

/-- Instance: the reflection `x ↦ -x` of `ℝ` as a map of excisive triads
`(ℝ; (-∞, 1), (0, ∞)) → (ℝ; (-1, ∞), (-∞, 0))` (Hatcher, p. 476; May, §7, p. 79): a continuous
map, not the identity, sending `A` into `C` and `B` into `D`, between two excisive triads covering
`ℝ` by open half-lines. Catalogue: ht-def-excisive-triad. -/
def reflectionHom : openHalfLineTriad.Hom reflectedHalfLineTriad where
  toContinuousMap := ⟨fun x ↦ -x, continuous_neg⟩
  mapsTo_left x hx := by
    change x < 1 at hx
    change -1 < -x
    linarith
  mapsTo_right x hx := by
    change 0 < x at hx
    change -x < 0
    linarith

/-- The model `reflectionHom` is not the identity (it sends `1` to `-1`). -/
theorem reflectionHom_apply_one : reflectionHom.toContinuousMap 1 = -1 := rfl

end Subdivision.Sanity
