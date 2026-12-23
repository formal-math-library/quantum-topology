/-
The sphere triangulated as the boundary of the cross-polytope.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Triangulation.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The sphere as the boundary of the cross-polytope

The cross-polytope of `ℝⁿ` has the vertices `e₀, …, eₙ₋₁, -e₀, …, -eₙ₋₁`, numbered in this order.
Its proper faces are spanned by the sets of vertices without opposite ones, and the radial
projection carries its boundary onto the unit sphere.

## Main definitions

* `ComparisonTheorems.TameLink.crossPolytope n`: the triangulation of the unit sphere.

## Main results

* `ComparisonTheorems.TameLink.mem_simplex_crossPolytope`: the simplices, by signs of coordinates.
* `ComparisonTheorems.TameLink.iUnion_firstSquare`: four edges make up a great circle of the 3-sphere.
* `ComparisonTheorems.TameLink.iUnion_squares`: eight edges make up the Hopf link.
-/

open Metric Set AbstractSimplicialComplex

noncomputable section

namespace ComparisonTheorems.TameLink

variable {n : ℕ}

/-- The vertices `eᵢ` and `-eⱼ` have different numbers. -/
theorem castAdd_ne_natAdd (i j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd n j := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- The proper faces of the cross-polytope: the sets of vertices without opposite ones. -/
def crossComplex (n : ℕ) : AbstractSimplicialComplex (Fin (n + n)) where
  faces := {s | s.Nonempty ∧ ∀ i : Fin n, Fin.castAdd n i ∈ s → Fin.natAdd n i ∉ s}
  isRelLowerSet_faces _ hs :=
    ⟨hs.1, fun _ hts ht => ⟨ht, fun i hi hi' => hs.2 i (hts hi) (hts hi')⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun i hi hi' => castAdd_ne_natAdd i i
    ((Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hi').symm)⟩

/-- A point of the standard simplex lies in the realisation when no two opposite coordinates are
both nonzero. -/
theorem mem_stdRealization_crossComplex {t : Fin (n + n) → ℝ} :
    t ∈ (crossComplex n).stdRealization ↔
      t ∈ stdSimplex ℝ (Fin (n + n)) ∧ ∀ i, t (Fin.castAdd n i) = 0 ∨ t (Fin.natAdd n i) = 0 := by
  constructor
  · intro h
    obtain ⟨s, hs, ht⟩ := mem_iUnion₂.1 h
    refine ⟨ht.1, fun i => ?_⟩
    by_cases hi : Fin.castAdd n i ∈ s
    · exact .inr (ht.2 _ (hs.2 i hi))
    · exact .inl (ht.2 _ hi)
  · rintro ⟨ht, h⟩
    refine mem_iUnion₂.2 ⟨Finset.univ.filter fun v => t v ≠ 0, ⟨?_, fun i hi hi' => ?_⟩, ht,
      fun i hi => by simpa using hi⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have h0 : ∑ v, t v = 0 := Finset.sum_eq_zero fun v _ => not_not.1 (hne (Finset.mem_univ v))
      exact one_ne_zero (ht.2.symm.trans h0)
    · exact (h i).elim (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hi').2

/-- The point of `ℝⁿ` with given coordinates at the vertices of the cross-polytope. -/
def crossPoint (t : Fin (n + n) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => t (Fin.castAdd n i) - t (Fin.natAdd n i)

/-- The coordinates at the vertices of the point of the boundary in the direction of `x`. -/
def crossCoord (x : EuclideanSpace ℝ (Fin n)) : Fin (n + n) → ℝ :=
  Fin.append (fun i => (∑ j, |x j|)⁻¹ * max (x i) 0) fun i => (∑ j, |x j|)⁻¹ * max (-x i) 0

/-- The coordinate at the vertex `eᵢ`. -/
theorem crossCoord_castAdd (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    crossCoord x (Fin.castAdd n i) = (∑ j, |x j|)⁻¹ * max (x i) 0 :=
  Fin.append_left _ _ i

/-- The coordinate at the vertex `-eᵢ`. -/
theorem crossCoord_natAdd (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    crossCoord x (Fin.natAdd n i) = (∑ j, |x j|)⁻¹ * max (-x i) 0 :=
  Fin.append_right _ _ i

/-- The coordinates of a nonzero vector have a positive sum of absolute values. -/
theorem sum_abs_pos {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < ∑ i, |x i| := by
  refine (Finset.sum_nonneg fun i _ => abs_nonneg (x i)).lt_of_ne' fun h => hx ?_
  ext i
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (x i)).1 h i
    (Finset.mem_univ i)

/-- A number is made up of its positive and its negative part. -/
theorem max_add_max_neg (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
  rcases le_total 0 a with h | h
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_nonpos h]

/-- The coordinates of a direction belong to a point of the boundary. -/
theorem crossCoord_mem {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    crossCoord x ∈ (crossComplex n).stdRealization := by
  have h0 := sum_abs_pos hx
  refine mem_stdRealization_crossComplex.2 ⟨⟨fun v => ?_, ?_⟩, fun i => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) v
    · rw [crossCoord_castAdd]; positivity
    · rw [crossCoord_natAdd]; positivity
  · simp_rw [Fin.sum_univ_add, crossCoord_castAdd, crossCoord_natAdd, ← Finset.mul_sum, ← mul_add,
      ← Finset.sum_add_distrib, max_add_max_neg]
    exact inv_mul_cancel₀ h0.ne'
  · rw [crossCoord_castAdd, crossCoord_natAdd]
    rcases le_total 0 (x i) with h | h
    · exact .inr (by rw [max_eq_right (neg_nonpos.2 h), mul_zero])
    · exact .inl (by rw [max_eq_right h, mul_zero])

/-- The point of the boundary in the direction of `x` is a multiple of `x`. -/
theorem crossPoint_crossCoord (x : EuclideanSpace ℝ (Fin n)) :
    crossPoint (crossCoord x) = (∑ i, |x i|)⁻¹ • x := by
  ext i
  simp only [crossPoint, crossCoord_castAdd, crossCoord_natAdd, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_sub]
  congr 1
  rcases le_total 0 (x i) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]

/-- On the boundary the coordinates at two opposite vertices are the positive and the negative part
of a coordinate in `ℝⁿ`. -/
theorem max_crossPoint {t : Fin (n + n) → ℝ} (ht : t ∈ (crossComplex n).stdRealization)
    (i : Fin n) :
    max (crossPoint t i) 0 = t (Fin.castAdd n i) ∧
      max (-crossPoint t i) 0 = t (Fin.natAdd n i) := by
  obtain ⟨ht, h⟩ := mem_stdRealization_crossComplex.1 ht
  have h1 := ht.1 (Fin.castAdd n i)
  have h2 := ht.1 (Fin.natAdd n i)
  simp only [crossPoint]
  rcases h i with h0 | h0 <;> rw [h0]
  · exact ⟨by rw [zero_sub, max_eq_right (neg_nonpos.2 h2)],
      by rw [zero_sub, neg_neg, max_eq_left h2]⟩
  · exact ⟨by rw [sub_zero, max_eq_left h1], by rw [sub_zero, max_eq_right (neg_nonpos.2 h1)]⟩

/-- The points of the boundary have coordinates with absolute values of sum one. -/
theorem sum_abs_crossPoint {t : Fin (n + n) → ℝ} (ht : t ∈ (crossComplex n).stdRealization) :
    ∑ i, |crossPoint t i| = 1 := by
  rw [← (mem_stdRealization_crossComplex.1 ht).1.2, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← max_add_max_neg, (max_crossPoint ht i).1, (max_crossPoint ht i).2]

/-- The boundary does not pass through the origin. -/
theorem crossPoint_ne_zero {t : Fin (n + n) → ℝ} (ht : t ∈ (crossComplex n).stdRealization) :
    crossPoint t ≠ 0 := fun h => by
  have := sum_abs_crossPoint ht
  simp [h] at this

/-- The coordinates depend only on the direction. -/
theorem crossCoord_smul {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ (Fin n)) :
    crossCoord (c • x) = crossCoord x := by
  have h : ∑ j, |(c • x) j| = c * ∑ j, |x j| := by
    simp_rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, Finset.mul_sum]
  have key : ∀ a : ℝ, (c * ∑ j, |x j|)⁻¹ * max (c * a) 0 = (∑ j, |x j|)⁻¹ * max a 0 := fun a => by
    rw [← mul_zero c, ← mul_max_of_nonneg _ _ hc.le, mul_zero, mul_inv, mul_mul_mul_comm,
      inv_mul_cancel₀ hc.ne', one_mul]
  funext v
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v
  · rw [crossCoord_castAdd, crossCoord_castAdd, h, ← key, PiLp.smul_apply, smul_eq_mul]
  · rw [crossCoord_natAdd, crossCoord_natAdd, h, ← key, PiLp.smul_apply, smul_eq_mul, mul_neg]

/-- A point of the boundary lies in its own direction. -/
theorem crossCoord_crossPoint {t : Fin (n + n) → ℝ} (ht : t ∈ (crossComplex n).stdRealization) :
    crossCoord (crossPoint t) = t := by
  funext v
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v
  · rw [crossCoord_castAdd, sum_abs_crossPoint ht, inv_one, one_mul, (max_crossPoint ht i).1]
  · rw [crossCoord_natAdd, sum_abs_crossPoint ht, inv_one, one_mul, (max_crossPoint ht i).2]

/-- The points depend continuously on the coordinates at the vertices. -/
theorem continuous_crossPoint : Continuous (crossPoint (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (by fun_prop)

/-- On the sphere the coordinates at the vertices are continuous. -/
theorem continuous_crossCoord :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => crossCoord x.1 := by
  have h : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => (∑ j, |x.1 j|)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x => (sum_abs_pos (ne_zero_of_mem_unit_sphere x)).ne'
  refine continuous_pi fun v => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v
  · simp_rw [crossCoord_castAdd]
    exact h.mul (by fun_prop)
  · simp_rw [crossCoord_natAdd]
    exact h.mul (by fun_prop)

/-- The unit sphere triangulated as the boundary of the cross-polytope. -/
def crossPolytope (n : ℕ) : TriangulationB (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  .ofHomeomorph (crossComplex n)
    { toFun := fun t => ⟨‖crossPoint t.1‖⁻¹ • crossPoint t.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 (crossPoint_ne_zero t.2))]⟩
      invFun := fun x => ⟨crossCoord x.1, crossCoord_mem (ne_zero_of_mem_unit_sphere x)⟩
      left_inv := fun t => Subtype.ext <| by
        show crossCoord (‖crossPoint t.1‖⁻¹ • crossPoint t.1) = t.1
        rw [crossCoord_smul (inv_pos.2 (norm_pos_iff.2 (crossPoint_ne_zero t.2))),
          crossCoord_crossPoint t.2]
      right_inv := fun x => Subtype.ext <| by
        have h := inv_pos.2 (sum_abs_pos (ne_zero_of_mem_unit_sphere x))
        show ‖crossPoint (crossCoord x.1)‖⁻¹ • crossPoint (crossCoord x.1) = x.1
        rw [crossPoint_crossCoord, norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_of_nonneg h.le, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
      continuous_toFun := by
        have h : Continuous fun t : (crossComplex n).stdRealization => crossPoint t.1 :=
          continuous_crossPoint.comp continuous_subtype_val
        exact ((h.norm.inv₀ fun t => norm_ne_zero_iff.2 (crossPoint_ne_zero t.2)).smul
          h).subtype_mk _
      continuous_invFun := continuous_crossCoord.subtype_mk _ }

/-- A point of the sphere lies in the simplex spanned by a set of vertices when its coordinates have
the signs of these vertices: coordinate `i` is positive only if `eᵢ` is one of them, and negative
only if `-eᵢ` is. -/
theorem mem_simplex_crossPolytope {s : Finset (Fin (n + n))}
    {x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1} :
    x ∈ (crossPolytope n).simplex s ↔ ∀ i, (Fin.castAdd n i ∉ s → x.1 i ≤ 0) ∧
      (Fin.natAdd n i ∉ s → 0 ≤ x.1 i) := by
  have h0 := inv_pos.2 (sum_abs_pos (ne_zero_of_mem_unit_sphere x))
  have h : x ∈ (crossPolytope n).simplex s ↔ crossCoord x.1 ∈ closedFace s := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : crossCoord ((crossPolytope n).toHomeomorph y).1 = y.1 :=
        congrArg Subtype.val ((crossPolytope n).toHomeomorph.symm_apply_apply y)
      rwa [hy']
    · exact fun hx => ⟨(crossPolytope n).toHomeomorph.symm x, hx,
        (crossPolytope n).toHomeomorph.apply_symm_apply x⟩
  rw [h]
  constructor
  · refine fun hx i => ⟨fun hi => ?_, fun hi => ?_⟩
    · have := hx.2 _ hi
      rw [crossCoord_castAdd, mul_eq_zero, or_iff_right h0.ne', max_eq_right_iff] at this
      exact this
    · have := hx.2 _ hi
      rw [crossCoord_natAdd, mul_eq_zero, or_iff_right h0.ne', max_eq_right_iff] at this
      exact neg_nonpos.1 this
  · refine fun hx => ⟨(mem_stdRealization_crossComplex.1
      (crossCoord_mem (ne_zero_of_mem_unit_sphere x))).1, fun v => ?_⟩
    refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) v
    · rw [crossCoord_castAdd, max_eq_right ((hx i).1 hi), mul_zero]
    · rw [crossCoord_natAdd, max_eq_right (neg_nonpos.2 ((hx i).2 hi)), mul_zero]

/-- The simplices of the three-sphere, coordinate by coordinate. -/
theorem mem_simplex_crossPolytope_four {s : Finset (Fin 8)}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ (crossPolytope 4).simplex s ↔
      ((0 ∉ s → x.1 0 ≤ 0) ∧ (4 ∉ s → 0 ≤ x.1 0)) ∧ ((1 ∉ s → x.1 1 ≤ 0) ∧ (5 ∉ s → 0 ≤ x.1 1)) ∧
      ((2 ∉ s → x.1 2 ≤ 0) ∧ (6 ∉ s → 0 ≤ x.1 2)) ∧ (3 ∉ s → x.1 3 ≤ 0) ∧ (7 ∉ s → 0 ≤ x.1 3) := by
  rw [mem_simplex_crossPolytope, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_one]
  rfl

/-- The edges of the cross-polytope of `ℝ⁴` in the plane of the first two coordinates. -/
def firstSquare : Finset (Finset (Fin 8)) := {{0, 1}, {1, 4}, {4, 5}, {5, 0}}

/-- The edges of the cross-polytope of `ℝ⁴` in the plane of the last two coordinates. -/
def secondSquare : Finset (Finset (Fin 8)) := {{2, 3}, {3, 6}, {6, 7}, {7, 2}}

/-- The edges in the plane of the first two coordinates make up a great circle. -/
theorem iUnion_firstSquare : ⋃ e ∈ firstSquare, (crossPolytope 4).simplex e =
    {x | x.1 2 = 0 ∧ x.1 3 = 0} := by
  ext x
  have h0 := le_total 0 (x.1 0)
  have h1 := le_total 0 (x.1 1)
  simp only [firstSquare, mem_iUnion₂, Finset.mem_insert, Finset.mem_singleton, exists_prop,
    exists_eq_or_imp, exists_eq_left, mem_simplex_crossPolytope_four, mem_ofPred_eq,
    le_antisymm_iff (α := ℝ)]
  simp
  tauto

/-- The edges in the plane of the last two coordinates make up the complementary great circle. -/
theorem iUnion_secondSquare : ⋃ e ∈ secondSquare, (crossPolytope 4).simplex e =
    {x | x.1 0 = 0 ∧ x.1 1 = 0} := by
  ext x
  have h2 := le_total 0 (x.1 2)
  have h3 := le_total 0 (x.1 3)
  simp only [secondSquare, mem_iUnion₂, Finset.mem_insert, Finset.mem_singleton, exists_prop,
    exists_eq_or_imp, exists_eq_left, mem_simplex_crossPolytope_four, mem_ofPred_eq,
    le_antisymm_iff (α := ℝ)]
  simp
  tauto

/-- The sides of the two squares are edges of the cross-polytope. -/
theorem isEdge_squares :
    ∀ e ∈ firstSquare ∪ secondSquare, e ∈ (crossPolytope 4).faces ∧ e.card = 2 := by
  show ∀ e ∈ firstSquare ∪ secondSquare,
    (e.Nonempty ∧ ∀ i : Fin 4, Fin.castAdd 4 i ∈ e → Fin.natAdd 4 i ∉ e) ∧ e.card = 2
  decide +kernel

/-- Two sides of the first square meet at each of its vertices. -/
theorem card_firstSquare : ∀ e ∈ firstSquare, ∀ v ∈ e, {e' ∈ firstSquare | v ∈ e'}.card = 2 := by
  decide +kernel

/-- Two sides of the squares meet at each vertex of the cross-polytope. -/
theorem card_squares : ∀ v : Fin 8, {e ∈ firstSquare ∪ secondSquare | v ∈ e}.card = 2 := by
  decide +kernel

/-- The two great circles make up the Hopf link. -/
theorem iUnion_squares : ⋃ e ∈ firstSquare ∪ secondSquare, (crossPolytope 4).simplex e =
    {x | x.1 2 = 0 ∧ x.1 3 = 0 ∨ x.1 0 = 0 ∧ x.1 1 = 0} := by
  have h : ⋃ e ∈ firstSquare ∪ secondSquare, (crossPolytope 4).simplex e =
      (⋃ e ∈ firstSquare, (crossPolytope 4).simplex e) ∪
        ⋃ e ∈ secondSquare, (crossPolytope 4).simplex e :=
    Finset.set_biUnion_union _ _ _
  rw [h, iUnion_firstSquare, iUnion_secondSquare]
  rfl

end ComparisonTheorems.TameLink
