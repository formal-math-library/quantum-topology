/-
Tests for convex polyhedra.
-/
import Canon.Analysis.Convex.Polyhedron
import Canon.Geometry.Manifold.GeometricStructure.Pseudogroup
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for `IsConvexPolyhedron`

* The whole space, the interval, the square, the unbounded slab and the empty set are examples, and
  so is a triangle, given as the convex hull of its corners: bounded ones are the polytopes.
* A polyhedron is convex, and closed in finite dimension; two points and an open interval are
  none, and neither is the closed convex region above a parabola, which needs infinitely many
  half-spaces.
* The polyhedra are the sets on which finitely many affine functions are nonnegative.
-/

namespace IsConvexPolyhedronSanity

open Set

/-- Example.  The whole space. -/
theorem isConvexPolyhedron_univ : IsConvexPolyhedron (univ : Set (ℝ × ℝ)) :=
  ⟨∅, by simp⟩

/-- Example.  The closed interval from `1` to `2`, which does not contain the origin. -/
theorem isConvexPolyhedron_Icc : IsConvexPolyhedron (Icc (1 : ℝ) 2) := by
  classical
  refine ⟨{(-LinearMap.id, -1), (LinearMap.id, 2)}, ?_⟩
  ext x
  simp

/-- Example.  The square. -/
theorem isConvexPolyhedron_square :
    IsConvexPolyhedron (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  classical
  refine ⟨{(-LinearMap.fst ℝ ℝ ℝ, 1), (LinearMap.fst ℝ ℝ ℝ, 1), (-LinearMap.snd ℝ ℝ ℝ, 1),
    (LinearMap.snd ℝ ℝ ℝ, 1)}, ?_⟩
  ext x
  simp [Prod.le_def, neg_le, and_assoc, and_left_comm]

/-- Example.  An unbounded one: the slab `|x| ≤ 1` in the plane. -/
theorem isConvexPolyhedron_slab : IsConvexPolyhedron {x : ℝ × ℝ | |x.1| ≤ 1} := by
  classical
  refine ⟨{(-LinearMap.fst ℝ ℝ ℝ, 1), (LinearMap.fst ℝ ℝ ℝ, 1)}, ?_⟩
  ext x
  simp [abs_le, neg_le]

/-- Example.  The empty set. -/
theorem isConvexPolyhedron_empty : IsConvexPolyhedron (∅ : Set ℝ) :=
  ⟨{(0, -1)}, by ext; simp⟩

/-- Example.  A triangle: the convex hull of three points is a bounded one, a polytope. -/
theorem isConvexPolyhedron_triangle :
    IsConvexPolyhedron (convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ))) ∧
      Bornology.IsBounded (convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ))) := by
  classical
  refine ⟨⟨{(-LinearMap.fst ℝ ℝ ℝ, 0), (-LinearMap.snd ℝ ℝ ℝ, 0),
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ, 1)}, subset_antisymm ?_ fun x hx => ?_⟩,
    isBounded_convexHull.2 (Set.toFinite _).isBounded⟩
  · refine convexHull_min ?_ fun x hx y hy a b ha hb hab q hq => ?_
    · simp [insert_subset_iff]
    calc q.1 (a • x + b • y) = a * q.1 x + b * q.1 y := by simp
      _ ≤ a * q.2 + b * q.2 := by
          gcongr
          exacts [hx q hq, hy q hq]
      _ = q.2 := by rw [← add_mul, hab, one_mul]
  · simp at hx
    obtain ⟨h1, h2, h3⟩ := hx
    have := (convex_convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set (ℝ × ℝ))).sum_mem
      (t := (Finset.univ : Finset (Fin 3))) (w := ![1 - x.1 - x.2, x.1, x.2])
      (z := ![(0, 0), (1, 0), (0, 1)])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    simpa [Fin.sum_univ_three] using this

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Property.  A polyhedron is convex. -/
theorem convex_of_isConvexPolyhedron {s : Set E} (h : IsConvexPolyhedron s) : Convex ℝ s := by
  obtain ⟨F, rfl⟩ := h
  intro x hx y hy a b ha hb hab q hq
  calc q.1 (a • x + b • y) = a * q.1 x + b * q.1 y := by simp
    _ ≤ a * q.2 + b * q.2 := by
        gcongr
        exacts [hx q hq, hy q hq]
    _ = q.2 := by rw [← add_mul, hab, one_mul]

/-- Property.  In finite dimension a polyhedron is closed. -/
theorem isClosed_of_isConvexPolyhedron {s : Set (ℝ × ℝ)} (h : IsConvexPolyhedron s) :
    IsClosed s := by
  obtain ⟨F, rfl⟩ := h
  simp only [ofPred_forall]
  exact isClosed_biInter fun q _ =>
    isClosed_le q.1.continuous_of_finiteDimensional continuous_const

/-- Non-example.  Two points. -/
theorem not_isConvexPolyhedron_pair : ¬ IsConvexPolyhedron ({0, 2} : Set ℝ) := fun h => by
  have := convex_of_isConvexPolyhedron h (by simp : (0 : ℝ) ∈ ({0, 2} : Set ℝ))
    (by simp : (2 : ℝ) ∈ ({0, 2} : Set ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at this

/-- Non-example.  An open interval. -/
theorem not_isConvexPolyhedron_Ioo : ¬ IsConvexPolyhedron (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
  fun h => by
  have h1 := (isClosed_of_isConvexPolyhedron h).closure_eq
  rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ] at h1
  have : ((0 : ℝ), (0 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    rw [← h1]; simp
  simp at this

/-- Non-example.  The region above a parabola, closed and convex. -/
theorem not_isConvexPolyhedron_parabola :
    ¬ IsConvexPolyhedron {x : ℝ × ℝ | x.1 ^ 2 ≤ x.2} := by
  rintro ⟨F, hF⟩
  have hmem : ∀ x : ℝ, ∀ q ∈ F, x * q.1 (1, 0) + x ^ 2 * q.1 (0, 1) ≤ q.2 := fun x q hq => by
    have := hF.le (show (x, x ^ 2) ∈ {x : ℝ × ℝ | x.1 ^ 2 ≤ x.2} from le_refl (x ^ 2)) q hq
    rwa [show ((x, x ^ 2) : ℝ × ℝ) = x • (1, 0) + x ^ 2 • (0, 1) by simp, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul] at this
  have hout : ∀ n : ℕ, ∃ q ∈ F,
      q.2 < 3 * (n : ℝ) * q.1 (1, 0) + ((3 * (n : ℝ)) ^ 2 - 1) * q.1 (0, 1) := fun n => by
    by_contra h
    push Not at h
    have : ((3 * (n : ℝ), (3 * (n : ℝ)) ^ 2 - 1) : ℝ × ℝ) ∈ {x : ℝ × ℝ | x.1 ^ 2 ≤ x.2} := by
      refine hF.ge fun q hq => ?_
      rw [show ((3 * (n : ℝ), (3 * (n : ℝ)) ^ 2 - 1) : ℝ × ℝ) =
        (3 * (n : ℝ)) • (1, 0) + ((3 * (n : ℝ)) ^ 2 - 1) • (0, 1) by simp, map_add, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul]
      exact h q hq
    simp only [mem_ofPred_eq] at this
    linarith
  choose f hfF hf using hout
  obtain ⟨m, -, n, -, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (F.card + 1)) (t := F) (by simp) (f := f) fun n _ => hfF n
  have hm := hf m
  have hn := hf n
  rw [← he] at hn
  have hmid := hmem ((3 * (m : ℝ) + 3 * (n : ℝ)) / 2) _ (hfF m)
  have hneg : (f m).1 (0, 1) < 0 := by
    have := hmem (3 * (m : ℝ)) _ (hfF m)
    nlinarith
  have hd : (1 : ℝ) ≤ ((m : ℝ) - n) ^ 2 := by
    have hz : (1 : ℤ) ≤ ((m : ℤ) - n) ^ 2 := by
      have : (m : ℤ) - n ≠ 0 := by omega
      nlinarith [Int.one_le_abs this, sq_abs ((m : ℤ) - n)]
    exact_mod_cast hz
  nlinarith [mul_le_mul_of_nonpos_left hd hneg.le]

/-- Property.  The polyhedra are the sets on which finitely many affine functions are
nonnegative. -/
theorem isConvexPolyhedron_iff_affinePolyhedron {s : Set E} :
    IsConvexPolyhedron s ↔ ∃ t : Finset (E →ᵃ[ℝ] ℝ), s = affinePolyhedron t := by
  classical
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F.image fun q => AffineMap.const ℝ E q.2 - q.1.toAffineMap, ?_⟩
    ext x
    simp only [mem_ofPred_eq, mem_affinePolyhedron, Finset.forall_mem_image, AffineMap.coe_sub,
      Pi.sub_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap, sub_nonneg]
  · rintro ⟨t, rfl⟩
    refine ⟨t.image fun φ => (-φ.linear, φ 0), ?_⟩
    ext x
    have hx : ∀ φ : E →ᵃ[ℝ] ℝ, φ x = φ.linear x + φ 0 := fun φ => congrFun φ.decomp x
    simp only [mem_ofPred_eq, mem_affinePolyhedron, Finset.forall_mem_image, LinearMap.neg_apply,
      neg_le_iff_add_nonneg', hx]

end IsConvexPolyhedronSanity
