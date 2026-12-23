/-
Tests for polygonal knots and links.
-/
import Canon.Knot.Polygonal
import Canon.Surface.Curve
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Knot.ClosedPolygon
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Tests for `Knot.IsPolygonal` and `Knot.IsPolygonalLink`

Examples (triangles in any real vector space; a concrete triangle, a lattice square, every closed
self-avoiding walk on the integer lattice and a hexagon that lies in no plane), non-examples (the
empty set, a point, a straight segment, a round circle, any subset of a round sphere, polygons
with infinitely many edges inscribed in a sphere, two polygons with one common point), the points
of the closed polygonal path, and properties: a polygonal knot is the union of the edges of a
polygon with at least three vertices, it is the image of a piecewise affine simple closed curve,
it is a simple closed curve, compact and connected, it meets a round sphere in finitely many
points, and injective affine maps carry polygonal knots to polygonal knots.  For links: the cases
of no component and of one component, lists of vertices, disjoint unions, affine maps, and the
number of components.
-/

namespace Knot.PolygonalSanity

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The closed polygonal path -/

/-- Value. The edge `i` of the closed polygonal path starts at the vertex `v i`. -/
theorem polygonPath_start {n : ℕ} (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    polygonPath v (i, 0) = v i := by
  simp [polygonPath]

/-- Property. The points of the closed polygonal path through `v 0, …, v n`, with every edge run
through in `0 ≤ s < 1`, form the union of the closed edges from `v i` to `v (i + 1)`. -/
theorem image_polygonPath {n : ℕ} (v : Fin (n + 1) → E) :
    polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1) = ⋃ i, segment ℝ (v i) (v (i + 1)) :=
  closedPolygon_image v (polygonPath v) fun _ _ => rfl

/-! ### Polygonal knots: examples -/

/-- Example. The boundary of a nondegenerate triangle, in any real vector space, is a polygonal
knot. -/
theorem isPolygonal_triangle {a b c : E} (h : AffineIndependent ℝ ![a, b, c]) :
    IsPolygonal (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) :=
  ⟨2, ![a, b, c], closedPolygon_triangle_injOn a b c h (polygonPath ![a, b, c]) fun _ _ => rfl,
    closedPolygon_triangle_image a b c (polygonPath ![a, b, c]) fun _ _ => rfl⟩

/-- Example. The triangle of Euclidean `3`-space with vertices `(1, 0, 0)`, `(0, 1, 0)` and
`(0, 0, 1)` is a polygonal knot. -/
theorem isPolygonal_standard_triangle :
    IsPolygonal (segment ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] ∪
      segment ℝ (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, 1] ∪
      segment ℝ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0]) := by
  refine isPolygonal_triangle ((affineIndependent_triangle_iff _ _ _).2 ?_)
  intro x y hxy
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hxy
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hxy
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- Example. The unit square with the vertices `(0, 0, 0)`, `(1, 0, 0)`, `(1, 1, 0)`, `(0, 1, 0)`
of the integer lattice of Euclidean `3`-space, a closed lattice walk with four steps that visits
no point twice, is a polygonal knot. -/
theorem isPolygonal_unit_square :
    IsPolygonal (segment ℝ (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0] ∪
      segment ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[1, 1, 0] ∪
      segment ℝ (!₂[1, 1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] ∪
      segment ℝ (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, 0]) := by
  refine ⟨3, ![!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0]], ?_, ?_⟩
  · refine closedPolygon_injOn_of_forall_ne _ _ (fun _ _ => rfl) ?_ ?_
    · intro i h
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      fin_cases i <;> simp at h0 h1
    · intro i j hij s hs t ht h
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      obtain ⟨hs0, hs1⟩ := hs
      obtain ⟨ht0, ht1⟩ := ht
      fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | (simp [AffineMap.lineMap_apply] at h0 h1; done)
        | (simp [AffineMap.lineMap_apply] at h0 h1; linarith)
  · rw [image_polygonPath]
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl hi))
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro (((h | h) | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩

/-- Integers whose squares add up to `1` all vanish but one, which is `1` or `-1`. -/
theorem exists_unit_step_of_sum_sq_eq_one {ι : Type*} [Fintype ι] (d : ι → ℤ)
    (h : ∑ k, d k ^ 2 = 1) : ∃ κ, (d κ = 1 ∨ d κ = -1) ∧ ∀ k, k ≠ κ → d k = 0 := by
  classical
  have hex : ∃ κ, d κ ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    simp [hne] at h
  obtain ⟨κ, hκ⟩ := hex
  have hsplit := Finset.add_sum_erase Finset.univ (fun k => d k ^ 2) (Finset.mem_univ κ)
  rw [h] at hsplit
  have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase κ, d k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hκ1 : 1 ≤ d κ ^ 2 := by
    have : 0 < d κ ^ 2 := by positivity
    omega
  have hκ2 : d κ ^ 2 = 1 := by omega
  have hrest0 : ∑ k ∈ Finset.univ.erase κ, d k ^ 2 = 0 := by omega
  refine ⟨κ, sq_eq_one_iff.1 hκ2, fun k hk => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (d k)).1 hrest0 k
    (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
  exact (pow_eq_zero_iff two_ne_zero).1 this

/-- An integer `m` that lies, as a real number, strictly between `a - 1` and `a + 1` for an
integer `a` is equal to `a`. -/
theorem int_eq_of_lt_of_lt {m a : ℤ} {x : ℝ} (h : (m : ℝ) = x) (h1 : (a : ℝ) - 1 < x)
    (h2 : x < a + 1) : m = a := by
  have h3 : (m : ℝ) < (a + 1 : ℤ) := by push_cast; linarith
  have h4 : ((a - 1 : ℤ) : ℝ) < m := by push_cast; linarith
  have h5 : m < a + 1 := by exact_mod_cast h3
  have h6 : a - 1 < m := by exact_mod_cast h4
  omega

/-- A closed walk on the integer lattice with steps of length `1` that visits no lattice point
twice and has at least three steps passes through no point twice: the closed polygonal path
through its points is injective. -/
theorem closedPolygon_lattice_injOn {ι : Type*} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    (w : Fin (n + 1) → ι → ℤ) (hw : Function.Injective w)
    (hstep : ∀ i, ∑ k, (w (i + 1) k - w i k) ^ 2 = 1)
    (v : Fin (n + 1) → EuclideanSpace ℝ ι) (hv : ∀ i k, v i k = w i k)
    (P : Fin (n + 1) × ℝ → EuclideanSpace ℝ ι)
    (hP : ∀ i s, P (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s) :
    InjOn P (univ ×ˢ Ico (0 : ℝ) 1) := by
  classical
  choose κ hκ hrest using fun i =>
    exists_unit_step_of_sum_sq_eq_one (fun k => w (i + 1) k - w i k) (hstep i)
  have hcoord : ∀ i s k, (AffineMap.lineMap (v i) (v (i + 1)) s : EuclideanSpace ℝ ι) k =
      w i k + s * ((w (i + 1) k - w i k : ℤ) : ℝ) := by
    intro i s k
    rw [AffineMap.lineMap_apply_module]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv, Int.cast_sub]
    ring
  refine closedPolygon_injOn_of_forall_ne v P hP ?_ ?_
  · intro i h
    have h1 := congrArg (fun p : EuclideanSpace ℝ ι => p (κ i)) h
    simp only [hv] at h1
    have h2 : w i (κ i) = w (i + 1) (κ i) := by exact_mod_cast h1
    rcases hκ i with h3 | h3 <;> omega
  · intro i j hij s hs t ht h
    have hc : ∀ k, (w i k : ℝ) + s * ((w (i + 1) k - w i k : ℤ) : ℝ) =
        w j k + t * ((w (j + 1) k - w j k : ℤ) : ℝ) := by
      intro k
      have := congrArg (fun p : EuclideanSpace ℝ ι => p k) h
      simpa only [hcoord] using this
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨ht0, ht1⟩ := ht
    by_cases hab : κ i = κ j
    · -- the two edges have the same direction
      have hoff : ∀ k, k ≠ κ j → w i k = w j k := by
        intro k hk
        have h1 := hc k
        rw [hrest i k (hab ▸ hk), hrest j k hk] at h1
        simpa using h1
      have hon := hc (κ j)
      have hκi := hκ i
      rw [hab] at hκi
      have hcl : w j (κ j) = w i (κ j) ∨
          (w j (κ j) = w (i + 1) (κ j) ∧ w i (κ j) = w (j + 1) (κ j)) := by
        rcases hκi with h1 | h1 <;> rcases hκ j with h2 | h2 <;> rw [h1, h2] at hon <;>
          push_cast at hon
        · left
          have := int_eq_of_lt_of_lt (m := w j (κ j) - w i (κ j)) (a := 0) (x := s - t)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          omega
        · by_cases hst : s + t < 1
          · left
            have := int_eq_of_lt_of_lt (m := w j (κ j) - w i (κ j)) (a := 0) (x := s + t)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            omega
          · right
            have := int_eq_of_lt_of_lt (m := w j (κ j) - w i (κ j)) (a := 1) (x := s + t)
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            omega
        · by_cases hst : s + t < 1
          · left
            have := int_eq_of_lt_of_lt (m := w j (κ j) - w i (κ j)) (a := 0) (x := -(s + t))
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            omega
          · right
            have := int_eq_of_lt_of_lt (m := w j (κ j) - w i (κ j)) (a := -1) (x := -(s + t))
              (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            omega
        · left
          have := int_eq_of_lt_of_lt (m := w j (κ j) - w i (κ j)) (a := 0) (x := t - s)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          omega
      rcases hcl with h1 | ⟨h1, h2⟩
      · refine hij.ne (hw (funext fun k => ?_))
        by_cases hk : k = κ j
        · rw [hk, h1]
        · exact hoff k hk
      · have hj : j = i + 1 := by
          refine hw (funext fun k => ?_)
          by_cases hk : k = κ j
          · rw [hk, h1]
          · have := hrest i k (hab ▸ hk)
            have := hoff k hk
            omega
        have hi : i = j + 1 := by
          refine hw (funext fun k => ?_)
          by_cases hk : k = κ j
          · rw [hk, h2]
          · have := hrest j k hk
            have := hoff k hk
            omega
        rw [hj, add_assoc, left_eq_add] at hi
        have h3 := congrArg Fin.val hi
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 1)] at h3
        simp only [Nat.reduceAdd, Fin.val_zero] at h3
        rw [Nat.mod_eq_of_lt (by omega : 2 < n + 1)] at h3
        omega
    · -- the two edges have different directions: both parameters vanish
      have h1 := hc (κ i)
      rw [hrest j (κ i) hab, Int.cast_zero, mul_zero, add_zero] at h1
      have h2 := hc (κ j)
      rw [hrest i (κ j) (Ne.symm hab), Int.cast_zero, mul_zero, add_zero] at h2
      have hs' : s = 0 := by
        rcases hκ i with h3 | h3 <;> rw [h3] at h1 <;> push_cast at h1
        · have := int_eq_of_lt_of_lt (m := w j (κ i) - w i (κ i)) (a := 0) (x := s)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          have h4 : w j (κ i) = w i (κ i) := by omega
          rw [h4] at h1
          linarith
        · have := int_eq_of_lt_of_lt (m := w j (κ i) - w i (κ i)) (a := 0) (x := -s)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          have h4 : w j (κ i) = w i (κ i) := by omega
          rw [h4] at h1
          linarith
      have ht' : t = 0 := by
        rcases hκ j with h3 | h3 <;> rw [h3] at h2 <;> push_cast at h2
        · have := int_eq_of_lt_of_lt (m := w i (κ j) - w j (κ j)) (a := 0) (x := t)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          have h4 : w i (κ j) = w j (κ j) := by omega
          rw [h4] at h2
          linarith
        · have := int_eq_of_lt_of_lt (m := w i (κ j) - w j (κ j)) (a := 0) (x := -t)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          have h4 : w i (κ j) = w j (κ j) := by omega
          rw [h4] at h2
          linarith
      refine hij.ne (hw (funext fun k => ?_))
      have h3 := hc k
      rw [hs', ht', zero_mul, zero_mul, add_zero, add_zero] at h3
      exact_mod_cast h3

/-- Example. A closed self-avoiding walk on the integer lattice of Euclidean `3`-space is a
polygonal knot: if the lattice points `w 0, …, w n`, at least three of them, are pairwise distinct
and every one lies at distance `1` from the next one, the last one from the first one, then the
union of the edges between consecutive points is a polygonal knot. -/
theorem isPolygonal_lattice_polygon {n : ℕ} (hn : 2 ≤ n) (w : Fin (n + 1) → Fin 3 → ℤ)
    (hw : Function.Injective w)
    (hstep : ∀ i, dist (!₂[(w i 0 : ℝ), w i 1, w i 2] : EuclideanSpace ℝ (Fin 3))
      !₂[(w (i + 1) 0 : ℝ), w (i + 1) 1, w (i + 1) 2] = 1) :
    IsPolygonal (⋃ i, segment ℝ (!₂[(w i 0 : ℝ), w i 1, w i 2] : EuclideanSpace ℝ (Fin 3))
      !₂[(w (i + 1) 0 : ℝ), w (i + 1) 1, w (i + 1) 2]) := by
  have hv : ∀ i k, (!₂[(w i 0 : ℝ), w i 1, w i 2] : EuclideanSpace ℝ (Fin 3)) k = w i k := by
    intro i k
    fin_cases k <;> rfl
  have hstep' : ∀ i, ∑ k, (w (i + 1) k - w i k) ^ 2 = 1 := by
    intro i
    have h1 := hstep i
    rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one] at h1
    simp only [Real.dist_eq, sq_abs] at h1
    rw [Fin.sum_univ_three] at h1
    have h3 : ((w i 0 : ℝ) - w (i + 1) 0) ^ 2 + ((w i 1 : ℝ) - w (i + 1) 1) ^ 2 +
        ((w i 2 : ℝ) - w (i + 1) 2) ^ 2 = 1 := h1
    rw [Fin.sum_univ_three]
    have h2 : (((w (i + 1) 0 - w i 0) ^ 2 + (w (i + 1) 1 - w i 1) ^ 2 +
        (w (i + 1) 2 - w i 2) ^ 2 : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    exact_mod_cast h2
  exact ⟨n, fun i => !₂[(w i 0 : ℝ), w i 1, w i 2],
    closedPolygon_lattice_injOn hn w hw hstep' _ hv _ fun _ _ => rfl, image_polygonPath _⟩

/-- Example. The closed hexagon of Euclidean `3`-space through the six points `(-1, 1, 0)`,
`(0, 0, 1)`, `(1, 0, -1)`, `(0, 1, 0)`, `(0, -1, 1)` and `(1, 0, 0)`, in this order, is a
polygonal knot, and its vertices do not lie in a plane.  The points are those of a drawing of the
trefoil with six straight edges. -/
theorem isPolygonal_hexagon (v : Fin 6 → EuclideanSpace ℝ (Fin 3))
    (hv : v = ![!₂[-1, 1, 0], !₂[0, 0, 1], !₂[1, 0, -1], !₂[0, 1, 0], !₂[0, -1, 1], !₂[1, 0, 0]]) :
    IsPolygonal (⋃ i, segment ℝ (v i) (v (i + 1))) ∧ ¬ Coplanar ℝ (Set.range v) := by
  subst hv
  refine ⟨⟨5, stickTrefoil, closedPolygon_stickTrefoil_injOn _ fun _ _ => rfl,
    image_polygonPath stickTrefoil⟩, fun h => ?_⟩
  have hW : vectorSpan ℝ (Set.range stickTrefoil) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h30 := vsub_mem_vectorSpan ℝ (mem_range_self (f := stickTrefoil) 3) (mem_range_self 0)
    have h53 := vsub_mem_vectorSpan ℝ (mem_range_self (f := stickTrefoil) 5) (mem_range_self 3)
    have h13 := vsub_mem_vectorSpan ℝ (mem_range_self (f := stickTrefoil) 1) (mem_range_self 3)
    have hx : x = (x 0 + x 1 + x 2) • (stickTrefoil 3 -ᵥ stickTrefoil 0) -
        (x 1 + x 2) • (stickTrefoil 5 -ᵥ stickTrefoil 3) +
        x 2 • (stickTrefoil 1 -ᵥ stickTrefoil 3) := by
      ext k
      fin_cases k <;> simp [stickTrefoil]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ h30)
      (Submodule.smul_mem _ _ h53)) (Submodule.smul_mem _ _ h13)
  have h2 := coplanar_iff_finrank_le_two.1 h
  have h3 : vectorSpan ℝ (Set.range ![(!₂[-1, 1, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 0, 1],
      !₂[1, 0, -1], !₂[0, 1, 0], !₂[0, -1, 1], !₂[1, 0, 0]]) = ⊤ := hW
  rw [h3, finrank_top, finrank_euclideanSpace_fin] at h2
  omega

/-! ### Polygonal knots: properties -/

/-- Property. A polygonal knot is the union of the edges of a closed polygon that has at least
three vertices and whose consecutive vertices are distinct. -/
theorem exists_vertices_of_isPolygonal {K : Set E} (h : IsPolygonal K) :
    ∃ (n : ℕ) (v : Fin (n + 1) → E), 2 ≤ n ∧ (∀ i, v i ≠ v (i + 1)) ∧
      K = ⋃ i, segment ℝ (v i) (v (i + 1)) := by
  obtain ⟨n, v, hinj, rfl⟩ := h
  exact ⟨n, v, closedPolygon_two_le v (polygonPath v) (fun _ _ => rfl) hinj,
    closedPolygon_vertex_ne v (polygonPath v) (fun _ _ => rfl) hinj, image_polygonPath v⟩

/-- Property. A subset is a polygonal knot exactly when it is the set of points of a closed
curve `γ` that is affine on each piece of a subdivision `t 0 < t 1 < … < t (n + 1)` of its
interval of parameters and injective but for its two end points, where it takes the same
value. -/
theorem isPolygonal_iff_exists_piecewise_affine {K : Set E} :
    IsPolygonal K ↔ ∃ (n : ℕ) (t : Fin (n + 2) → ℝ) (γ : ℝ → E), StrictMono t ∧
      γ (t 0) = γ (t (Fin.last (n + 1))) ∧ InjOn γ (Ico (t 0) (t (Fin.last (n + 1)))) ∧
      (∀ i : Fin (n + 1), ∀ s ∈ Icc (0 : ℝ) 1,
        γ (AffineMap.lineMap (t i.castSucc) (t i.succ) s) =
          AffineMap.lineMap (γ (t i.castSucc)) (γ (t i.succ)) s) ∧
      γ '' Icc (t 0) (t (Fin.last (n + 1))) = K := by
  constructor
  · rintro ⟨n, v, hinj, rfl⟩
    obtain ⟨t, γ, h⟩ :=
      exists_piecewise_affine_of_closedPolygon v (polygonPath v) (fun _ _ => rfl) hinj
    exact ⟨n, t, γ, h⟩
  · rintro ⟨n, t, γ, ht, hclosed, hinj, haff, rfl⟩
    obtain ⟨h1, h2⟩ := closedPolygon_of_piecewise_affine t ht γ hclosed hinj haff
      (polygonPath fun i : Fin (n + 1) => γ (t i.castSucc)) fun _ _ => rfl
    exact ⟨n, _, h1, h2⟩

/-- Property. An injective affine map carries polygonal knots to polygonal knots. -/
theorem isPolygonal_image_affineMap {F : Type*} [AddCommGroup F] [Module ℝ F] {K : Set E}
    (h : IsPolygonal K) (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) : IsPolygonal (f '' K) := by
  obtain ⟨n, v, hinj, rfl⟩ := h
  have hcomp : ∀ p, polygonPath (fun i => f (v i)) p = f (polygonPath v p) :=
    closedPolygon_affineMap_apply f v (polygonPath v) (fun _ _ => rfl) _ fun _ _ => rfl
  refine ⟨n, fun i => f (v i), ?_, ?_⟩
  · intro p hp q hq hpq
    rw [hcomp, hcomp] at hpq
    exact hinj hp hq (hf hpq)
  · rw [image_image]
    exact image_congr fun p _ => hcomp p

/-- Property. A translate of a polygonal knot is a polygonal knot. -/
theorem isPolygonal_translate {K : Set E} (h : IsPolygonal K) (w : E) :
    IsPolygonal ((fun x => w + x) '' K) := by
  have h1 := isPolygonal_image_affineMap h (AffineEquiv.constVAdd ℝ E w).toAffineMap
    (AffineEquiv.constVAdd ℝ E w).injective
  exact h1

/-- Property. Scaling by a nonzero factor carries polygonal knots to polygonal knots. -/
theorem isPolygonal_smul_set {K : Set E} (h : IsPolygonal K) {c : ℝ} (hc : c ≠ 0) :
    IsPolygonal ((fun x => c • x) '' K) := by
  have h1 := isPolygonal_image_affineMap h (c • LinearMap.id : E →ₗ[ℝ] E).toAffineMap
    (fun x y hxy => smul_right_injective E hc (by simpa using hxy))
  exact h1

/-- Property. An invertible affine map carries polygonal knots, and only them, to polygonal
knots. -/
theorem isPolygonal_image_affineEquiv_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (K : Set E) : IsPolygonal (e '' K) ↔ IsPolygonal K := by
  constructor
  · intro h
    have h1 := isPolygonal_image_affineMap h e.symm.toAffineMap e.symm.injective
    rwa [image_image, show (fun x => e.symm.toAffineMap (e x)) = id from
      funext fun x => e.symm_apply_apply x, image_id] at h1
  · intro h
    exact isPolygonal_image_affineMap h e.toAffineMap e.injective

section Topology

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]

/-- Property. A polygonal knot in a Hausdorff topological vector space is a simple closed curve:
the image of a topological embedding of the circle. -/
theorem isSimpleClosedCurve_of_isPolygonal {K : Set E} (h : IsPolygonal K) :
    Surface.IsSimpleClosedCurve K := by
  obtain ⟨n, v, hinj, rfl⟩ := h
  exact closedPolygon_exists_circle_embedding v (polygonPath v) (fun _ _ => rfl) hinj

/-- Property. A polygonal knot is compact. -/
theorem isCompact_of_isPolygonal {K : Set E} (h : IsPolygonal K) : IsCompact K := by
  obtain ⟨γ, hγ, rfl⟩ := isSimpleClosedCurve_of_isPolygonal h
  exact isCompact_range hγ.continuous

/-- Property. A polygonal knot is connected. -/
theorem isConnected_of_isPolygonal {K : Set E} (h : IsPolygonal K) : IsConnected K := by
  obtain ⟨γ, hγ, rfl⟩ := isSimpleClosedCurve_of_isPolygonal h
  exact isConnected_range hγ.continuous

/-- Non-example. A straight segment, and in particular a single point, is not a polygonal
knot. -/
theorem not_isPolygonal_segment (a b : E) : ¬ IsPolygonal (segment ℝ a b) := by
  rintro ⟨n, v, hinj, h⟩
  exact closedPolygon_image_ne_segment v (polygonPath v) (fun _ _ => rfl) hinj a b h

/-- Non-example. A single point is not a polygonal knot. -/
theorem not_isPolygonal_singleton (a : E) : ¬ IsPolygonal ({a} : Set E) := by
  rw [← segment_same ℝ a]
  exact not_isPolygonal_segment a a

/-- Property. A polygonal knot has infinitely many points. -/
theorem infinite_of_isPolygonal {K : Set E} (h : IsPolygonal K) : K.Infinite :=
  (isSimpleClosedCurve_of_isPolygonal h).infinite

/-- Property. A polygonal knot stays connected when one of its points is removed, and falls into
two pieces when two points are removed. -/
theorem isConnected_diff_singleton_of_isPolygonal {K : Set E} (h : IsPolygonal K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    IsConnected (K \ {x}) ∧ ¬ IsPreconnected (K \ {x, y}) :=
  ⟨(isSimpleClosedCurve_of_isPolygonal h).isConnected_diff_singleton hx,
    (isSimpleClosedCurve_of_isPolygonal h).not_isPreconnected_diff_pair hx hy hxy⟩

/-- Non-example. Two polygonal knots that meet in exactly one point, such as two triangles with
one common vertex, do not form a polygonal knot. -/
theorem not_isPolygonal_union_of_inter_eq_singleton {K₁ K₂ : Set E} (h₁ : IsPolygonal K₁)
    (h₂ : IsPolygonal K₂) {x : E} (hx : K₁ ∩ K₂ = {x}) : ¬ IsPolygonal (K₁ ∪ K₂) := by
  intro h
  have hxmem : x ∈ K₁ ∩ K₂ := hx ▸ mem_singleton x
  have hconn := ((isSimpleClosedCurve_of_isPolygonal h).isConnected_diff_singleton
    (Or.inl hxmem.1 : x ∈ K₁ ∪ K₂)).isPreconnected
  obtain ⟨y₁, hy₁, hy₁x⟩ := ((infinite_of_isPolygonal h₁).sdiff (finite_singleton x)).nonempty
  obtain ⟨y₂, hy₂, hy₂x⟩ := ((infinite_of_isPolygonal h₂).sdiff (finite_singleton x)).nonempty
  obtain ⟨z, ⟨-, hzx⟩, hz⟩ := isPreconnected_closed_iff.1 hconn K₁ K₂
    (isCompact_of_isPolygonal h₁).isClosed (isCompact_of_isPolygonal h₂).isClosed
    sdiff_subset ⟨y₁, ⟨Or.inl hy₁, hy₁x⟩, hy₁⟩ ⟨y₂, ⟨Or.inr hy₂, hy₂x⟩, hy₂⟩
  rw [hx] at hz
  exact hzx hz

end Topology

/-- Non-example. No subset of the real line is a polygonal knot: a closed polygon on a line runs
through some point twice. -/
theorem not_isPolygonal_real (K : Set ℝ) : ¬ IsPolygonal K := fun h =>
  Surface.not_isSimpleClosedCurve_real K (isSimpleClosedCurve_of_isPolygonal h)

/-- Non-example. In Euclidean `3`-space the triangle with vertices `(1, 0, 0)`, `(0, 1, 0)`,
`(0, 0, 1)` and the triangle with vertices `(1, 0, 0)`, `(2, 1, 1)`, `(2, 0, 1)` have the single
point `(1, 0, 0)` in common; their union, a figure eight made of six edges, is not a polygonal
knot. -/
theorem not_isPolygonal_two_triangles_common_vertex :
    ¬ IsPolygonal
      ((segment ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] ∪
        segment ℝ (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, 1] ∪
        segment ℝ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0]) ∪
      (segment ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[2, 1, 1] ∪
        segment ℝ (!₂[2, 1, 1] : EuclideanSpace ℝ (Fin 3)) !₂[2, 0, 1] ∪
        segment ℝ (!₂[2, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0])) := by
  have h₂ : IsPolygonal (segment ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[2, 1, 1] ∪
      segment ℝ (!₂[2, 1, 1] : EuclideanSpace ℝ (Fin 3)) !₂[2, 0, 1] ∪
      segment ℝ (!₂[2, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0]) := by
    refine isPolygonal_triangle ((affineIndependent_triangle_iff _ _ _).2 ?_)
    intro x y hxy
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hxy
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hxy
    simp at h0 h1
    constructor <;> linarith
  refine not_isPolygonal_union_of_inter_eq_singleton isPolygonal_standard_triangle h₂
    (x := !₂[1, 0, 0]) ?_
  -- the sum of the coordinates is `1` on the first triangle and larger on the second one,
  -- except at the common vertex
  have hsum : ∀ (a b : EuclideanSpace ℝ (Fin 3)), a 0 + a 1 + a 2 = 1 →
      b 0 + b 1 + b 2 = 1 → ∀ x ∈ segment ℝ a b, x 0 + x 1 + x 2 = 1 := by
    rintro a b ha hb x ⟨s, t, -, -, hst, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination s * ha + t * hb + hst
  have hfar : ∀ (a b : EuclideanSpace ℝ (Fin 3)), 1 < a 0 + a 1 + a 2 →
      1 < b 0 + b 1 + b 2 → ∀ x ∈ segment ℝ a b, x 0 + x 1 + x 2 ≠ 1 := by
    rintro a b ha hb x ⟨s, t, hs, ht, hst, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : 1 < s * (a 0 + a 1 + a 2) + t * (b 0 + b 1 + b 2) := by
      rcases eq_or_lt_of_le hs with h0 | h0
      · have ht1 : t = 1 := by linarith
        rw [← h0, ht1]
        linarith
      · nlinarith
    intro h
    linarith
  have hnear : ∀ (b : EuclideanSpace ℝ (Fin 3)), 1 < b 0 + b 1 + b 2 →
      ∀ x ∈ segment ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) b, x 0 + x 1 + x 2 = 1 →
        x = !₂[1, 0, 0] := by
    rintro b hb x ⟨s, t, hs, ht, hst, rfl⟩ h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    have h1 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 + (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) 1
        + (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by simp
    have ht0 : t = 0 := by
      by_contra hne
      have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
      nlinarith
    have hs1 : s = 1 := by linarith
    rw [ht0, hs1]
    simp
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    have h1 : x 0 + x 1 + x 2 = 1 := by
      rcases hx1 with (hx | hx) | hx
      · exact hsum _ _ (by simp) (by simp) x hx
      · exact hsum _ _ (by simp) (by simp) x hx
      · exact hsum _ _ (by simp) (by simp) x hx
    rcases hx2 with (hx | hx) | hx
    · exact hnear _ (by simp; norm_num) x hx h1
    · exact absurd h1 (hfar _ _ (by simp; norm_num) (by simp) x hx)
    · rw [segment_symm] at hx
      exact hnear _ (by simp) x hx h1
  · intro hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact ⟨Or.inl (Or.inl (left_mem_segment ℝ _ _)), Or.inl (Or.inl (left_mem_segment ℝ _ _))⟩

/-- Non-example. The empty set is not a polygonal knot. -/
theorem not_isPolygonal_empty : ¬ IsPolygonal (∅ : Set E) := by
  rintro ⟨n, v, -, h⟩
  have : polygonPath v (0, 0) ∈ (∅ : Set E) := h ▸ ⟨(0, 0), ⟨mem_univ _, by simp⟩, rfl⟩
  exact this

/-- Non-example. No polygonal knot lies on a round sphere of a strictly convex normed space, such
as a Euclidean space. -/
theorem not_isPolygonal_of_subset_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [StrictConvexSpace ℝ V] {K : Set V} (c : V) (r : ℝ) (hK : K ⊆ Metric.sphere c r) :
    ¬ IsPolygonal K := by
  rintro ⟨n, v, hinj, rfl⟩
  exact closedPolygon_not_subset_sphere v (polygonPath v) (fun _ _ => rfl) hinj c r hK

/-- Non-example. The round unit circle of the horizontal plane of Euclidean `3`-space is not a
polygonal knot. -/
theorem not_isPolygonal_round_circle :
    ¬ IsPolygonal {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  refine not_isPolygonal_of_subset_sphere 0 1 ?_
  rintro x ⟨h1, h2⟩
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, h2]
  linarith

/-- Property. A polygonal knot in a strictly convex normed space, such as a Euclidean space,
meets every round sphere in finitely many points. -/
theorem finite_inter_sphere_of_isPolygonal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [StrictConvexSpace ℝ V] {K : Set V} (h : IsPolygonal K) (c : V) (r : ℝ) :
    (K ∩ Metric.sphere c r).Finite := by
  obtain ⟨n, v, -, rfl⟩ := h
  exact closedPolygon_inter_sphere_finite v (polygonPath v) (fun _ _ => rfl) c r

/-- Non-example. A polygon with infinitely many edges, through distinct points `p 0, p 1, …` of a
round sphere, is not a polygonal knot, whatever set `A` is added in order to close it up. -/
theorem not_isPolygonal_of_infinite_polygon {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [StrictConvexSpace ℝ V] (p : ℕ → V) (hp : Function.Injective p) (c : V) (r : ℝ)
    (hs : ∀ k, p k ∈ Metric.sphere c r) (A : Set V) :
    ¬ IsPolygonal (A ∪ ⋃ k, segment ℝ (p k) (p (k + 1))) := by
  intro h
  refine (infinite_range_of_injective hp).mono ?_ (finite_inter_sphere_of_isPolygonal h c r)
  rintro x ⟨k, rfl⟩
  exact ⟨Or.inr (mem_iUnion.2 ⟨k, left_mem_segment ℝ _ _⟩), hs k⟩

/-- The point `((m² - 1) / (m² + 1), 2 m / (m² + 1), 0)`, with `m = k + 1`, of the unit circle of
the horizontal plane of Euclidean `3`-space.  For `k = 0, 1, 2, …` these points run from
`(0, 1, 0)` towards `(1, 0, 0)`. -/
noncomputable def circlePoint (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(((k : ℝ) + 1) ^ 2 - 1) / (((k : ℝ) + 1) ^ 2 + 1),
    2 * ((k : ℝ) + 1) / (((k : ℝ) + 1) ^ 2 + 1), 0]

/-- Non-example. The closed polygon with infinitely many edges that runs through the points
`circlePoint 0 = (0, 1, 0)`, `circlePoint 1`, `circlePoint 2`, … of the unit circle, reaches their
limit `(1, 0, 0)` and returns to `(0, 1, 0)` along a chord is not a polygonal knot. -/
theorem not_isPolygonal_inscribed_infinite_polygon :
    ¬ IsPolygonal (({!₂[1, 0, 0]} ∪ segment ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0]) ∪
      ⋃ k, segment ℝ (circlePoint k) (circlePoint (k + 1))) := by
  refine not_isPolygonal_of_infinite_polygon circlePoint ?_ 0 1 ?_ _
  · intro k l h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    simp only [circlePoint] at h0
    have hk : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 + 1 := by positivity
    have hl : (0 : ℝ) < ((l : ℝ) + 1) ^ 2 + 1 := by positivity
    have h1 : ((k : ℝ) + 1) ^ 2 = ((l : ℝ) + 1) ^ 2 := by
      have h2 : (((k : ℝ) + 1) ^ 2 - 1) / (((k : ℝ) + 1) ^ 2 + 1) =
          (((l : ℝ) + 1) ^ 2 - 1) / (((l : ℝ) + 1) ^ 2 + 1) := by simpa using h0
      rw [div_eq_div_iff hk.ne' hl.ne'] at h2
      linarith
    have h3 : (k : ℝ) + 1 = (l : ℝ) + 1 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hl0 : (0 : ℝ) ≤ (l : ℝ) + 1 := by positivity
      nlinarith
    exact_mod_cast add_right_cancel h3
  · intro k
    have hk : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 + 1 := by positivity
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [circlePoint, Real.norm_eq_abs, sq_abs]
    simp
    field_simp
    ring

/-! ### Polygonal links -/

/-- Degenerate case. A polygonal link without components is empty, and conversely. -/
theorem isPolygonalLink_zero_iff {L : Set E} : IsPolygonalLink L 0 ↔ L = ∅ := by
  constructor
  · rintro ⟨K, -, -, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- Property. A polygonal link with one component is a polygonal knot, and conversely. -/
theorem isPolygonalLink_one_iff {L : Set E} : IsPolygonalLink L 1 ↔ IsPolygonal L := by
  constructor
  · rintro ⟨K, hK, -, rfl⟩
    have : ⋃ i, K i = K 0 := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by rwa [Subsingleton.elim i 0] at hi, fun hx => ⟨0, hx⟩⟩
    rw [this]
    exact hK 0
  · intro h
    refine ⟨fun _ => L, fun _ => h, ?_, ?_⟩
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · ext x
      simp

/-- Property. A subset is a polygonal link with `k` components exactly when it is the set of
points of `k` closed polygons, given by their lists of vertices, such that no point lies on two of
the polygons or twice on one of them. -/
theorem isPolygonalLink_iff_exists_vertices {L : Set E} {k : ℕ} :
    IsPolygonalLink L k ↔ ∃ (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → E),
      InjOn (fun p : (Σ j : Fin k, Fin (m j + 1)) × ℝ => polygonPath (v p.1.1) (p.1.2, p.2))
        (univ ×ˢ Ico (0 : ℝ) 1) ∧
      (fun p : (Σ j : Fin k, Fin (m j + 1)) × ℝ => polygonPath (v p.1.1) (p.1.2, p.2)) ''
        (univ ×ˢ Ico (0 : ℝ) 1) = L := by
  constructor
  · rintro ⟨K, hK, hd, rfl⟩
    choose m v hinj himg using hK
    refine ⟨m, v, (injOn_sigma_prod_iff (fun j => polygonPath (v j)) _).2 ⟨hinj, ?_⟩, ?_⟩
    · rwa [show (fun j => polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1)) = K from funext himg]
    · rw [image_sigma_prod fun j => polygonPath (v j)]
      exact iUnion_congr himg
  · rintro ⟨m, v, hinj, rfl⟩
    obtain ⟨h1, h2⟩ := (injOn_sigma_prod_iff (fun j => polygonPath (v j)) _).1 hinj
    exact ⟨fun j => polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1), fun j => ⟨m j, v j, h1 j, rfl⟩,
      h2, image_sigma_prod (fun j => polygonPath (v j)) _⟩

/-- Property. Two disjoint polygonal knots form a polygonal link with two components. -/
theorem isPolygonalLink_two_of_disjoint {K₁ K₂ : Set E} (h₁ : IsPolygonal K₁)
    (h₂ : IsPolygonal K₂) (h : Disjoint K₁ K₂) : IsPolygonalLink (K₁ ∪ K₂) 2 := by
  refine ⟨![K₁, K₂], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · exact h.symm
    · exact absurd rfl hij
  · ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (hx | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
    · rintro ⟨i, hx⟩
      fin_cases i
      · exact Or.inl hx
      · exact Or.inr hx

/-- Property. An injective affine map carries a polygonal link with `n` components to a polygonal
link with `n` components. -/
theorem isPolygonalLink_image_affineMap {F : Type*} [AddCommGroup F] [Module ℝ F] {L : Set E}
    {n : ℕ} (h : IsPolygonalLink L n) (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) :
    IsPolygonalLink (f '' L) n := by
  obtain ⟨K, hK, hd, rfl⟩ := h
  refine ⟨fun i => f '' K i, fun i => isPolygonal_image_affineMap (hK i) f hf, ?_, image_iUnion⟩
  intro i j hij
  exact (disjoint_image_iff hf).2 (hd hij)

/-- Example. The triangle of Euclidean `3`-space with vertices `(1, 0, 0)`, `(0, 1, 0)`,
`(0, 0, 1)` and its translate by the vector `(1, 1, 1)`, the triangle with vertices `(2, 1, 1)`,
`(1, 2, 1)`, `(1, 1, 2)`, form a polygonal link with two components. -/
theorem isPolygonalLink_two_triangles :
    IsPolygonalLink
      ((segment ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] ∪
        segment ℝ (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, 1] ∪
        segment ℝ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0]) ∪
      (segment ℝ (!₂[2, 1, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 2, 1] ∪
        segment ℝ (!₂[1, 2, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 1, 2] ∪
        segment ℝ (!₂[1, 1, 2] : EuclideanSpace ℝ (Fin 3)) !₂[2, 1, 1])) 2 := by
  have htr : (fun x => (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) + x) ''
        (segment ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 1, 0] ∪
          segment ℝ (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) !₂[0, 0, 1] ∪
          segment ℝ (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 0, 0]) =
      segment ℝ (!₂[2, 1, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 2, 1] ∪
        segment ℝ (!₂[1, 2, 1] : EuclideanSpace ℝ (Fin 3)) !₂[1, 1, 2] ∪
        segment ℝ (!₂[1, 1, 2] : EuclideanSpace ℝ (Fin 3)) !₂[2, 1, 1] := by
    have e1 : (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) + !₂[1, 0, 0] = !₂[2, 1, 1] := by
      ext i; fin_cases i <;> norm_num
    have e2 : (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) + !₂[0, 1, 0] = !₂[1, 2, 1] := by
      ext i; fin_cases i <;> norm_num
    have e3 : (!₂[1, 1, 1] : EuclideanSpace ℝ (Fin 3)) + !₂[0, 0, 1] = !₂[1, 1, 2] := by
      ext i; fin_cases i <;> norm_num
    rw [image_union, image_union]
    simp only [segment_translate_image, e1, e2, e3]
  have hsum : ∀ (a b : EuclideanSpace ℝ (Fin 3)) (c : ℝ), a 0 + a 1 + a 2 = c →
      b 0 + b 1 + b 2 = c → ∀ x ∈ segment ℝ a b, x 0 + x 1 + x 2 = c := by
    rintro a b c ha hb x ⟨s, t, -, -, hst, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination s * ha + t * hb + c * hst
  rw [← htr]
  refine isPolygonalLink_two_of_disjoint isPolygonal_standard_triangle
    (isPolygonal_translate isPolygonal_standard_triangle _) ?_
  rw [htr, Set.disjoint_left]
  intro x hx hx'
  have h1 : x 0 + x 1 + x 2 = 1 := by
    rcases hx with (hx | hx) | hx
    · exact hsum _ _ 1 (by simp) (by simp) x hx
    · exact hsum _ _ 1 (by simp) (by simp) x hx
    · exact hsum _ _ 1 (by simp) (by simp) x hx
  have h4 : x 0 + x 1 + x 2 = 4 := by
    rcases hx' with (hx' | hx') | hx'
    · exact hsum _ _ 4 (by simp; norm_num) (by simp; norm_num) x hx'
    · exact hsum _ _ 4 (by simp; norm_num) (by simp; norm_num) x hx'
    · exact hsum _ _ 4 (by simp; norm_num) (by simp; norm_num) x hx'
  linarith

section Topology

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]

/-- Property. The number of components of a polygonal link is the number of connected components
of its set of points. -/
theorem natCard_connectedComponents_of_isPolygonalLink {L : Set E} {n : ℕ}
    (h : IsPolygonalLink L n) : Nat.card (ConnectedComponents L) = n := by
  obtain ⟨K, hK, hd, rfl⟩ := h
  rw [FinitePieces.card_connectedComponents (fun i => isConnected_of_isPolygonal (hK i))
    (fun i => (isCompact_of_isPolygonal (hK i)).isClosed) hd, Nat.card_fin]

/-- Property. The number of components of a polygonal link is determined by its set of points. -/
theorem eq_of_isPolygonalLink {L : Set E} {m n : ℕ} (hm : IsPolygonalLink L m)
    (hn : IsPolygonalLink L n) : m = n := by
  rw [← natCard_connectedComponents_of_isPolygonalLink hm,
    natCard_connectedComponents_of_isPolygonalLink hn]

/-- Non-example. A polygonal knot is not a polygonal link with two components. -/
theorem not_isPolygonalLink_two_of_isPolygonal {K : Set E} (h : IsPolygonal K) :
    ¬ IsPolygonalLink K 2 := fun h2 =>
  absurd (eq_of_isPolygonalLink (isPolygonalLink_one_iff.2 h) h2) (by norm_num)

/-- Non-example. A polygonal link whose number of components is not `1`, such as two disjoint
triangles, is not a polygonal knot. -/
theorem not_isPolygonal_of_isPolygonalLink {L : Set E} {n : ℕ} (h : IsPolygonalLink L n)
    (hn : n ≠ 1) : ¬ IsPolygonal L := fun hL =>
  hn (eq_of_isPolygonalLink h (isPolygonalLink_one_iff.2 hL))

/-- Property. A polygonal link is compact. -/
theorem isCompact_of_isPolygonalLink {L : Set E} {n : ℕ} (h : IsPolygonalLink L n) :
    IsCompact L := by
  obtain ⟨K, hK, -, rfl⟩ := h
  exact isCompact_iUnion fun i => isCompact_of_isPolygonal (hK i)

end Topology

end Knot.PolygonalSanity
