/-
Tests for codes of polygonal links.
-/
import Canon.Knot.PolygonCode
import Canon.Knot.Polygonal
import Canon.Knot.LinkHomotopy.Sanity
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Tests for codes of polygonal links

The curve of a code is a closed polygon through its vertices, whose coordinates are the coded
fractions; a triangle and a closed walk on the lattice `ℤ³` are one-component links, a segment run
back and forth, a crossing quadrilateral and two copies of a triangle are none.  The
codes of links are exactly those whose polygons are simple and disjoint in the sense of
`Knot.IsPolygonalLink`.  The components keep the numbering and the directions of the lists: a Hopf
link of two diamonds beside a third one has linking numbers `-1`, `0`, `0` in this order, and
exchanging two of its codes gives a link that is not link-homotopic to it.
-/

noncomputable section

namespace Knot.PolygonCode.Sanity

open Set

/-- Value. The pair `(1, 1)` stands for `1 / 2` and `(-3, 0)` for `-3`. -/
theorem point_values :
    point ((1, 1), (-3, 0), (4, 7)) = ((1 / 2 : ℝ), (-3 : ℝ), (1 / 2 : ℝ)) := by
  simp [point]
  norm_num

/-- Property. Every point of `ℚ³` is a vertex of a code. -/
theorem every_rational_point_is_a_vertex :
    ∀ q r s : ℚ, ∃ c : RationalVertexList, vertex c 0 = ((q : ℝ), (r : ℝ), (s : ℝ)) := by
  intro q r s
  refine ⟨[((q.num, q.den - 1), (r.num, r.den - 1), s.num, s.den - 1)], ?_⟩
  have h : ∀ a : ℚ, (a.num : ℝ) / (((a.den - 1 : ℕ) : ℝ) + 1) = (a : ℝ) := by
    intro a
    rw [Nat.cast_sub (by exact a.pos), Nat.cast_one, sub_add_cancel, Rat.cast_def]
  simp [vertex, point, h]

/-- The share of the period that has passed at the parameter `2 * π * x`. -/
theorem fract_param (x : ℝ) : Int.fract (2 * Real.pi * x / (2 * Real.pi)) = Int.fract x := by
  rw [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) * Real.pi ≠ 0)]

/-- Property. At the parameter `2π k / N` the curve is at the `k`-th of its `N` vertices, and on
the following edge it is straight. -/
theorem curve_edge (c : RationalVertexList) {k : ℕ} (hk : k < c.length) {f : ℝ}
    (hf : f ∈ Ico (0 : ℝ) 1) :
    curve c (2 * Real.pi * ((k + f) / c.length)) =
      (1 - f) • vertex c k + f • vertex c (k + 1) := by
  have hN : (0 : ℝ) < c.length := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hk' : (k : ℝ) + 1 ≤ c.length := by exact_mod_cast hk
  have h1 : Int.fract ((k + f) / c.length : ℝ) = (k + f) / c.length :=
    Int.fract_eq_self.2 ⟨div_nonneg (add_nonneg k.cast_nonneg hf.1) hN.le,
      (div_lt_one hN).2 (by linarith [hf.2])⟩
  rw [curve, fract_param, h1, div_mul_cancel₀ _ hN.ne', add_comm (k : ℝ) f,
    Nat.floor_add_natCast hf.1, Nat.floor_eq_zero.2 hf.2, zero_add, Int.fract_add_natCast,
    Int.fract_eq_self.2 hf, AffineMap.lineMap_apply_module]

/-- Property. The curve of every code is continuous and has period `2π`. -/
theorem curve_continuous_periodic (c : RationalVertexList) :
    Continuous (curve c) ∧ ∀ θ, curve c (θ + 2 * Real.pi) = curve c θ := by
  refine ⟨?_, fun θ => ?_⟩
  · let g : ℝ → ℝ × ℝ × ℝ := fun y =>
      AffineMap.lineMap (vertex c ⌊y⌋₊) (vertex c (⌊y⌋₊ + 1)) (Int.fract y)
    have hi : ∀ k : ℕ, ContinuousOn g (Icc (k : ℝ) (k + 1)) := by
      intro k
      refine (show Continuous fun y : ℝ =>
          AffineMap.lineMap (vertex c k) (vertex c (k + 1)) (y - k) by
        simp only [AffineMap.lineMap_apply_module]; fun_prop).continuousOn.congr fun y hy => ?_
      rcases eq_or_lt_of_le hy.2 with h | h
      · subst h
        have hf1 : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by exact_mod_cast Nat.floor_natCast (k + 1)
        show AffineMap.lineMap (vertex c ⌊(k : ℝ) + 1⌋₊) _ (Int.fract ((k : ℝ) + 1)) =
          AffineMap.lineMap (vertex c k) (vertex c (k + 1)) ((k : ℝ) + 1 - k)
        simp [hf1, Int.fract_add_one, Int.fract_natCast]
      · have hk : ⌊y⌋₊ = k := (Nat.floor_eq_iff (le_trans k.cast_nonneg hy.1)).2 ⟨hy.1, h⟩
        have hfr : Int.fract y = y - k :=
          Int.fract_eq_iff.2 ⟨by linarith [hy.1], by linarith, k, by simp⟩
        show AffineMap.lineMap (vertex c ⌊y⌋₊) _ (Int.fract y) = _
        rw [hk, hfr]
    have hall : ∀ N : ℕ, ContinuousOn g (Icc (0 : ℝ) N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have := ContinuousOn.union_of_isClosed ih (hi N) isClosed_Icc isClosed_Icc
        rwa [Icc_union_Icc_eq_Icc N.cast_nonneg (by linarith : (N : ℝ) ≤ N + 1),
          ← Nat.cast_succ] at this
    have h0 : g 0 = g c.length := by
      simp [g, vertex, Nat.floor_natCast, Int.fract_natCast]
    have hc : Continuous fun x : ℝ => g (Int.fract x * c.length) := by
      refine ContinuousOn.comp_fract'' (f := fun x => g (x * c.length))
        ((hall c.length).comp (continuous_id.mul continuous_const).continuousOn fun x hx => ?_) ?_
      · exact ⟨mul_nonneg hx.1 (by positivity), mul_le_of_le_one_left (by positivity) hx.2⟩
      · simpa using h0
    exact hc.comp (continuous_id.div_const (2 * Real.pi))
  · rw [curve, add_div, div_self (by positivity : (2 : ℝ) * Real.pi ≠ 0), Int.fract_add_one]
    rfl

/-- Value. The triangle on `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` is half way along its last edge
at the parameter `5 π / 3`: the polygon closes up. -/
theorem curve_triangle_last :
    curve [((1, 0), (0, 0), 0, 0), ((0, 0), (1, 0), 0, 0), ((0, 0), (0, 0), 1, 0)]
      (5 * Real.pi / 3) = ((1 / 2 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) := by
  have h := curve_edge [((1, 0), (0, 0), 0, 0), ((0, 0), (1, 0), 0, 0), ((0, 0), (0, 0), 1, 0)]
    (k := 2) (by simp) (f := 1 / 2) ⟨by norm_num, by norm_num⟩
  convert h using 1
  · congr 1
    simp
    ring
  · simp [vertex, point]
    norm_num

/-- Value. The curve of a code with two vertices in fractions: it starts at `(1/2, -3, 1/2)`, is
at `(-2/3, 5/2, 0)` after half the period, and half way between the two after a quarter of it.
So the pair `(a, b)` is read as `a / (b + 1)` in each coordinate of the curve, also for `b ≠ 0`. -/
theorem curve_values :
    curve [((1, 1), (-3, 0), (4, 7)), ((-2, 2), (5, 1), (0, 3))] 0 =
        ((1 / 2 : ℝ), (-3 : ℝ), (1 / 2 : ℝ)) ∧
      curve [((1, 1), (-3, 0), (4, 7)), ((-2, 2), (5, 1), (0, 3))] Real.pi =
        ((-2 / 3 : ℝ), (5 / 2 : ℝ), (0 : ℝ)) ∧
      curve [((1, 1), (-3, 0), (4, 7)), ((-2, 2), (5, 1), (0, 3))] (Real.pi / 2) =
        ((-1 / 12 : ℝ), (-1 / 4 : ℝ), (1 / 4 : ℝ)) := by
  set c : RationalVertexList := [((1, 1), (-3, 0), (4, 7)), ((-2, 2), (5, 1), (0, 3))] with hc
  refine ⟨?_, ?_, ?_⟩
  · have h := curve_edge c (k := 0) (by simp [hc]) (f := 0) ⟨le_rfl, zero_lt_one⟩
    simp [hc, vertex, point] at h ⊢
    rw [h]
    norm_num
  · have h := curve_edge c (k := 1) (by simp [hc]) (f := 0) ⟨le_rfl, zero_lt_one⟩
    convert h using 1
    · congr 1
      simp [hc]
      ring
    · simp [hc, vertex, point]
      norm_num
  · have h := curve_edge c (k := 0) (by simp [hc]) (f := 1 / 2) ⟨by norm_num, by norm_num⟩
    convert h using 1
    · congr 1
      simp [hc]
      ring
    · simp [hc, vertex, point]
      norm_num

/-- The triangle on `(0, 0, z)`, `(1, 0, z)`, `(0, 1, z)`. -/
def triangle (z : ℤ) : RationalVertexList :=
  [((0, 0), (0, 0), z, 0), ((1, 0), (0, 0), z, 0), ((0, 0), (1, 0), z, 0)]

/-- Two of these triangles meet only if their heights agree, and then only at equal parameters. -/
theorem triangle_eq {z w : ℤ} {s t : ℝ} (h' : curve (triangle z) s = curve (triangle w) t) :
    z = w ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have key : ∀ (z : ℤ) (r : ℝ), ∃ (k : ℕ) (f : ℝ), k < 3 ∧ f ∈ Ico (0 : ℝ) 1 ∧
      Int.fract (r / (2 * Real.pi)) = (k + f) / 3 ∧
      curve (triangle z) r = (1 - f) • vertex (triangle z) k + f • vertex (triangle z) (k + 1) := by
    intro z r
    set x := Int.fract (r / (2 * Real.pi))
    have hx : x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hk : ⌊x * 3⌋₊ < 3 := (Nat.floor_lt (by linarith [hx.1])).2 (by push_cast; linarith [hx.2])
    refine ⟨⌊x * 3⌋₊, Int.fract (x * 3), hk, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
    · have : (⌊x * 3⌋₊ : ℝ) + Int.fract (x * 3) = x * 3 := by
        rw [natCast_floor_eq_intCast_floor (by linarith [hx.1] : (0 : ℝ) ≤ x * 3)]
        exact Int.floor_add_fract _
      rw [this]
      ring
    · rw [curve, AffineMap.lineMap_apply_module, show (triangle z).length = 3 from rfl]
      norm_num [x]
  obtain ⟨k, f, hk, hf, ek, ck⟩ := key z s
  obtain ⟨l, g, hl, hg, el, cl⟩ := key w t
  rw [ck, cl] at h'
  obtain rfl : z = w := by
    have hz : ∀ (y : ℤ) (m : ℕ), (vertex (triangle y) m).2.2 = y := by
      intro y m
      have hm : m % 3 < 3 := Nat.mod_lt _ three_pos
      interval_cases hm' : m % 3 <;> simp [triangle, vertex, point, hm']
    have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h'
    simp only [Prod.snd_add, Prod.smul_snd, hz, smul_eq_mul] at h3
    exact_mod_cast (by linarith : (z : ℝ) = w)
  have e : k = l ∧ f = g := by
    have h1 := congrArg Prod.fst h'
    have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h'
    obtain ⟨f0, f1⟩ := hf
    obtain ⟨g0, g1⟩ := hg
    interval_cases k <;> interval_cases l <;>
      simp [triangle, vertex, point] at h1 h2 ⊢ <;>
      linarith
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨rfl, ⌊s / (2 * Real.pi)⌋ - ⌊t / (2 * Real.pi)⌋, ?_⟩
  have := ek.trans el.symm
  rw [Int.fract, Int.fract] at this
  push_cast
  field_simp at this ⊢
  linarith

/-- Example. A triangle is a one-component link. -/
theorem isLink_triangle :
    IsLink 1 [[((0, 0), (0, 0), 0, 0), ((1, 0), (0, 0), 0, 0), ((0, 0), (1, 0), 0, 0)]] :=
  ⟨rfl, fun i j s t h => ⟨Subsingleton.elim i j, (triangle_eq (z := 0) (w := 0) (by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact h)).2⟩⟩

/-- Example. Two triangles in different horizontal planes are a two-component link. -/
theorem isLink_two_triangles :
    IsLink 2 [[((0, 0), (0, 0), 0, 0), ((1, 0), (0, 0), 0, 0), ((0, 0), (1, 0), 0, 0)],
      [((0, 0), (0, 0), 1, 0), ((1, 0), (0, 0), 1, 0), ((0, 0), (1, 0), 1, 0)]] := by
  refine ⟨rfl, fun i j s t h => ?_⟩
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, (triangle_eq (z := 0) (w := 0) h).2⟩
  · exact absurd (triangle_eq (z := 0) (w := 1) h).1 zero_ne_one
  · exact absurd (triangle_eq (z := 1) (w := 0) h).1 one_ne_zero
  · exact ⟨rfl, (triangle_eq (z := 1) (w := 1) h).2⟩

/-- Non-example. A segment run back and forth, two copies of a triangle, and a list of the wrong
length are no links. -/
theorem not_isLink :
    ¬ IsLink 1 [[((0, 0), (0, 0), 0, 0), ((1, 0), (0, 0), 0, 0)]] ∧
      ¬ IsLink 2 [[((0, 0), (0, 0), 0, 0), ((1, 0), (0, 0), 0, 0), ((0, 0), (1, 0), 0, 0)],
        [((0, 0), (0, 0), 0, 0), ((1, 0), (0, 0), 0, 0), ((0, 0), (1, 0), 0, 0)]] ∧
      ¬ IsLink 1 [] := by
  refine ⟨fun h => ?_, fun h => absurd (h.2 0 1 0 0 rfl).1 (by decide), fun h => by simpa using h.1⟩
  set c : RationalVertexList := [((0, 0), (0, 0), 0, 0), ((1, 0), (0, 0), 0, 0)] with hc
  have e1 := curve_edge c (k := 0) (by simp [hc]) (f := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e2 := curve_edge c (k := 1) (by simp [hc]) (f := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : curve c (2 * Real.pi * (((0 : ℕ) + 1 / 2) / c.length)) =
      curve c (2 * Real.pi * (((1 : ℕ) + 1 / 2) / c.length)) := by
    rw [e1, e2]
    simp [hc, vertex, point]
    norm_num
  obtain ⟨m, hm⟩ := (h.2 0 0 _ _ e).2
  simp [hc] at hm
  have h2 : (m : ℝ) = -(1 / 2) :=
    mul_right_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0) (by linarith)
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 : ℝ) * m + 1 = 0)
  omega

/-- Property. The vertices of every code have rational coordinates. -/
theorem every_vertex_is_rational (c : RationalVertexList) (k : ℕ) :
    ∃ q r s : ℚ, vertex c k = ((q : ℝ), (r : ℝ), (s : ℝ)) := by
  have h : ∀ v, ∃ q r s : ℚ, point v = ((q : ℝ), (r : ℝ), (s : ℝ)) := fun v =>
    ⟨v.1.1 / (v.1.2 + 1), v.2.1.1 / (v.2.1.2 + 1), v.2.2.1 / (v.2.2.2 + 1), by simp [point]⟩
  exact h _

/-- Property. Every finite cyclic list of rational points is coded, point by point. -/
theorem every_rational_list_is_coded (l : List (ℚ × ℚ × ℚ)) :
    ∃ c : RationalVertexList, c.length = l.length ∧ ∀ (k : ℕ) (h : k < l.length),
      vertex c k = ((l[k].1 : ℝ), (l[k].2.1 : ℝ), (l[k].2.2 : ℝ)) := by
  refine ⟨l.map fun p => ((p.1.num, p.1.den - 1), (p.2.1.num, p.2.1.den - 1), p.2.2.num,
    p.2.2.den - 1), by simp, fun k h => ?_⟩
  have e : ∀ a : ℚ, (a.num : ℝ) / (((a.den - 1 : ℕ) : ℝ) + 1) = (a : ℝ) := by
    intro a
    rw [Nat.cast_sub (by exact a.pos), Nat.cast_one, sub_add_cancel, Rat.cast_def]
  simp [vertex, point, Nat.mod_eq_of_lt h, List.getD_eq_getElem?_getD, h, e]

/-- Non-example. A code need not be simple: the diagonals of a square are two edges of the code
`(0, 0, 0)`, `(1, 1, 0)`, `(1, 0, 0)`, `(0, 1, 0)`, which therefore is no link. -/
theorem not_isLink_crossing :
    ¬ IsLink 1 [[((0, 0), (0, 0), 0, 0), ((1, 0), (1, 0), 0, 0), ((1, 0), (0, 0), 0, 0),
      ((0, 0), (1, 0), 0, 0)]] := by
  intro h
  set c : RationalVertexList := [((0, 0), (0, 0), 0, 0), ((1, 0), (1, 0), 0, 0),
    ((1, 0), (0, 0), 0, 0), ((0, 0), (1, 0), 0, 0)] with hc
  have e1 := curve_edge c (k := 0) (by simp [hc]) (f := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e2 := curve_edge c (k := 2) (by simp [hc]) (f := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : curve c (2 * Real.pi * (((0 : ℕ) + 1 / 2) / c.length)) =
      curve c (2 * Real.pi * (((2 : ℕ) + 1 / 2) / c.length)) := by
    rw [e1, e2]
    simp [hc, vertex, point]
    norm_num
  obtain ⟨m, hm⟩ := (h.2 0 0 _ _ e).2
  simp [hc] at hm
  have h2 : (m : ℝ) = -(1 / 2) :=
    mul_right_cancel₀ (by positivity : (2 : ℝ) * Real.pi ≠ 0) (by linarith)
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 : ℝ) * m + 1 = 0)
  omega

/-- Value. The components are the curves of the listed codes, in the order of the list. -/
theorem components_value (c d : RationalVertexList) :
    components 2 [c, d] 0 = curve c ∧ components 2 [c, d] 1 = curve d :=
  ⟨rfl, rfl⟩

/-- The vertices of a nonempty code, as the vertices of a closed polygon. -/
def polygonVertices (c : RationalVertexList) {m : ℕ} (_h : c.length = m + 1) :
    Fin (m + 1) → ℝ × ℝ × ℝ :=
  fun k => vertex c k

/-- The parameter `θ` of the curve of a code as an edge and a position on it. -/
def edgeParam (m : ℕ) (θ : ℝ) : Fin (m + 1) × ℝ :=
  (Fin.ofNat (m + 1) ⌊Int.fract (θ / (2 * Real.pi)) * (m + 1)⌋₊,
    Int.fract (Int.fract (θ / (2 * Real.pi)) * (m + 1)))

/-- The index of `edgeParam` needs no reduction. -/
theorem floor_lt_edges (m : ℕ) (θ : ℝ) :
    ⌊Int.fract (θ / (2 * Real.pi)) * (m + 1)⌋₊ < m + 1 :=
  (Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) (by positivity))).2 (by
    have := Int.fract_lt_one (θ / (2 * Real.pi))
    push_cast
    nlinarith)

/-- The curve of a code is the closed polygonal path through its vertices. -/
theorem curve_eq_polygonPath (c : RationalVertexList) {m : ℕ} (h : c.length = m + 1) (θ : ℝ) :
    curve c θ = polygonPath (polygonVertices c h) (edgeParam m θ) := by
  have e : ((c.length : ℕ) : ℝ) = (m : ℝ) + 1 := by rw [h]; push_cast; rfl
  have hv : ∀ k : ℕ, vertex c k = polygonVertices c h (Fin.ofNat (m + 1) k) := fun k => by
    change _ = vertex c (Fin.ofNat (m + 1) k : ℕ)
    rw [vertex, vertex, h, Fin.val_ofNat, Nat.mod_mod]
  rw [curve, e, polygonPath, edgeParam]
  dsimp only
  rw [hv, hv (_ + 1)]
  congr 2
  refine congrArg (polygonVertices c h) (Fin.ext ?_)
  change (_ + 1) % (m + 1) = (_ % (m + 1) + 1 % (m + 1)) % (m + 1)
  exact Nat.add_mod _ _ _

/-- Every edge and position on it is taken at some parameter. -/
theorem exists_edgeParam_eq (m : ℕ) {q : Fin (m + 1) × ℝ} (hq : q.2 ∈ Ico (0 : ℝ) 1) :
    ∃ θ, edgeParam m θ = q := by
  obtain ⟨k, f⟩ := q
  refine ⟨2 * Real.pi * ((k + f) / (m + 1)), ?_⟩
  have hk : (k : ℝ) + 1 ≤ m + 1 := by exact_mod_cast k.isLt
  have h1 : Int.fract ((k + f) / (m + 1) : ℝ) = (k + f) / (m + 1) :=
    Int.fract_eq_self.2 ⟨div_nonneg (add_nonneg (by positivity) hq.1) (by positivity),
      (div_lt_one (by positivity)).2 (by linarith [hq.2])⟩
  rw [edgeParam, fract_param, h1, div_mul_cancel₀ _ (by positivity : (m : ℝ) + 1 ≠ 0)]
  refine Prod.ext (Fin.ext ?_) ?_
  · dsimp only
    rw [Fin.val_ofNat, add_comm (k : ℝ) f, Nat.floor_add_natCast hq.1, Nat.floor_eq_zero.2 hq.2,
      zero_add, Nat.mod_eq_of_lt k.isLt]
  · dsimp only
    rw [add_comm (k : ℝ) f, Int.fract_add_natCast, Int.fract_eq_self.2 hq]

/-- Parameters with the same edge and position differ by a multiple of the period. -/
theorem edgeParam_eq_iff (m : ℕ) {s t : ℝ} :
    edgeParam m s = edgeParam m t ↔ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hπ : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have h1' := congrArg Fin.val h1
    rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (floor_lt_edges m s),
      Nat.mod_eq_of_lt (floor_lt_edges m t)] at h1'
    have key : ∀ r : ℝ, (⌊Int.fract (r / (2 * Real.pi)) * (m + 1)⌋₊ : ℝ) +
        Int.fract (Int.fract (r / (2 * Real.pi)) * (m + 1)) =
          Int.fract (r / (2 * Real.pi)) * (m + 1) := fun r => by
      rw [natCast_floor_eq_intCast_floor (mul_nonneg (Int.fract_nonneg _) (by positivity))]
      exact Int.floor_add_fract _
    have e : Int.fract (s / (2 * Real.pi)) = Int.fract (t / (2 * Real.pi)) :=
      mul_right_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0) (by rw [← key s, ← key t, h1', h2])
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 e
    exact ⟨k, by field_simp at hk; linarith⟩
  · rintro ⟨k, hk⟩
    have e : s / (2 * Real.pi) = t / (2 * Real.pi) + k := by field_simp; linarith
    rw [edgeParam, edgeParam, e, Int.fract_add_intCast]

/-- Property. The list codes a link exactly when it has `n` nonempty members whose closed polygons
pass through no point twice and are pairwise disjoint. -/
theorem isLink_iff_simple_disjoint (n : ℕ) (L : List RationalVertexList) :
    IsLink n L ↔ L.length = n ∧
      (∀ i : Fin n, ∃ (m : ℕ) (h : (L.getD i []).length = m + 1),
        Set.InjOn (polygonPath (polygonVertices (L.getD i []) h)) (univ ×ˢ Ico (0 : ℝ) 1)) ∧
      Pairwise (Function.onFun Disjoint fun i : Fin n => range (components n L i)) := by
  refine and_congr_right fun _ => ⟨fun H => ⟨fun i => ?_, fun i j hij => ?_⟩, fun H i j s t e => ?_⟩
  · have h0 : (L.getD i []).length ≠ 0 := fun h0 => by
      -- the curve of the empty code is constant
      have hc : ∀ θ, curve (L.getD i []) θ = curve (L.getD i []) 0 := fun θ => by
        rw [curve, curve, h0]
        simp
      obtain ⟨k, hk⟩ := (H i i Real.pi 0 ((hc _).trans (hc 0).symm)).2
      have h2 : (2 * k - 1 : ℤ) = 0 := by
        have : ((2 : ℝ) * k - 1) * Real.pi = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_right Real.pi_ne_zero
        exact_mod_cast this
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨m, hm, fun a ha b hb hab => ?_⟩
    obtain ⟨s, rfl⟩ := exists_edgeParam_eq m ha.2
    obtain ⟨t, rfl⟩ := exists_edgeParam_eq m hb.2
    rw [← curve_eq_polygonPath, ← curve_eq_polygonPath] at hab
    exact (edgeParam_eq_iff m).2 (H i i s t hab).2
  · rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (H i j s t ht.symm).1
  · obtain ⟨hinj, hdisj⟩ := H
    by_cases hij : i = j
    · subst hij
      obtain ⟨m, hm, hm'⟩ := hinj i
      rw [curve_eq_polygonPath _ hm, curve_eq_polygonPath _ hm] at e
      exact ⟨rfl, (edgeParam_eq_iff m).1 (hm' ⟨mem_univ _, Int.fract_nonneg _, Int.fract_lt_one _⟩
        ⟨mem_univ _, Int.fract_nonneg _, Int.fract_lt_one _⟩ e)⟩
    · exact absurd ⟨t, e.symm⟩ (Set.disjoint_left.1 (hdisj hij) ⟨s, rfl⟩)

/-- Example. The closed walk of six unit steps on the lattice `ℤ³` through `(0, 0, 0)`,
`(1, 0, 0)`, `(1, 1, 0)`, `(1, 1, 1)`, `(0, 1, 1)`, `(0, 0, 1)`: its curve is at each of these
points in turn after every sixth of the period, half way along a step it is at the middle of a
lattice edge, and it is a one-component link that lies in no plane. -/
theorem lattice_walk :
    (let c : RationalVertexList := [((0, 0), (0, 0), 0, 0), ((1, 0), (0, 0), 0, 0),
        ((1, 0), (1, 0), 0, 0), ((1, 0), (1, 0), 1, 0), ((0, 0), (1, 0), 1, 0),
        ((0, 0), (0, 0), 1, 0)]
    curve c 0 = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∧
      curve c (Real.pi / 3) = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∧
      curve c (2 * Real.pi / 3) = ((1 : ℝ), (1 : ℝ), (0 : ℝ)) ∧
      curve c Real.pi = ((1 : ℝ), (1 : ℝ), (1 : ℝ)) ∧
      curve c (4 * Real.pi / 3) = ((0 : ℝ), (1 : ℝ), (1 : ℝ)) ∧
      curve c (5 * Real.pi / 3) = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ∧
      curve c (11 * Real.pi / 6) = ((0 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) ∧
      IsLink 1 [c]) := by
  intro c
  have hlen : c.length = 6 := rfl
  have hv : ∀ k : ℕ, k < 6 →
      curve c (2 * Real.pi * (k / 6)) = vertex c k := fun k hk => by
    simpa [hlen] using curve_edge c (k := k) hk (f := 0) ⟨le_rfl, zero_lt_one⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (isLink_iff_simple_disjoint 1 [c]).2
    ⟨rfl, fun i => ⟨5, by fin_cases i; rfl, ?_⟩, Subsingleton.pairwise⟩⟩
  · simpa [c, vertex, point] using hv 0 (by norm_num)
  · convert hv 1 (by norm_num) using 1
    · congr 1; ring
    · simp [c, vertex, point]
  · convert hv 2 (by norm_num) using 1
    · congr 1; push_cast; ring
    · simp [c, vertex, point]
  · convert hv 3 (by norm_num) using 1
    · congr 1; push_cast; ring
    · simp [c, vertex, point]
  · convert hv 4 (by norm_num) using 1
    · congr 1; push_cast; ring
    · simp [c, vertex, point]
  · convert hv 5 (by norm_num) using 1
    · congr 1; push_cast; ring
    · simp [c, vertex, point]
  · convert curve_edge c (k := 5) (by simp [hlen]) (f := 1 / 2) ⟨by norm_num, by norm_num⟩ using 1
    · congr 1; rw [hlen]; push_cast; ring
    · simp [c, vertex, point]
      norm_num
  · rintro ⟨k, f⟩ ⟨-, f0, f1⟩ ⟨l, g⟩ ⟨-, g0, g1⟩ e
    fin_cases i
    have h1 := congrArg Prod.fst e
    have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) e
    have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
    fin_cases k <;> fin_cases l <;>
      simp [c, polygonPath, polygonVertices, vertex, point,
        AffineMap.lineMap_apply_module] at h1 h2 h3 f0 f1 g0 g1 ⊢ <;>
      linarith

/-- Property. The components of a code of an `n`-component link form a polygonal link with `n`
components in the sense of `Knot.IsPolygonalLink`. -/
theorem isPolygonalLink_of_isLink {n : ℕ} {L : List RationalVertexList} (h : IsLink n L) :
    IsPolygonalLink (⋃ i : Fin n, range (components n L i)) n := by
  obtain ⟨-, hinj, hdisj⟩ := (isLink_iff_simple_disjoint n L).1 h
  refine ⟨_, fun i => ?_, hdisj, rfl⟩
  obtain ⟨m, hm, hm'⟩ := hinj i
  refine ⟨m, polygonVertices (L.getD i []) hm, hm', ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨θ, rfl⟩ := exists_edgeParam_eq m hq.2
    exact ⟨θ, curve_eq_polygonPath _ hm θ⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨edgeParam m θ, ⟨mem_univ _, Int.fract_nonneg _, Int.fract_lt_one _⟩,
      (curve_eq_polygonPath _ hm θ).symm⟩

/-- Property. A polygonal link whose vertices are rational is coded: if `n` closed polygons with
rational vertices pass through no point twice and are pairwise disjoint, there is a code of an
`n`-component link with these polygons as components, in this order. -/
theorem exists_isLink_of_polygons {n : ℕ} (m : Fin n → ℕ) (v : ∀ i, Fin (m i + 1) → ℚ × ℚ × ℚ)
    (K : Fin n → Set (ℝ × ℝ × ℝ))
    (hK : ∀ i, polygonPath (fun k => (((v i k).1 : ℝ), ((v i k).2.1 : ℝ), ((v i k).2.2 : ℝ))) ''
      (univ ×ˢ Ico (0 : ℝ) 1) = K i)
    (hinj : ∀ i, Set.InjOn
      (polygonPath fun k => (((v i k).1 : ℝ), ((v i k).2.1 : ℝ), ((v i k).2.2 : ℝ)))
      (univ ×ˢ Ico (0 : ℝ) 1))
    (hdisj : Pairwise (Function.onFun Disjoint K)) :
    ∃ L, IsLink n L ∧ ∀ i, range (components n L i) = K i := by
  choose c hlen hc using fun i => every_rational_list_is_coded (List.ofFn (v i))
  let L : List RationalVertexList := List.ofFn c
  have hget : ∀ i : Fin n, L.getD i [] = c i := fun i => by
    simp [L, List.getD_eq_getElem?_getD]
  have hm : ∀ i : Fin n, (L.getD i []).length = m i + 1 := fun i => by
    rw [hget, hlen, List.length_ofFn]
  have hv : ∀ i : Fin n, polygonVertices (L.getD i []) (hm i) =
      fun k => (((v i k).1 : ℝ), ((v i k).2.1 : ℝ), ((v i k).2.2 : ℝ)) := fun i =>
      funext fun k => by
    have := hc i k (by rw [List.length_ofFn]; exact k.isLt)
    rw [polygonVertices, hget, this]
    simp only [List.getElem_ofFn]
  have hr : ∀ i, range (components n L i) = K i := fun i => by
    rw [← hK i, ← hv i]
    ext x
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨edgeParam (m i) θ, ⟨mem_univ _, Int.fract_nonneg _, Int.fract_lt_one _⟩,
        (curve_eq_polygonPath _ (hm i) θ).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨θ, rfl⟩ := exists_edgeParam_eq (m i) hq.2
      exact ⟨θ, curve_eq_polygonPath _ (hm i) θ⟩
  refine ⟨L, (isLink_iff_simple_disjoint n L).2 ⟨List.length_ofFn, fun i => ⟨m i, hm i, ?_⟩,
    fun i j hij => ?_⟩, hr⟩
  · rw [hv i]
    exact hinj i
  · simpa only [Function.onFun, hr] using hdisj hij

/-- Property. The `i`-th component passes through the vertices of the `i`-th code in their
order, the `k`-th of its `N` vertices at the parameter `2π k / N`. -/
theorem components_visit {n : ℕ} (L : List RationalVertexList) (i : Fin n) (h : (i : ℕ) < L.length)
    {k : ℕ} (hk : k < L[(i : ℕ)].length) :
    components n L i (2 * Real.pi * (k / L[(i : ℕ)].length)) = vertex L[(i : ℕ)] k := by
  have hL : L.getD i [] = L[(i : ℕ)] := by simp [List.getD_eq_getElem?_getD, h]
  have e := curve_edge L[(i : ℕ)] hk (f := 0) ⟨le_rfl, zero_lt_one⟩
  rw [add_zero, sub_zero, one_smul, zero_smul, add_zero] at e
  rw [components, hL]
  exact e

/-- The curve of a nonempty code at any parameter, as an edge and a position on it. -/
theorem exists_edge (c : RationalVertexList) (hc : c ≠ []) (r : ℝ) :
    ∃ (k : ℕ) (f : ℝ), k < c.length ∧ f ∈ Ico (0 : ℝ) 1 ∧
      Int.fract (r / (2 * Real.pi)) = (k + f) / c.length ∧
      curve c r = (1 - f) • vertex c k + f • vertex c (k + 1) := by
  set x := Int.fract (r / (2 * Real.pi))
  have hN : (0 : ℝ) < c.length := by exact_mod_cast List.length_pos_iff.2 hc
  have h0 : 0 ≤ x * c.length := mul_nonneg (Int.fract_nonneg _) hN.le
  refine ⟨⌊x * c.length⌋₊, Int.fract (x * c.length), ?_,
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, by
      rw [curve, AffineMap.lineMap_apply_module]⟩
  · exact (Nat.floor_lt h0).2 (mul_lt_of_lt_one_left hN (Int.fract_lt_one _))
  · rw [natCast_floor_eq_intCast_floor h0, Int.floor_add_fract]
    field_simp

/-- Property. As a set the `i`-th component is the closed polygon of the `i`-th code: the union
of the segments from each vertex to the next, the last one leading back to the first. -/
theorem components_range {n : ℕ} (L : List RationalVertexList) (i : Fin n)
    (h : (i : ℕ) < L.length) (hne : L[(i : ℕ)] ≠ []) :
    range (components n L i) =
      ⋃ k < L[(i : ℕ)].length, segment ℝ (vertex L[(i : ℕ)] k) (vertex L[(i : ℕ)] (k + 1)) := by
  have hL : components n L i = curve L[(i : ℕ)] := by
    simp [components, List.getD_eq_getElem?_getD, h]
  rw [hL]
  set c := L[(i : ℕ)]
  ext x
  simp only [mem_iUnion, mem_range, segment_eq_image, mem_image]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨k, f, hk, hf, -, e⟩ := exists_edge c hne r
    exact ⟨k, hk, f, Ico_subset_Icc_self hf, e.symm⟩
  · rintro ⟨k, hk, f, hf, rfl⟩
    rcases eq_or_lt_of_le hf.2 with h1 | h1
    · subst h1
      -- the end of an edge is the start of the next one
      refine ⟨2 * Real.pi * ((((k + 1) % c.length : ℕ) + 0 : ℝ) / c.length), ?_⟩
      rw [curve_edge c (Nat.mod_lt _ (List.length_pos_iff.2 hne)) ⟨le_rfl, zero_lt_one⟩]
      simp [vertex]
    · exact ⟨_, curve_edge c hk ⟨hf.1, h1⟩⟩

/-- Property. Listing the codes in another order renumbers the components in the same way. -/
theorem components_permute {n : ℕ} (L : List RationalVertexList) (σ : Equiv.Perm (Fin n)) :
    components n (List.ofFn fun i => L.getD (σ i) []) = components n L ∘ σ := by
  funext i
  simp [components, List.getD_eq_getElem?_getD]

/-- Property. Without its first member a list gives the components after the first one. -/
theorem components_cons_succ {n : ℕ} (c : RationalVertexList) (L : List RationalVertexList)
    (i : Fin n) : components (n + 1) (c :: L) i.succ = components n L i := by
  simp [components]

/-- Value. Beyond the end of the list a component is the constant curve at the origin, which is
no component of a link. -/
theorem components_missing :
    components 2 [triangle 1] 1 = (fun _ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) ∧
      ¬ IsLink 2 [triangle 1] :=
  ⟨funext fun t => by simp [components, curve, vertex, point], fun h => absurd h.1 (by simp)⟩

/-- Value. Of three triangles stacked at the heights `0`, `1`, `2`, the `i`-th component lies at
the height `i` and runs from `(0, 0, i)` first to `(1, 0, i)` and then to `(0, 1, i)`. -/
theorem components_stacked (i : Fin 3) :
    (∀ t, (components 3 [triangle 0, triangle 1, triangle 2] i t).2.2 = (i : ℕ)) ∧
      components 3 [triangle 0, triangle 1, triangle 2] i 0 = (0, 0, ((i : ℕ) : ℝ)) ∧
      components 3 [triangle 0, triangle 1, triangle 2] i (2 * Real.pi / 3) =
        (1, 0, ((i : ℕ) : ℝ)) ∧
      components 3 [triangle 0, triangle 1, triangle 2] i (4 * Real.pi / 3) =
        (0, 1, ((i : ℕ) : ℝ)) := by
  have hi : components 3 [triangle 0, triangle 1, triangle 2] i = curve (triangle (i : ℕ)) := by
    fin_cases i <;> rfl
  rw [hi]
  generalize ((i : ℕ) : ℕ) = z
  refine ⟨fun t => ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, f, hk, -, -, e⟩ := exists_edge (triangle (z : ℤ)) (by simp [triangle]) t
    rw [e]
    simp [triangle] at hk
    interval_cases k <;> simp [triangle, vertex, point] <;> ring
  · simpa [triangle, vertex, point] using
      curve_edge (triangle (z : ℤ)) (k := 0) (by simp [triangle]) (f := 0) ⟨le_rfl, zero_lt_one⟩
  · convert curve_edge (triangle (z : ℤ)) (k := 1) (by simp [triangle]) (f := 0)
      ⟨le_rfl, zero_lt_one⟩ using 1
    · congr 1; simp [triangle]; ring
    · simp [triangle, vertex, point]
  · convert curve_edge (triangle (z : ℤ)) (k := 2) (by simp [triangle]) (f := 0)
      ⟨le_rfl, zero_lt_one⟩ using 1
    · congr 1; simp [triangle]; ring
    · simp [triangle, vertex, point]

/-- The diamond on `(0, 0, 1)`, `(1, 0, 0)`, `(0, 0, -1)`, `(-1, 0, 0)`, moved by `x` along the
first axis. -/
def diamond (x : ℤ) : RationalVertexList :=
  [((x, 0), (0, 0), 1, 0), ((x + 1, 0), (0, 0), 0, 0), ((x, 0), (0, 0), -1, 0),
    ((x - 1, 0), (0, 0), 0, 0)]

/-- The diamond on `(0, 0, 2)`, `(0, 1, 1)`, `(0, 0, 0)`, `(0, -1, 1)`, which links
`diamond 0`. -/
def linkedDiamond : RationalVertexList :=
  [((0, 0), (0, 0), 2, 0), ((0, 0), (1, 0), 1, 0), ((0, 0), (0, 0), 0, 0),
    ((0, 0), (-1, 0), 1, 0)]

/-- The code of a Hopf link of two diamonds with a third diamond beside it. -/
def hopfCode : List RationalVertexList := [diamond 0, linkedDiamond, diamond 5]

/-- The three round circles about the diamonds of `hopfCode`: the Hopf link of
`Knot.LinkHomotopySanity.hopfLink` and a circle beside it. -/
def roundLink : Fin 3 → ℝ → Linking.E :=
  ![LinkHomotopySanity.hopfLink 0, LinkHomotopySanity.hopfLink 1,
    fun t => (5 + Real.sin t, 0, Real.cos t)]

/-- The diamonds follow the round circles: at each parameter they are in the same quadrant, and
they are on an axis only together. -/
theorem diamond_circle (t : ℝ) : ∃ p q : ℝ,
    (∀ x : ℤ, curve (diamond x) t = (x + p, 0, q)) ∧ curve linkedDiamond t = (0, p, 1 + q) ∧
      |p| ≤ 1 ∧ 0 ≤ p * Real.sin t ∧
      (p = 0 ∨ Real.sin t = 0 → p = 0 ∧ q ^ 2 = 1 ∧ q = Real.cos t) := by
  obtain ⟨k, f, hk, hf, ef, ec⟩ := exists_edge linkedDiamond (by simp [linkedDiamond]) t
  simp only [linkedDiamond, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hk ef
  have hd : ∀ x : ℤ, curve (diamond x) t =
      (1 - f) • vertex (diamond x) k + f • vertex (diamond x) (k + 1) := fun x => by
    obtain ⟨l, g, hl, hg, eg, el⟩ := exists_edge (diamond x) (by simp [diamond]) t
    simp only [diamond, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at hl eg
    have h4 : (k : ℝ) + f = l + g := by
      have := ef.symm.trans eg
      push_cast at this
      linarith
    have hkl : k = l := by
      have := congrArg Nat.floor h4
      rwa [add_comm (k : ℝ), add_comm (l : ℝ), Nat.floor_add_natCast hf.1,
        Nat.floor_add_natCast hg.1, Nat.floor_eq_zero.2 hf.2, Nat.floor_eq_zero.2 hg.2,
        zero_add, zero_add] at this
    subst hkl
    obtain rfl : f = g := by linarith
    exact el
  -- the parameter is an angle in the `k`-th quarter turn, up to whole turns
  have hs : Real.sin t = Real.sin (Real.pi * f / 2 + k * (Real.pi / 2)) ∧
      Real.cos t = Real.cos (Real.pi * f / 2 + k * (Real.pi / 2)) := by
    have e : t = Real.pi * f / 2 + k * (Real.pi / 2) +
        ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      rw [Int.fract] at ef
      push_cast at ef
      field_simp at ef
      linarith
    constructor <;> nth_rw 1 [e]
    · rw [Real.sin_add_int_mul_two_pi]
    · rw [Real.cos_add_int_mul_two_pi]
  set a := Real.pi * f / 2 with ha
  have a0 : 0 ≤ a := by have := hf.1; positivity
  have a1 : a < Real.pi / 2 := by rw [ha]; nlinarith [hf.2, Real.pi_pos]
  have sa : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi a0 (by linarith [Real.pi_pos])
  have ca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], a1⟩
  have sz : Real.sin a = 0 → f = 0 := fun h => by
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).1 h
    rw [ha] at this
    simpa [Real.pi_ne_zero] using this
  obtain ⟨f0, f1⟩ := hf
  interval_cases k
  · refine ⟨f, 1 - f, fun x => ?_, ?_, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [hd]; simp [diamond, vertex, point]; ring
    · rw [ec]; simp [linkedDiamond, vertex, point]; ring
    · rw [hs.1]; simpa using mul_nonneg f0 sa
    · rw [hs.1, hs.2]
      rintro (rfl | h)
      · simp [ha]
      · obtain rfl := sz (by simpa using h)
        simp [ha]
  · refine ⟨1 - f, -f, fun x => ?_, ?_, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [hd]; simp [diamond, vertex, point]; ring
    · rw [ec]; simp [linkedDiamond, vertex, point]; ring
    · rw [hs.1]
      simpa [Real.sin_add_pi_div_two] using mul_nonneg (by linarith : (0:ℝ) ≤ 1 - f) ca.le
    · rw [hs.1]
      rintro (h | h)
      · exfalso; linarith
      · simp [Real.sin_add_pi_div_two] at h; exfalso; linarith
  · have e : a + ((2 : ℕ) : ℝ) * (Real.pi / 2) = a + Real.pi := by push_cast; ring
    rw [e] at hs
    refine ⟨-f, f - 1, fun x => ?_, ?_, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [hd]; simp [diamond, vertex, point]; ring
    · rw [ec]; simp [linkedDiamond, vertex, point]
    · rw [hs.1, Real.sin_add_pi, neg_mul_neg]; exact mul_nonneg f0 sa
    · rw [hs.1, hs.2, Real.sin_add_pi, Real.cos_add_pi]
      rintro (h | h)
      · obtain rfl : f = 0 := by linarith
        simp [ha]
      · obtain rfl := sz (by linarith)
        simp [ha]
  · have e : a + ((3 : ℕ) : ℝ) * (Real.pi / 2) = a + Real.pi / 2 + Real.pi := by push_cast; ring
    rw [e] at hs
    refine ⟨f - 1, f, fun x => ?_, ?_, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [hd]; simp [diamond, vertex, point]; ring
    · rw [ec]; simp [linkedDiamond, vertex, point]; ring
    · rw [hs.1, Real.sin_add_pi, Real.sin_add_pi_div_two]
      nlinarith
    · rw [hs.1, Real.sin_add_pi, Real.sin_add_pi_div_two]
      rintro (h | h) <;> (exfalso; linarith)

/-- Example. The components of `hopfCode` are link-homotopic, number for number, to the round
Hopf link with a circle beside it. -/
theorem linkHomotopic_hopfCode : LinkHomotopic (components 3 hopfCode) roundLink := by
  refine ⟨fun i a => (1 - a.1) • components 3 hopfCode i a.2 + a.1 • roundLink i a.2,
    fun i => ?_, fun i u t => ?_, fun i t => by simp, fun i t => by simp,
    fun u hu i j hij s t h => ?_⟩
  · have hc : Continuous (components 3 hopfCode i) := (curve_continuous_periodic _).1
    have hr : Continuous (roundLink i) := by
      fin_cases i <;> simp [roundLink, LinkHomotopySanity.hopfLink] <;>
        refine ⟨?_, ?_, ?_⟩ <;> fun_prop
    exact ((continuous_const.sub continuous_fst).smul (hc.comp continuous_snd)).add
      (continuous_fst.smul (hr.comp continuous_snd))
  · have hc : components 3 hopfCode i (t + 2 * Real.pi) = components 3 hopfCode i t :=
      (curve_continuous_periodic _).2 t
    have hr : roundLink i (t + 2 * Real.pi) = roundLink i t := by
      fin_cases i <;> simp [roundLink, LinkHomotopySanity.hopfLink]
    simp only [hc, hr]
  · obtain ⟨p, q, hA, hB, hp, hps, hp0⟩ := diamond_circle s
    obtain ⟨p', q', hA', hB', hp', hps', hp0'⟩ := diamond_circle t
    -- a diamond or its circle is over an axis only with the height of that of the other
    have zero : ∀ (r : ℝ) (p q : ℝ), 0 ≤ p * Real.sin r →
        (p = 0 ∨ Real.sin r = 0 → p = 0 ∧ q ^ 2 = 1 ∧ q = Real.cos r) →
        (1 - u) * p + u * Real.sin r = 0 →
        (1 - u) * q + u * Real.cos r = q ∧ q ^ 2 = 1 := by
      intro r p q h1 h2 h3
      obtain ⟨-, e2, e3⟩ := h2 (by
        rcases eq_or_lt_of_le hu.2 with rfl | h4
        · right; linarith
        · left
          have h5 : (1 - u) * p ^ 2 + u * (p * Real.sin r) = 0 := by linear_combination p * h3
          have h6 : 0 ≤ (1 - u) * p ^ 2 := by nlinarith
          have h7 : 0 ≤ u * (p * Real.sin r) := mul_nonneg hu.1 h1
          have h8 : (1 - u) * p ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.1 ((mul_eq_zero.1 h8).resolve_left (by linarith)))
      exact ⟨by rw [← e3]; ring, e2⟩
    have bound : ∀ (r p : ℝ), |p| ≤ 1 → -1 ≤ (1 - u) * p + u * Real.sin r ∧
        (1 - u) * p + u * Real.sin r ≤ 1 := by
      intro r p h1
      rw [abs_le] at h1
      constructor <;> nlinarith [hu.1, hu.2, Real.sin_le_one r, Real.neg_one_le_sin r]
    have b := bound s p hp
    have b' := bound t p' hp'
    fin_cases i <;> fin_cases j <;>
      simp [hopfCode, components, roundLink, LinkHomotopySanity.hopfLink, hA, hA', hB, hB']
        at hij h
    all_goals try (linarith [h.1])
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨e1, f1⟩ := zero s p q hps hp0 h1
      obtain ⟨e2, f2⟩ := zero t p' q' hps' hp0' h2.symm
      have h4 : q = 1 + q' := by linarith
      subst h4
      nlinarith
    · obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨e1, f1⟩ := zero s p q hps hp0 h2
      obtain ⟨e2, f2⟩ := zero t p' q' hps' hp0' h1.symm
      have h4 : q' = 1 + q := by linarith
      subst h4
      nlinarith

/-- Example. `hopfCode` is a code of a three-component link. -/
theorem isLink_hopfCode : IsLink 3 hopfCode := by
  refine (isLink_iff_simple_disjoint 3 hopfCode).2
    ⟨rfl, fun i => ⟨3, by fin_cases i <;> rfl, ?_⟩, fun i j hij => ?_⟩
  · rintro ⟨k, f⟩ ⟨-, f0, f1⟩ ⟨l, g⟩ ⟨-, g0, g1⟩ e
    have h1 := congrArg Prod.fst e
    have h2 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) e
    have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
    fin_cases i <;> fin_cases k <;> fin_cases l <;>
      simp [hopfCode, diamond, linkedDiamond, polygonPath, polygonVertices, vertex, point,
        AffineMap.lineMap_apply_module] at h1 h2 h3 f0 f1 g0 g1 ⊢ <;>
      linarith
  · rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact (LinkHomotopySanity.ends_of_linkHomotopic linkHomotopic_hopfCode).2.1 i j hij s t ht.symm

/-- The components of any code are continuous. -/
theorem continuous_components (n : ℕ) (L : List RationalVertexList) (i : Fin n) :
    Continuous (components n L i) :=
  (curve_continuous_periodic _).1

/-- The linking number of two components of a code. -/
def codeLk (n : ℕ) (L : List RationalVertexList) (i j : Fin n) : ℤ :=
  Linking.lk (LinkHomotopySanity.loopE (components n L i) (continuous_components n L i))
    (LinkHomotopySanity.loopE (components n L j) (continuous_components n L j))

/-- Value. The components of `hopfCode` have the linking numbers `-1` of the first with the
second and `0` of either with the third. -/
theorem linkingNumbers_hopfCode :
    codeLk 3 hopfCode 0 1 = -1 ∧ codeLk 3 hopfCode 0 2 = 0 ∧ codeLk 3 hopfCode 1 2 = 0 := by
  have hc : ∀ i, Continuous (roundLink i) := fun i =>
    ((LinkHomotopySanity.ends_of_linkHomotopic linkHomotopic_hopfCode).1 i).2.2.1
  have key : ∀ {i j : Fin 3}, i ≠ j → codeLk 3 hopfCode i j = _ := fun hij =>
    LinkHomotopySanity.lk_eq_of_linkHomotopic linkHomotopic_hopfCode
      (continuous_components 3 hopfCode) hc hij
  refine ⟨?_, ?_, ?_⟩ <;> rw [key (by decide)]
  · refine Eq.trans ?_ (Linking.Hopf.pass_hopf Linking.isCount_theCount)
    rfl
  · exact Linking.Laws.pass_sep Linking.isCount_theCount _ _ fun u v _ e => by
      simp [LinkHomotopySanity.loopE, roundLink, LinkHomotopySanity.hopfLink] at e
      linarith [Real.sin_le_one (2 * Real.pi * (u : ℝ)),
        Real.neg_one_le_sin (2 * Real.pi * (v : ℝ))]
  · exact Linking.Laws.pass_sep Linking.isCount_theCount _ _ fun u v _ e => by
      simp [LinkHomotopySanity.loopE, roundLink, LinkHomotopySanity.hopfLink] at e
      linarith [Real.neg_one_le_sin (2 * Real.pi * (v : ℝ))]

/-- Non-example. The numbering matters: with the second and third code exchanged `hopfCode` gives
a link that is not link-homotopic to the first one. -/
theorem not_linkHomotopic_exchanged_code :
    ¬ LinkHomotopic (components 3 hopfCode)
      (components 3 [diamond 0, diamond 5, linkedDiamond]) := by
  intro h
  have e : codeLk 3 hopfCode 0 1 = codeLk 3 [diamond 0, diamond 5, linkedDiamond] 0 1 :=
    LinkHomotopySanity.lk_eq_of_linkHomotopic h (continuous_components 3 hopfCode)
      (continuous_components 3 [diamond 0, diamond 5, linkedDiamond]) (by decide)
  have e' : codeLk 3 [diamond 0, diamond 5, linkedDiamond] 0 1 = codeLk 3 hopfCode 0 2 := rfl
  rw [e', linkingNumbers_hopfCode.1, linkingNumbers_hopfCode.2.1] at e
  omega

/-- Property. The components of a code of a link are closed curves, disjoint from one another,
and so link-homotopic to themselves. -/
theorem linkHomotopic_components_self {n : ℕ} {L : List RationalVertexList} (h : IsLink n L) :
    LinkHomotopic (components n L) (components n L) :=
  LinkHomotopySanity.linkHomotopic_refl (continuous_components n L)
    (fun _ => (curve_continuous_periodic _).2) fun i j hij s t e => hij (h.2 i j s t e).1

/-- Property. Scaled by a suitable positive integer, the components become the polygons of a code
with integer vertices, and such a scaling keeps links links. -/
theorem exists_integer_scaling (n : ℕ) (L : List RationalVertexList) :
    ∃ (M : ℕ) (L' : List RationalVertexList), 0 < M ∧
      (∀ c ∈ L', ∀ v ∈ c, v.1.2 = 0 ∧ v.2.1.2 = 0 ∧ v.2.2.2 = 0) ∧
      (∀ i t, components n L' i t = (M : ℝ) • components n L i t) ∧ (IsLink n L → IsLink n L') := by
  let den : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) → ℕ := fun v =>
    (v.1.2 + 1) * ((v.2.1.2 + 1) * (v.2.2.2 + 1))
  set M := (L.flatten.map den).prod with hM
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h => by
    obtain ⟨v, -, hv⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h)
    exact absurd hv (by positivity)
  let g : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) → (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) := fun v =>
    ((v.1.1 * (M / (v.1.2 + 1) : ℕ), 0), (v.2.1.1 * (M / (v.2.1.2 + 1) : ℕ), 0),
      v.2.2.1 * (M / (v.2.2.2 + 1) : ℕ), 0)
  have coord : ∀ (a : ℤ) (b : ℕ), b + 1 ∣ M →
      ((a * (M / (b + 1) : ℕ) : ℤ) : ℝ) / ((0 : ℕ) + 1) = (M : ℝ) * ((a : ℝ) / (b + 1)) := by
    rintro a b ⟨d, hd⟩
    rw [hd, Nat.mul_div_cancel_left _ (Nat.succ_pos b)]
    push_cast
    field_simp
    ring
  have hg : ∀ v ∈ L.flatten, point (g v) = (M : ℝ) • point v := fun v hv => by
    have h : den v ∣ M := List.dvd_prod (List.mem_map.2 ⟨v, hv, rfl⟩)
    simp only [point, g, Prod.smul_mk, smul_eq_mul]
    rw [coord _ _ ((Nat.dvd_mul_right _ _).trans h),
      coord _ _ (((Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_left _ _)).trans h),
      coord _ _ (((Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_left _ _)).trans h)]
  have hcurve : ∀ c ∈ L ++ [[]], ∀ t, curve (c.map g) t = (M : ℝ) • curve c t := fun c hc t => by
    rcases c.eq_nil_or_concat with rfl | hne
    · simp [curve, vertex, point]
    · have hc' : c ∈ L := by
        obtain ⟨as, a, rfl⟩ := hne
        simpa using hc
      have hv : ∀ k, vertex (c.map g) k = (M : ℝ) • vertex c k := fun k => by
        have hlt : k % c.length < c.length := Nat.mod_lt _ (by
          obtain ⟨as, a, rfl⟩ := hne
          simp)
        simp only [vertex, List.length_map, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
        exact hg _ (List.mem_flatten.2 ⟨c, hc', List.getElem_mem hlt⟩)
      simp only [curve, List.length_map, hv, AffineMap.lineMap_apply_module, smul_add]
      rw [smul_comm (M : ℝ), smul_comm (M : ℝ)]
  have hcomp : ∀ (i : Fin n) t, curve ((L.map (List.map g)).getD i []) t =
      (M : ℝ) • curve (L.getD i []) t := fun i t => by
    by_cases h : (i : ℕ) < L.length
    · simpa [List.getD_eq_getElem?_getD, h] using hcurve L[(i : ℕ)] (by simp) t
    · simpa [List.getD_eq_getElem?_getD, h] using hcurve [] (by simp) t
  refine ⟨M, L.map (List.map g), hM0, fun c hc v hv => ?_, hcomp, fun h => ⟨by simpa using h.1,
    fun i j s t e => h.2 i j s t ?_⟩⟩
  · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨v', -, rfl⟩ := List.mem_map.1 hv
    simp [g]
  · rw [hcomp, hcomp] at e
    exact smul_right_injective _ (by exact_mod_cast hM0.ne' : (M : ℝ) ≠ 0) e

/-- Property. Scaling by a positive factor does not change the link homotopy class of a coded
link: the factor grows or shrinks through positive numbers, which keep the components apart. -/
theorem linkHomotopic_scaled {n : ℕ} {L : List RationalVertexList} (h : IsLink n L) {a : ℝ}
    (ha : 0 < a) : LinkHomotopic (components n L) (fun i t => a • components n L i t) := by
  refine ⟨fun i p => ((1 - p.1) + p.1 * a) • components n L i p.2, fun i => ?_, fun i u t => ?_,
    fun i t => by simp, fun i t => by simp, fun u hu i j hij s t e => ?_⟩
  · exact ((continuous_const.sub continuous_fst).add (continuous_fst.mul continuous_const)).smul
      ((continuous_components n L i).comp continuous_snd)
  · have hp : components n L i (t + 2 * Real.pi) = components n L i t :=
      (curve_continuous_periodic _).2 t
    simp only [hp]
  · refine hij (h.2 i j s t (smul_right_injective _ (ne_of_gt ?_) e)).1
    rcases eq_or_lt_of_le hu.2 with rfl | h1
    · linarith
    · nlinarith [hu.1]

end Knot.PolygonCode.Sanity

end
