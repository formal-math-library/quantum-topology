import Canon.BorderedFloer.DecoratedCurve
import Mathlib.Analysis.Convex.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Linarith

/-!
# Charts of the plane without the lattice

The plane without the lattice `ℤ × ℤ` is covered by the open unit squares and, around each edge of
the grid, by the open rhombus whose other two corners are the centres of the two squares at that
edge.  Two squares never meet and two rhombi never meet, so no point lies in three charts.  Each
chart lies in a convex set free of lattice points that also contains the centres of the squares
next to it.

Crossing an edge of the grid is recorded in the free group on two generators `a` and `b`: `a` for
a vertical edge crossed to the right and `b` for a horizontal edge crossed upwards.  The resulting
transition function is invariant under the translations of the lattice.

## Main definitions

* `BorderedFloer.PuncturedTorus.Chart`: the index of a chart.
* `BorderedFloer.PuncturedTorus.Chart.domain`, `BorderedFloer.PuncturedTorus.Chart.hull`: the open
  set of a chart and the convex set containing it.
* `BorderedFloer.PuncturedTorus.squareOf`: the square assigned to a point.
* `BorderedFloer.PuncturedTorus.transition`: the element of the free group by which two charts
  differ.
-/

open Set

noncomputable section

namespace BorderedFloer.PuncturedTorus

/-- The index of a chart: an open square, named by its lower left corner, or the rhombus around a
horizontal or vertical edge, named by the left or lower end of the edge. -/
inductive Chart
  /-- The open square with the given lower left corner. -/
  | square (p : ℤ × ℤ)
  /-- The rhombus around the horizontal edge with the given left end. -/
  | horiz (p : ℤ × ℤ)
  /-- The rhombus around the vertical edge with the given lower end. -/
  | vert (p : ℤ × ℤ)
  deriving DecidableEq

namespace Chart

/-- The open set of a chart. -/
def domain : Chart → Set (ℝ × ℝ)
  | square p => {x | (p.1 : ℝ) < x.1 ∧ x.1 < p.1 + 1 ∧ (p.2 : ℝ) < x.2 ∧ x.2 < p.2 + 1}
  | horiz p => {x | (p.1 : ℝ) < x.1 - (x.2 - p.2) ∧ (p.1 : ℝ) < x.1 + (x.2 - p.2) ∧
      x.1 - (x.2 - p.2) < p.1 + 1 ∧ x.1 + (x.2 - p.2) < p.1 + 1}
  | vert p => {x | (p.2 : ℝ) < x.2 - (x.1 - p.1) ∧ (p.2 : ℝ) < x.2 + (x.1 - p.1) ∧
      x.2 - (x.1 - p.1) < p.2 + 1 ∧ x.2 + (x.1 - p.1) < p.2 + 1}

/-- A convex set free of lattice points that contains the chart: the square itself, or the closed
rhombus without its two corners on the lattice. -/
def hull : Chart → Set (ℝ × ℝ)
  | square p => {x | (p.1 : ℝ) < x.1 ∧ x.1 < p.1 + 1 ∧ (p.2 : ℝ) < x.2 ∧ x.2 < p.2 + 1}
  | horiz p => {x | ((p.1 : ℝ) ≤ x.1 - (x.2 - p.2) ∧ (p.1 : ℝ) ≤ x.1 + (x.2 - p.2) ∧
      x.1 - (x.2 - p.2) ≤ p.1 + 1 ∧ x.1 + (x.2 - p.2) ≤ p.1 + 1) ∧
      (p.1 : ℝ) < x.1 ∧ x.1 < p.1 + 1}
  | vert p => {x | ((p.2 : ℝ) ≤ x.2 - (x.1 - p.1) ∧ (p.2 : ℝ) ≤ x.2 + (x.1 - p.1) ∧
      x.2 - (x.1 - p.1) ≤ p.2 + 1 ∧ x.2 + (x.1 - p.1) ≤ p.2 + 1) ∧
      (p.2 : ℝ) < x.2 ∧ x.2 < p.2 + 1}

/-- The chart moved by a vector of the lattice. -/
def translate (q : ℤ × ℤ) : Chart → Chart
  | square p => square (p + q)
  | horiz p => horiz (p + q)
  | vert p => vert (p + q)

/-- The domain of a chart is open. -/
theorem isOpen_domain (i : Chart) : IsOpen i.domain := by
  cases i <;> simp only [domain, ofPred_and] <;>
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))))

/-- The hull of a chart contains its domain. -/
theorem domain_subset_hull (i : Chart) : i.domain ⊆ i.hull := by
  cases i
  · exact Subset.rfl
  all_goals
    rintro x ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1.le, h2.le, h3.le, h4.le⟩, by linarith, by linarith⟩

/-- The hull of a chart is convex. -/
theorem convex_hull (i : Chart) : Convex ℝ i.hull := by
  intro x hx y hy a b ha hb hab
  have lt : ∀ {c u v : ℝ}, c < u → c < v → c < a * u + b * v := fun {c u v} hu hv => by
    have h : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    rcases ha.eq_or_lt with h0 | h0
    · obtain rfl : b = 1 := by linarith
      subst h0
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left hv.le hb, mul_lt_mul_of_pos_left hu h0]
  have lt' : ∀ {c u v : ℝ}, u < c → v < c → a * u + b * v < c := fun {c u v} hu hv => by
    have h : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    rcases ha.eq_or_lt with h0 | h0
    · obtain rfl : b = 1 := by linarith
      subst h0
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left hv.le hb, mul_lt_mul_of_pos_left hu h0]
  have e : ∀ c : ℝ, c = a * c + b * c := fun c => by rw [← add_mul, hab, one_mul]
  cases i with
  | square p =>
    obtain ⟨x1, x2, x3, x4⟩ := hx
    obtain ⟨y1, y2, y3, y4⟩ := hy
    exact ⟨lt x1 y1, lt' x2 y2, lt x3 y3, lt' x4 y4⟩
  | horiz p =>
    obtain ⟨⟨x1, x2, x3, x4⟩, x5, x6⟩ := hx
    obtain ⟨⟨y1, y2, y3, y4⟩, y5, y6⟩ := hy
    refine ⟨⟨?_, ?_, ?_, ?_⟩, lt x5 y5, lt' x6 y6⟩ <;>
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] <;>
      nlinarith [e (p.1 : ℝ), e (p.2 : ℝ)]
  | vert p =>
    obtain ⟨⟨x1, x2, x3, x4⟩, x5, x6⟩ := hx
    obtain ⟨⟨y1, y2, y3, y4⟩, y5, y6⟩ := hy
    refine ⟨⟨?_, ?_, ?_, ?_⟩, lt x5 y5, lt' x6 y6⟩ <;>
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] <;>
      nlinarith [e (p.1 : ℝ), e (p.2 : ℝ)]

/-- The hull of a chart contains no lattice point. -/
theorem ne_latticePoint_of_mem_hull {i : Chart} {x : ℝ × ℝ} (h : x ∈ i.hull) (q : ℤ × ℤ) :
    x ≠ latticePoint q := by
  rintro rfl
  have key : ∀ m n : ℤ, (m : ℝ) < n → (n : ℝ) < m + 1 → False := fun m n h1 h2 => by
    have h1' : m < n := by exact_mod_cast h1
    have h2' : n < m + 1 := by exact_mod_cast h2
    omega
  cases i with
  | square p => exact key _ _ h.1 h.2.1
  | horiz p => exact key _ _ h.2.1 h.2.2
  | vert p => exact key _ _ h.2.1 h.2.2

/-- The translate of a point lies in the translate of a chart exactly when the point lies in the
chart. -/
theorem mem_domain_translate {i : Chart} {q : ℤ × ℤ} {x : ℝ × ℝ} :
    x + latticePoint q ∈ (i.translate q).domain ↔ x ∈ i.domain := by
  cases i <;>
    simp only [translate, domain, latticePoint, Prod.fst_add, Prod.snd_add, Int.cast_add,
      Set.mem_ofPred_eq] <;>
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Moving a chart by a sum of vectors moves it by one and then by the other. -/
theorem translate_translate (i : Chart) (q q' : ℤ × ℤ) :
    (i.translate q).translate q' = i.translate (q + q') := by
  cases i <;> simp [translate, add_assoc]

/-- The chart is a square. -/
def isSquare : Chart → Bool
  | square _ => true
  | _ => false

/-- Two charts of one kind that meet are equal. -/
theorem eq_of_mem_domain {i j : Chart} {x : ℝ × ℝ} (hi : x ∈ i.domain) (hj : x ∈ j.domain)
    (h : i.isSquare = j.isSquare) : i = j := by
  have key : ∀ m n : ℤ, (m : ℝ) < n + 1 → (n : ℝ) < m + 1 → m = n := fun m n h1 h2 => by
    have h1' : m < n + 1 := by exact_mod_cast h1
    have h2' : n < m + 1 := by exact_mod_cast h2
    omega
  cases i with
  | square p => cases j with
    | square p' =>
      obtain ⟨i1, i2, i3, i4⟩ := hi
      obtain ⟨j1, j2, j3, j4⟩ := hj
      rw [Prod.ext (key p.1 p'.1 (by linarith) (by linarith))
        (key p.2 p'.2 (by linarith) (by linarith))]
    | horiz p' => simp [isSquare] at h
    | vert p' => simp [isSquare] at h
  | horiz p => cases j with
    | square p' => simp [isSquare] at h
    | horiz p' =>
      obtain ⟨i1, i2, i3, i4⟩ := hi
      obtain ⟨j1, j2, j3, j4⟩ := hj
      rw [Prod.ext (key p.1 p'.1 (by linarith) (by linarith))
        (key p.2 p'.2 (by linarith) (by linarith))]
    | vert p' =>
      obtain ⟨i1, i2, i3, i4⟩ := hi
      obtain ⟨j1, j2, j3, j4⟩ := hj
      have e1 : p.1 + 1 = p'.1 ∨ p.1 = p'.1 := by
        have a1 : (p.1 : ℝ) < p'.1 + 1 := by linarith
        have a2 : (p'.1 : ℝ) < p.1 + 2 := by linarith
        have a1' : p.1 < p'.1 + 1 := by exact_mod_cast a1
        have a2' : p'.1 < p.1 + 2 := by exact_mod_cast a2
        omega
      have e2 : p'.2 + 1 = p.2 ∨ p'.2 = p.2 := by
        have a1 : (p'.2 : ℝ) < p.2 + 1 := by linarith
        have a2 : (p.2 : ℝ) < p'.2 + 2 := by linarith
        have a1' : p'.2 < p.2 + 1 := by exact_mod_cast a1
        have a2' : p.2 < p'.2 + 2 := by exact_mod_cast a2
        omega
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
      · have e1' := congrArg (fun n : ℤ => (n : ℝ)) e1
        have e2' := congrArg (fun n : ℤ => (n : ℝ)) e2
        push_cast at e1' e2'
        linarith
  | vert p => cases j with
    | square p' => simp [isSquare] at h
    | horiz p' =>
      obtain ⟨j1, j2, j3, j4⟩ := hi
      obtain ⟨i1, i2, i3, i4⟩ := hj
      have e1 : p'.1 + 1 = p.1 ∨ p'.1 = p.1 := by
        have a1 : (p'.1 : ℝ) < p.1 + 1 := by linarith
        have a2 : (p.1 : ℝ) < p'.1 + 2 := by linarith
        have a1' : p'.1 < p.1 + 1 := by exact_mod_cast a1
        have a2' : p.1 < p'.1 + 2 := by exact_mod_cast a2
        omega
      have e2 : p.2 + 1 = p'.2 ∨ p.2 = p'.2 := by
        have a1 : (p.2 : ℝ) < p'.2 + 1 := by linarith
        have a2 : (p'.2 : ℝ) < p.2 + 2 := by linarith
        have a1' : p.2 < p'.2 + 1 := by exact_mod_cast a1
        have a2' : p'.2 < p.2 + 2 := by exact_mod_cast a2
        omega
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
      · have e1' := congrArg (fun n : ℤ => (n : ℝ)) e1
        have e2' := congrArg (fun n : ℤ => (n : ℝ)) e2
        push_cast at e1' e2'
        linarith
    | vert p' =>
      obtain ⟨i1, i2, i3, i4⟩ := hi
      obtain ⟨j1, j2, j3, j4⟩ := hj
      rw [Prod.ext (key p.1 p'.1 (by linarith) (by linarith))
        (key p.2 p'.2 (by linarith) (by linarith))]

/-- No point lies in three different charts. -/
theorem eq_or_eq_or_eq_of_mem_domain {i j k : Chart} {x : ℝ × ℝ} (hi : x ∈ i.domain)
    (hj : x ∈ j.domain) (hk : x ∈ k.domain) : i = j ∨ j = k ∨ i = k := by
  rcases Bool.eq_or_eq_not i.isSquare j.isSquare with h | h
  · exact Or.inl (eq_of_mem_domain hi hj h)
  rcases Bool.eq_or_eq_not j.isSquare k.isSquare with h' | h'
  · exact Or.inr (Or.inl (eq_of_mem_domain hj hk h'))
  · exact Or.inr (Or.inr (eq_of_mem_domain hi hk (by rw [h, h', Bool.not_not])))

end Chart

/-- The centre of a square. -/
def centre (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2)

/-- The square assigned to a point: that of the point, and the one below or to the left for a
point on the grid. -/
def squareOf (x : ℝ × ℝ) : ℤ × ℤ :=
  (⌈x.1⌉ - 1, ⌈x.2⌉ - 1)

/-- Translations of the centre. -/
theorem centre_add (p q : ℤ × ℤ) : centre (p + q) = centre p + latticePoint q := by
  simp [centre, latticePoint]
  constructor <;> ring

/-- The assigned square commutes with translations of the lattice. -/
theorem squareOf_add (x : ℝ × ℝ) (q : ℤ × ℤ) : squareOf (x + latticePoint q) = squareOf x + q := by
  simp [squareOf, latticePoint, Prod.ext_iff]
  omega

/-- The square assigned to a centre is its own. -/
theorem squareOf_centre (p : ℤ × ℤ) : squareOf (centre p) = p := by
  have h : ∀ n : ℤ, ⌈(n : ℝ) + 1 / 2⌉ = n + 1 := fun n => by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  simp only [squareOf, centre, h, add_sub_cancel_right]

/-- The chart of a point: its square, or the rhombus of the edge through it. -/
def chartAt (x : ℝ × ℝ) : Chart :=
  if x.1 = ⌊x.1⌋ then .vert (⌊x.1⌋, ⌊x.2⌋)
  else if x.2 = ⌊x.2⌋ then .horiz (⌊x.1⌋, ⌊x.2⌋)
  else .square (⌊x.1⌋, ⌊x.2⌋)

/-- Every point off the lattice lies in its chart. -/
theorem mem_chartAt_domain {x : ℝ × ℝ} (h : ∀ q, x ≠ latticePoint q) :
    x ∈ (chartAt x).domain := by
  unfold chartAt
  have a1 := Int.floor_le x.1
  have a2 := Int.lt_floor_add_one x.1
  have b1 := Int.floor_le x.2
  have b2 := Int.lt_floor_add_one x.2
  split_ifs with h1 h2
  · have : (⌊x.2⌋ : ℝ) ≠ x.2 := fun e => h (⌊x.1⌋, ⌊x.2⌋) (Prod.ext h1 e.symm)
    have := lt_of_le_of_ne b1 this
    simp only [Chart.domain, mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · have := lt_of_le_of_ne a1 (Ne.symm h1)
    simp only [Chart.domain, mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · exact ⟨lt_of_le_of_ne a1 (Ne.symm h1), a2, lt_of_le_of_ne b1 (Ne.symm h2), b2⟩

/-- The chart of a point commutes with translations of the lattice. -/
theorem chartAt_add (x : ℝ × ℝ) (q : ℤ × ℤ) :
    chartAt (x + latticePoint q) = (chartAt x).translate q := by
  have hx : (x + latticePoint q).1 = x.1 + q.1 := rfl
  have hy : (x + latticePoint q).2 = x.2 + q.2 := rfl
  simp only [chartAt, hx, hy, Int.floor_add_intCast, Int.cast_add, add_left_inj]
  split_ifs <;> rfl

/-- The centre of the square assigned to a point of a chart lies in the hull of the chart. -/
theorem centre_squareOf_mem_hull {i : Chart} {x : ℝ × ℝ} (h : x ∈ i.domain) :
    centre (squareOf x) ∈ i.hull := by
  cases i with
  | square p =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e1 : ⌈x.1⌉ = p.1 + 1 := by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    have e2 : ⌈x.2⌉ = p.2 + 1 := by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    simp [squareOf, centre, Chart.hull, e1, e2]
    norm_num
  | horiz p =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e1 : ⌈x.1⌉ = p.1 + 1 := by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    have e2 : ⌈x.2⌉ = p.2 + 1 ∨ ⌈x.2⌉ = p.2 := by
      rcases lt_or_ge (p.2 : ℝ) x.2 with hc | hc
      · left; rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      · right; rw [Int.ceil_eq_iff]; constructor <;> linarith
    simp only [squareOf, centre, Chart.hull, mem_ofPred_eq, e1]
    rcases e2 with e2 | e2 <;> rw [e2] <;> push_cast <;>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  | vert p =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e1 : ⌈x.2⌉ = p.2 + 1 := by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
    have e2 : ⌈x.1⌉ = p.1 + 1 ∨ ⌈x.1⌉ = p.1 := by
      rcases lt_or_ge (p.1 : ℝ) x.1 with hc | hc
      · left; rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      · right; rw [Int.ceil_eq_iff]; constructor <;> linarith
    simp only [squareOf, centre, Chart.hull, mem_ofPred_eq, e1]
    rcases e2 with e2 | e2 <;> rw [e2] <;> push_cast <;>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- What crossing from the chart `i` into the chart `j` contributes when it crosses an edge
forwards: `b` from a horizontal rhombus into the square above it, `a` from a vertical rhombus into
the square to its right. -/
def forward : Chart → Chart → FreeGroup (Fin 2)
  | .horiz p, .square q => if q = p then FreeGroup.of 1 else 1
  | .vert p, .square q => if q = p then FreeGroup.of 0 else 1
  | _, _ => 1

/-- The element of the free group by which the chart `j` differs from the chart `i`: the rhombus of
a horizontal edge counts with the square below, that of a vertical edge with the square on the
left. -/
def transition (i j : Chart) : FreeGroup (Fin 2) :=
  forward i j * (forward j i)⁻¹

/-- No transition within one chart. -/
@[simp] theorem transition_self (i : Chart) : transition i i = 1 := by
  simp [transition]

/-- The transition back is the inverse. -/
theorem transition_inv (i j : Chart) : (transition i j)⁻¹ = transition j i := by
  simp [transition]

/-- The cocycle law on charts with a common point. -/
theorem transition_mul {i j k : Chart} {x : ℝ × ℝ} (hi : x ∈ i.domain) (hj : x ∈ j.domain)
    (hk : x ∈ k.domain) : transition i j * transition j k = transition i k := by
  rcases Chart.eq_or_eq_or_eq_of_mem_domain hi hj hk with rfl | rfl | rfl
  · simp
  · simp
  · simp [← transition_inv i j]

/-- The transitions are invariant under translations of the lattice. -/
theorem transition_translate (i j : Chart) (q : ℤ × ℤ) :
    transition (i.translate q) (j.translate q) = transition i j := by
  cases i <;> cases j <;> simp [transition, forward, Chart.translate]

end BorderedFloer.PuncturedTorus
