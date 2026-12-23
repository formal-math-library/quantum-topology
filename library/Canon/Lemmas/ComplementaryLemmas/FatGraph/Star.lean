import Canon.Lemmas.ComplementaryLemmas.FatGraph.Generation
import Canon.Lemmas.Skein.Stated.Square
import Canon.Skein.Stated.MarkedSurface

/-!
# Three discs and two bands in the square

The square is the union of a disc on its bottom side, a disc on its left side and a disc on its
right side, and of two bands, which join the first disc to the other two. Along the first disc the
band on the left comes before the band on the right.

## Main results

* `ComplementaryLemmas.FatGraphStar.surface`: the square with an edge on each of the three sides.
* `ComplementaryLemmas.FatGraphStar.isFatGraph`: the three discs and the two bands form the square.
* `ComplementaryLemmas.FatGraphStar.band_end`: the places at which the bands are attached.
-/

noncomputable section

open Set unitInterval SquareEdgeChart ThickenedOrientation
open scoped Manifold

namespace ComplementaryLemmas.FatGraphStar

/-- The point of the square with coordinates `x` from `-4` to `4` and `y` from `0` to `1`. -/
def point (p : ℝ × ℝ) : Square := (clamp (p.1 / 4), clamp (2 * p.2 - 1))

/-- The point depends continuously on its coordinates. -/
theorem continuous_point : Continuous point :=
  (continuous_clamp.comp (by fun_prop)).prodMk (continuous_clamp.comp (by fun_prop))

/-- The coordinates of a point. -/
theorem point_coord {p : ℝ × ℝ} (hp : |p.1| ≤ 4 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) :
    ((point p).1 : ℝ) = p.1 / 4 ∧ ((point p).2 : ℝ) = 2 * p.2 - 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hp.1
  exact ⟨coe_clamp ⟨by linarith, by linarith⟩,
    coe_clamp ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

/-- How far the point `(t, s)` lies beyond the line from `(1, 0)` to `(1 / 2, 1)`. -/
def excess (t s : ℝ) : ℝ := max 0 (2 * t + s - 2)

/-- The coordinates of the disc of a vertex. The disc of `none` stands on the bottom side. It is a
trapezoid; its two slanted sides belong to the upper side of the parameter square. The discs of
`some false` and `some true` are rectangles on the left side and on the right side. -/
def discCoord : Option Bool → I × I → ℝ × ℝ
  | none, p => (2 * p.1 - 1 + excess (2 * p.1 - 1) p.2 - excess (1 - 2 * p.1) p.2,
      p.2 - excess (2 * p.1 - 1) p.2 - excess (1 - 2 * p.1) p.2)
  | some false, p => (p.2 - 4, 1 - p.1)
  | some true, p => (4 - p.2, p.1)

/-- The coordinates of the two bands, on the left and on the right of the trapezoid. -/
def bandCoord : Bool → I × I → ℝ × ℝ
  | false, p => (-((2 - 3 / 2 * p.2) * (1 - p.1) + 3 * p.1), p.2)
  | true, p => ((2 - 3 / 2 * (1 - p.2)) * (1 - p.1) + 3 * p.1, 1 - p.2)

/-- The part of the square that the disc of a vertex fills. -/
def discRegion : Option Bool → Set (ℝ × ℝ)
  | none => {q | |q.1| ≤ 2 - 3 / 2 * q.2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1}
  | some false => {q | -4 ≤ q.1 ∧ q.1 ≤ -3 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1}
  | some true => {q | 3 ≤ q.1 ∧ q.1 ≤ 4 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1}

/-- The part of the square that a band fills. -/
def bandRegion : Bool → Set (ℝ × ℝ)
  | false => {q | -3 ≤ q.1 ∧ q.1 ≤ -(2 - 3 / 2 * q.2) ∧ 0 ≤ q.2 ∧ q.2 ≤ 1}
  | true => {q | 2 - 3 / 2 * q.2 ≤ q.1 ∧ q.1 ≤ 3 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1}

/-- The three parts of the parameter square of the trapezoid. -/
theorem excess_cases (p : I × I) :
    (excess (2 * p.1 - 1) p.2 = 0 ∧ excess (1 - 2 * p.1) p.2 = 0 ∧
        2 * (2 * p.1 - 1) + p.2 ≤ (2 : ℝ) ∧ 2 * (1 - 2 * p.1) + p.2 ≤ (2 : ℝ)) ∨
      (excess (2 * p.1 - 1) p.2 = 2 * (2 * p.1 - 1) + p.2 - 2 ∧ excess (1 - 2 * p.1) p.2 = 0 ∧
        (2 : ℝ) ≤ 2 * (2 * p.1 - 1) + p.2) ∨
      (excess (2 * p.1 - 1) p.2 = 0 ∧ excess (1 - 2 * p.1) p.2 = 2 * (1 - 2 * p.1) + p.2 - 2 ∧
        (2 : ℝ) ≤ 2 * (1 - 2 * p.1) + p.2) := by
  obtain ⟨⟨t, ht, ht'⟩, ⟨s, hs, hs'⟩⟩ := p
  simp only [excess]
  rcases le_total (2 * (2 * t - 1) + s) 2 with h | h
  · rcases le_total (2 * (1 - 2 * t) + s) 2 with h' | h'
    · exact Or.inl ⟨max_eq_left (by linarith), max_eq_left (by linarith), h, h'⟩
    · exact Or.inr (Or.inr ⟨max_eq_left (by linarith), max_eq_right (by linarith), h'⟩)
  · exact Or.inr (Or.inl ⟨max_eq_right (by linarith), max_eq_left (by linarith), h⟩)

/-- The disc of a vertex is injective. -/
theorem discCoord_injective (v : Option Bool) : Function.Injective (discCoord v) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rcases v with _ | _ | _ <;> simp only [discCoord] at h1 h2
  · have hp := p.2.2.2
    have hq := q.2.2.2
    rcases excess_cases p with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      rcases excess_cases q with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ | ⟨a', b', c'⟩ <;>
      rw [a, b, a', b'] at h1 h2 <;>
      exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))
  · exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))
  · exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext (by linarith))

/-- A band is injective. -/
theorem bandCoord_injective (e : Bool) : Function.Injective (bandCoord e) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hq := q.2.2.1
  have hq' := q.2.2.2
  cases e <;> simp only [bandCoord] at h1 h2
  · rw [h2] at h1
    refine Prod.ext (Subtype.ext (mul_left_cancel₀ (a := 1 + 3 / 2 * (q.2 : ℝ)) ?_ ?_))
      (Subtype.ext h2) <;> linarith
  · have hu : (p.2 : ℝ) = q.2 := by linarith
    rw [hu] at h1
    refine Prod.ext (Subtype.ext (mul_left_cancel₀ (a := 5 / 2 - 3 / 2 * (q.2 : ℝ)) ?_ ?_))
      (Subtype.ext hu) <;> linarith

/-- The disc of a vertex fills its part of the square. -/
theorem range_discCoord (v : Option Bool) : range (discCoord v) = discRegion v := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨p, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hp := p.1.2.1
    have hp' := p.1.2.2
    have hq := p.2.2.1
    have hq' := p.2.2.2
    rcases v with _ | _ | _ <;> simp only [discCoord] at h1 h2
    · rcases excess_cases p with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b] at h1 h2 <;>
        exact ⟨abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
          by simp only; linarith⟩
    · exact ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
        by simp only; linarith⟩
    · exact ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith,
        by simp only; linarith⟩
  · intro h
    rcases v with _ | _ | _
    · obtain ⟨h, h0, h1⟩ := h
      obtain ⟨h, h'⟩ := abs_le.1 h
      simp only at h h' h0 h1
      obtain ⟨p, hp⟩ : ∃ p : I × I,
          (p.1 = (x + 1) / 2 ∧ p.2 = y ∧ x ≤ 1 - y / 2 ∧ -x ≤ 1 - y / 2) ∨
          (p.1 = 1 - y / 4 ∧ p.2 = x - 1 + 3 / 2 * y ∧ 1 - y / 2 ≤ x) ∨
          (p.1 = y / 4 ∧ p.2 = -x - 1 + 3 / 2 * y ∧ 1 - y / 2 ≤ -x) := by
        rcases le_total x (1 - y / 2) with hx | hx
        · rcases le_total (-x) (1 - y / 2) with hx' | hx'
          · exact ⟨(⟨(x + 1) / 2, by linarith, by linarith⟩, ⟨y, h0, h1⟩),
              Or.inl ⟨rfl, rfl, hx, hx'⟩⟩
          · exact ⟨(⟨y / 4, by linarith, by linarith⟩,
              ⟨-x - 1 + 3 / 2 * y, by linarith, by linarith⟩), Or.inr (Or.inr ⟨rfl, rfl, hx'⟩)⟩
        · exact ⟨(⟨1 - y / 4, by linarith, by linarith⟩,
            ⟨x - 1 + 3 / 2 * y, by linarith, by linarith⟩), Or.inr (Or.inl ⟨rfl, rfl, hx⟩)⟩
      refine ⟨p, ?_⟩
      rcases excess_cases p with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
        rcases hp with ⟨e, e', e''⟩ | ⟨e, e', e''⟩ | ⟨e, e', e''⟩ <;>
        exact Prod.ext (by simp only [discCoord]; rw [a, b]; linarith)
          (by simp only [discCoord]; rw [a, b]; linarith)
    · exact ⟨(⟨1 - y, by linarith [h.2.2.2], by linarith [h.2.2.1]⟩,
        ⟨x + 4, by linarith [h.1], by linarith [h.2.1]⟩),
        Prod.ext (by simp [discCoord]) (by simp [discCoord])⟩
    · exact ⟨(⟨y, h.2.2.1, h.2.2.2⟩, ⟨4 - x, by linarith [h.2.1], by linarith [h.1]⟩),
        Prod.ext (by simp [discCoord]) (by simp [discCoord])⟩

/-- A band fills its part of the square. -/
theorem range_bandCoord (e : Bool) : range (bandCoord e) = bandRegion e := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨p, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hq := p.2.2.1
    have hq' := p.2.2.2
    cases e <;> simp only [bandCoord] at h1 h2
    · have h3 := mul_nonneg p.1.2.1 (show (0 : ℝ) ≤ 1 + 3 / 2 * y by linarith)
      have h4 := mul_nonneg (sub_nonneg.2 p.1.2.2) (show (0 : ℝ) ≤ 1 + 3 / 2 * y by linarith)
      rw [h2] at h1
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
    · have h3 := mul_nonneg p.1.2.1 (show (0 : ℝ) ≤ 1 + 3 / 2 * y by linarith)
      have h4 := mul_nonneg (sub_nonneg.2 p.1.2.2) (show (0 : ℝ) ≤ 1 + 3 / 2 * y by linarith)
      rw [h2] at h1
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
  · intro h
    cases e
    · obtain ⟨h1, h2, h3, h4⟩ := h
      simp only at h1 h2 h3 h4
      have h5 : 0 < 1 + 3 / 2 * y := by linarith
      refine ⟨(⟨(-x - 2 + 3 / 2 * y) / (1 + 3 / 2 * y), div_nonneg (by linarith) h5.le,
        (div_le_one h5).2 (by linarith)⟩, ⟨y, h3, h4⟩), Prod.ext ?_ rfl⟩
      simp only [bandCoord]
      field_simp
      ring
    · obtain ⟨h1, h2, h3, h4⟩ := h
      simp only at h1 h2 h3 h4
      have h5 : 0 < 1 + 3 / 2 * y := by linarith
      refine ⟨(⟨(x - 2 + 3 / 2 * y) / (1 + 3 / 2 * y), div_nonneg (by linarith) h5.le,
        (div_le_one h5).2 (by linarith)⟩, ⟨1 - y, by linarith, by linarith⟩), Prod.ext ?_ ?_⟩
      · simp only [bandCoord, sub_sub_cancel]
        field_simp
        ring
      · simp [bandCoord]

/-- The coordinates of the square. -/
def box : Set (ℝ × ℝ) := {q | |q.1| ≤ 4 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1}

/-- Different coordinates belong to different points. -/
theorem injOn_point : InjOn point box := fun p hp q hq h => by
  obtain ⟨h1, h2⟩ := point_coord hp
  obtain ⟨h3, h4⟩ := point_coord hq
  rw [h] at h1 h2
  exact Prod.ext (by linarith) (by linarith)

/-- Every point of the square has coordinates. -/
theorem exists_point (w : Square) : ∃ q ∈ box, point q = w := by
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := w
  have h : ((4 * x, (y + 1) / 2) : ℝ × ℝ) ∈ box :=
    ⟨abs_le.2 ⟨by linarith, by linarith⟩, by simp only; linarith, by simp only; linarith⟩
  obtain ⟨h1, h2⟩ := point_coord h
  exact ⟨_, h, Prod.ext (Subtype.ext (h1.trans (by ring))) (Subtype.ext (h2.trans (by ring)))⟩

/-- The discs lie in the square. -/
theorem discRegion_subset (v : Option Bool) : discRegion v ⊆ box := by
  rintro q h
  rcases v with _ | _ | _
  · exact ⟨by linarith [h.1, h.2.1], h.2⟩
  · exact ⟨abs_le.2 ⟨by linarith [h.1], by linarith [h.2.1]⟩, h.2.2⟩
  · exact ⟨abs_le.2 ⟨by linarith [h.1], by linarith [h.2.1]⟩, h.2.2⟩

/-- The bands lie in the square. -/
theorem bandRegion_subset (e : Bool) : bandRegion e ⊆ box := by
  rintro q h
  cases e <;> exact ⟨abs_le.2 ⟨by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2],
    by linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩, h.2.2⟩

/-- The disc of a vertex. -/
def disc (v : Option Bool) : C(I × I, Square) where
  toFun p := point (discCoord v p)
  continuous_toFun := continuous_point.comp (by
    rcases v with _ | _ | _ <;> unfold discCoord <;> simp only [excess] <;> fun_prop)

/-- The bands, on the left and on the right. -/
def band (e : Bool) : C(I × I, Square) where
  toFun p := point (bandCoord e p)
  continuous_toFun := continuous_point.comp (by cases e <;> unfold bandCoord <;> fun_prop)

/-- The vertex at an end of a band: both start at the bottom side. -/
def vertex (h : Bool × Bool) : Option Bool := cond h.2 (some h.1) none

/-- The points of a disc. -/
theorem mem_range_disc {q : ℝ × ℝ} (hq : q ∈ box) (v : Option Bool) :
    point q ∈ range (disc v) ↔ q ∈ discRegion v := by
  rw [← range_discCoord]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, injOn_point (discRegion_subset v (range_discCoord v ▸ mem_range_self p)) hq hp⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, rfl⟩

/-- The points of a band. -/
theorem mem_range_band {q : ℝ × ℝ} (hq : q ∈ box) (e : Bool) :
    point q ∈ range (band e) ↔ q ∈ bandRegion e := by
  rw [← range_bandCoord]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, injOn_point (bandRegion_subset e (range_bandCoord e ▸ mem_range_self p)) hq hp⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p, rfl⟩

/-- The places on the upper sides of the discs at which the ends of the bands are attached. -/
def attach : Bool × Bool → C(I, I)
  | (false, false) => ⟨fun u => ⟨u / 4, by linarith [u.2.1], by linarith [u.2.2]⟩, by fun_prop⟩
  | (true, false) =>
    ⟨fun u => ⟨3 / 4 + u / 4, by linarith [u.2.1], by linarith [u.2.2]⟩, by fun_prop⟩
  | (_, true) => ⟨σ, continuous_symm⟩

/-- The ends of the bands are attached to the discs. -/
theorem band_end (e b : Bool) (u : I) :
    band e (cond b 1 0, u) = disc (vertex (e, b)) (attach (e, b) u, 1) := by
  refine congrArg point ?_
  have hu := u.2.1
  have hu' := u.2.2
  have h0 : (attach (false, false) u : ℝ) = u / 4 := rfl
  have h1 : (attach (true, false) u : ℝ) = 3 / 4 + u / 4 := rfl
  have h2 : (attach (e, true) u : ℝ) = 1 - u := by cases e <;> rfl
  cases b
  · cases e
    · rcases excess_cases (attach (false, false) u, 1) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
        simp only [h0, Icc.coe_one] at a b c <;> refine Prod.ext ?_ ?_ <;>
        simp only [vertex, cond_false, discCoord, bandCoord, h0, a, b, Icc.coe_one,
          Icc.coe_zero] <;>
        linarith
    · rcases excess_cases (attach (true, false) u, 1) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
        simp only [h1, Icc.coe_one] at a b c <;> refine Prod.ext ?_ ?_ <;>
        simp only [vertex, cond_false, discCoord, bandCoord, h1, a, b, Icc.coe_one,
          Icc.coe_zero] <;>
        linarith
  · cases e <;> refine Prod.ext ?_ ?_ <;>
      simp only [vertex, cond_true, discCoord, bandCoord, h2, Icc.coe_one] <;> ring

/-- **The three discs and the two bands form the square.** -/
theorem isFatGraph : FatGraphPaths.IsFatGraph disc band vertex where
  disc_injective v p q h := discCoord_injective v (injOn_point
    (discRegion_subset v (range_discCoord v ▸ mem_range_self p))
    (discRegion_subset v (range_discCoord v ▸ mem_range_self q)) h)
  band_injective e p q h := bandCoord_injective e (injOn_point
    (bandRegion_subset e (range_bandCoord e ▸ mem_range_self p))
    (bandRegion_subset e (range_bandCoord e ▸ mem_range_self q)) h)
  cover := by
    refine eq_univ_of_forall fun w => ?_
    obtain ⟨q, hq, rfl⟩ := exists_point w
    have hd := fun v => mem_range_disc hq v
    have hb := fun e => mem_range_band hq e
    obtain ⟨⟨h1, h2⟩, h3⟩ := And.imp_left abs_le.1 hq
    rcases le_total q.1 (-3) with h | h
    · exact Or.inl (mem_iUnion.2 ⟨some false, (hd _).2 ⟨h1, h, h3⟩⟩)
    rcases le_total 3 q.1 with h' | h'
    · exact Or.inl (mem_iUnion.2 ⟨some true, (hd _).2 ⟨h', h2, h3⟩⟩)
    rcases le_total q.1 (-(2 - 3 / 2 * q.2)) with k | k
    · exact Or.inr (mem_iUnion.2 ⟨false, (hb _).2 ⟨h, k, h3⟩⟩)
    rcases le_total (2 - 3 / 2 * q.2) q.1 with k' | k'
    · exact Or.inr (mem_iUnion.2 ⟨true, (hb _).2 ⟨k', h', h3⟩⟩)
    · exact Or.inl (mem_iUnion.2 ⟨none, (hd _).2 ⟨abs_le.2 ⟨k, k'⟩, h3⟩⟩)
  disc_disjoint v v' h := by
    refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨q, hq, rfl⟩ := exists_point w
    rw [mem_range_disc hq] at hw hw'
    have h0 := hq.2.1
    rcases v with _ | _ | _ <;> rcases v' with _ | _ | _ <;> first
      | exact h rfl
      | exact absurd (abs_le.1 hw.1) fun k => by linarith [k.1, k.2, hw'.1, hw'.2.1]
      | exact absurd (abs_le.1 hw'.1) fun k => by linarith [k.1, k.2, hw.1, hw.2.1]
      | linarith [hw.1, hw.2.1, hw'.1, hw'.2.1]
  band_disjoint e e' h := by
    refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨q, hq, rfl⟩ := exists_point w
    rw [mem_range_band hq] at hw hw'
    have h0 := hq.2.2
    cases e <;> cases e' <;> first
      | exact h rfl
      | linarith [hw.1, hw.2.1, hw'.1, hw'.2.1]
  mem_disc e v p := by
    constructor
    · intro h
      have hp : bandCoord e p ∈ bandRegion e := range_bandCoord e ▸ mem_range_self p
      have h := (mem_range_disc (bandRegion_subset e hp) v).1 h
      obtain ⟨⟨s, hs, hs'⟩, ⟨u, hu, hu'⟩⟩ := p
      have h0 {c : ℝ} (hc : 0 < c) (k : s * c ≤ 0) : s = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_left k hc) hs
      have h1 {c : ℝ} (hc : 0 < c) (k : (1 - s) * c ≤ 0) : s = 1 :=
        le_antisymm hs' (sub_nonpos.1 (nonpos_of_mul_nonpos_left k hc))
      cases e
      · have hc : 0 < 1 + 3 / 2 * u := by linarith
        rcases v with _ | _ | _
        · have := (abs_le.1 h.1).1
          simp only [bandCoord] at this
          exact ⟨false, Subtype.ext (h0 hc (by linarith)), rfl⟩
        · have := h.2.1
          simp only [bandCoord] at this
          exact ⟨true, Subtype.ext (h1 hc (by linarith)), rfl⟩
        · linarith [h.1, hp.2.1, hp.2.2.2]
      · have hc : 0 < 1 + 3 / 2 * (1 - u) := by linarith
        rcases v with _ | _ | _
        · have := (abs_le.1 h.1).2
          simp only [bandCoord] at this
          exact ⟨false, Subtype.ext (h0 hc (by linarith)), rfl⟩
        · linarith [h.2.1, hp.1, hp.2.2.2]
        · have := h.1
          simp only [bandCoord] at this
          exact ⟨true, Subtype.ext (h1 hc (by linarith)), rfl⟩
    · obtain ⟨s, u⟩ := p
      rintro ⟨b, rfl, rfl⟩
      exact ⟨_, (band_end e b u).symm⟩

/-- The square with three edges: the middle part of its bottom side, its left side and its right
side. -/
def surface : ArcMarkedSurface model Square where
  Edge := Option Bool
  edge v := ⟨fun t => disc v (t, 0), by fun_prop⟩
  injective := by
    rintro ⟨v, t⟩ ⟨v', t'⟩ h
    obtain rfl : v = v' := by
      by_contra hv
      exact disjoint_left.1 (isFatGraph.disc_disjoint v v' hv) ⟨_, rfl⟩ ⟨_, h.symm⟩
    exact Prod.ext rfl (congrArg Prod.fst (isFatGraph.disc_injective v h))
  edge_mem v t := by
    have hv : discCoord v (t, 0) ∈ discRegion v := range_discCoord v ▸ mem_range_self _
    obtain ⟨h1, h2⟩ := point_coord (discRegion_subset v hv)
    refine (mem_boundary _).2 ?_
    rcases v with _ | _ | _
    · refine Or.inl (Or.inl (h2.trans ?_))
      rcases excess_cases (t, 0) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
        simp only [Icc.coe_zero] at a b c <;> simp only [discCoord, a, b, Icc.coe_zero] <;>
        linarith [t.2.1, t.2.2]
    · exact Or.inr (Or.inl (h1.trans (by norm_num [discCoord])))
    · exact Or.inr (Or.inr (h1.trans (by norm_num [discCoord])))
  finrank_eq := fact_finrank.out
  compactSpace := inferInstance
  t2Space := inferInstance

end ComplementaryLemmas.FatGraphStar
