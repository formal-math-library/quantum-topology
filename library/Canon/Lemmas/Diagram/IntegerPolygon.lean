/-
Polygons with integer vertices as diagrams of codes.
-/
import Canon.Diagram.Polygonal
import Canon.Lemmas.Diagram.Polygon
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagrams of polygons with integer vertices

Whether a polygon with integer vertices draws a given code is decided by finitely many signs of
integers: two edges that do not meet in a crossing are separated by a coordinate or by the line
of one of them, or follow one another without turning back, and two edges that cross do so in
their midpoints.

## Main definitions and results

* `Diagram.IntPolygon.Draws D u A B ε`: the polygon `u` draws the code `D`, its crossing `c` in
  the midpoints of the edges `A c` and `B c`.
* `Diagram.IntPolygon.Draws.injOn_polygonPoint`,
  `Diagram.IntPolygon.Draws.exists_passage`: its points and its double points.
* `Diagram.IntPolygon.Draws.isDiagramOfPolygons`: the code is the diagram of the scaled polygon.
-/

open Set

noncomputable section

namespace Diagram

namespace IntPolygon

variable {m : ℕ}

/-- The vertices with integer coordinates, scaled by `s`. -/
def vertices (s : ℝ) (u : Fin (m + 1) → ℤ × ℤ × ℤ) (i : Fin (m + 1)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[s * (u i).1, s * (u i).2.1, s * (u i).2.2]

/-- The determinant of the shadows of the vectors from `p` to `q` and from `r` to `t`. -/
def cross (p q r t : ℤ × ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (t.2.1 - r.2.1) - (q.2.1 - p.2.1) * (t.1 - r.1)

/-- The shadows of the segments from `p` to `q` and from `r` to `t` are separated by a coordinate
or by the line of one of them. -/
abbrev SegmentsApart (p q r t : ℤ × ℤ × ℤ) : Prop :=
  max p.1 q.1 < min r.1 t.1 ∨ max r.1 t.1 < min p.1 q.1 ∨
    max p.2.1 q.2.1 < min r.2.1 t.2.1 ∨ max r.2.1 t.2.1 < min p.2.1 q.2.1 ∨
    (0 < cross p q p r ∧ 0 < cross p q p t) ∨ (cross p q p r < 0 ∧ cross p q p t < 0) ∨
    (0 < cross r t r p ∧ 0 < cross r t r q) ∨ (cross r t r p < 0 ∧ cross r t r q < 0)

/-- The polygon does not turn back on itself at the vertex after `i`. -/
abbrev Corner (u : Fin (m + 1) → ℤ × ℤ × ℤ) (i : Fin (m + 1)) : Prop :=
  cross (u i) (u (i + 1)) (u (i + 1)) (u (i + 1 + 1)) ≠ 0 ∨
    0 < ((u (i + 1)).1 - (u i).1) * ((u (i + 1 + 1)).1 - (u (i + 1)).1) +
      ((u (i + 1)).2.1 - (u i).2.1) * ((u (i + 1 + 1)).2.1 - (u (i + 1)).2.1)

/-- The direction in which a dart leaves, computed with integers. -/
def direction {n : ℕ} (u : Fin (m + 1) → ℤ × ℤ × ℤ) (A B : Fin n → Fin (m + 1))
    (ε : Fin n → ℤˣ) (d : Fin n × ZMod 4) : ℤ :=
  if 0 < cross (u (A d.1)) (u (A d.1 + 1)) (u (B d.1)) (u (B d.1 + 1)) then
    if d.2 = 0 ∨ d.2 = 1 then (ε d.1 : ℤ) else -(ε d.1 : ℤ)
  else if d.2 = 0 ∨ d.2 = 3 then (ε d.1 : ℤ) else -(ε d.1 : ℤ)

/-- The edge on which a dart lies. -/
def passage {n : ℕ} (A B : Fin n → Fin (m + 1)) (d : Fin n × ZMod 4) : Fin (m + 1) :=
  if d.2 = 0 ∨ d.2 = 2 then A d.1 else B d.1

/-- The number of edges from `i` to `j` in the direction `τ`. -/
def gap (τ : ℤ) (i j : Fin (m + 1)) : ℤ :=
  (τ * ((j : ℕ) - (i : ℕ) : ℤ)) % ((m : ℤ) + 1)

/-- The polygon with the vertices `u` draws the code `D`: the passages of the crossing `c` are
the midpoints of the edges `A c` and `B c`, the latter above, and `ε c` is the direction in which
the dart `0` leaves. -/
structure Draws (D : PD) (u : Fin (m + 1) → ℤ × ℤ × ℤ) (A B : Fin D.numCrossings → Fin (m + 1))
    (ε : Fin D.numCrossings → ℤˣ) : Prop where
  /-- No edge is vertical. -/
  horizontal : ∀ i, (u i).1 ≠ (u (i + 1)).1 ∨ (u i).2.1 ≠ (u (i + 1)).2.1
  /-- Two edges cross, follow one another or are apart. -/
  apart : ∀ i j, i < j → (∃ c, (A c = i ∧ B c = j) ∨ (A c = j ∧ B c = i)) ∨
    (j = i + 1 ∧ Corner u i) ∨ (i = j + 1 ∧ Corner u j) ∨
    SegmentsApart (u i) (u (i + 1)) (u j) (u (j + 1))
  /-- The two edges of a crossing cross in their midpoints, the second above. -/
  crossing : ∀ c, (u (A c)).1 + (u (A c + 1)).1 = (u (B c)).1 + (u (B c + 1)).1 ∧
    (u (A c)).2.1 + (u (A c + 1)).2.1 = (u (B c)).2.1 + (u (B c + 1)).2.1 ∧
    cross (u (A c)) (u (A c + 1)) (u (B c)) (u (B c + 1)) ≠ 0 ∧
    (u (A c)).2.2 + (u (A c + 1)).2.2 < (u (B c)).2.2 + (u (B c + 1)).2.2 ∧ D.oddOver c = true
  /-- Every passage has an edge of its own. -/
  injective : Function.Injective (Sum.elim A B)
  /-- The arcs lead to the next passage. -/
  next : ∀ d, direction u A B ε (D.edge d) = -direction u A B ε d ∧
    0 < gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ∧
    ∀ c, (gap (direction u A B ε d) (passage A B d) (A c) = 0 ∨
        gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ≤
          gap (direction u A B ε d) (passage A B d) (A c)) ∧
      (gap (direction u A B ε d) (passage A B d) (B c) = 0 ∨
        gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ≤
          gap (direction u A B ε d) (passage A B d) (B c))
  /-- The code has a crossing. -/
  pos : 0 < D.numCrossings
  /-- The code has no loop. -/
  loops : D.loops = 0

/-- Two points of separated segments have different shadows. -/
theorem SegmentsApart.not_eq {p q r t : ℤ × ℤ × ℤ} (h : SegmentsApart p q r t) {x y : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    (h0 : (1 - x) * (p.1 : ℝ) + x * q.1 = (1 - y) * r.1 + y * t.1)
    (h1 : (1 - x) * (p.2.1 : ℝ) + x * q.2.1 = (1 - y) * r.2.1 + y * t.2.1) : False := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have key : ∀ a b c d : ℤ, max a b < min c d →
      (1 - x) * (a : ℝ) + x * b < (1 - y) * c + y * d ∧
      (1 - y) * (a : ℝ) + y * b < (1 - x) * c + x * d := by
    intro a b c d hh
    have hh' : ((max a b : ℤ) : ℝ) < ((min c d : ℤ) : ℝ) := Int.cast_lt.2 hh
    push_cast at hh'
    have := le_max_left (a : ℝ) b
    have := le_max_right (a : ℝ) b
    have := min_le_left (c : ℝ) d
    have := min_le_right (c : ℝ) d
    constructor <;> nlinarith
  have side : ∀ P Q R T : ℤ × ℤ × ℤ, ∀ s t : ℝ, 0 ≤ t → t < 1 →
      (1 - s) * (P.1 : ℝ) + s * Q.1 = (1 - t) * R.1 + t * T.1 →
      (1 - s) * (P.2.1 : ℝ) + s * Q.2.1 = (1 - t) * R.2.1 + t * T.2.1 →
      ¬ ((0 < cross P Q P R ∧ 0 < cross P Q P T) ∨ (cross P Q P R < 0 ∧ cross P Q P T < 0)) := by
    intro P Q R T s t ht0 ht1 e0 e1 hh
    have e : (1 - t) * (cross P Q P R : ℝ) + t * (cross P Q P T) = 0 := by
      simp only [cross]
      push_cast
      linear_combination ((Q.2.1 : ℝ) - P.2.1) * e0 - ((Q.1 : ℝ) - P.1) * e1
    rcases hh with ⟨a, b⟩ | ⟨a, b⟩
    · have a' : (0 : ℝ) < cross P Q P R := Int.cast_pos.2 a
      have b' : (0 : ℝ) < cross P Q P T := Int.cast_pos.2 b
      nlinarith
    · have a' : (cross P Q P R : ℝ) < 0 := Int.cast_lt_zero.2 a
      have b' : (cross P Q P T : ℝ) < 0 := Int.cast_lt_zero.2 b
      nlinarith
  rcases h with h | h | h | h | h | h | h | h
  · exact (key _ _ _ _ h).1.ne h0
  · exact (key _ _ _ _ h).2.ne h0.symm
  · exact (key _ _ _ _ h).1.ne h1
  · exact (key _ _ _ _ h).2.ne h1.symm
  · exact side p q r t x y hy0 hy1 h0 h1 (Or.inl h)
  · exact side p q r t x y hy0 hy1 h0 h1 (Or.inr h)
  · exact side r t p q y x hx0 hx1 h0.symm h1.symm (Or.inl h)
  · exact side r t p q y x hx0 hx1 h0.symm h1.symm (Or.inr h)

/-- Two consecutive edges that do not turn back meet only in their common vertex. -/
theorem Corner.not_eq {u : Fin (m + 1) → ℤ × ℤ × ℤ} {i : Fin (m + 1)} (h : Corner u i)
    (hi : (u i).1 ≠ (u (i + 1)).1 ∨ (u i).2.1 ≠ (u (i + 1)).2.1)
    {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : 0 ≤ y)
    (h0 : (1 - x) * ((u i).1 : ℝ) + x * (u (i + 1)).1 =
      (1 - y) * (u (i + 1)).1 + y * (u (i + 1 + 1)).1)
    (h1 : (1 - x) * ((u i).2.1 : ℝ) + x * (u (i + 1)).2.1 =
      (1 - y) * (u (i + 1)).2.1 + y * (u (i + 1 + 1)).2.1) : False := by
  set a0 : ℝ := ((u (i + 1)).1 : ℝ) - (u i).1 with ha0
  set a1 : ℝ := ((u (i + 1)).2.1 : ℝ) - (u i).2.1 with ha1
  set b0 : ℝ := ((u (i + 1 + 1)).1 : ℝ) - (u (i + 1)).1 with hb0
  set b1 : ℝ := ((u (i + 1 + 1)).2.1 : ℝ) - (u (i + 1)).2.1 with hb1
  have e0 : (x - 1) * a0 = y * b0 := by rw [ha0, hb0]; linear_combination h0
  have e1 : (x - 1) * a1 = y * b1 := by rw [ha1, hb1]; linear_combination h1
  rcases h with h | h
  · have h' : ((cross (u i) (u (i + 1)) (u (i + 1)) (u (i + 1 + 1)) : ℤ) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.2 h
    have e : ((cross (u i) (u (i + 1)) (u (i + 1)) (u (i + 1 + 1)) : ℤ) : ℝ) =
        a0 * b1 - a1 * b0 := by
      simp only [cross, ha0, ha1, hb0, hb1]
      push_cast
      ring
    have : (x - 1) * (a0 * b1 - a1 * b0) = 0 := by linear_combination b1 * e0 - b0 * e1
    rw [e] at h'
    rcases mul_eq_zero.1 this with hh | hh
    · linarith [hx.2]
    · exact h' hh
  · have h' : 0 < a0 * b0 + a1 * b1 := by
      rw [ha0, ha1, hb0, hb1]
      exact_mod_cast h
    have hpos : 0 < a0 * a0 + a1 * a1 := by
      rcases hi with hi | hi
      · have : a0 ≠ 0 := sub_ne_zero.2 (Int.cast_injective.ne hi.symm)
        nlinarith [mul_self_pos.2 this, mul_self_nonneg a1]
      · have : a1 ≠ 0 := sub_ne_zero.2 (Int.cast_injective.ne hi.symm)
        nlinarith [mul_self_pos.2 this, mul_self_nonneg a0]
    have e : (x - 1) * (a0 * a0 + a1 * a1) = y * (a0 * b0 + a1 * b1) := by
      linear_combination a0 * e0 + a1 * e1
    nlinarith [mul_nonneg hy h'.le, hx.2]

namespace Draws

variable {D : PD} {u : Fin (m + 1) → ℤ × ℤ × ℤ} {A B : Fin D.numCrossings → Fin (m + 1)}
  {ε : Fin D.numCrossings → ℤˣ} {s : ℝ} (h : Draws D u A B ε) (hs : 0 < s)

/-- The passage on the edge `i` in its midpoint. -/
def mid (i : Fin (m + 1)) : (Σ _ : Fin 1, Fin (m + 1)) × ℝ := (⟨0, i⟩, 1 / 2)

/-- The coordinates of a point of the polygon. -/
theorem point_eq (i : Fin (m + 1)) (x : ℝ) :
    polygonPoint (fun _ : Fin 1 => vertices s u) (⟨0, i⟩, x) 0 =
        s * ((1 - x) * (u i).1 + x * (u (i + 1)).1) ∧
    polygonPoint (fun _ : Fin 1 => vertices s u) (⟨0, i⟩, x) 1 =
        s * ((1 - x) * (u i).2.1 + x * (u (i + 1)).2.1) ∧
    polygonPoint (fun _ : Fin 1 => vertices s u) (⟨0, i⟩, x) 2 =
        s * ((1 - x) * (u i).2.2 + x * (u (i + 1)).2.2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [polygonPoint_apply (m := fun _ : Fin 1 => m) (fun _ : Fin 1 => vertices s u) 0 i x] <;>
    simp [vertices] <;> ring

include h hs in
/-- Two different points with the same shadow are the two passages of a crossing. -/
theorem exists_passage {p q : (Σ _ : Fin 1, Fin (m + 1)) × ℝ}
    (hp : p.2 ∈ Ico (0 : ℝ) 1) (hq : q.2 ∈ Ico (0 : ℝ) 1) (hne : p ≠ q)
    (he : polygonShadow (polygonPoint (fun _ : Fin 1 => vertices s u) p) =
      polygonShadow (polygonPoint (fun _ : Fin 1 => vertices s u) q)) :
    ∃ c, (p = mid (A c) ∧ q = mid (B c)) ∨ (p = mid (B c) ∧ q = mid (A c)) := by
  obtain ⟨⟨p0, i⟩, x⟩ := p
  obtain ⟨⟨q0, j⟩, y⟩ := q
  obtain rfl : p0 = 0 := Subsingleton.elim _ _
  obtain rfl : q0 = 0 := Subsingleton.elim _ _
  simp only [polygonShadow, Prod.ext_iff, (point_eq i x).1, (point_eq i x).2.1,
    (point_eq j y).1, (point_eq j y).2.1, mul_right_inj' hs.ne'] at he
  obtain ⟨h0, h1⟩ := he
  have hmid : ∀ c, ∀ x y : ℝ,
      (1 - x) * ((u (A c)).1 : ℝ) + x * (u (A c + 1)).1 =
        (1 - y) * (u (B c)).1 + y * (u (B c + 1)).1 →
      (1 - x) * ((u (A c)).2.1 : ℝ) + x * (u (A c + 1)).2.1 =
        (1 - y) * (u (B c)).2.1 + y * (u (B c + 1)).2.1 → x = 1 / 2 ∧ y = 1 / 2 := by
    intro c x y e0 e1
    obtain ⟨m0, m1, hc, -, -⟩ := h.crossing c
    have hc' : ((cross (u (A c)) (u (A c + 1)) (u (B c)) (u (B c + 1)) : ℤ) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.2 hc
    have m0' : ((u (A c)).1 : ℝ) + (u (A c + 1)).1 = (u (B c)).1 + (u (B c + 1)).1 := by
      exact_mod_cast m0
    have m1' : ((u (A c)).2.1 : ℝ) + (u (A c + 1)).2.1 = (u (B c)).2.1 + (u (B c + 1)).2.1 := by
      exact_mod_cast m1
    simp only [cross] at hc'
    push_cast at hc'
    constructor
    · have := mul_left_cancel₀ hc' (a := (((u (A c + 1)).1 : ℝ) - (u (A c)).1) *
          (((u (B c + 1)).2.1 : ℝ) - (u (B c)).2.1) - (((u (A c + 1)).2.1 : ℝ) - (u (A c)).2.1) *
          (((u (B c + 1)).1 : ℝ) - (u (B c)).1)) (b := x) (c := 1 / 2) (by
        linear_combination (((u (B c + 1)).2.1 : ℝ) - (u (B c)).2.1) * (e0 - m0' / 2) -
          (((u (B c + 1)).1 : ℝ) - (u (B c)).1) * (e1 - m1' / 2))
      exact this
    · have := mul_left_cancel₀ hc' (a := (((u (A c + 1)).1 : ℝ) - (u (A c)).1) *
          (((u (B c + 1)).2.1 : ℝ) - (u (B c)).2.1) - (((u (A c + 1)).2.1 : ℝ) - (u (A c)).2.1) *
          (((u (B c + 1)).1 : ℝ) - (u (B c)).1)) (b := y) (c := 1 / 2) (by
        linear_combination (((u (A c + 1)).2.1 : ℝ) - (u (A c)).2.1) * (e0 - m0' / 2) -
          (((u (A c + 1)).1 : ℝ) - (u (A c)).1) * (e1 - m1' / 2))
      exact this
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases h.apart i j hij with ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | hc
    · obtain ⟨rfl, rfl⟩ := hmid c x y h0 h1
      exact ⟨c, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := hmid c y x h0.symm h1.symm
      exact ⟨c, Or.inr ⟨rfl, rfl⟩⟩
    · exact (hc.not_eq (h.horizontal i) hp hq.1 h0 h1).elim
    · exact (hc.not_eq (h.horizontal j) hq hp.1 h0.symm h1.symm).elim
    · exact (hc.not_eq hp hq h0 h1).elim
  · subst hij
    refine absurd ?_ hne
    have : x = y := by
      rcases h.horizontal i with hh | hh
      · have hh' : ((u (i + 1)).1 : ℝ) - (u i).1 ≠ 0 :=
          sub_ne_zero.2 (Int.cast_injective.ne hh.symm)
        exact mul_left_cancel₀ hh' (by linear_combination h0)
      · have hh' : ((u (i + 1)).2.1 : ℝ) - (u i).2.1 ≠ 0 :=
          sub_ne_zero.2 (Int.cast_injective.ne hh.symm)
        exact mul_left_cancel₀ hh' (by linear_combination h1)
    rw [this]
  · rcases h.apart j i hij with ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | hc
    · obtain ⟨rfl, rfl⟩ := hmid c y x h0.symm h1.symm
      exact ⟨c, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := hmid c x y h0 h1
      exact ⟨c, Or.inl ⟨rfl, rfl⟩⟩
    · exact (hc.not_eq (h.horizontal j) hq hp.1 h0.symm h1.symm).elim
    · exact (hc.not_eq (h.horizontal i) hp hq.1 h0 h1).elim
    · exact (hc.not_eq hq hp h0.symm h1.symm).elim

include h hs in
/-- The passage on the second edge is the higher one. -/
theorem height_lt (c : Fin D.numCrossings) :
    polygonPoint (fun _ : Fin 1 => vertices s u) (mid (A c)) 2 <
      polygonPoint (fun _ : Fin 1 => vertices s u) (mid (B c)) 2 := by
  rw [mid, mid, (point_eq _ _).2.2, (point_eq _ _).2.2]
  refine mul_lt_mul_of_pos_left ?_ hs
  have : ((u (A c)).2.2 : ℝ) + (u (A c + 1)).2.2 < (u (B c)).2.2 + (u (B c + 1)).2.2 := by
    exact_mod_cast (h.crossing c).2.2.2.1
  linarith

include h hs in
/-- The polygon is simple. -/
theorem injOn_polygonPoint :
    InjOn (polygonPoint fun _ : Fin 1 => vertices s u) (univ ×ˢ Ico (0 : ℝ) 1) := by
  intro p hp q hq he
  by_contra hne
  obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    h.exists_passage hs hp.2 hq.2 hne (congrArg polygonShadow he) <;>
    have := h.height_lt hs c <;> rw [he] at this <;> exact lt_irrefl _ this

/-- The turn of two edges. -/
theorem polygonTurn_eq (i j : Fin (m + 1)) :
    polygonTurn (fun _ : Fin 1 => vertices s u) ⟨0, i⟩ ⟨0, j⟩ =
      s ^ 2 * (cross (u i) (u (i + 1)) (u j) (u (j + 1)) : ℤ) := by
  simp only [polygonTurn, vertices, cross]
  simp
  ring

include h hs in
/-- The directions of the darts. -/
theorem dartDirection_eq (d : D.Dart) : dartDirection (fun _ : Fin 1 => vertices s u)
    (fun c => mid (A c)) (fun c => mid (B c)) ε d = direction u A B ε d := by
  obtain ⟨c, i⟩ := d
  have ht := polygonTurn_eq (u := u) (s := s) (A c) (B c)
  rcases lt_or_gt_of_ne (h.crossing c).2.2.1 with hc | hc
  · have hneg : polygonTurn (fun _ : Fin 1 => vertices s u) (mid (A c)).1 (mid (B c)).1 < 0 := by
      rw [mid, mid, ht]
      exact mul_neg_of_pos_of_neg (by positivity) (Int.cast_lt_zero.2 hc)
    rw [Diagram.dartDirection_of_neg (v := fun _ : Fin 1 => vertices s u) (a := fun c => mid (A c))
      (b := fun c => mid (B c)) (ε := ε) (c := c) i hneg, direction, if_neg (not_lt.2 hc.le)]
  · have hpos : 0 < polygonTurn (fun _ : Fin 1 => vertices s u) (mid (A c)).1 (mid (B c)).1 := by
      rw [mid, mid, ht]
      exact mul_pos (by positivity) (Int.cast_pos.2 hc)
    rw [Diagram.dartDirection_of_pos (v := fun _ : Fin 1 => vertices s u) (a := fun c => mid (A c))
      (b := fun c => mid (B c)) (ε := ε) (c := c) i hpos, direction, if_pos hc]

/-- The passage of a dart. -/
theorem dartPassage_eq (d : D.Dart) :
    dartPassage (fun c => mid (A c)) (fun c => mid (B c)) d = mid (passage A B d) := by
  unfold dartPassage passage
  split <;> rfl

/-- The place of a midpoint. -/
theorem polygonPlace_mid (i : Fin (m + 1)) :
    polygonPlace (mid i : (Σ _ : Fin 1, Fin (m + 1)) × ℝ) = (i : ℕ) + 1 / 2 :=
  rfl

include h hs in
/-- **The code is the diagram of the polygon.** -/
theorem isDiagramOfPolygons : D.IsDiagramOfPolygons (fun _ : Fin 1 => vertices s u) := by
  refine ⟨h.injOn_polygonPoint hs, fun c => mid (A c), fun c => mid (B c), ε, ?_, fun c => ?_,
    fun p hp q hq hne he => h.exists_passage hs hp.2 hq.2 hne he, fun d => ?_, ?_⟩
  · have hmid : Function.Injective (mid : Fin (m + 1) → _) := fun i j e =>
      eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Prod.fst e)).2
    have : Sum.elim (fun c => mid (A c)) (fun c => mid (B c)) = mid ∘ Sum.elim A B := by
      ext x <;> cases x <;> rfl
    rw [this]
    exact hmid.comp h.injective
  · obtain ⟨m0, m1, hc, -, ho⟩ := h.crossing c
    refine ⟨by norm_num [mid], by norm_num [mid], ?_, ?_, ?_⟩
    · simp only [polygonShadow, mid, (point_eq (A c) _).1, (point_eq (A c) _).2.1,
        (point_eq (B c) _).1, (point_eq (B c) _).2.1]
      have m0' : ((u (A c)).1 : ℝ) + (u (A c + 1)).1 = (u (B c)).1 + (u (B c + 1)).1 := by
        exact_mod_cast m0
      have m1' : ((u (A c)).2.1 : ℝ) + (u (A c + 1)).2.1 =
          (u (B c)).2.1 + (u (B c + 1)).2.1 := by exact_mod_cast m1
      exact Prod.ext (by linear_combination s / 2 * m0') (by linear_combination s / 2 * m1')
    · show polygonTurn (fun _ : Fin 1 => vertices s u) ⟨0, A c⟩ ⟨0, B c⟩ ≠ 0
      rw [polygonTurn_eq]
      exact mul_ne_zero (pow_ne_zero _ hs.ne') (Int.cast_ne_zero.2 hc)
    · simp [ho, h.height_lt hs c]
  · obtain ⟨h1, h2, h3⟩ := h.next d
    rw [h.dartDirection_eq hs, h.dartDirection_eq hs, dartPassage_eq, dartPassage_eq]
    refine ⟨rfl, h1, ?_⟩
    set τ := direction u A B ε d with hτ
    set i := passage A B d
    set j := passage A B (D.edge d)
    set g := gap τ i j with hg
    have hτ2 : τ * τ = 1 := by
      have hu := Int.units_eq_one_or (ε d.1)
      simp only [hτ, direction]
      split_ifs <;> rcases hu with e | e <;> simp [e]
    have hN : (0 : ℤ) < (m : ℤ) + 1 := by positivity
    set q := (τ * ((j : ℕ) - (i : ℕ) : ℤ)) / ((m : ℤ) + 1)
    have hdiv : g + ((m : ℤ) + 1) * q = τ * ((j : ℕ) - (i : ℕ) : ℤ) :=
      Int.emod_add_mul_ediv _ _
    refine ⟨-(τ * q), ?_, ?_⟩
    · have e : τ * ((j : ℕ) + -(τ * q) * ((m : ℤ) + 1) - (i : ℕ)) = g := by
        linear_combination -hdiv - q * ((m : ℤ) + 1) * hτ2
      have e' : (τ : ℝ) * (((j : ℕ) : ℝ) + ((-(τ * q) : ℤ) : ℝ) * ((m : ℝ) + 1) - (i : ℕ)) =
          g := by exact_mod_cast e
      have h2' : (0 : ℝ) < g := Int.cast_pos.2 h2
      rw [polygonPlace_mid, polygonPlace_mid]
      have e2 : (τ : ℝ) * (((j : ℕ) : ℝ) + 1 / 2 + ((-(τ * q) : ℤ) : ℝ) * ((m : ℝ) + 1) -
          (((i : ℕ) : ℝ) + 1 / 2)) = g := by linear_combination e'
      rw [e2]
      exact h2'
    · rintro y ⟨p, ⟨⟨c, hp⟩, -⟩, rfl⟩ w ⟨hw1, hw2⟩
      obtain ⟨k, hpk, hk⟩ : ∃ k, p = mid k ∧ (gap τ i k = 0 ∨ g ≤ gap τ i k) := by
        rcases hp with rfl | rfl
        exacts [⟨A c, rfl, (h3 c).1⟩, ⟨B c, rfl, (h3 c).2⟩]
      subst hpk
      rw [polygonPlace_mid, polygonPlace_mid] at hw1 hw2
      set x : ℤ := τ * ((k : ℕ) + w * ((m : ℤ) + 1) - (i : ℕ)) with hx
      have e : τ * ((j : ℕ) + -(τ * q) * ((m : ℤ) + 1) - (i : ℕ)) = g := by
        linear_combination -hdiv - q * ((m : ℤ) + 1) * hτ2
      have hx1 : 0 < x := by
        have : (0 : ℝ) < (x : ℝ) := by
          rw [hx]
          push_cast
          linear_combination hw1
        exact_mod_cast this
      have hx2 : x < g := by
        have e' : (τ : ℝ) * (((j : ℕ) : ℝ) + ((-(τ * q) : ℤ) : ℝ) * ((m : ℝ) + 1) - (i : ℕ)) =
            g := by exact_mod_cast e
        have : (x : ℝ) < (g : ℝ) := by
          rw [hx]
          push_cast at hw2 e' ⊢
          linear_combination hw2 + e'
        exact_mod_cast this
      have hgN : g < (m : ℤ) + 1 := Int.emod_lt_of_pos _ hN
      have hgx : gap τ i k = x := by
        rw [gap, ← Int.emod_eq_of_lt hx1.le (hx2.trans hgN)]
        refine (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 ?_)
        rw [hx, show τ * ((k : ℕ) - (i : ℕ) : ℤ) - τ * ((k : ℕ) + w * ((m : ℤ) + 1) - (i : ℕ)) =
          ((m : ℤ) + 1) * (-(τ * w)) by ring]
        exact Int.mul_emod_right _ _
      rcases hk with hk | hk <;> omega
  · rw [h.loops, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact (hj ⟨0, h.pos⟩).1 (Subsingleton.elim _ _)

end Draws

end IntPolygon

end Diagram
