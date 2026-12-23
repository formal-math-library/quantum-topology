/-
Several integer polygons drawing a code, with the polygon of every passage.
-/
import Canon.Lemmas.Diagram.IntegerPolygon
import Canon.Lemmas.Diagram.NumberedUnique.Marking
import Canon.Lemmas.Diagram.PolygonSmooth

/-!
# Links of integer polygons drawing a code

As for one polygon, the edges that do not meet in a crossing are separated by signs of integers
and the crossings are in midpoints.  The smooth links near two such systems of polygons for one
code are isotopic, the polygons being matched through the passages of the code.

## Main definitions and results

* `Diagram.IntPolygons.Draws`: polygons that draw a code, a decidable condition.
* `Diagram.IntPolygons.Draws.exists_isotopicB`: two drawings of one code.
-/

open Set

open scoped Manifold

noncomputable section

namespace Diagram.IntPolygons

variable {k : ℕ} {m : Fin k → ℕ} {n : ℕ}

/-- The first end of an edge. -/
def tail (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) (p : Σ j : Fin k, Fin (m j + 1)) :
    ℤ × ℤ × ℤ :=
  u p.1 p.2

/-- The second end of an edge. -/
def head (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) (p : Σ j : Fin k, Fin (m j + 1)) :
    ℤ × ℤ × ℤ :=
  u p.1 (p.2 + 1)

/-- The turn of two edges in integers. -/
def turn (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) (p q : Σ j : Fin k, Fin (m j + 1)) : ℤ :=
  IntPolygon.cross (tail u p) (head u p) (tail u q) (head u q)

/-- The edge `q` follows `p` without turning back. -/
def Follows (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) (p q : Σ j : Fin k, Fin (m j + 1)) :
    Prop :=
  q = ⟨p.1, p.2 + 1⟩ ∧ IntPolygon.Corner (u p.1) p.2

instance (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) (p q : Σ j : Fin k, Fin (m j + 1)) :
    Decidable (Follows u p q) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The edge on which a dart lies. -/
def passage (A B : Fin n → Σ j : Fin k, Fin (m j + 1)) (d : Fin n × ZMod 4) :
    Σ j : Fin k, Fin (m j + 1) :=
  if d.2 = 0 ∨ d.2 = 2 then A d.1 else B d.1

/-- The direction in which a dart leaves. -/
def direction (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ)
    (A B : Fin n → Σ j : Fin k, Fin (m j + 1)) (ε : Fin n → ℤˣ) (d : Fin n × ZMod 4) : ℤ :=
  if 0 < turn u (A d.1) (B d.1) then
    if d.2 = 0 ∨ d.2 = 1 then (ε d.1 : ℤ) else -(ε d.1 : ℤ)
  else if d.2 = 0 ∨ d.2 = 3 then (ε d.1 : ℤ) else -(ε d.1 : ℤ)

/-- The number of edges from `p` to `q` in the direction `τ`, along the polygon of `p`. -/
def gap (τ : ℤ) (p q : Σ j : Fin k, Fin (m j + 1)) : ℤ :=
  (τ * ((q.2 : ℕ) - (p.2 : ℕ) : ℤ)) % ((m p.1 : ℤ) + 1)

/-- The polygons `u` draw the code `D`: the passages of the crossing `c` are the midpoints of the
edges `A c` and `B c`, the latter above, and `ε c` is the direction in which the dart `0`
leaves. -/
structure Draws (D : PD) (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ)
    (A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)) (ε : Fin D.numCrossings → ℤˣ) :
    Prop where
  /-- No edge is vertical. -/
  horizontal : ∀ p, (tail u p).1 ≠ (head u p).1 ∨ (tail u p).2.1 ≠ (head u p).2.1
  /-- Two edges cross, follow one another or are apart. -/
  apart : ∀ p q, p = q ∨ (∃ c, (A c = p ∧ B c = q) ∨ (A c = q ∧ B c = p)) ∨
    Follows u p q ∨ Follows u q p ∨
    IntPolygon.SegmentsApart (tail u p) (head u p) (tail u q) (head u q)
  /-- The two edges of a crossing cross in their midpoints, the second above. -/
  crossing : ∀ c, (tail u (A c)).1 + (head u (A c)).1 = (tail u (B c)).1 + (head u (B c)).1 ∧
    (tail u (A c)).2.1 + (head u (A c)).2.1 = (tail u (B c)).2.1 + (head u (B c)).2.1 ∧
    turn u (A c) (B c) ≠ 0 ∧
    (tail u (A c)).2.2 + (head u (A c)).2.2 < (tail u (B c)).2.2 + (head u (B c)).2.2 ∧
    D.oddOver c = true
  /-- Every passage has an edge of its own. -/
  injective : Function.Injective (Sum.elim A B)
  /-- The arcs lead to the next passage on the same polygon. -/
  next : ∀ d, (passage A B (D.edge d)).1 = (passage A B d).1 ∧
    direction u A B ε (D.edge d) = -direction u A B ε d ∧
    0 < gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ∧
    ∀ c, ((A c).1 ≠ (passage A B d).1 ∨
        gap (direction u A B ε d) (passage A B d) (A c) = 0 ∨
        gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ≤
          gap (direction u A B ε d) (passage A B d) (A c)) ∧
      ((B c).1 ≠ (passage A B d).1 ∨
        gap (direction u A B ε d) (passage A B d) (B c) = 0 ∨
        gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ≤
          gap (direction u A B ε d) (passage A B d) (B c))
  /-- Every polygon has a passage. -/
  covered : ∀ j, ∃ c, (A c).1 = j ∨ (B c).1 = j
  /-- The code has no loop. -/
  loops : D.loops = 0

instance (D : PD) (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ)
    (A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)) (ε : Fin D.numCrossings → ℤˣ) :
    Decidable (Draws D u A B ε) :=
  decidable_of_iff ((∀ p, (tail u p).1 ≠ (head u p).1 ∨ (tail u p).2.1 ≠ (head u p).2.1) ∧
      (∀ p q, p = q ∨ (∃ c, (A c = p ∧ B c = q) ∨ (A c = q ∧ B c = p)) ∨
        Follows u p q ∨ Follows u q p ∨
        IntPolygon.SegmentsApart (tail u p) (head u p) (tail u q) (head u q)) ∧
      (∀ c, (tail u (A c)).1 + (head u (A c)).1 = (tail u (B c)).1 + (head u (B c)).1 ∧
        (tail u (A c)).2.1 + (head u (A c)).2.1 = (tail u (B c)).2.1 + (head u (B c)).2.1 ∧
        turn u (A c) (B c) ≠ 0 ∧
        (tail u (A c)).2.2 + (head u (A c)).2.2 < (tail u (B c)).2.2 + (head u (B c)).2.2 ∧
        D.oddOver c = true) ∧
      Function.Injective (Sum.elim A B) ∧
      (∀ d, (passage A B (D.edge d)).1 = (passage A B d).1 ∧
        direction u A B ε (D.edge d) = -direction u A B ε d ∧
        0 < gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ∧
        ∀ c, ((A c).1 ≠ (passage A B d).1 ∨
            gap (direction u A B ε d) (passage A B d) (A c) = 0 ∨
            gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ≤
              gap (direction u A B ε d) (passage A B d) (A c)) ∧
          ((B c).1 ≠ (passage A B d).1 ∨
            gap (direction u A B ε d) (passage A B d) (B c) = 0 ∨
            gap (direction u A B ε d) (passage A B d) (passage A B (D.edge d)) ≤
              gap (direction u A B ε d) (passage A B d) (B c))) ∧
      (∀ j, ∃ c, (A c).1 = j ∨ (B c).1 = j) ∧ D.loops = 0)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- The vertices scaled by `s`. -/
def vertices (s : ℝ) (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ) (j : Fin k) :
    Fin (m j + 1) → EuclideanSpace ℝ (Fin 3) :=
  IntPolygon.vertices s (u j)

/-- The passage on an edge in its midpoint. -/
def mid (p : Σ j : Fin k, Fin (m j + 1)) : (Σ j : Fin k, Fin (m j + 1)) × ℝ := (p, 1 / 2)

/-- The place of a midpoint. -/
theorem polygonPlace_mid (p : Σ j : Fin k, Fin (m j + 1)) :
    polygonPlace (mid p) = (p.2 : ℕ) + 1 / 2 :=
  rfl

variable {s : ℝ} {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ}

/-- The coordinates of a point of the polygons. -/
theorem point_eq (p : Σ j : Fin k, Fin (m j + 1)) (x : ℝ) :
    polygonPoint (vertices s u) (p, x) 0 = s * ((1 - x) * (tail u p).1 + x * (head u p).1) ∧
    polygonPoint (vertices s u) (p, x) 1 = s * ((1 - x) * (tail u p).2.1 + x * (head u p).2.1) ∧
    polygonPoint (vertices s u) (p, x) 2 =
      s * ((1 - x) * (tail u p).2.2 + x * (head u p).2.2) := by
  obtain ⟨j, i⟩ := p
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [polygonPoint_apply (vertices s u) j i x] <;>
    simp [vertices, IntPolygon.vertices, tail, head] <;> ring

/-- The turn of two edges. -/
theorem polygonTurn_eq (p q : Σ j : Fin k, Fin (m j + 1)) :
    polygonTurn (vertices s u) p q = s ^ 2 * (turn u p q : ℤ) := by
  simp only [polygonTurn, turn, IntPolygon.cross, vertices, IntPolygon.vertices, tail, head]
  simp
  ring

namespace Draws

variable {D : PD} {A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)}
  {ε : Fin D.numCrossings → ℤˣ} (h : Draws D u A B ε) (hs : 0 < s)

include h in
/-- A point of crossing edges with a common shadow is their midpoint. -/
theorem eq_half (c : Fin D.numCrossings) {x y : ℝ}
    (e0 : (1 - x) * ((tail u (A c)).1 : ℝ) + x * (head u (A c)).1 =
      (1 - y) * (tail u (B c)).1 + y * (head u (B c)).1)
    (e1 : (1 - x) * ((tail u (A c)).2.1 : ℝ) + x * (head u (A c)).2.1 =
      (1 - y) * (tail u (B c)).2.1 + y * (head u (B c)).2.1) : x = 1 / 2 ∧ y = 1 / 2 := by
  obtain ⟨m0, m1, hc, -, -⟩ := h.crossing c
  revert e0 e1 m0 m1 hc
  simp only [turn, IntPolygon.cross]
  generalize tail u (A c) = P
  generalize head u (A c) = Q
  generalize tail u (B c) = R
  generalize head u (B c) = T
  intro e0 e1 m0 m1 hc
  have m0' : (P.1 : ℝ) + Q.1 = R.1 + T.1 := by exact_mod_cast m0
  have m1' : (P.2.1 : ℝ) + Q.2.1 = R.2.1 + T.2.1 := by exact_mod_cast m1
  have hc' : ((Q.1 : ℝ) - P.1) * ((T.2.1 : ℝ) - R.2.1) -
      ((Q.2.1 : ℝ) - P.2.1) * ((T.1 : ℝ) - R.1) ≠ 0 := by exact_mod_cast hc
  constructor
  · exact mul_left_cancel₀ hc' (by
      linear_combination ((T.2.1 : ℝ) - R.2.1) * (e0 - m0' / 2) -
        ((T.1 : ℝ) - R.1) * (e1 - m1' / 2))
  · exact mul_left_cancel₀ hc' (by
      linear_combination ((Q.2.1 : ℝ) - P.2.1) * (e0 - m0' / 2) -
        ((Q.1 : ℝ) - P.1) * (e1 - m1' / 2))

include h hs in
/-- Two different points with the same shadow are the two passages of a crossing. -/
theorem exists_passage {p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ}
    (hp : p.2 ∈ Ico (0 : ℝ) 1) (hq : q.2 ∈ Ico (0 : ℝ) 1) (hne : p ≠ q)
    (he : polygonShadow (polygonPoint (vertices s u) p) =
      polygonShadow (polygonPoint (vertices s u) q)) :
    ∃ c, (p = mid (A c) ∧ q = mid (B c)) ∨ (p = mid (B c) ∧ q = mid (A c)) := by
  obtain ⟨p, x⟩ := p
  obtain ⟨q, y⟩ := q
  simp only [polygonShadow, Prod.ext_iff, (point_eq p x).1, (point_eq p x).2.1,
    (point_eq q y).1, (point_eq q y).2.1, mul_right_inj' hs.ne'] at he
  obtain ⟨h0, h1⟩ := he
  rcases h.apart p q with e | ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | hc
  · subst e
    refine absurd ?_ hne
    have : x = y := by
      rcases h.horizontal p with hh | hh
      · have hh' : ((head u p).1 : ℝ) - (tail u p).1 ≠ 0 :=
          sub_ne_zero.2 (Int.cast_injective.ne hh.symm)
        exact mul_left_cancel₀ hh' (by linear_combination h0)
      · have hh' : ((head u p).2.1 : ℝ) - (tail u p).2.1 ≠ 0 :=
          sub_ne_zero.2 (Int.cast_injective.ne hh.symm)
        exact mul_left_cancel₀ hh' (by linear_combination h1)
    rw [this]
  · obtain ⟨rfl, rfl⟩ := h.eq_half c h0 h1
    exact ⟨c, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl⟩ := h.eq_half c h0.symm h1.symm
    exact ⟨c, Or.inr ⟨rfl, rfl⟩⟩
  · exact (hc.not_eq (h.horizontal p) hp hq.1 h0 h1).elim
  · exact (hc.not_eq (h.horizontal q) hq hp.1 h0.symm h1.symm).elim
  · exact (hc.not_eq hp hq h0 h1).elim

include h hs in
/-- The passage on the second edge is the higher one. -/
theorem height_lt (c : Fin D.numCrossings) :
    polygonPoint (vertices s u) (mid (A c)) 2 < polygonPoint (vertices s u) (mid (B c)) 2 := by
  rw [mid, mid, (point_eq _ _).2.2, (point_eq _ _).2.2]
  refine mul_lt_mul_of_pos_left ?_ hs
  have : ((tail u (A c)).2.2 : ℝ) + (head u (A c)).2.2 <
      (tail u (B c)).2.2 + (head u (B c)).2.2 := by
    exact_mod_cast (h.crossing c).2.2.2.1
  linarith

include h hs in
/-- The polygons are simple and disjoint. -/
theorem injOn_polygonPoint : InjOn (polygonPoint (vertices s u)) (univ ×ˢ Ico (0 : ℝ) 1) := by
  intro p hp q hq he
  by_contra hne
  obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    h.exists_passage hs hp.2 hq.2 hne (congrArg polygonShadow he) <;>
    have := h.height_lt hs c <;> rw [he] at this <;> exact lt_irrefl _ this

include h hs in
/-- The directions of the darts. -/
theorem dartDirection_eq (d : D.Dart) : dartDirection (vertices s u)
    (fun c => mid (A c)) (fun c => mid (B c)) ε d = direction u A B ε d := by
  obtain ⟨c, i⟩ := d
  have ht := polygonTurn_eq (u := u) (s := s) (A c) (B c)
  rcases lt_or_gt_of_ne (h.crossing c).2.2.1 with hc | hc
  · have hneg : polygonTurn (vertices s u) (mid (A c)).1 (mid (B c)).1 < 0 := by
      rw [mid, mid, ht]
      exact mul_neg_of_pos_of_neg (by positivity) (Int.cast_lt_zero.2 hc)
    rw [Diagram.dartDirection_of_neg (v := vertices s u) (a := fun c => mid (A c))
      (b := fun c => mid (B c)) (ε := ε) (c := c) i hneg, direction, if_neg (not_lt.2 hc.le)]
  · have hpos : 0 < polygonTurn (vertices s u) (mid (A c)).1 (mid (B c)).1 := by
      rw [mid, mid, ht]
      exact mul_pos (by positivity) (Int.cast_pos.2 hc)
    rw [Diagram.dartDirection_of_pos (v := vertices s u) (a := fun c => mid (A c))
      (b := fun c => mid (B c)) (ε := ε) (c := c) i hpos, direction, if_pos hc]

/-- The passage of a dart. -/
theorem dartPassage_eq (d : D.Dart) :
    dartPassage (fun c => mid (A c)) (fun c => mid (B c)) d = mid (passage A B d) := by
  unfold dartPassage passage
  split <;> rfl

include h hs in
/-- The arcs lead to the next passage on the circle of their polygon. -/
theorem edge_spec (d : D.Dart) :
    let a := fun c => mid (A c)
    let b := fun c => mid (B c)
    (dartPassage a b (D.edge d)).1.1 = (dartPassage a b d).1.1 ∧
      dartDirection (vertices s u) a b ε (D.edge d) = -dartDirection (vertices s u) a b ε d ∧
      IsNextOnCircle
        (polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1})
        (m (dartPassage a b d).1.1 + 1) (dartDirection (vertices s u) a b ε d)
        (polygonPlace (dartPassage a b d)) (polygonPlace (dartPassage a b (D.edge d))) := by
  intro a b
  obtain ⟨hj, h1, h2, h3⟩ := h.next d
  rw [h.dartDirection_eq hs, h.dartDirection_eq hs, dartPassage_eq, dartPassage_eq]
  refine ⟨hj, h1, ?_⟩
  set τ := direction u A B ε d with hτ
  set i := passage A B d
  set j := passage A B (D.edge d)
  set N : ℤ := (m i.1 : ℤ) + 1 with hNdef
  set g := gap τ i j with hg
  have hτ2 : τ * τ = 1 := by
    have hu := Int.units_eq_one_or (ε d.1)
    simp only [hτ, direction]
    split_ifs <;> rcases hu with e | e <;> simp [e]
  have hN : (0 : ℤ) < N := by positivity
  set q := (τ * ((j.2 : ℕ) - (i.2 : ℕ) : ℤ)) / N
  have hdiv : g + N * q = τ * ((j.2 : ℕ) - (i.2 : ℕ) : ℤ) := Int.emod_add_mul_ediv _ _
  have e : τ * ((j.2 : ℕ) + -(τ * q) * N - (i.2 : ℕ)) = g := by
    linear_combination -hdiv - q * N * hτ2
  have e' : (τ : ℝ) * (((j.2 : ℕ) : ℝ) + ((-(τ * q) : ℤ) : ℝ) * ((m i.1 : ℝ) + 1) -
      (i.2 : ℕ)) = g := by
    rw [hNdef] at e
    exact_mod_cast e
  refine ⟨-(τ * q), ?_, ?_⟩
  · have h2' : (0 : ℝ) < g := Int.cast_pos.2 h2
    rw [polygonPlace_mid, polygonPlace_mid]
    simp only [mid]
    linear_combination h2' - e'
  · rintro y ⟨p, ⟨⟨c, hp⟩, hpj⟩, rfl⟩ w ⟨hw1, hw2⟩
    obtain ⟨r, hpr, hr⟩ : ∃ r, p = mid r ∧ (r.1 ≠ i.1 ∨ gap τ i r = 0 ∨ g ≤ gap τ i r) := by
      rcases hp with rfl | rfl
      exacts [⟨A c, rfl, (h3 c).1⟩, ⟨B c, rfl, (h3 c).2⟩]
    subst hpr
    replace hr := hr.resolve_left (not_not_intro hpj)
    rw [polygonPlace_mid, polygonPlace_mid] at hw1 hw2
    simp only [mid] at hw1 hw2
    set x : ℤ := τ * ((r.2 : ℕ) + w * N - (i.2 : ℕ)) with hx
    have hx1 : 0 < x := by
      have : (0 : ℝ) < (x : ℝ) := by
        rw [hx, hNdef]
        push_cast
        linear_combination hw1
      exact_mod_cast this
    have hx2 : x < g := by
      have : (x : ℝ) < (g : ℝ) := by
        rw [hx, hNdef]
        push_cast at hw2 e' ⊢
        linear_combination hw2 + e'
      exact_mod_cast this
    have hgN : g < N := Int.emod_lt_of_pos _ hN
    have hgx : gap τ i r = x := by
      rw [gap, ← hNdef, ← Int.emod_eq_of_lt hx1.le (hx2.trans hgN)]
      refine (Int.emod_eq_emod_iff_emod_sub_eq_zero.2 ?_)
      rw [hx, show τ * ((r.2 : ℕ) - (i.2 : ℕ) : ℤ) - τ * ((r.2 : ℕ) + w * N - (i.2 : ℕ)) =
        N * (-(τ * w)) by ring]
      exact Int.mul_emod_right _ _
    rcases hr with hr | hr <;> omega

include h hs in
/-- The code, directed along the polygons, is marked on a diagram of a link near them, every dart
on the component of its polygon. -/
theorem exists_marking : ∃ (o : D.Orientation)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (P : PlaneDiagram k) (par : D.Dart → ℝ),
      (∀ d, o.out d = decide (direction u A B ε d = 1)) ∧
      D.IsMarking o P (fun d => (passage A B d).1) par ∧ P.IsDiagramOf L ∧
      Knot.NearIso (fun j => polygonLoop (vertices s u j)) L := by
  have hv := h.injOn_polygonPoint hs
  have hsh : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (vertices s u) p) =
        polygonShadow (polygonPoint (vertices s u) q) →
        ∃ c, (p = mid (A c) ∧ q = mid (B c)) ∨ (p = mid (B c) ∧ q = mid (A c)) :=
    fun p hp q hq hne he => h.exists_passage hs hp.2 hq.2 hne he
  have hinj : Function.Injective (Sum.elim (fun c => mid (A c)) fun c => mid (B c)) := by
    have e : Sum.elim (fun c => mid (A c)) (fun c => mid (B c)) = mid ∘ Sum.elim A B := by
      ext x <;> cases x <;> rfl
    rw [e]
    exact Function.Injective.comp (fun p q e' => congrArg Prod.fst e') h.injective
  have hc : ∀ c, (mid (A c)).2 ∈ Ioo (0 : ℝ) 1 ∧ (mid (B c)).2 ∈ Ioo (0 : ℝ) 1 ∧
      polygonShadow (polygonPoint (vertices s u) (mid (A c))) =
        polygonShadow (polygonPoint (vertices s u) (mid (B c))) ∧
      polygonTurn (vertices s u) (mid (A c)).1 (mid (B c)).1 ≠ 0 ∧
      (D.oddOver c = true ↔ polygonPoint (vertices s u) (mid (A c)) 2 <
        polygonPoint (vertices s u) (mid (B c)) 2) := fun c => by
    obtain ⟨m0, m1, ht, -, ho⟩ := h.crossing c
    refine ⟨by norm_num [mid], by norm_num [mid], ?_, ?_, by simp [ho, h.height_lt hs c]⟩
    · simp only [polygonShadow, mid, (point_eq (A c) _).1, (point_eq (A c) _).2.1,
        (point_eq (B c) _).1, (point_eq (B c) _).2.1]
      have m0' : ((tail u (A c)).1 : ℝ) + (head u (A c)).1 =
          (tail u (B c)).1 + (head u (B c)).1 := by exact_mod_cast m0
      have m1' : ((tail u (A c)).2.1 : ℝ) + (head u (A c)).2.1 =
          (tail u (B c)).2.1 + (head u (B c)).2.1 := by exact_mod_cast m1
      exact Prod.ext (by linear_combination s / 2 * m0') (by linear_combination s / 2 * m1')
    · show polygonTurn (vertices s u) (A c) (B c) ≠ 0
      rw [polygonTurn_eq]
      exact mul_ne_zero (pow_ne_zero _ hs.ne') (Int.cast_ne_zero.2 ht)
  have hloops : D.loops = (Finset.univ.filter fun j : Fin k =>
      ∀ c, (mid (A c)).1.1 ≠ j ∧ (mid (B c)).1.1 ≠ j).card := by
    rw [h.loops, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    obtain ⟨c, hc | hc⟩ := h.covered j
    exacts [(hj c).1 hc, (hj c).2 hc]
  obtain ⟨r₀, hr₀, H⟩ := exists_pos_forall_mem_Ioo (fun c => (hc c).1) (fun c => (hc c).2.1)
  obtain ⟨ρ, hρ, δ, hδ, HN⟩ := PD.exists_forall_isotopic_of_isNear_polygonLoop hv
  have hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (vertices s u) p) =
        polygonShadow (polygonPoint (vertices s u) q) →
        0 < p.2 ∧ polygonTurn (vertices s u) p.1 q.1 ≠ 0 := fun p hp q hq hne he => by
    obtain ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hsh p hp q hq hne he
    · exact ⟨(hc c).1.1, (hc c).2.2.2.1⟩
    · refine ⟨(hc c).2.1.1, ?_⟩
      rw [polygonTurn_swap]
      exact neg_ne_zero.2 (hc c).2.2.2.1
  obtain ⟨r, -, hle, L, hL, hnear⟩ := exists_isRounding hv hreg hr₀ hρ hδ
  obtain ⟨o, P, ho, hP, -⟩ := hL.exists_presents hinj hc hsh (h.edge_spec hs) hloops (H r hle)
  have hmark := hL.isMarking hinj hc hsh (h.edge_spec hs) hloops (H r hle) hP ho
  refine ⟨o, L, P, fun d => polygonAngle (m (passage A B d).1) (polygonPlace (mid (passage A B d))),
    fun d => ?_, ?_, ⟨L, Knot.Link.IsotopicB.refl L, hP⟩,
    ρ, hρ, δ, hδ, fun L' hL' => HN L' L hL' hnear⟩
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, ho, h.dartDirection_eq hs]
  · simp only [dartPassage_eq] at hmark
    exact hmark

include h hs in
/-- **Two drawings of one code**: if the passages on the polygons `j` of one lie on the polygons
`e j` of the other, in the opposite direction where `δ (e j)`, links near the two systems are
isotopic after this renumbering and these reversals. -/
theorem exists_isotopicB {m' : Fin k → ℕ} {u' : (j : Fin k) → Fin (m' j + 1) → ℤ × ℤ × ℤ}
    {A' B' : Fin D.numCrossings → Σ j : Fin k, Fin (m' j + 1)}
    {ε' : Fin D.numCrossings → ℤˣ} {s' : ℝ} (h' : Draws D u' A' B' ε') (hs' : 0 < s')
    (e : Equiv.Perm (Fin k)) (δ : Fin k → Bool)
    (he : ∀ d, e (passage A B d).1 = (passage A' B' d).1)
    (hδ : ∀ d, decide (direction u A B ε d = 1) =
      (decide (direction u' A' B' ε' d = 1) != δ (passage A' B' d).1)) :
    ∃ (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      Knot.NearIso (fun j => polygonLoop (vertices s u j)) L ∧
      Knot.NearIso (fun j => polygonLoop (vertices s' u' j)) L' ∧
      L.IsotopicB ((L'.reorient δ).reindex e) := by
  obtain ⟨o, L, P, par, ho, hm, hP, hL⟩ := h.exists_marking hs
  obtain ⟨o', L', P', par', ho', hm', hP', hL'⟩ := h'.exists_marking hs'
  obtain ⟨σ, hσ, hiso⟩ := hm.exists_isotopicB_reorient hm' hP hP' δ fun d => by
    rw [ho, ho']
    exact hδ d
  obtain rfl : σ = e := Equiv.ext fun j => by
    obtain ⟨c, hc | hc⟩ := h.covered j
    · have := (hσ (c, 0)).trans (he (c, 0)).symm
      simpa [passage, hc] using this
    · have := (hσ (c, 1)).trans (he (c, 1)).symm
      simpa [passage, show ¬((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) by decide, hc] using this
  exact ⟨L, L', hL, hL', hiso⟩

end Draws

end Diagram.IntPolygons
