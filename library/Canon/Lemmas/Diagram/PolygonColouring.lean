/-
Colours along the polygons of a polygonal link from a Fox colouring of its diagram.
-/
import Canon.Diagram.FoxColouring
import Canon.Diagram.Polygonal
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Diagram.NextOnCircle
import Canon.Lemmas.Diagram.Polygon
import Canon.Lemmas.Diagram.PolygonComponents
import Canon.Lemmas.Diagram.PolygonCurve
import Canon.Lemmas.Diagram.PolygonStrands
import Canon.Lemmas.Diagram.PolygonUnique
import Canon.Lemmas.Knot.ColouredCurve

/-!
# Colours along a polygonal link

Let `a`, `b`, `ε` be the passages and directions that exhibit a code `D` as the diagram of the
polygons `v` (`Diagram.PD.IsDiagramOfPolygons`), and let `c` be a Fox colouring of `D`.  Then `c`
colours the link itself: the colour at a place of a polygon is the colour of the arc of the
diagram that arrives there when the polygon is run through in the direction of its vertex list.
Places are real numbers as in `Diagram.polygonPlace`, and the polygon `j` is run through once when
the place grows by `m j + 1`.

* `Diagram.exists_last_copy_lt`, `Diagram.exists_gap_above`, `Diagram.exists_gap_below`: a finite
  set of marks, repeated with a period, has a last copy before every number, and leaves a gap on
  both sides of every number.
* `Diagram.placeColour`: the colour at a place of a polygon.
* `Diagram.placeColour_add_int_mul`: the colour is periodic.
* `Diagram.placeColour_of_up`, `Diagram.placeColour_of_down`: the colour on the arc that leaves a
  passage upwards, and on the arc that leaves it downwards, is the colour of the dart.
* `Diagram.exists_placeColour_eq_near`: the colours just before and just after a passage.
* `Diagram.exists_placeColour_eq_of_isOver`: the colour does not change at an overpassage.
* `Diagram.exists_placeColour_const`: away from the underpassages the colour is locally constant.
* `Diagram.exists_placeColour_fox`: at an underpassage the colours before and after add up to
  twice the colour of the strand that passes over.
* `Diagram.exists_placeColour_eq_dart`: every colour of the Fox colouring occurs along the
  polygons.
* `Diagram.placeColourAfter`: the colour just after a place; it differs from the colour at the
  place only at the lower passage of a crossing
  (`Diagram.placeColourAfter_eq_placeColour_of_forall_ne`).
* `Diagram.exists_placeColour_sides`: both colours are constant on each side of every place.
* `Diagram.placeColour_add_placeColourAfter_crossing`: the colour at the lower passage of a
  crossing and the colour just after it add up to twice the colour of the upper passage.
* `Diagram.PD.IsDiagramOfPolygons.exists_colouredCurve`: a polygonal knot whose diagram has a Fox
  colouring modulo `N` with two colours is a coloured curve (`Knot.ColouredCurve`) on which two
  colours occur.

The statements take the clauses of `Diagram.PD.IsDiagramOfPolygons` as separate hypotheses, in the
form in which they are obtained from it.
-/

open Set

namespace Diagram

section Marks

/-- Among the copies `s + w * T` of a number `s`, there is a largest one below `x`; it lies
within one period of `x`. -/
theorem exists_copy_lt {T : ℝ} (hT : 0 < T) (s x : ℝ) :
    ∃ w : ℤ, s + w * T < x ∧ x - T ≤ s + w * T ∧
      ∀ w' : ℤ, s + w' * T < x → s + w' * T ≤ s + w * T := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (x - s) / T := ⟨_, rfl⟩
  have hrT : r * T = x - s := by
    rw [hr]
    field_simp
  have h1 : ((⌈r⌉ : ℤ) : ℝ) < r + 1 := Int.ceil_lt_add_one r
  have h2 : r ≤ ((⌈r⌉ : ℤ) : ℝ) := Int.le_ceil r
  refine ⟨⌈r⌉ - 1, ?_, ?_, ?_⟩
  · push_cast
    nlinarith
  · push_cast
    nlinarith
  · intro w' hw'
    have h3 : (w' : ℝ) < r := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith
    have h4 : (w' : ℝ) < ((⌈r⌉ : ℤ) : ℝ) := lt_of_lt_of_le h3 h2
    have h5 : w' ≤ ⌈r⌉ - 1 := by
      have : w' < ⌈r⌉ := by exact_mod_cast h4
      omega
    have h6 : (w' : ℝ) ≤ ((⌈r⌉ - 1 : ℤ) : ℝ) := by exact_mod_cast h5
    nlinarith

/-- Among the copies `s + w * T` of a number `s`, there is a smallest one above `y`. -/
theorem exists_copy_gt {T : ℝ} (hT : 0 < T) (s y : ℝ) :
    ∃ w : ℤ, y < s + w * T ∧ ∀ w' : ℤ, y < s + w' * T → s + w * T ≤ s + w' * T := by
  obtain ⟨w, hw, -, hmax⟩ := exists_copy_lt hT (-s) (-y)
  refine ⟨-w, ?_, ?_⟩
  · push_cast
    linarith
  · intro w' hw'
    have := hmax (-w') (by push_cast; linarith)
    push_cast at this ⊢
    linarith

/-- A nonempty finite set of marks, repeated with the period `T`, has a last copy below `x`. -/
theorem exists_last_copy_lt {S : Set ℝ} (hS : S.Finite) (hne : S.Nonempty) {T : ℝ} (hT : 0 < T)
    (x : ℝ) :
    ∃ s ∈ S, ∃ w : ℤ, s + w * T < x ∧
      ∀ s' ∈ S, ∀ w' : ℤ, s' + w' * T < x → s' + w' * T ≤ s + w * T := by
  choose w hw1 _ hw3 using fun s : ℝ => exists_copy_lt hT s x
  obtain ⟨s, hs, hmax⟩ := hS.toFinset.exists_max_image (fun s => s + w s * T)
    ((Set.Finite.toFinset_nonempty hS).2 hne)
  refine ⟨s, (Set.Finite.mem_toFinset hS).1 hs, w s, hw1 s, fun s' hs' w' hw' => ?_⟩
  exact (hw3 s' w' hw').trans (hmax s' ((Set.Finite.mem_toFinset hS).2 hs'))

/-- A finite set of marks, repeated with the period `T`, has no copy just above `y`. -/
theorem exists_gap_above {S : Set ℝ} (hS : S.Finite) {T : ℝ} (hT : 0 < T) (y : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, ∀ w : ℤ, y < s + w * T → y + δ ≤ s + w * T := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun s hs => absurd hs (Set.notMem_empty s)⟩
  | @insert a S _ _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    obtain ⟨w, hw, hmin⟩ := exists_copy_gt hT a y
    refine ⟨min δ (a + w * T - y), lt_min hδ (by linarith), fun s hs w' hw' => ?_⟩
    rcases Set.mem_insert_iff.1 hs with rfl | hs
    · have := hmin w' hw'
      have := min_le_right δ (s + w * T - y)
      linarith
    · have := h s hs w' hw'
      have := min_le_left δ (a + w * T - y)
      linarith

/-- A finite set of marks, repeated with the period `T`, has no copy just below `y`. -/
theorem exists_gap_below {S : Set ℝ} (hS : S.Finite) {T : ℝ} (hT : 0 < T) (y : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, ∀ w : ℤ, s + w * T < y → s + w * T ≤ y - δ := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun s hs => absurd hs (Set.notMem_empty s)⟩
  | @insert a S _ _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    obtain ⟨w, hw, -, hmax⟩ := exists_copy_lt hT a y
    refine ⟨min δ (y - (a + w * T)), lt_min hδ (by linarith), fun s hs w' hw' => ?_⟩
    rcases Set.mem_insert_iff.1 hs with rfl | hs
    · have := hmax w' hw'
      have := min_le_right δ (y - (s + w * T))
      linarith
    · have := h s hs w' hw'
      have := min_le_left δ (y - (a + w * T))
      linarith

end Marks

section Colouring

variable {k : ℕ} {m : Fin k → ℕ}

/-- The places of the passages on the polygon `j`. -/
def passagePlaces {n : ℕ} (a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (j : Fin k) : Set ℝ :=
  polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = j}

/-- A polygon has finitely many passages. -/
theorem passagePlaces_finite {n : ℕ} (a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ)
    (j : Fin k) : (passagePlaces a b j).Finite := by
  apply Set.Finite.image
  apply Set.Finite.subset ((Set.finite_range a).union (Set.finite_range b))
  rintro p ⟨⟨c, rfl | rfl⟩, -⟩
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr ⟨c, rfl⟩

/-- The place of the passage of a dart is one of the places of the passages on its polygon. -/
theorem polygonPlace_dartPassage_mem {n : ℕ} (a b : Fin n → (Σ j : Fin k, Fin (m j + 1)) × ℝ)
    (d : Fin n × ZMod 4) :
    polygonPlace (dartPassage a b d) ∈ passagePlaces a b (dartPassage a b d).1.1 :=
  ⟨_, ⟨⟨d.1, dartPassage_eq_or a b d⟩, rfl⟩, rfl⟩

variable {D : PD} {N : ℕ} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
  {a b : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ} {ε : Fin D.numCrossings → ℤˣ}

/-- At every passage of a polygon there is a dart that leaves it in a given direction. -/
theorem exists_dart_of_mem_passagePlaces (hturn : ∀ c, polygonTurn v (a c).1 (b c).1 ≠ 0)
    {j : Fin k} {s : ℝ} (hs : s ∈ passagePlaces a b j) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) :
    ∃ d : D.Dart, (dartPassage a b d).1.1 = j ∧ polygonPlace (dartPassage a b d) = s ∧
      dartDirection v a b ε d = τ := by
  obtain ⟨p, ⟨⟨c, hp⟩, hj⟩, rfl⟩ := hs
  obtain ⟨i, hi⟩ : ∃ i : ZMod 4, dartPassage a b (c, i) = p := by
    rcases hp with rfl | rfl
    · exact ⟨0, dartPassage_zero a b c⟩
    · exact ⟨1, dartPassage_one a b c⟩
  by_cases h : dartDirection v a b ε (c, i) = τ
  · exact ⟨(c, i), by rw [hi]; exact hj, by rw [hi], h⟩
  · refine ⟨(c, i + 2), by rw [dartPassage_add_two, hi]; exact hj,
      by rw [dartPassage_add_two, hi], ?_⟩
    rw [dartDirection_add_two]
    rcases dartDirection_eq_one_or (ε := ε) hturn (c, i) with h1 | h1 <;>
      rcases hτ with rfl | rfl <;> rw [h1] at h ⊢ <;> simp at h ⊢

/-- The colour `q` is the colour at the place `x` of the polygon `j`: it is the colour of the dart
that leaves upwards the last passage strictly below `x`. -/
def IsArcColour (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (a b : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (ε : Fin D.numCrossings → ℤˣ)
    (c : D.FoxColouring N) (j : Fin k) (x : ℝ) (q : ZMod N) : Prop :=
  ∃ d : D.Dart, (dartPassage a b d).1.1 = j ∧ dartDirection v a b ε d = 1 ∧
    (∃ w : ℤ, polygonPlace (dartPassage a b d) + w * ((m j : ℝ) + 1) < x ∧
      ∀ s ∈ passagePlaces a b j, ∀ w' : ℤ, s + w' * ((m j : ℝ) + 1) < x →
        s + w' * ((m j : ℝ) + 1) ≤ polygonPlace (dartPassage a b d) + w * ((m j : ℝ) + 1)) ∧
    c.dart d = q

open Classical in
/-- The colour at the place `x` of the polygon `j`: the colour of the arc of the diagram that
arrives at `x` when the polygon is run through upwards. On a polygon without passages it is
`0`. -/
noncomputable def placeColour (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (a b : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (ε : Fin D.numCrossings → ℤˣ)
    (c : D.FoxColouring N) (j : Fin k) (x : ℝ) : ZMod N :=
  if h : ∃ q, IsArcColour v a b ε c j x q then h.choose else 0

/-- Moving the place by a multiple of the period of the polygon does not change its colour. -/
theorem IsArcColour.add_int_mul {c : D.FoxColouring N} {j : Fin k} {x : ℝ} {q : ZMod N}
    (h : IsArcColour v a b ε c j x q) (n : ℤ) :
    IsArcColour v a b ε c j (x + n * ((m j : ℝ) + 1)) q := by
  obtain ⟨d, hj, hdir, ⟨w, hw, hmax⟩, hq⟩ := h
  refine ⟨d, hj, hdir, ⟨w + n, ?_, fun s hs w' hw' => ?_⟩, hq⟩
  · push_cast
    linarith
  · have := hmax s hs (w' - n) (by push_cast; linarith)
    push_cast at this ⊢
    linarith

variable (hinj : Function.Injective (Sum.elim a b))
  (hc : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b c).2 ∈ Ioo (0 : ℝ) 1 ∧
    polygonShadow (polygonPoint v (a c)) = polygonShadow (polygonPoint v (b c)) ∧
    polygonTurn v (a c).1 (b c).1 ≠ 0 ∧
    (D.oddOver c = true ↔ polygonPoint v (a c) 2 < polygonPoint v (b c) 2))
  (hd : ∀ d, (dartPassage a b (D.edge d)).1.1 = (dartPassage a b d).1.1 ∧
    dartDirection v a b ε (D.edge d) = -dartDirection v a b ε d ∧
    IsNextOnCircle
      (polygonPlace '' {p | (∃ c, p = a c ∨ p = b c) ∧ p.1.1 = (dartPassage a b d).1.1})
      (m (dartPassage a b d).1.1 + 1) (dartDirection v a b ε d)
      (polygonPlace (dartPassage a b d)) (polygonPlace (dartPassage a b (D.edge d))))

include hinj hc in
/-- A place of a polygon has at most one colour. -/
theorem IsArcColour.unique {c : D.FoxColouring N} {j : Fin k} {x : ℝ} {q q' : ZMod N}
    (h : IsArcColour v a b ε c j x q) (h' : IsArcColour v a b ε c j x q') : q = q' := by
  obtain ⟨d, hj, hdir, ⟨w, hw, hmax⟩, rfl⟩ := h
  obtain ⟨d', hj', hdir', ⟨w', hw', hmax'⟩, rfl⟩ := h'
  have hmem : polygonPlace (dartPassage a b d) ∈ passagePlaces a b j := by
    have := polygonPlace_dartPassage_mem a b d
    rwa [hj] at this
  have hmem' : polygonPlace (dartPassage a b d') ∈ passagePlaces a b j := by
    have := polygonPlace_dartPassage_mem a b d'
    rwa [hj'] at this
  have h1 := hmax' _ hmem w hw
  have h2 := hmax _ hmem' w' hw'
  have hp : dartPassage a b d = dartPassage a b d' := by
    apply eq_of_polygonPlace_eq_add
      (dartPassage_mem (fun c => (hc c).1) (fun c => (hc c).2.1) _).2
      (dartPassage_mem (fun c => (hc c).1) (fun c => (hc c).2.1) _).2 (hj.trans hj'.symm)
      (n := w' - w)
    rw [hj]
    push_cast
    linarith
  rw [eq_of_dartPassage_eq_of_dartDirection_eq hinj (fun c => (hc c).2.2.2.1) hp
    (hdir.trans hdir'.symm)]

include hinj hc in
/-- The colour at a place is the colour that the place has. -/
theorem IsArcColour.placeColour_eq {c : D.FoxColouring N} {j : Fin k} {x : ℝ} {q : ZMod N}
    (h : IsArcColour v a b ε c j x q) : placeColour v a b ε c j x = q := by
  have hex : ∃ q, IsArcColour v a b ε c j x q := ⟨q, h⟩
  rw [placeColour, dif_pos hex]
  exact IsArcColour.unique hinj hc hex.choose_spec h

include hc in
/-- On a polygon with a passage, every place has a colour. -/
theorem exists_isArcColour (c : D.FoxColouring N) {j : Fin k}
    (hne : (passagePlaces a b j).Nonempty) (x : ℝ) : ∃ q, IsArcColour v a b ε c j x q := by
  have hT : (0 : ℝ) < (m j : ℝ) + 1 := by positivity
  obtain ⟨s, hs, w, hw, hmax⟩ := exists_last_copy_lt (passagePlaces_finite a b j) hne hT x
  obtain ⟨d, hj, hplace, hdir⟩ :=
    exists_dart_of_mem_passagePlaces (ε := ε) (fun c => (hc c).2.2.2.1) hs (Or.inl rfl)
  exact ⟨c.dart d, d, hj, hdir, ⟨w, by rw [hplace]; exact hw, by rw [hplace]; exact hmax⟩, rfl⟩

include hinj hc in
/-- The colour along a polygon is periodic: it returns when the polygon has been run through
once. -/
theorem placeColour_add_int_mul (c : D.FoxColouring N) (j : Fin k) (x : ℝ) (n : ℤ) :
    placeColour v a b ε c j (x + n * ((m j : ℝ) + 1)) = placeColour v a b ε c j x := by
  by_cases h : ∃ q, IsArcColour v a b ε c j x q
  · obtain ⟨q, hq⟩ := h
    rw [hq.placeColour_eq hinj hc, (hq.add_int_mul n).placeColour_eq hinj hc]
  · have h' : ¬ ∃ q, IsArcColour v a b ε c j (x + n * ((m j : ℝ) + 1)) q := by
      rintro ⟨q, hq⟩
      apply h
      refine ⟨q, ?_⟩
      have := hq.add_int_mul (-n)
      rwa [show x + n * ((m j : ℝ) + 1) + ((-n : ℤ) : ℝ) * ((m j : ℝ) + 1) = x by
        push_cast; ring] at this
    rw [placeColour, placeColour, dif_neg h, dif_neg h']

include hinj hc in
/-- Above a passage, up to the next passage, the colour is that of the dart that leaves the
passage upwards. -/
theorem placeColour_of_up (c : D.FoxColouring N) {d : D.Dart}
    (hdir : dartDirection v a b ε d = 1) {x : ℝ} {w : ℤ}
    (hx : polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) < x)
    (hmax : ∀ s ∈ passagePlaces a b (dartPassage a b d).1.1, ∀ w' : ℤ,
      s + w' * ((m (dartPassage a b d).1.1 : ℝ) + 1) < x →
        s + w' * ((m (dartPassage a b d).1.1 : ℝ) + 1) ≤
          polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1)) :
    placeColour v a b ε c (dartPassage a b d).1.1 x = c.dart d :=
  IsArcColour.placeColour_eq hinj hc ⟨d, rfl, hdir, ⟨w, hx, hmax⟩, rfl⟩

include hinj hc hd in
/-- Below a passage, down to the previous passage, and at the passage itself, the colour is that
of the dart that leaves the passage downwards. -/
theorem placeColour_of_down (c : D.FoxColouring N) {d : D.Dart}
    (hdir : dartDirection v a b ε d = -1) {x : ℝ} {w : ℤ}
    (hx : x ≤ polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1))
    (hmin : ∀ s ∈ passagePlaces a b (dartPassage a b d).1.1, ∀ w' : ℤ,
      s + w' * ((m (dartPassage a b d).1.1 : ℝ) + 1) <
          polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) →
        s + w' * ((m (dartPassage a b d).1.1 : ℝ) + 1) < x) :
    placeColour v a b ε c (dartPassage a b d).1.1 x = c.dart d := by
  obtain ⟨hpoly, hdir', hnext⟩ := hd d
  rw [hdir] at hdir' hnext
  obtain ⟨z, hz, hbetween⟩ := hnext
  push_cast at hz hbetween
  have hmem : polygonPlace (dartPassage a b (D.edge d)) ∈
      passagePlaces a b (dartPassage a b d).1.1 := by
    have := polygonPlace_dartPassage_mem a b (D.edge d)
    rwa [hpoly] at this
  have h1 : polygonPlace (dartPassage a b (D.edge d)) +
      ((z + w : ℤ) : ℝ) * ((m (dartPassage a b d).1.1 : ℝ) + 1) < x := by
    apply hmin _ hmem
    push_cast
    linarith
  have key : IsArcColour v a b ε c (dartPassage a b d).1.1 x (c.dart (D.edge d)) := by
    refine ⟨D.edge d, hpoly, by rw [hdir']; norm_num, ⟨z + w, h1, fun s hs w' hw' => ?_⟩, rfl⟩
    by_contra hcon
    rw [not_le] at hcon
    refine hbetween s hs (w' - w) ⟨?_, ?_⟩
    · push_cast
      linarith
    · push_cast at hcon ⊢
      linarith
  rw [key.placeColour_eq hinj hc, c.dart_edge]

include hinj hc in
/-- Just above a passage the colour is that of the dart that leaves the passage upwards. -/
theorem exists_placeColour_eq_above (c : D.FoxColouring N) {d : D.Dart}
    (hdir : dartDirection v a b ε d = 1) :
    ∃ δ > 0, ∀ (w : ℤ) (y : ℝ),
      polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) < y →
      y ≤ polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) + δ →
        placeColour v a b ε c (dartPassage a b d).1.1 y = c.dart d := by
  have hT : (0 : ℝ) < (m (dartPassage a b d).1.1 : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_above (passagePlaces_finite a b (dartPassage a b d).1.1) hT
    (polygonPlace (dartPassage a b d))
  refine ⟨δ, hδ, fun w y hy1 hy2 => placeColour_of_up hinj hc c hdir hy1 fun s hs w' hw' => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  have := hgap s hs (w' - w) (by push_cast; linarith)
  push_cast at this
  linarith

include hinj hc hd in
/-- Just below a passage, and at the passage itself, the colour is that of the dart that leaves
the passage downwards. -/
theorem exists_placeColour_eq_below (c : D.FoxColouring N) {d : D.Dart}
    (hdir : dartDirection v a b ε d = -1) :
    ∃ δ > 0, ∀ (w : ℤ) (y : ℝ),
      polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) - δ < y →
      y ≤ polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) →
        placeColour v a b ε c (dartPassage a b d).1.1 y = c.dart d := by
  have hT : (0 : ℝ) < (m (dartPassage a b d).1.1 : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_below (passagePlaces_finite a b (dartPassage a b d).1.1) hT
    (polygonPlace (dartPassage a b d))
  refine ⟨δ, hδ, fun w y hy1 hy2 =>
    placeColour_of_down hinj hc hd c hdir hy2 fun s hs w' hw' => ?_⟩
  have := hgap s hs (w' - w) (by push_cast; linarith)
  push_cast at this
  linarith

include hinj hc hd in
/-- Near a passage the colour is that of the dart that leaves the passage downwards, up to and
including the passage, and that of the opposite dart beyond it. -/
theorem exists_placeColour_eq_near (c : D.FoxColouring N) {d : D.Dart}
    (hdir : dartDirection v a b ε d = -1) :
    ∃ δ > 0, ∀ (w : ℤ) (y : ℝ),
      (polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) - δ < y →
        y ≤ polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) →
          placeColour v a b ε c (dartPassage a b d).1.1 y = c.dart d) ∧
      (polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) < y →
        y < polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) + δ →
          placeColour v a b ε c (dartPassage a b d).1.1 y = c.dart (D.opp d)) := by
  obtain ⟨cr, i⟩ := d
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_placeColour_eq_below hinj hc hd c hdir
  have hdir' : dartDirection v a b ε (cr, i + 2) = 1 := by
    rw [dartDirection_add_two, hdir, neg_neg]
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_placeColour_eq_above hinj hc c hdir'
  rw [dartPassage_add_two] at h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w y => ⟨fun hy1 hy2 => h₁ w y ?_ hy2,
    fun hy1 hy2 => h₂ w y hy1 ?_⟩⟩
  · have := min_le_left δ₁ δ₂
    linarith
  · have := min_le_right δ₁ δ₂
    linarith

include hinj hc hd in
/-- The colour does not change at an overpassage: near the passage of a dart of the overcrossing
strand, the colour is that of the dart. -/
theorem exists_placeColour_eq_of_isOver (c : D.FoxColouring N) {d : D.Dart}
    (hover : D.isOver d = true) :
    ∃ δ > 0, ∀ (w : ℤ) (y : ℝ),
      |y - (polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1))| < δ →
        placeColour v a b ε c (dartPassage a b d).1.1 y = c.dart d := by
  rcases dartDirection_eq_one_or (ε := ε) (fun c => (hc c).2.2.2.1) d with hdir | hdir
  · have hdir' : dartDirection v a b ε (D.opp d) = -1 := by
      change dartDirection v a b ε (d.1, d.2 + 2) = -1
      rw [dartDirection_add_two, hdir]
    have hpass : dartPassage a b (D.opp d) = dartPassage a b d := dartPassage_add_two a b d.1 d.2
    obtain ⟨δ, hδ, h⟩ := exists_placeColour_eq_near hinj hc hd c hdir'
    rw [hpass, D.opp_opp, c.dart_opp d hover] at h
    refine ⟨δ, hδ, fun w y hy => ?_⟩
    rw [abs_lt] at hy
    rcases le_or_gt y
      (polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1)) with h' | h'
    · exact (h w y).1 (by linarith) h'
    · exact (h w y).2 h' (by linarith)
  · obtain ⟨δ, hδ, h⟩ := exists_placeColour_eq_near hinj hc hd c hdir
    rw [c.dart_opp d hover] at h
    refine ⟨δ, hδ, fun w y hy => ?_⟩
    rw [abs_lt] at hy
    rcases le_or_gt y
      (polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1)) with h' | h'
    · exact (h w y).1 (by linarith) h'
    · exact (h w y).2 h' (by linarith)

include hinj hc hd in
/-- Away from the underpassages the colour along a polygon is locally constant. -/
theorem exists_placeColour_const (c : D.FoxColouring N) (j : Fin k) (x : ℝ)
    (hx : ∀ d : D.Dart, D.isOver d = false → (dartPassage a b d).1.1 = j →
      ∀ w : ℤ, x ≠ polygonPlace (dartPassage a b d) + w * ((m j : ℝ) + 1)) :
    ∃ δ > 0, ∀ y : ℝ, |y - x| < δ → placeColour v a b ε c j y = placeColour v a b ε c j x := by
  have hT : (0 : ℝ) < (m j : ℝ) + 1 := by positivity
  by_cases hmark : ∃ s ∈ passagePlaces a b j, ∃ w : ℤ, x = s + w * ((m j : ℝ) + 1)
  · obtain ⟨s, hs, w, rfl⟩ := hmark
    obtain ⟨d, rfl, rfl, hdir⟩ :=
      exists_dart_of_mem_passagePlaces (ε := ε) (fun c => (hc c).2.2.2.1) hs (Or.inr rfl)
    have hover : D.isOver d = true := by
      by_contra hcon
      exact hx d (by simpa using hcon) rfl w rfl
    obtain ⟨δ, hδ, h⟩ := exists_placeColour_eq_of_isOver hinj hc hd c hover
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [h w y hy, h w _ (by simpa using hδ)]
  · by_cases hne : (passagePlaces a b j).Nonempty
    · obtain ⟨s, hs, w, hw, hmax⟩ := exists_last_copy_lt (passagePlaces_finite a b j) hne hT x
      obtain ⟨d, rfl, rfl, hdir⟩ :=
        exists_dart_of_mem_passagePlaces (ε := ε) (fun c => (hc c).2.2.2.1) hs (Or.inl rfl)
      obtain ⟨δ₁, hδ₁, hgap⟩ :=
        exists_gap_above (passagePlaces_finite a b (dartPassage a b d).1.1) hT x
      have key : ∀ y, |y - x| < min δ₁ (x - (polygonPlace (dartPassage a b d) +
          w * ((m (dartPassage a b d).1.1 : ℝ) + 1))) →
          placeColour v a b ε c (dartPassage a b d).1.1 y = c.dart d := by
        intro y hy
        rw [abs_lt] at hy
        have h1 := min_le_left δ₁ (x - (polygonPlace (dartPassage a b d) +
          w * ((m (dartPassage a b d).1.1 : ℝ) + 1)))
        have h2 := min_le_right δ₁ (x - (polygonPlace (dartPassage a b d) +
          w * ((m (dartPassage a b d).1.1 : ℝ) + 1)))
        apply placeColour_of_up hinj hc c hdir (w := w) (by linarith)
        intro s' hs' w' hw'
        rcases lt_trichotomy (s' + w' * ((m (dartPassage a b d).1.1 : ℝ) + 1)) x with h | h | h
        · exact hmax s' hs' w' h
        · exact absurd ⟨s', hs', w', h.symm⟩ hmark
        · have := hgap s' hs' w' h
          linarith
      have hpos : 0 < min δ₁ (x - (polygonPlace (dartPassage a b d) +
          w * ((m (dartPassage a b d).1.1 : ℝ) + 1))) := lt_min hδ₁ (by linarith)
      refine ⟨_, hpos, fun y hy => ?_⟩
      rw [key y hy, key x (by simpa using hpos)]
    · refine ⟨1, one_pos, fun y _ => ?_⟩
      have hno : ∀ y, ¬ ∃ q, IsArcColour v a b ε c j y q := by
        rintro y ⟨q, d, hj, -⟩
        apply hne
        have := polygonPlace_dartPassage_mem a b d
        rw [hj] at this
        exact ⟨_, this⟩
      rw [placeColour, placeColour, dif_neg (hno y), dif_neg (hno x)]

include hc in
/-- At every crossing, one of the two darts of the undercrossing strand leaves the crossing
downwards. -/
theorem exists_isOver_eq_false_dartDirection (cr : D.Crossing) :
    ∃ i : ZMod 4, D.isOver (cr, i) = false ∧ dartDirection v a b ε (cr, i) = -1 := by
  obtain ⟨i, hi⟩ : ∃ i : ZMod 4, D.isOver (cr, i) = false := by
    cases h : D.isOver (cr, 0)
    · exact ⟨0, h⟩
    · exact ⟨0 + 1, by rw [D.isOver_rot, h]; rfl⟩
  rcases dartDirection_eq_one_or (ε := ε) (fun c => (hc c).2.2.2.1) (cr, i) with hdir | hdir
  · refine ⟨i + 2, ?_, by rw [dartDirection_add_two, hdir]⟩
    rw [show i + 2 = i + 1 + 1 by ring, D.isOver_rot, D.isOver_rot, hi]
    rfl
  · exact ⟨i, hi, hdir⟩

include hinj hc hd in
/-- **The Fox relation along the polygons.** At an underpassage, the colour before the passage
and the colour after it add up to twice the colour of the strand that passes over; the latter
colour does not change near the overpassage. -/
theorem exists_placeColour_fox (c : D.FoxColouring N) {d : D.Dart} (hunder : D.isOver d = false)
    (hdir : dartDirection v a b ε d = -1) :
    c.dart d + c.dart (D.opp d) = 2 * c.dart (D.rot d) ∧ ∃ δ > 0, ∀ (w : ℤ) (y : ℝ),
      (polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) - δ < y →
        y ≤ polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) →
          placeColour v a b ε c (dartPassage a b d).1.1 y = c.dart d) ∧
      (polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) < y →
        y < polygonPlace (dartPassage a b d) + w * ((m (dartPassage a b d).1.1 : ℝ) + 1) + δ →
          placeColour v a b ε c (dartPassage a b d).1.1 y = c.dart (D.opp d)) ∧
      (|y - (polygonPlace (dartPassage a b (D.rot d)) +
          w * ((m (dartPassage a b (D.rot d)).1.1 : ℝ) + 1))| < δ →
        placeColour v a b ε c (dartPassage a b (D.rot d)).1.1 y = c.dart (D.rot d)) := by
  refine ⟨c.dart_add d hunder, ?_⟩
  have hover : D.isOver (D.rot d) = true := by
    change D.isOver (d.1, d.2 + 1) = true
    rw [D.isOver_rot]
    change (!D.isOver d) = true
    rw [hunder]
    rfl
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_placeColour_eq_near hinj hc hd c hdir
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_placeColour_eq_of_isOver hinj hc hd c hover
  have hl := min_le_left δ₁ δ₂
  have hr := min_le_right δ₁ δ₂
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w y => ⟨fun hy1 hy2 => (h₁ w y).1 (by linarith) hy2,
    fun hy1 hy2 => (h₁ w y).2 hy1 (by linarith), fun hy => h₂ w y (lt_of_lt_of_le hy hr)⟩⟩

include hinj hc hd in
/-- Every colour of a dart is the colour of a place on the polygon of the dart. -/
theorem exists_placeColour_eq_dart (c : D.FoxColouring N) (d : D.Dart) :
    ∃ x : ℝ, placeColour v a b ε c (dartPassage a b d).1.1 x = c.dart d := by
  rcases dartDirection_eq_one_or (ε := ε) (fun c => (hc c).2.2.2.1) d with hdir | hdir
  · obtain ⟨δ, hδ, h⟩ := exists_placeColour_eq_above hinj hc c hdir
    exact ⟨_, h 0 (polygonPlace (dartPassage a b d) +
      ((0 : ℤ) : ℝ) * ((m (dartPassage a b d).1.1 : ℝ) + 1) + δ) (by linarith) le_rfl⟩
  · obtain ⟨δ, hδ, h⟩ := exists_placeColour_eq_below hinj hc hd c hdir
    exact ⟨_, h 0 (polygonPlace (dartPassage a b d) +
      ((0 : ℤ) : ℝ) * ((m (dartPassage a b d).1.1 : ℝ) + 1)) (by linarith) le_rfl⟩

/-- The colour at a place does not change while no passage is met: if no passage lies at `x`
or between `x` and `y`, then `y` has the colours that `x` has. -/
theorem isArcColour_iff_of_forall_not {c : D.FoxColouring N} {j : Fin k} {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ s ∈ passagePlaces a b j, ∀ w : ℤ,
      ¬ (x ≤ s + w * ((m j : ℝ) + 1) ∧ s + w * ((m j : ℝ) + 1) < y)) (q : ZMod N) :
    IsArcColour v a b ε c j y q ↔ IsArcColour v a b ε c j x q := by
  constructor
  · rintro ⟨d, hj, hdir, ⟨w, hw, hmax⟩, hq⟩
    have hmem : polygonPlace (dartPassage a b d) ∈ passagePlaces a b j := by
      have := polygonPlace_dartPassage_mem a b d
      rwa [hj] at this
    refine ⟨d, hj, hdir, ⟨w, ?_, fun s hs w' hw' => hmax s hs w' (lt_of_lt_of_le hw' hxy)⟩, hq⟩
    by_contra hcon
    exact h _ hmem w ⟨not_lt.1 hcon, hw⟩
  · rintro ⟨d, hj, hdir, ⟨w, hw, hmax⟩, hq⟩
    refine ⟨d, hj, hdir, ⟨w, lt_of_lt_of_le hw hxy, fun s hs w' hw' => hmax s hs w' ?_⟩, hq⟩
    by_contra hcon
    exact h s hs w' ⟨not_lt.1 hcon, hw'⟩

include hinj hc in
/-- The colour at a place does not change while no passage is met. -/
theorem placeColour_eq_of_forall_not (c : D.FoxColouring N) {j : Fin k} {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ s ∈ passagePlaces a b j, ∀ w : ℤ,
      ¬ (x ≤ s + w * ((m j : ℝ) + 1) ∧ s + w * ((m j : ℝ) + 1) < y)) :
    placeColour v a b ε c j y = placeColour v a b ε c j x := by
  by_cases hex : ∃ q, IsArcColour v a b ε c j x q
  · obtain ⟨q, hq⟩ := hex
    rw [hq.placeColour_eq hinj hc,
      ((isArcColour_iff_of_forall_not hxy h q).2 hq).placeColour_eq hinj hc]
  · have hex' : ¬ ∃ q, IsArcColour v a b ε c j y q := fun ⟨q, hq⟩ =>
      hex ⟨q, (isArcColour_iff_of_forall_not hxy h q).1 hq⟩
    rw [placeColour, placeColour, dif_neg hex, dif_neg hex']

open Classical in
/-- The colour just after the place `x` of the polygon `j`: the colour of all places shortly
after `x`. It differs from the colour at `x` only if `x` is the place of an underpassage. -/
noncomputable def placeColourAfter
    (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
    (a b : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ) (ε : Fin D.numCrossings → ℤˣ)
    (c : D.FoxColouring N) (j : Fin k) (x : ℝ) : ZMod N :=
  if h : ∃ q, ∃ δ > 0, ∀ y, x < y → y < x + δ → placeColour v a b ε c j y = q then h.choose
  else 0

/-- The colour just after a place is the colour of the places shortly after it. -/
theorem placeColourAfter_eq {c : D.FoxColouring N} {j : Fin k} {x δ : ℝ} {q : ZMod N}
    (hδ : 0 < δ) (h : ∀ y, x < y → y < x + δ → placeColour v a b ε c j y = q) :
    placeColourAfter v a b ε c j x = q := by
  have hex : ∃ q, ∃ δ > 0, ∀ y, x < y → y < x + δ → placeColour v a b ε c j y = q :=
    ⟨q, δ, hδ, h⟩
  rw [placeColourAfter, dif_pos hex]
  obtain ⟨δ', hδ', h'⟩ := hex.choose_spec
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  have hl := min_le_left δ δ'
  have hr := min_le_right δ δ'
  rw [← h' (x + min δ δ' / 2) (by linarith) (by linarith),
    h (x + min δ δ' / 2) (by linarith) (by linarith)]

/-- Where the colour is constant on an interval, the colour just after each place of the
interval, its lower end included, is that constant. -/
theorem placeColourAfter_eq_of_forall {c : D.FoxColouring N} {j : Fin k} {x₁ x₂ : ℝ}
    {q : ZMod N} (h : ∀ y, x₁ < y → y < x₂ → placeColour v a b ε c j y = q) {x : ℝ}
    (hx₁ : x₁ ≤ x) (hx₂ : x < x₂) : placeColourAfter v a b ε c j x = q :=
  placeColourAfter_eq (δ := x₂ - x) (by linarith) fun y hy₁ hy₂ =>
    h y (by linarith) (by linarith)

include hinj hc in
/-- Shortly after every place, the colour is the colour just after the place. -/
theorem exists_placeColour_eq_placeColourAfter (c : D.FoxColouring N) (j : Fin k) (x : ℝ) :
    ∃ δ > 0, ∀ y, x < y → y < x + δ →
      placeColour v a b ε c j y = placeColourAfter v a b ε c j x := by
  have hT : (0 : ℝ) < (m j : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_above (passagePlaces_finite a b j) hT x
  have key : ∀ y, x < y → y < x + δ →
      placeColour v a b ε c j y = placeColour v a b ε c j (x + δ / 2) := by
    intro y hy₁ hy₂
    rcases le_total y (x + δ / 2) with hle | hle
    · refine (placeColour_eq_of_forall_not hinj hc c hle fun s hs w hw => ?_).symm
      have := hgap s hs w (by linarith [hw.1])
      linarith [hw.2]
    · refine placeColour_eq_of_forall_not hinj hc c hle fun s hs w hw => ?_
      have := hgap s hs w (by linarith [hw.1])
      linarith [hw.2]
  exact ⟨δ, hδ, fun y hy₁ hy₂ => by rw [placeColourAfter_eq hδ key, key y hy₁ hy₂]⟩

include hinj hc in
/-- Shortly before every place, and at the place, the colour is the colour at the place. -/
theorem exists_placeColour_eq_placeColour (c : D.FoxColouring N) (j : Fin k) (x : ℝ) :
    ∃ δ > 0, ∀ y, x - δ < y → y ≤ x → placeColour v a b ε c j y = placeColour v a b ε c j x := by
  have hT : (0 : ℝ) < (m j : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_below (passagePlaces_finite a b j) hT x
  refine ⟨δ, hδ, fun y hy₁ hy₂ =>
    (placeColour_eq_of_forall_not hinj hc c hy₂ fun s hs w hw => ?_).symm⟩
  have := hgap s hs w hw.2
  linarith [hw.1]

include hinj hc in
/-- **The colours along a polygon are constant on both sides of every place.** Shortly after a
place, the colour and the colour just after are the colour just after the place; shortly before
it, they are the colour at the place. -/
theorem exists_placeColour_sides (c : D.FoxColouring N) (j : Fin k) (t : ℝ) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ,
      placeColourAfter v a b ε c j (t + s) = placeColourAfter v a b ε c j t ∧
      placeColour v a b ε c j (t + s) = placeColourAfter v a b ε c j t ∧
      placeColourAfter v a b ε c j (t - s) = placeColour v a b ε c j t ∧
      placeColour v a b ε c j (t - s) = placeColour v a b ε c j t := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_placeColour_eq_placeColourAfter hinj hc c j t
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_placeColour_eq_placeColour hinj hc c j t
  have hl := min_le_left δ₁ δ₂
  have hr := min_le_right δ₁ δ₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact placeColourAfter_eq_of_forall h₁ (by linarith [hs.1]) (by linarith [hs.2])
  · exact h₁ _ (by linarith [hs.1]) (by linarith [hs.2])
  · exact placeColourAfter_eq_of_forall (x₁ := t - δ₂) (x₂ := t)
      (fun y hy₁ hy₂ => h₂ y hy₁ hy₂.le) (by linarith [hs.2]) (by linarith [hs.1])
  · exact h₂ _ (by linarith [hs.2]) (by linarith [hs.1])

include hinj hc in
/-- The colour just after a place is periodic. -/
theorem placeColourAfter_add_int_mul (c : D.FoxColouring N) (j : Fin k) (x : ℝ) (n : ℤ) :
    placeColourAfter v a b ε c j (x + n * ((m j : ℝ) + 1)) = placeColourAfter v a b ε c j x := by
  obtain ⟨δ, hδ, h⟩ := exists_placeColour_eq_placeColourAfter (ε := ε) hinj hc c j x
  refine placeColourAfter_eq hδ fun y hy₁ hy₂ => ?_
  have := placeColour_add_int_mul (ε := ε) hinj hc c j (y - n * ((m j : ℝ) + 1)) n
  rw [sub_add_cancel] at this
  rw [this]
  exact h _ (by linarith) (by linarith)

include hinj hc hd in
/-- Away from the underpassages, the colour just after a place is the colour at the place. -/
theorem placeColourAfter_eq_placeColour (c : D.FoxColouring N) (j : Fin k) (x : ℝ)
    (hx : ∀ d : D.Dart, D.isOver d = false → (dartPassage a b d).1.1 = j →
      ∀ w : ℤ, x ≠ polygonPlace (dartPassage a b d) + w * ((m j : ℝ) + 1)) :
    placeColourAfter v a b ε c j x = placeColour v a b ε c j x := by
  obtain ⟨δ, hδ, h⟩ := exists_placeColour_const hinj hc hd c j x hx
  exact placeColourAfter_eq hδ fun y hy₁ hy₂ => h y (abs_lt.2 ⟨by linarith, by linarith⟩)

include hinj hc hd in
/-- **The Fox relation along the polygons.** At an underpassage, the colour at the passage and
the colour just after it add up to twice the colour of the overpassage of the same crossing. -/
theorem placeColour_add_placeColourAfter (c : D.FoxColouring N) {d : D.Dart}
    (hunder : D.isOver d = false) (hdir : dartDirection v a b ε d = -1) :
    placeColour v a b ε c (dartPassage a b d).1.1 (polygonPlace (dartPassage a b d)) +
        placeColourAfter v a b ε c (dartPassage a b d).1.1 (polygonPlace (dartPassage a b d)) =
      2 * placeColourAfter v a b ε c (dartPassage a b (D.rot d)).1.1
        (polygonPlace (dartPassage a b (D.rot d))) := by
  obtain ⟨hfox, δ, hδ, h⟩ := exists_placeColour_fox hinj hc hd c hunder hdir
  have h0 := h 0
  simp only [Int.cast_zero, zero_mul, add_zero] at h0
  rw [(h0 _).1 (by linarith) le_rfl, placeColourAfter_eq hδ fun y hy₁ hy₂ => (h0 y).2.1 hy₁ hy₂,
    placeColourAfter_eq hδ fun y hy₁ hy₂ => (h0 y).2.2 (abs_lt.2 ⟨by linarith, by linarith⟩)]
  exact hfox

include hinj hc hd in
/-- Every colour of a dart is the colour just after a place on the polygon of the dart. -/
theorem exists_placeColourAfter_eq_dart (c : D.FoxColouring N) (d : D.Dart) :
    ∃ x : ℝ, placeColourAfter v a b ε c (dartPassage a b d).1.1 x = c.dart d := by
  rcases dartDirection_eq_one_or (ε := ε) (fun c => (hc c).2.2.2.1) d with hdir | hdir
  · obtain ⟨δ, hδ, h⟩ := exists_placeColour_eq_above hinj hc c hdir
    have h0 := h 0
    simp only [Int.cast_zero, zero_mul, add_zero] at h0
    exact ⟨_, placeColourAfter_eq hδ fun y hy₁ hy₂ => h0 y hy₁ hy₂.le⟩
  · obtain ⟨δ, hδ, h⟩ := exists_placeColour_eq_below hinj hc hd c hdir
    have h0 := h 0
    simp only [Int.cast_zero, zero_mul, add_zero] at h0
    exact ⟨polygonPlace (dartPassage a b d) - δ, placeColourAfter_eq hδ fun y hy₁ hy₂ =>
      h0 y hy₁ (by linarith)⟩

/-- The darts of the undercrossing strand at a crossing lie on its lower passage: the passage
`a` if the strand through the darts `1` and `3` passes over, and the passage `b` otherwise. -/
theorem dartPassage_of_isOver_eq_false {cr : D.Crossing} {i : ZMod 4}
    (h : D.isOver (cr, i) = false) :
    dartPassage a b (cr, i) = if D.oddOver cr then a cr else b cr := by
  have key : ∀ i : ZMod 4, (i = 0 ∨ i = 2) ↔ ¬ (i = 1 ∨ i = 3) := by decide
  rw [D.isOver_eq] at h
  unfold dartPassage
  dsimp only
  by_cases hi : i = 0 ∨ i = 2
  · rw [decide_eq_false ((key i).1 hi)] at h
    rw [if_pos hi]
    cases hodd : D.oddOver cr
    · rw [hodd] at h
      exact absurd h (by decide)
    · rw [if_pos rfl]
  · rw [decide_eq_true (not_not.1 ((key i).not.1 hi))] at h
    rw [if_neg hi]
    cases hodd : D.oddOver cr
    · rw [if_neg Bool.false_ne_true]
    · rw [hodd] at h
      exact absurd h (by decide)

/-- The darts of the overcrossing strand at a crossing lie on its upper passage. -/
theorem dartPassage_of_isOver {cr : D.Crossing} {i : ZMod 4} (h : D.isOver (cr, i) = true) :
    dartPassage a b (cr, i) = if D.oddOver cr then b cr else a cr := by
  have h' : D.isOver (cr, i + 1) = false := by rw [D.isOver_rot, h]; rfl
  have := dartPassage_of_isOver_eq_false (a := a) (b := b) h'
  rw [dartPassage_add_one] at this
  unfold dartPassage
  dsimp only
  by_cases hi : i = 0 ∨ i = 2
  · rw [if_pos hi] at this ⊢
    cases hodd : D.oddOver cr
    · rw [if_neg Bool.false_ne_true]
    · rw [hodd, if_pos rfl] at this
      rw [if_pos rfl, this]
  · rw [if_neg hi] at this ⊢
    cases hodd : D.oddOver cr
    · rw [hodd, if_neg Bool.false_ne_true] at this
      rw [if_neg Bool.false_ne_true, this]
    · rw [if_pos rfl]

include hinj in
/-- The upper passage of a crossing is not the lower passage of a crossing. -/
theorem overPassage_ne_underPassage (cr cr' : D.Crossing) :
    (if D.oddOver cr then b cr else a cr) ≠ if D.oddOver cr' then a cr' else b cr' := by
  intro h
  cases hodd : D.oddOver cr <;> cases hodd' : D.oddOver cr' <;> rw [hodd, hodd'] at h
  · exact Sum.inl_ne_inr (hinj (a₁ := Sum.inl cr) (a₂ := Sum.inr cr') h)
  · have := Sum.inl_injective (hinj (a₁ := Sum.inl cr) (a₂ := Sum.inl cr') h)
    rw [this, hodd'] at hodd
    exact absurd hodd (by decide)
  · have := Sum.inr_injective (hinj (a₁ := Sum.inr cr) (a₂ := Sum.inr cr') h)
    rw [this, hodd'] at hodd
    exact absurd hodd (by decide)
  · exact Sum.inr_ne_inl (hinj (a₁ := Sum.inr cr) (a₂ := Sum.inl cr') h)

include hinj hc hd in
/-- At a place that is not the place of the lower passage of a crossing, the colour just after
the place is the colour at the place. -/
theorem placeColourAfter_eq_placeColour_of_forall_ne (c : D.FoxColouring N) (j : Fin k) (x : ℝ)
    (hx : ∀ cr : D.Crossing, (if D.oddOver cr then a cr else b cr).1.1 = j → ∀ z : ℤ,
      x ≠ polygonPlace (if D.oddOver cr then a cr else b cr) + z * ((m j : ℝ) + 1)) :
    placeColourAfter v a b ε c j x = placeColour v a b ε c j x := by
  refine placeColourAfter_eq_placeColour hinj hc hd c j x fun d hunder hj w => ?_
  obtain ⟨cr, i⟩ := d
  rw [dartPassage_of_isOver_eq_false hunder] at hj ⊢
  exact hx cr hj w

include hinj hc hd in
/-- **The Fox relation at a crossing, read along the polygons.** The colour at the lower passage
of a crossing and the colour just after it add up to twice the colour of the upper passage. -/
theorem placeColour_add_placeColourAfter_crossing (c : D.FoxColouring N) (cr : D.Crossing) :
    placeColour v a b ε c (if D.oddOver cr then a cr else b cr).1.1
        (polygonPlace (if D.oddOver cr then a cr else b cr)) +
      placeColourAfter v a b ε c (if D.oddOver cr then a cr else b cr).1.1
        (polygonPlace (if D.oddOver cr then a cr else b cr)) =
      2 * placeColourAfter v a b ε c (if D.oddOver cr then b cr else a cr).1.1
        (polygonPlace (if D.oddOver cr then b cr else a cr)) := by
  obtain ⟨i, hunder, hdir⟩ := exists_isOver_eq_false_dartDirection (ε := ε) hc cr
  have hover : D.isOver (cr, i + 1) = true := by rw [D.isOver_rot, hunder]; rfl
  have := placeColour_add_placeColourAfter hinj hc hd c hunder hdir
  rw [show D.rot (cr, i) = (cr, i + 1) from rfl, dartPassage_of_isOver_eq_false hunder,
    dartPassage_of_isOver hover] at this
  exact this

include hinj hc hd in
/-- At an overpassage, the colour at the passage and the colour just after it are the colour of
the dart. -/
theorem placeColour_eq_of_isOver (c : D.FoxColouring N) {d : D.Dart}
    (hover : D.isOver d = true) :
    placeColour v a b ε c (dartPassage a b d).1.1 (polygonPlace (dartPassage a b d)) =
        c.dart d ∧
      placeColourAfter v a b ε c (dartPassage a b d).1.1 (polygonPlace (dartPassage a b d)) =
        c.dart d := by
  obtain ⟨δ, hδ, h⟩ := exists_placeColour_eq_of_isOver hinj hc hd c hover
  have h0 := h 0
  simp only [Int.cast_zero, zero_mul, add_zero] at h0
  exact ⟨h0 _ (by simpa using hδ), placeColourAfter_eq hδ fun y hy₁ hy₂ =>
    h0 y (abs_lt.2 ⟨by linarith, by linarith⟩)⟩

end Colouring

namespace PD

/-- **A polygonal knot whose diagram has a Fox colouring is a coloured curve.** If the code `D`
is the diagram of a closed polygon, a Fox colouring modulo `N` of `D` that uses two colours
colours the polygon: run through as a periodic curve, it carries colours that are constant
along it except at the lower point of each crossing, where the colours before and after add up
to twice the colour of the upper point. -/
theorem IsDiagramOfPolygons.exists_colouredCurve {D : PD} {N : ℕ} {m : Fin 1 → ℕ}
    {v : (j : Fin 1) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)} (h : D.IsDiagramOfPolygons v)
    (c : D.FoxColouring N) (hne : ∃ d d', c.dart d ≠ c.dart d') :
    ∃ C : Knot.ColouredCurve N, Set.range C.curve = Knot.spaceComplexReal '' polygonCarrier v ∧
      ∃ t t', C.colF t ≠ C.colF t' := by
  obtain ⟨hv, a, b, ε, hinj, hc, hsh, hd, -⟩ := h
  have hw := spaceComplexReal_sub_fst_ne hc hsh
  have h0 : ∀ p : (Σ j : Fin 1, Fin (m j + 1)) × ℝ, p.1.1 = 0 := fun p => Subsingleton.elim _ _
  refine ⟨{ curve := polygonCurve (v 0)
            period := (m 0 : ℝ) + 1
            fwd := polygonFwd (v 0)
            bwd := polygonBwd (v 0)
            colF := placeColourAfter v a b ε c 0
            colB := placeColour v a b ε c 0
            slope := polygonSlope (v 0)
            period_pos := by positivity
            continuous_curve := continuous_polygonCurve (v 0)
            curve_periodic := polygonCurve_periodic (v 0)
            fwd_periodic := polygonFwd_periodic (v 0)
            bwd_periodic := polygonBwd_periodic (v 0)
            colF_periodic := fun t => by
              simpa using placeColourAfter_add_int_mul hinj hc c 0 t 1
            colB_periodic := fun t => by simpa using placeColour_add_int_mul hinj hc c 0 t 1
            eq_add_of_curve_eq := fun t t' h => eq_add_of_polygonCurve_eq hv h
            straight := polygonCurve_straight (v 0)
            fwd_ne := polygonFwd_fst_ne (v 0) hw
            bwd_ne := polygonBwd_fst_ne (v 0) hw
            slope_fwd := abs_polygonFwd_snd_le (v 0) hw
            slope_bwd := abs_polygonBwd_snd_le (v 0) hw
            col_const := exists_placeColour_sides hinj hc c 0
            crossing := ?_
            col_eq := ?_ }, range_polygonCurve_eq_image_polygonCarrier v, ?_⟩
  · intro t t' h1 h2
    obtain ⟨hb, hb', hcross, hthird⟩ := polygonCurve_crossing hv hinj hc hsh h1 h2
    obtain ⟨d, z, z', hunder, hdir, ht, ht'⟩ :=
      exists_dart_eq_polygonPlace_of_polygonCurve_lt hv hinj hc hsh ε h1 h2
    have hover : D.isOver (D.rot d) = true := by
      change D.isOver (d.1, d.2 + 1) = true
      rw [D.isOver_rot]
      change (!D.isOver d) = true
      rw [hunder]
      rfl
    have hO := placeColour_eq_of_isOver hinj hc hd c hover
    have hU := placeColour_add_placeColourAfter hinj hc hd c hunder hdir
    simp only [h0] at hO hU
    refine ⟨hb, hb', hcross, ?_, ?_, hthird⟩
    · rw [ht', placeColour_add_int_mul hinj hc, placeColourAfter_add_int_mul hinj hc, hO.1, hO.2]
    · rw [ht, ht', placeColour_add_int_mul hinj hc, placeColourAfter_add_int_mul hinj hc,
        placeColourAfter_add_int_mul hinj hc]
      exact hU
  · intro t hmax
    refine (placeColourAfter_eq_placeColour hinj hc hd c 0 t fun d hunder _ w heq => ?_).symm
    obtain ⟨t', h1, h2⟩ := exists_polygonCurve_lt_of_isOver_eq_false hv hinj hc hunder w
    rw [← heq] at h1 h2
    exact absurd (hmax t' h1) (not_le.2 h2)
  · obtain ⟨d, d', hdd⟩ := hne
    obtain ⟨x, hx⟩ := exists_placeColourAfter_eq_dart hinj hc hd c d
    obtain ⟨x', hx'⟩ := exists_placeColourAfter_eq_dart hinj hc hd c d'
    simp only [h0] at hx hx'
    refine ⟨x, x', ?_⟩
    change placeColourAfter v a b ε c 0 x ≠ placeColourAfter v a b ε c 0 x'
    rw [hx, hx']
    exact hdd

end PD

end Diagram
