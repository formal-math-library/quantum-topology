/-
From a drawing of a code by straight segments to a polygonal link with this diagram.
-/
import Canon.Lemmas.Diagram.Realization.Drawing
import Canon.Lemmas.Diagram.Realization.FreeLoops
import Canon.Lemmas.Diagram.Orientable

/-!
# Polygons from a drawing of a code

Let the paths `path d` form a drawing of the code `D` by straight segments
(`Diagram.PD.IsDrawing`).  After the choice of an orientation, the points of the paths of the
darts that leave their crossing are the vertices of closed polygons: each vertex is followed by
the next point of its path, and the last point of a path, which is the end of a dart arriving at
a crossing, is followed across the crossing by the end of the opposite dart.  The ends of the
over strand of each crossing are lifted to height `1`.

* `Diagram.PD.segPoint_injective`, `Diagram.PD.eq_half_of_segPoint_eq`: segments in the plane.
* `Diagram.PD.DrawingVertex`, `Diagram.PD.vertexPerm`, `Diagram.PD.vertexPosition`: the vertices,
  their successor and their points of space; `Diagram.PD.passageVertex`: the vertex at which the
  edge through a crossing begins.
* `Diagram.PD.eq_or_of_segPoint_eq`: two edges of the polygons meet only in the midpoint of the
  two diagonals of a crossing.
* `Diagram.PD.IsDrawing.isDiagramOfCycles`: the code is the diagram of these polygons, in the
  form of `Diagram.PD.IsDiagramOfCycles`.
* `Diagram.PD.IsDrawing.exists_isDiagramOfPolygons`: a code with a drawing by straight segments
  is the diagram of a polygonal link (`Diagram.PD.IsDiagramOfPolygons`).
-/

open Set

namespace Diagram

namespace PD

/-! ### Segments in the plane -/

/-- The positions on a segment with different ends are determined by the points. -/
theorem segPoint_injective {P Q : ℝ × ℝ} (hPQ : P ≠ Q) {t t' : ℝ}
    (h : segPoint P Q t = segPoint P Q t') : t = t' := by
  have h1 : t * (Q.1 - P.1) = t' * (Q.1 - P.1) := by
    have := congrArg Prod.fst h
    simp only [segPoint] at this
    linarith
  have h2 : t * (Q.2 - P.2) = t' * (Q.2 - P.2) := by
    have := congrArg Prod.snd h
    simp only [segPoint] at this
    linarith
  by_contra hne
  have h1' : Q.1 - P.1 = 0 := by
    have : (t - t') * (Q.1 - P.1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd (sub_eq_zero.1 h0) hne
    · exact h0
  have h2' : Q.2 - P.2 = 0 := by
    have : (t - t') * (Q.2 - P.2) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd (sub_eq_zero.1 h0) hne
    · exact h0
  exact hPQ (Prod.ext (by linarith) (by linarith))

/-- Position `0` of a segment is its first end. -/
theorem segPoint_zero (P Q : ℝ × ℝ) : segPoint P Q 0 = P := by
  simp [segPoint]

/-- The two diagonals of a parallelogram meet only in their midpoints. -/
theorem eq_half_of_segPoint_eq {A A' B B' : ℝ × ℝ} (hadd : A + A' = B + B')
    (hdet : (A.1 - A'.1) * (B.2 - B'.2) - (A.2 - A'.2) * (B.1 - B'.1) ≠ 0) {t t' : ℝ}
    (h : segPoint A A' t = segPoint B B' t') : t = 1 / 2 ∧ t' = 1 / 2 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have a1 := congrArg Prod.fst hadd
  have a2 := congrArg Prod.snd hadd
  simp only [segPoint, Prod.fst_add, Prod.snd_add] at h1 h2 a1 a2
  have e1 : (1 - 2 * t) * ((A.1 - A'.1) * (B.2 - B'.2) - (A.2 - A'.2) * (B.1 - B'.1)) = 0 := by
    linear_combination (2 * (B.2 - B'.2)) * h1 - (2 * (B.1 - B'.1)) * h2 -
      (B.2 - B'.2) * a1 + (B.1 - B'.1) * a2
  have e2 : (1 - 2 * t') * ((A.1 - A'.1) * (B.2 - B'.2) - (A.2 - A'.2) * (B.1 - B'.1)) = 0 := by
    linear_combination (2 * (A.2 - A'.2)) * h1 - (2 * (A.1 - A'.1)) * h2 -
      (A.2 - A'.2) * a1 + (A.1 - A'.1) * a2
  constructor
  · rcases mul_eq_zero.1 e1 with h0 | h0
    · linarith
    · exact absurd h0 hdet
  · rcases mul_eq_zero.1 e2 with h0 | h0
    · linarith
    · exact absurd h0 hdet

/-! ### The points of a drawing -/

namespace IsDrawing

variable {D : PD} {path : D.Dart → List (ℝ × ℝ)} (h : D.IsDrawing path)

include h

/-- Every path of a drawing has a point. -/
theorem length_pos (d : D.Dart) : 0 < (path d).length :=
  lt_of_lt_of_le (by norm_num) (h.two_le_length d)

/-- The two paths of an arc have the same number of points. -/
theorem length_edge (d : D.Dart) : (path (D.edge d)).length = (path d).length := by
  rw [h.path_edge, List.length_reverse]

/-- The end of a dart is the first point of its path. -/
theorem headI_eq (d : D.Dart) : (path d).headI = (path d)[0]'(h.length_pos d) := by
  have key : ∀ (l : List (ℝ × ℝ)) (hl : 0 < l.length), l.headI = l[0] := by
    intro l hl
    cases l with
    | nil => exact absurd hl (lt_irrefl _)
    | cons x l => rfl
  exact key _ _

/-- The points of the path of the dart at the other end of an arc. -/
theorem getElem_edge (d : D.Dart) (r : ℕ) (hr : r < (path (D.edge d)).length) :
    (path (D.edge d))[r] =
      (path d)[(path d).length - 1 - r]'(by have := h.length_pos d; omega) := by
  rw [List.getElem_of_eq (h.path_edge d) hr, List.getElem_reverse]

/-- The end of the dart at the other end of an arc is the last point of the path. -/
theorem headI_edge (d : D.Dart) :
    (path (D.edge d)).headI = (path d)[(path d).length - 1]'(by have := h.length_pos d; omega) := by
  rw [h.headI_eq, h.getElem_edge]
  rfl

/-- Consecutive points of a path are different. -/
theorem getElem_ne_succ (d : D.Dart) (r : ℕ) (hr : r + 1 < (path d).length) :
    (path d)[r] ≠ (path d)[r + 1] := by
  intro heq
  rcases h.point_inj d d r (r + 1) (by omega) hr heq with ⟨-, h1⟩ | ⟨h1, -⟩
  · omega
  · exact D.edge_ne d h1.symm

/-- The ends of two opposite darts are different points. -/
theorem headI_ne_opp (e : D.Dart) : (path e).headI ≠ (path (D.opp e)).headI := by
  intro heq
  rw [h.headI_eq, h.headI_eq] at heq
  rcases h.point_inj e (D.opp e) 0 0 (h.length_pos _) (h.length_pos _) heq with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact D.opp_ne e h1
  · have := h.two_le_length e
    omega

/-- The two diagonals at a crossing meet only in their midpoints. -/
theorem eq_half_of_diagonals (c : D.Crossing) (j j' : ZMod 4) (hj : j' = j + 1 ∨ j' = j + 3)
    {t t' : ℝ}
    (heq : segPoint (path (c, j)).headI (path (c, j + 2)).headI t =
      segPoint (path (c, j')).headI (path (c, j' + 2)).headI t') : t = 1 / 2 ∧ t' = 1 / 2 := by
  have ha := h.corner_add c
  have ht := h.corner_turn c
  have a1 := congrArg Prod.fst ha
  have a2 := congrArg Prod.snd ha
  simp only [Prod.fst_add, Prod.snd_add] at a1 a2
  have key : ∀ j j' : ZMod 4, (j' = j + 1 ∨ j' = j + 3) →
      (((j = 0 ∧ j + 2 = 2) ∨ (j = 2 ∧ j + 2 = 0)) ∧
        ((j' = 1 ∧ j' + 2 = 3) ∨ (j' = 3 ∧ j' + 2 = 1))) ∨
      (((j = 1 ∧ j + 2 = 3) ∨ (j = 3 ∧ j + 2 = 1)) ∧
        ((j' = 0 ∧ j' + 2 = 2) ∨ (j' = 2 ∧ j' + 2 = 0))) := by decide
  rcases key j j' hj with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ |
    ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ <;>
  · rw [h2, h4, h1, h3] at heq
    refine eq_half_of_segPoint_eq (Prod.ext ?_ ?_) (fun h0 => ?_) heq
    · simp only [Prod.fst_add]
      linarith
    · simp only [Prod.snd_add]
      linarith
    · linarith

end IsDrawing

/-! ### The vertices and their successor -/

section Vertices

variable {D : PD} (path : D.Dart → List (ℝ × ℝ)) (out : D.Dart → Bool)

/-- The vertices of the polygons drawn by the paths: the points of the paths of the darts that
leave their crossing, each given by its dart and its place in the path. -/
abbrev DrawingVertex : Type :=
  Σ d : {d : D.Dart // out d = true}, Fin (path d).length

variable {path out}

/-- The dart of a vertex and its place in the path of the dart. -/
def vertexCode (w : DrawingVertex path out) : D.Dart × ℕ :=
  (w.1.1, w.2.1)

/-- A vertex is determined by its dart and its place. -/
theorem vertexCode_injective : Function.Injective (vertexCode (path := path) (out := out)) := by
  rintro ⟨⟨d, hd⟩, ⟨i, hi⟩⟩ ⟨⟨d', hd'⟩, ⟨i', hi'⟩⟩ hc
  simp only [vertexCode, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  rfl

/-- The place of a vertex is a place of the path. -/
theorem vertexCode_lt (w : DrawingVertex path out) :
    (vertexCode w).2 < (path (vertexCode w).1).length :=
  w.2.2

/-- The dart of a vertex leaves its crossing. -/
theorem out_vertexCode (w : DrawingVertex path out) : out (vertexCode w).1 = true :=
  w.1.2

variable (path out) in
/-- The vertex at the place `i` of the path of the dart `d`. -/
def vertexOf (d : D.Dart) (hd : out d = true) (i : ℕ) (hi : i < (path d).length) :
    DrawingVertex path out :=
  ⟨⟨d, hd⟩, ⟨i, hi⟩⟩

/-- The point of the plane at a vertex. -/
def vertexPoint (w : DrawingVertex path out) : ℝ × ℝ :=
  (path w.1.1)[w.2.1]'w.2.2

/-- The point at a vertex with a given dart and place. -/
theorem vertexPoint_eq (w : DrawingVertex path out) {d : D.Dart} {i : ℕ}
    (hw : vertexCode w = (d, i)) (hi : i < (path d).length) : vertexPoint w = (path d)[i] := by
  obtain ⟨⟨d', hd'⟩, ⟨i', hi'⟩⟩ := w
  simp only [vertexCode, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  rfl

variable (h : D.IsDrawing path) (hoe : ∀ d, out (D.edge d) = !out d)
  (hoo : ∀ d, out (D.opp d) = !out d)

/-- The vertex after a vertex: the next point of the path, and after the last point of a path,
which is the end of a dart arriving at a crossing, the end of the opposite dart. -/
def vertexNext (w : DrawingVertex path out) : DrawingVertex path out :=
  if hi : w.2.1 + 1 < (path w.1.1).length then vertexOf path out w.1.1 w.1.2 (w.2.1 + 1) hi
  else vertexOf path out (D.opp (D.edge w.1.1)) (by rw [hoo, hoe, w.1.2]; rfl) 0 (h.length_pos _)

/-- The vertex after a vertex that is not the last of its path. -/
theorem vertexCode_vertexNext_of_lt (w : DrawingVertex path out)
    (hi : (vertexCode w).2 + 1 < (path (vertexCode w).1).length) :
    vertexCode (vertexNext h hoe hoo w) = ((vertexCode w).1, (vertexCode w).2 + 1) := by
  have hi' : w.2.1 + 1 < (path w.1.1).length := hi
  unfold vertexNext
  rw [dif_pos hi']
  rfl

/-- The vertex after the last vertex of a path. -/
theorem vertexCode_vertexNext_of_not_lt (w : DrawingVertex path out)
    (hi : ¬(vertexCode w).2 + 1 < (path (vertexCode w).1).length) :
    vertexCode (vertexNext h hoe hoo w) = (D.opp (D.edge (vertexCode w).1), 0) := by
  have hi' : ¬w.2.1 + 1 < (path w.1.1).length := hi
  unfold vertexNext
  rw [dif_neg hi']
  rfl

/-- Different vertices are followed by different vertices. -/
theorem vertexNext_injective : Function.Injective (vertexNext h hoe hoo) := by
  intro w w' hww
  apply vertexCode_injective
  have hc := congrArg vertexCode hww
  by_cases hi : (vertexCode w).2 + 1 < (path (vertexCode w).1).length <;>
    by_cases hi' : (vertexCode w').2 + 1 < (path (vertexCode w').1).length
  · rw [vertexCode_vertexNext_of_lt h hoe hoo w hi, vertexCode_vertexNext_of_lt h hoe hoo w' hi',
      Prod.mk.injEq] at hc
    exact Prod.ext hc.1 (by omega)
  · rw [vertexCode_vertexNext_of_lt h hoe hoo w hi,
      vertexCode_vertexNext_of_not_lt h hoe hoo w' hi', Prod.mk.injEq] at hc
    omega
  · rw [vertexCode_vertexNext_of_not_lt h hoe hoo w hi,
      vertexCode_vertexNext_of_lt h hoe hoo w' hi', Prod.mk.injEq] at hc
    omega
  · rw [vertexCode_vertexNext_of_not_lt h hoe hoo w hi,
      vertexCode_vertexNext_of_not_lt h hoe hoo w' hi', Prod.mk.injEq] at hc
    have h1 : (vertexCode w).1 = (vertexCode w').1 := by
      have := congrArg D.opp hc.1
      rw [D.opp_opp, D.opp_opp] at this
      have := congrArg D.edge this
      rwa [D.edge_edge, D.edge_edge] at this
    have h2 := vertexCode_lt w
    have h3 := vertexCode_lt w'
    rw [← h1] at hi' h3
    exact Prod.ext h1 (by omega)

/-- The successor of the vertices, as a permutation. -/
noncomputable def vertexPerm : Equiv.Perm (DrawingVertex path out) :=
  Equiv.ofBijective (vertexNext h hoe hoo)
    (Finite.injective_iff_bijective.1 (vertexNext_injective h hoe hoo))

/-- Along a path the successor moves to the next points. -/
theorem vertexCode_vertexPerm_pow (w : DrawingVertex path out) (q : ℕ)
    (hq : (vertexCode w).2 + q < (path (vertexCode w).1).length) :
    vertexCode ((vertexPerm h hoe hoo ^ q) w) = ((vertexCode w).1, (vertexCode w).2 + q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have ih' := ih (by omega)
    rw [pow_succ', Equiv.Perm.mul_apply]
    show vertexCode (vertexNext h hoe hoo ((vertexPerm h hoe hoo ^ q) w)) = _
    rw [vertexCode_vertexNext_of_lt h hoe hoo _ (by rw [ih']; exact (by omega)), ih']
    rfl

/-- The point at the vertex after a vertex that is not the last of its path. -/
theorem vertexPoint_vertexNext_of_lt (w : DrawingVertex path out)
    (hi : (vertexCode w).2 + 1 < (path (vertexCode w).1).length) :
    vertexPoint (vertexNext h hoe hoo w) = (path (vertexCode w).1)[(vertexCode w).2 + 1] :=
  vertexPoint_eq _ (vertexCode_vertexNext_of_lt h hoe hoo w hi) hi

/-- The point at the vertex after the last vertex of a path is the end of the dart opposite to
the dart at which the path arrives. -/
theorem vertexPoint_vertexNext_of_not_lt (w : DrawingVertex path out)
    (hi : ¬(vertexCode w).2 + 1 < (path (vertexCode w).1).length) :
    vertexPoint (vertexNext h hoe hoo w) = (path (D.opp (D.edge (vertexCode w).1))).headI := by
  rw [vertexPoint_eq _ (vertexCode_vertexNext_of_not_lt h hoe hoo w hi) (h.length_pos _),
    h.headI_eq]

include h in
/-- The point at the last vertex of a path is the end of the dart at which the path arrives. -/
theorem vertexPoint_of_not_lt (w : DrawingVertex path out)
    (hi : ¬(vertexCode w).2 + 1 < (path (vertexCode w).1).length) :
    vertexPoint w = (path (D.edge (vertexCode w).1)).headI := by
  have h2 : w.2.1 < (path w.1.1).length := w.2.2
  have hi' : ¬w.2.1 + 1 < (path w.1.1).length := hi
  rw [h.headI_edge, vertexPoint_eq w rfl h2]
  congr 1
  show w.2.1 = (path w.1.1).length - 1
  omega

/-! ### Where two edges meet -/

/-- Two segments of the paths meet only where they are the same point of the same segment. -/
theorem eq_of_segPoint_eq_of_lt_of_lt (w w' : DrawingVertex path out)
    (hi : (vertexCode w).2 + 1 < (path (vertexCode w).1).length)
    (hi' : (vertexCode w').2 + 1 < (path (vertexCode w').1).length) {s s' : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (heq : segPoint (vertexPoint w) (vertexPoint (vertexNext h hoe hoo w)) s =
      segPoint (vertexPoint w') (vertexPoint (vertexNext h hoe hoo w')) s') :
    w = w' ∧ s = s' := by
  have hlt := vertexCode_lt w
  have hlt' := vertexCode_lt w'
  rw [vertexPoint_vertexNext_of_lt h hoe hoo w hi, vertexPoint_vertexNext_of_lt h hoe hoo w' hi',
    vertexPoint_eq w rfl hlt, vertexPoint_eq w' rfl hlt'] at heq
  have hout : (vertexCode w').1 ≠ D.edge (vertexCode w).1 := by
    intro he
    have h1 := out_vertexCode w'
    rw [he, hoe, out_vertexCode w] at h1
    exact absurd h1 (by simp)
  rcases h.seg_seg _ _ _ _ hi hi' s s' ⟨hs.1, hs.2.le⟩ ⟨hs'.1, hs'.2.le⟩ heq with
    ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩
  · have hww : w = w' := vertexCode_injective (Prod.ext h1.symm h2.symm)
    subst hww
    exact ⟨rfl, segPoint_injective (h.getElem_ne_succ _ _ hi) heq⟩
  · exact absurd h1 hout
  · have hs0 : s = 0 := h1.resolve_right hs.2.ne
    have hs0' : s' = 0 := h2.resolve_right hs'.2.ne
    subst hs0 hs0'
    rw [segPoint_zero, segPoint_zero] at heq
    rcases h.point_inj _ _ _ _ hlt hlt' heq with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨vertexCode_injective (Prod.ext h1.symm h2.symm), rfl⟩
    · exact absurd h1 hout

/-- A segment of a path and a diagonal do not meet, the last end of each left aside. -/
theorem not_segPoint_eq_of_lt_of_not_lt (w w' : DrawingVertex path out)
    (hi : (vertexCode w).2 + 1 < (path (vertexCode w).1).length)
    (hi' : ¬(vertexCode w').2 + 1 < (path (vertexCode w').1).length) {s s' : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1) :
    segPoint (vertexPoint w) (vertexPoint (vertexNext h hoe hoo w)) s ≠
      segPoint (vertexPoint w') (vertexPoint (vertexNext h hoe hoo w')) s' := by
  intro heq
  have hlt := vertexCode_lt w
  have hlt' := vertexCode_lt w'
  rw [vertexPoint_vertexNext_of_lt h hoe hoo w hi, vertexPoint_eq w rfl hlt,
    vertexPoint_of_not_lt h w' hi', vertexPoint_vertexNext_of_not_lt h hoe hoo w' hi'] at heq
  obtain ⟨h1, h2⟩ := h.seg_diag _ _ hi (D.edge (vertexCode w').1) s s' ⟨hs.1, hs.2.le⟩
    ⟨hs'.1, hs'.2.le⟩ heq
  have hs0 : s = 0 := h1.resolve_right hs.2.ne
  have hs0' : s' = 0 := h2.resolve_right hs'.2.ne
  subst hs0 hs0'
  rw [segPoint_zero, segPoint_zero, h.headI_edge] at heq
  rcases h.point_inj _ _ _ _ hlt (by omega) heq with ⟨h1, h2⟩ | ⟨h1, -⟩
  · rw [h1] at h2
    omega
  · have h3 := out_vertexCode w'
    rw [h1, hoe, out_vertexCode w] at h3
    exact absurd h3 (by simp)

/-- Two diagonals meet only where they are the same point of the same diagonal, or in the
common midpoint of the two diagonals of a crossing. -/
theorem eq_or_of_segPoint_eq_of_not_lt_of_not_lt (w w' : DrawingVertex path out)
    (hi : ¬(vertexCode w).2 + 1 < (path (vertexCode w).1).length)
    (hi' : ¬(vertexCode w').2 + 1 < (path (vertexCode w').1).length) {s s' : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (heq : segPoint (vertexPoint w) (vertexPoint (vertexNext h hoe hoo w)) s =
      segPoint (vertexPoint w') (vertexPoint (vertexNext h hoe hoo w')) s') :
    (w = w' ∧ s = s') ∨ (s = 1 / 2 ∧ s' = 1 / 2 ∧
      (D.edge (vertexCode w').1).1 = (D.edge (vertexCode w).1).1 ∧
      ((D.edge (vertexCode w').1).2 = (D.edge (vertexCode w).1).2 + 1 ∨
        (D.edge (vertexCode w').1).2 = (D.edge (vertexCode w).1).2 + 3)) := by
  have hlt := vertexCode_lt w
  have hlt' := vertexCode_lt w'
  rw [vertexPoint_of_not_lt h w hi, vertexPoint_vertexNext_of_not_lt h hoe hoo w hi,
    vertexPoint_of_not_lt h w' hi', vertexPoint_vertexNext_of_not_lt h hoe hoo w' hi'] at heq
  have hww : D.edge (vertexCode w').1 = D.edge (vertexCode w).1 → w = w' := by
    intro he
    have hd : (vertexCode w').1 = (vertexCode w).1 := by
      have := congrArg D.edge he
      rwa [D.edge_edge, D.edge_edge] at this
    refine vertexCode_injective (Prod.ext hd.symm ?_)
    rw [hd] at hi' hlt'
    omega
  have ho : out (D.edge (vertexCode w).1) = false := by
    rw [hoe, out_vertexCode w]
    rfl
  have ho' : out (D.edge (vertexCode w').1) = false := by
    rw [hoe, out_vertexCode w']
    rfl
  rcases h.diag_diag _ _ s s' ⟨hs.1, hs.2.le⟩ ⟨hs'.1, hs'.2.le⟩ heq with hc | ⟨h1, h2⟩
  · have key : ∀ j j' : ZMod 4, j' = j ∨ j' = j + 2 ∨ j' = j + 1 ∨ j' = j + 3 := by decide
    rcases key (D.edge (vertexCode w).1).2 (D.edge (vertexCode w').1).2 with hj | hj | hj
    · have he : D.edge (vertexCode w').1 = D.edge (vertexCode w).1 := Prod.ext hc hj
      have := hww he
      subst this
      exact Or.inl ⟨rfl, segPoint_injective (h.headI_ne_opp _) heq⟩
    · have he : D.edge (vertexCode w').1 = D.opp (D.edge (vertexCode w).1) := Prod.ext hc hj
      rw [he, hoo, ho] at ho'
      exact absurd ho' (by simp)
    · refine Or.inr ?_
      obtain ⟨h1, h2⟩ := h.eq_half_of_diagonals (D.edge (vertexCode w).1).1
        (D.edge (vertexCode w).1).2 (D.edge (vertexCode w').1).2 hj (t := s) (t' := s') (by
          have e1 : ∀ e : D.Dart, ((e.1, e.2 + 2) : D.Dart) = D.opp e := fun e => rfl
          have e2 : ((D.edge (vertexCode w).1).1, (D.edge (vertexCode w').1).2) =
              D.edge (vertexCode w').1 := Prod.ext hc.symm rfl
          have e3 : ((D.edge (vertexCode w).1).1, (D.edge (vertexCode w').1).2 + 2) =
              D.opp (D.edge (vertexCode w').1) := Prod.ext hc.symm rfl
          rw [e1, e2, e3]
          exact heq)
      exact ⟨h1, h2, hc, hj⟩
  · have hs0 : s = 0 := h1.resolve_right hs.2.ne
    have hs0' : s' = 0 := h2.resolve_right hs'.2.ne
    subst hs0 hs0'
    rw [segPoint_zero, segPoint_zero, h.headI_eq, h.headI_eq] at heq
    rcases h.point_inj _ _ _ _ (h.length_pos _) (h.length_pos _) heq with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact Or.inl ⟨hww h1, rfl⟩
    · have := h.two_le_length (D.edge (vertexCode w).1)
      omega

/-- Two edges of the polygons meet only where they are the same point of the same edge, or in the
common midpoint of the two diagonals of a crossing. -/
theorem eq_or_of_segPoint_eq (w w' : DrawingVertex path out) {s s' : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (heq : segPoint (vertexPoint w) (vertexPoint (vertexNext h hoe hoo w)) s =
      segPoint (vertexPoint w') (vertexPoint (vertexNext h hoe hoo w')) s') :
    (w = w' ∧ s = s') ∨ (s = 1 / 2 ∧ s' = 1 / 2 ∧
      ¬(vertexCode w).2 + 1 < (path (vertexCode w).1).length ∧
      ¬(vertexCode w').2 + 1 < (path (vertexCode w').1).length ∧
      (D.edge (vertexCode w').1).1 = (D.edge (vertexCode w).1).1 ∧
      ((D.edge (vertexCode w').1).2 = (D.edge (vertexCode w).1).2 + 1 ∨
        (D.edge (vertexCode w').1).2 = (D.edge (vertexCode w).1).2 + 3)) := by
  by_cases hi : (vertexCode w).2 + 1 < (path (vertexCode w).1).length <;>
    by_cases hi' : (vertexCode w').2 + 1 < (path (vertexCode w').1).length
  · exact Or.inl (eq_of_segPoint_eq_of_lt_of_lt h hoe hoo w w' hi hi' hs hs' heq)
  · exact absurd heq (not_segPoint_eq_of_lt_of_not_lt h hoe hoo w w' hi hi' hs hs')
  · exact absurd heq.symm (not_segPoint_eq_of_lt_of_not_lt h hoe hoo w' w hi' hi hs' hs)
  · rcases eq_or_of_segPoint_eq_of_not_lt_of_not_lt h hoe hoo w w' hi hi' hs hs' heq with
      h1 | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2, hi, hi', h3, h4⟩

/-! ### The passages -/

variable (out) in
/-- The dart of the strand of `d` through its crossing along which the polygons arrive at the
crossing. -/
def inDart (d : D.Dart) : D.Dart :=
  if out d = true then D.opp d else d

include hoo in
/-- The polygons do not leave a crossing along the dart by which they arrive. -/
theorem out_inDart (d : D.Dart) : out (inDart out d) = false := by
  unfold inDart
  split_ifs with hd
  · rw [hoo, hd]
    rfl
  · simpa using hd

include hoo in
/-- Opposite darts lie on the same strand. -/
theorem inDart_opp (d : D.Dart) : inDart out (D.opp d) = inDart out d := by
  unfold inDart
  by_cases hd : out d = true
  · rw [if_neg (by rw [hoo, hd]; simp), if_pos hd]
  · rw [if_pos (by rw [hoo]; simpa using hd), if_neg hd, D.opp_opp]

/-- A dart by which the polygons arrive is the arriving dart of its strand. -/
theorem inDart_of_out_eq_false {d : D.Dart} (hd : out d = false) : inDart out d = d :=
  if_neg (by simp [hd])

/-- The vertex at which the edge through the crossing of `d` along the strand of `d` begins: the
last point of the path that arrives at the crossing along this strand. -/
def passageVertex (d : D.Dart) : DrawingVertex path out :=
  vertexOf path out (D.edge (inDart out d)) (by rw [hoe, out_inDart hoo]; rfl)
    ((path (D.edge (inDart out d))).length - 1) (Nat.sub_lt (h.length_pos _) Nat.one_pos)

/-- The dart and the place of the vertex of a passage. -/
theorem vertexCode_passageVertex (d : D.Dart) :
    vertexCode (passageVertex h hoe hoo d) =
      (D.edge (inDart out d), (path (D.edge (inDart out d))).length - 1) :=
  rfl

/-- Opposite darts have the same passage. -/
theorem passageVertex_opp (d : D.Dart) :
    passageVertex h hoe hoo (D.opp d) = passageVertex h hoe hoo d := by
  apply vertexCode_injective
  rw [vertexCode_passageVertex, vertexCode_passageVertex, inDart_opp hoo]

/-- The last vertex of a path is the vertex of the passage of the dart at which the path
arrives. -/
theorem eq_passageVertex_of_not_lt (w : DrawingVertex path out)
    (hi : ¬(vertexCode w).2 + 1 < (path (vertexCode w).1).length) :
    w = passageVertex h hoe hoo (D.edge (vertexCode w).1) := by
  apply vertexCode_injective
  have hd : out (D.edge (vertexCode w).1) = false := by
    rw [hoe, out_vertexCode w]
    rfl
  have hlt := vertexCode_lt w
  rw [vertexCode_passageVertex, inDart_of_out_eq_false hd, D.edge_edge]
  exact Prod.ext rfl (by omega)

/-- The vertex of a passage is the last vertex of its path. -/
theorem not_lt_passageVertex (d : D.Dart) :
    ¬(vertexCode (passageVertex h hoe hoo d)).2 + 1 <
      (path (vertexCode (passageVertex h hoe hoo d)).1).length := by
  rw [vertexCode_passageVertex]
  have := h.length_pos (D.edge (inDart out d))
  show ¬(path (D.edge (inDart out d))).length - 1 + 1 < (path (D.edge (inDart out d))).length
  omega

/-- The passage of a dart is the passage of the dart `0` or of the dart `1` of its crossing. -/
theorem passageVertex_eq (d : D.Dart) :
    ((d.2 = 0 ∨ d.2 = 2) ∧ passageVertex h hoe hoo d = passageVertex h hoe hoo (d.1, 0)) ∨
      ((d.2 = 1 ∨ d.2 = 3) ∧ passageVertex h hoe hoo d = passageVertex h hoe hoo (d.1, 1)) := by
  obtain ⟨c, i⟩ := d
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    revert i
    decide
  rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨Or.inl rfl, rfl⟩
  · exact Or.inr ⟨Or.inl rfl, rfl⟩
  · exact Or.inl ⟨Or.inr rfl, passageVertex_opp h hoe hoo (c, 0)⟩
  · exact Or.inr ⟨Or.inr rfl, passageVertex_opp h hoe hoo (c, 1)⟩

/-- The arriving dart of a strand lies at the crossing of the strand. -/
theorem inDart_fst (d : D.Dart) : (inDart out d).1 = d.1 := by
  unfold inDart
  split_ifs <;> rfl

/-- The arriving dart of the strand of `d` is `d` or the opposite dart. -/
theorem inDart_snd (d : D.Dart) : (inDart out d).2 = d.2 ∨ (inDart out d).2 = d.2 + 2 := by
  unfold inDart
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The vertices of the passages of two darts agree only if the darts lie on one strand. -/
theorem passageVertex_inj {d d' : D.Dart}
    (hdd : passageVertex h hoe hoo d = passageVertex h hoe hoo d') :
    d'.1 = d.1 ∧ (d'.2 = d.2 ∨ d'.2 = d.2 + 2) := by
  have hc := congrArg vertexCode hdd
  rw [vertexCode_passageVertex, vertexCode_passageVertex, Prod.mk.injEq] at hc
  have he : inDart out d = inDart out d' := by
    have := congrArg D.edge hc.1
    rwa [D.edge_edge, D.edge_edge] at this
  have h1 := inDart_fst (out := out) d
  have h1' := inDart_fst (out := out) d'
  have h2 := inDart_snd (out := out) d
  have h2' := inDart_snd (out := out) d'
  rw [he] at h1 h2
  refine ⟨h1'.symm.trans h1, ?_⟩
  have key : ∀ i i' j : ZMod 4, (j = i ∨ j = i + 2) → (j = i' ∨ j = i' + 2) →
      i' = i ∨ i' = i + 2 := by decide
  exact key _ _ _ h2 h2'

/-- The point at the vertex of a passage is the end of the arriving dart. -/
theorem vertexPoint_passageVertex (d : D.Dart) :
    vertexPoint (passageVertex h hoe hoo d) = (path (inDart out d)).headI := by
  rw [vertexPoint_of_not_lt h _ (not_lt_passageVertex h hoe hoo d), vertexCode_passageVertex,
    D.edge_edge]

/-- The vertex after the vertex of a passage is the end of the dart opposite to the arriving
dart. -/
theorem vertexCode_vertexNext_passageVertex (d : D.Dart) :
    vertexCode (vertexNext h hoe hoo (passageVertex h hoe hoo d)) =
      (D.opp (inDart out d), 0) := by
  rw [vertexCode_vertexNext_of_not_lt h hoe hoo _ (not_lt_passageVertex h hoe hoo d),
    vertexCode_passageVertex, D.edge_edge]

/-- The point at the vertex after the vertex of a passage. -/
theorem vertexPoint_vertexNext_passageVertex (d : D.Dart) :
    vertexPoint (vertexNext h hoe hoo (passageVertex h hoe hoo d)) =
      (path (D.opp (inDart out d))).headI := by
  rw [vertexPoint_vertexNext_of_not_lt h hoe hoo _ (not_lt_passageVertex h hoe hoo d),
    vertexCode_passageVertex, D.edge_edge]

/-- After the passage of a dart that leaves its crossing, the polygon runs through the path of
the dart. -/
theorem vertexCode_pow_passageVertex {d : D.Dart} (hd : out d = true) (q : ℕ)
    (hq : q < (path d).length) :
    vertexCode ((vertexPerm h hoe hoo ^ (q + 1)) (passageVertex h hoe hoo d)) = (d, q) := by
  have h0 : vertexCode (vertexPerm h hoe hoo (passageVertex h hoe hoo d)) = (d, 0) := by
    show vertexCode (vertexNext h hoe hoo _) = _
    rw [vertexCode_vertexNext_passageVertex]
    unfold inDart
    rw [if_pos hd, D.opp_opp]
  rw [pow_succ, Equiv.Perm.mul_apply, vertexCode_vertexPerm_pow h hoe hoo _ q (by rw [h0]; simpa),
    h0]
  simp

/-! ### The polygons in space -/

variable (D path) in
/-- The height of the vertex at the place `x.2` of the path of the dart `x.1`: the two ends of a
path lie at height `1` when their darts lie on the over strand of their crossing, every other
vertex lies at height `0`. -/
def vertexHeight (x : D.Dart × ℕ) : ℝ :=
  if x.2 = 0 then (if D.isOver x.1 = true then 1 else 0)
  else if x.2 + 1 = (path x.1).length then (if D.isOver (D.edge x.1) = true then 1 else 0)
  else 0

/-- The point of space at a vertex: its point of the plane, at its height. -/
noncomputable def vertexPosition (w : DrawingVertex path out) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(vertexPoint w).1, (vertexPoint w).2, vertexHeight D path (vertexCode w)]

/-- The shadow of a point of an edge of the polygons is the point of the segment between the
points of the plane at the two ends of the edge. -/
theorem polygonShadow_cyclePoint (w : DrawingVertex path out) (s : ℝ) :
    polygonShadow (cyclePoint (vertexPerm h hoe hoo) vertexPosition (w, s)) =
      segPoint (vertexPoint w) (vertexPoint (vertexNext h hoe hoo w)) s := by
  have hn : vertexPerm h hoe hoo w = vertexNext h hoe hoo w := rfl
  refine Prod.ext ?_ ?_
  · show cyclePoint _ _ (w, s) 0 =
      (vertexPoint w).1 + s * ((vertexPoint (vertexNext h hoe hoo w)).1 - (vertexPoint w).1)
    rw [cyclePoint_apply, hn]
    show (1 - s) * (vertexPoint w).1 + s * (vertexPoint (vertexNext h hoe hoo w)).1 = _
    ring
  · show cyclePoint _ _ (w, s) 1 =
      (vertexPoint w).2 + s * ((vertexPoint (vertexNext h hoe hoo w)).2 - (vertexPoint w).2)
    rw [cyclePoint_apply, hn]
    show (1 - s) * (vertexPoint w).2 + s * (vertexPoint (vertexNext h hoe hoo w)).2 = _
    ring

/-- Opposite darts lie both on the over strand or both on the under strand. -/
private theorem isOver_opp_aux (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
  obtain ⟨c, i⟩ := d
  have h1 := D.isOver_rot c i
  have h2 := D.isOver_rot c (i + 1)
  have h3 : D.opp (c, i) = (c, i + 1 + 1) := Prod.ext rfl (by show i + 2 = i + 1 + 1; ring)
  rw [h3, h2, h1, Bool.not_not]

/-- A dart on the other strand of a crossing lies over exactly when the given dart lies under. -/
private theorem isOver_other_aux {e e' : D.Dart} (hc : e'.1 = e.1)
    (hj : e'.2 = e.2 + 1 ∨ e'.2 = e.2 + 3) : D.isOver e' = !D.isOver e := by
  obtain ⟨c, j⟩ := e
  obtain ⟨c', j'⟩ := e'
  simp only at hc hj
  subst hc
  rcases hj with rfl | rfl
  · exact D.isOver_rot c' j
  · have h3 : j + 3 = j + 1 + 1 + 1 := by ring
    rw [h3, D.isOver_rot, D.isOver_rot, D.isOver_rot, Bool.not_not]

/-- The whole edge of a passage lies at height `1` when the strand passes over, and at height `0`
when it passes under. -/
theorem cyclePoint_passageVertex_two (d : D.Dart) (s : ℝ) :
    cyclePoint (vertexPerm h hoe hoo) vertexPosition (passageVertex h hoe hoo d, s) 2 =
      if D.isOver d = true then 1 else 0 := by
  have hin : D.isOver (inDart out d) = D.isOver d := by
    unfold inDart
    split_ifs
    · exact isOver_opp_aux d
    · rfl
  have h1 : vertexHeight D path (vertexCode (passageVertex h hoe hoo d)) =
      if D.isOver d = true then 1 else 0 := by
    have hlen := h.two_le_length (D.edge (inDart out d))
    rw [vertexCode_passageVertex]
    unfold vertexHeight
    rw [if_neg (by show ¬(path (D.edge (inDart out d))).length - 1 = 0; omega),
      if_pos (by
        show (path (D.edge (inDart out d))).length - 1 + 1 = (path (D.edge (inDart out d))).length
        omega), D.edge_edge, hin]
  have h2 : vertexHeight D path (vertexCode (vertexNext h hoe hoo (passageVertex h hoe hoo d))) =
      if D.isOver d = true then 1 else 0 := by
    rw [vertexCode_vertexNext_passageVertex]
    unfold vertexHeight
    rw [if_pos rfl, isOver_opp_aux, hin]
  have hn : vertexPerm h hoe hoo (passageVertex h hoe hoo d) =
      vertexNext h hoe hoo (passageVertex h hoe hoo d) := rfl
  rw [cyclePoint_apply, hn]
  show (1 - s) * vertexHeight D path (vertexCode (passageVertex h hoe hoo d)) +
    s * vertexHeight D path (vertexCode (vertexNext h hoe hoo (passageVertex h hoe hoo d))) = _
  rw [h1, h2]
  ring

/-- The passage of a dart, in the form of `Diagram.cyclePassage`. -/
theorem cyclePassage_passageVertex (d : D.Dart) :
    cyclePassage (fun c => (passageVertex h hoe hoo (c, 0), (1 / 2 : ℝ)))
      (fun c => (passageVertex h hoe hoo (c, 1), (1 / 2 : ℝ))) d =
        (passageVertex h hoe hoo d, 1 / 2) := by
  unfold cyclePassage
  rcases passageVertex_eq h hoe hoo d with ⟨hd, hp⟩ | ⟨hd, hp⟩
  · rw [if_pos hd, hp]
  · have hd' : ¬(d.2 = 0 ∨ d.2 = 2) := by
      have key : ∀ i : ZMod 4, (i = 1 ∨ i = 3) → ¬(i = 0 ∨ i = 2) := by decide
      exact key _ hd
    rw [if_neg hd', hp]

/-- The midpoint of the diagonal of a strand does not depend on the direction of the strand. -/
theorem segPoint_half_inDart (d : D.Dart) :
    segPoint (path (inDart out d)).headI (path (D.opp (inDart out d))).headI (1 / 2) =
      segPoint (path d).headI (path (D.opp d)).headI (1 / 2) := by
  unfold inDart
  split_ifs
  · rw [D.opp_opp]
    refine Prod.ext ?_ ?_ <;> simp only [segPoint] <;> ring
  · rfl

/-- The code `D` is the diagram of the polygons drawn by the paths of a drawing of `D`, with the
ends of the over strands lifted. -/
theorem IsDrawing.isDiagramOfCycles :
    D.IsDiagramOfCycles (vertexPerm h hoe hoo) vertexPosition
      (fun c => (passageVertex h hoe hoo (c, 0), (1 / 2 : ℝ)))
      (fun c => (passageVertex h hoe hoo (c, 1), (1 / 2 : ℝ))) out where
  injOn := by
    rintro ⟨w, s⟩ hp ⟨w', s'⟩ hq hpq
    have hsh := congrArg polygonShadow hpq
    rw [polygonShadow_cyclePoint, polygonShadow_cyclePoint] at hsh
    rcases eq_or_of_segPoint_eq h hoe hoo w w' hp.2 hq.2 hsh with
      ⟨rfl, rfl⟩ | ⟨-, -, hi, hi', hc, hj⟩
    · rfl
    · exfalso
      have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hpq
      simp only at hz
      rw [eq_passageVertex_of_not_lt h hoe hoo w hi, eq_passageVertex_of_not_lt h hoe hoo w' hi',
        cyclePoint_passageVertex_two, cyclePoint_passageVertex_two, isOver_other_aux hc hj] at hz
      cases hov : D.isOver (D.edge (vertexCode w).1) <;> simp [hov] at hz
  edge_injective := by
    have key : ∀ i i' : ZMod 4, (i' = i ∨ i' = i + 2) → (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 0) →
        False := by decide
    rintro (c | c) (c' | c') hcc
    · exact congrArg Sum.inl (passageVertex_inj h hoe hoo hcc).1.symm
    · exact (key _ _ (passageVertex_inj h hoe hoo hcc).2 (Or.inl ⟨rfl, rfl⟩)).elim
    · exact (key _ _ (passageVertex_inj h hoe hoo hcc).2 (Or.inr ⟨rfl, rfl⟩)).elim
    · exact congrArg Sum.inr (passageVertex_inj h hoe hoo hcc).1.symm
  mem_a := fun c => ⟨by norm_num, by norm_num⟩
  mem_b := fun c => ⟨by norm_num, by norm_num⟩
  shadow_eq := by
    intro c
    rw [polygonShadow_cyclePoint, polygonShadow_cyclePoint, vertexPoint_passageVertex,
      vertexPoint_vertexNext_passageVertex, vertexPoint_passageVertex,
      vertexPoint_vertexNext_passageVertex, segPoint_half_inDart, segPoint_half_inDart]
    have ha := h.corner_add c
    have a1 := congrArg Prod.fst ha
    have a2 := congrArg Prod.snd ha
    simp only [Prod.fst_add, Prod.snd_add] at a1 a2
    refine Prod.ext ?_ ?_
    · show (path (c, 0)).headI.1 + 1 / 2 * ((path (c, 2)).headI.1 - (path (c, 0)).headI.1) =
        (path (c, 1)).headI.1 + 1 / 2 * ((path (c, 3)).headI.1 - (path (c, 1)).headI.1)
      linarith
    · show (path (c, 0)).headI.2 + 1 / 2 * ((path (c, 2)).headI.2 - (path (c, 0)).headI.2) =
        (path (c, 1)).headI.2 + 1 / 2 * ((path (c, 3)).headI.2 - (path (c, 1)).headI.2)
      linarith
  turn_pos := by
    intro c
    have ht := h.corner_turn c
    have hn : ∀ d, vertexPerm h hoe hoo (passageVertex h hoe hoo d) =
        vertexNext h hoe hoo (passageVertex h hoe hoo d) := fun d => rfl
    have e2 : D.opp (c, 0) = (c, 2) := rfl
    have e3 : D.opp (c, 1) = (c, 3) := rfl
    have e0 : D.opp (c, 2) = (c, 0) := rfl
    have e1 : D.opp (c, 3) = (c, 1) := rfl
    show 0 < (if out (c, 0) = out (c, 1) then (1 : ℝ) else -1) *
      (((vertexPoint (vertexPerm h hoe hoo (passageVertex h hoe hoo (c, 0)))).1 -
            (vertexPoint (passageVertex h hoe hoo (c, 0))).1) *
          ((vertexPoint (vertexPerm h hoe hoo (passageVertex h hoe hoo (c, 1)))).2 -
            (vertexPoint (passageVertex h hoe hoo (c, 1))).2) -
        ((vertexPoint (vertexPerm h hoe hoo (passageVertex h hoe hoo (c, 0)))).2 -
            (vertexPoint (passageVertex h hoe hoo (c, 0))).2) *
          ((vertexPoint (vertexPerm h hoe hoo (passageVertex h hoe hoo (c, 1)))).1 -
            (vertexPoint (passageVertex h hoe hoo (c, 1))).1))
    rw [hn, hn, vertexPoint_passageVertex, vertexPoint_vertexNext_passageVertex,
      vertexPoint_passageVertex, vertexPoint_vertexNext_passageVertex]
    unfold inDart
    cases h0 : out (c, 0) <;> cases h1 : out (c, 1) <;>
      simp only [e0, e1, e2, e3, if_true, if_false, Bool.false_eq_true, reduceCtorEq] <;>
      linarith
  over_iff := by
    intro c
    rw [cyclePoint_passageVertex_two, cyclePoint_passageVertex_two]
    have h1 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
    unfold oddOver
    rw [h1]
    cases D.isOver (c, 0) <;> simp
  eq_passage := by
    rintro ⟨w, s⟩ hp ⟨w', s'⟩ hq hne hsh
    rw [polygonShadow_cyclePoint, polygonShadow_cyclePoint] at hsh
    rcases eq_or_of_segPoint_eq h hoe hoo w w' hp.2 hq.2 hsh with
      ⟨rfl, rfl⟩ | ⟨hs, hs', hi, hi', hc, hj⟩
    · exact absurd rfl hne
    · have key : ∀ j j' : ZMod 4, (j' = j + 1 ∨ j' = j + 3) →
          ((j = 0 ∨ j = 2) → (j' = 0 ∨ j' = 2) → False) ∧
            ((j = 1 ∨ j = 3) → (j' = 1 ∨ j' = 3) → False) := by decide
      have hw := eq_passageVertex_of_not_lt h hoe hoo w hi
      have hw' := eq_passageVertex_of_not_lt h hoe hoo w' hi'
      refine ⟨(D.edge (vertexCode w).1).1, ?_⟩
      rcases passageVertex_eq h hoe hoo (D.edge (vertexCode w).1) with ⟨he, hp1⟩ | ⟨he, hp1⟩ <;>
        rcases passageVertex_eq h hoe hoo (D.edge (vertexCode w').1) with
          ⟨he', hp2⟩ | ⟨he', hp2⟩
      · exact ((key _ _ hj).1 he he').elim
      · rw [hc] at hp2
        exact Or.inl ⟨Prod.ext (hw.trans hp1) hs, Prod.ext (hw'.trans hp2) hs'⟩
      · rw [hc] at hp2
        exact Or.inr ⟨Prod.ext (hw.trans hp1) hs, Prod.ext (hw'.trans hp2) hs'⟩
      · exact ((key _ _ hj).2 he he').elim
  out_edge := hoe
  out_opp := hoo
  next := by
    intro d hd
    refine ⟨(path d).length, h.length_pos d, ?_, ?_⟩
    · rw [cyclePassage_passageVertex, cyclePassage_passageVertex]
      apply vertexCode_injective
      have hlen := h.length_pos d
      have hd' : out (D.edge d) = false := by
        rw [hoe, hd]
        rfl
      show vertexCode ((vertexPerm h hoe hoo ^ (path d).length) (passageVertex h hoe hoo d)) =
        vertexCode (passageVertex h hoe hoo (D.edge d))
      rw [vertexCode_passageVertex, inDart_of_out_eq_false hd', D.edge_edge,
        show (path d).length = (path d).length - 1 + 1 by omega,
        vertexCode_pow_passageVertex h hoe hoo hd _ (by omega)]
      simp
    · intro q hq0 hq d' hdd
      rw [cyclePassage_passageVertex, cyclePassage_passageVertex] at hdd
      have hc := congrArg vertexCode hdd
      simp only at hc
      rw [vertexCode_passageVertex, show q = q - 1 + 1 by omega,
        vertexCode_pow_passageVertex h hoe hoo hd _ (by omega), Prod.mk.injEq] at hc
      obtain ⟨hc1, hc2⟩ := hc
      rw [hc1] at hc2
      omega

/-- Every vertex lies on a polygon that passes through a crossing. -/
theorem exists_sameCycle_passageVertex (w : DrawingVertex path out) :
    ∃ c, (vertexPerm h hoe hoo).SameCycle (passageVertex h hoe hoo (c, 0)) w ∨
      (vertexPerm h hoe hoo).SameCycle (passageVertex h hoe hoo (c, 1)) w := by
  have hw : (vertexPerm h hoe hoo ^ ((vertexCode w).2 + 1))
      (passageVertex h hoe hoo (vertexCode w).1) = w :=
    vertexCode_injective
      (vertexCode_pow_passageVertex h hoe hoo (out_vertexCode w) _ (vertexCode_lt w))
  have hsc : (vertexPerm h hoe hoo).SameCycle (passageVertex h hoe hoo (vertexCode w).1) w :=
    ⟨(((vertexCode w).2 + 1 : ℕ) : ℤ), by rw [zpow_natCast, hw]⟩
  rcases passageVertex_eq h hoe hoo (vertexCode w).1 with ⟨-, hp⟩ | ⟨-, hp⟩
  · exact ⟨(vertexCode w).1.1, Or.inl (hp ▸ hsc)⟩
  · exact ⟨(vertexCode w).1.1, Or.inr (hp ▸ hsc)⟩

end Vertices

/-- **Every drawing of a code by straight segments is the shadow of a polygonal link whose
diagram is the code.**  The polygons run along the paths of the drawing and straight across the
crossings, the ends of the over strands are lifted, and each component without crossings is drawn
by a triangle away from the rest. -/
theorem IsDrawing.exists_isDiagramOfPolygons {D : PD} {path : D.Dart → List (ℝ × ℝ)}
    (h : D.IsDrawing path) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
      D.IsDiagramOfPolygons v := by
  obtain ⟨o⟩ := D.nonempty_orientation
  exact (h.isDiagramOfCycles o.out_edge o.out_opp).exists_isDiagramOfPolygons_of_forall_sameCycle
    (exists_sameCycle_passageVertex h o.out_edge o.out_opp)

end PD

end Diagram
