/-
Tests of pictures.
-/
import Canon.DefectTQFT.Gray.Picture
import Canon.Lemmas.DefectTQFT.Gray.Drawing.StackReading
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.DefectTQFT.Gray.SingleWall
import Canon.Lemmas.DefectTQFT.Gray.ThreeWallsLine
import Canon.Lemmas.FurtherTheory.ChartedSphere.Uniqueness
import Canon.Lemmas.FurtherTheory.Picture.StarPiece
import Canon.Lemmas.FurtherNotions.ChartOrientation
import Canon.Lemmas.DefectTQFT.Bord.Examples.Simplex
import Canon.Models.FurtherTheory.Picture.StarBook
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Marks of the five kinds and their turning by half a turn; the straight drawings of a complex, which
are isomorphisms exactly onto the pictures that show it; single vertices in the strata of all
indices; a rising segment, a broken line, a vertical triangle and the interval with an oriented
point inside, and an arc of a parabola, which is no picture of a segment; the cubes over diagrams,
among them the cube of a wall and the cube of a line on which three walls meet; the star-like discs
and the cylinders over them, with any number of arms of any signs; and the complex, up to one
isomorphism, and the star-like models that a picture determines.
-/

namespace DefectTQFT.GrayPictureSanity

open Matrix PlainSimplex Topology

universe u

/-- The unit vector of the first coordinate. -/
def ex : Fin 3 → ℝ := ![1, 0, 0]
/-- The unit vector of the middle coordinate. -/
def ey : Fin 3 → ℝ := ![0, 1, 0]
/-- The unit vector of the last coordinate. -/
def ez : Fin 3 → ℝ := ![0, 0, 1]

/-- The standard frame is positive for a bulk and an odd permutation of it is not. -/
theorem bulk_orientation :
    (Mark.bulk (L := Labels) ()).orientValue [ex, ey, ez] = 1 ∧
      (Mark.bulk (L := Labels) ()).orientValue [ey, ex, ez] = -1 := by
  constructor <;> simp [Mark.orientValue, ex, ey, ez, det_fin_three]

/-- On a surface of sign `1` the vertical, then the middle unit vector is positive, whatever the
slope of the surface; the sign `-1` reverses this. -/
theorem surface_orientation (a b : ℝ) :
    (Mark.surface (L := Labels) ((), 1)).orientValue [![a, 0, 1], ![b, 1, 0]] = 1 ∧
      (Mark.surface (L := Labels) ((), 1)).orientValue [![b, 1, 0], ![a, 0, 1]] = -1 ∧
      (Mark.surface (L := Labels) ((), -1)).orientValue [![a, 0, 1], ![b, 1, 0]] = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Mark.orientValue]

/-- A line of sign `1` rises and one of sign `-1` falls. -/
theorem line_orientation (a b : ℝ) :
    (Mark.line (L := Labels) () 1).orientValue [![a, b, 1]] = 1 ∧
      (Mark.line (L := Labels) () (-1)).orientValue [![a, b, -1]] = 1 := by
  constructor <;> simp [Mark.orientValue]

/-- The empty frame of a point is positive exactly for the sign `1`. -/
theorem point_orientation :
    (Mark.point (L := Labels) () 1).orientValue [] = 1 ∧
      (Mark.point (L := Labels) () (-1)).orientValue [] = -1 := by
  constructor <;> simp [Mark.orientValue]

/-- No frame is read off at a crease. -/
theorem crease_orientation (vs : List (Fin 3 → ℝ)) :
    (Mark.crease (L := Labels) ()).orientValue vs = 0 := by
  simp [Mark.orientValue]

/-- The strata of the marks have the indices of bulks, surfaces, lines and points. -/
theorem stratum_index :
    ((Mark.bulk (L := Labels) ()).stratum.1, (Mark.surface (L := Labels) ((), 1)).stratum.1,
      (Mark.crease (L := Labels) ()).stratum.1, (Mark.line (L := Labels) () 1).stratum.1,
      (Mark.point (L := Labels) () 1).stratum.1) = (3, 2, 2, 1, 0) :=
  rfl

/-- Whatever the labels, each of them can be drawn, the labels of points included. -/
theorem exists_mark_stratum {L : Fin 4 → Type u} : ∀ l : Σ i, L i, ∃ m : Mark L, m.stratum = l
  | ⟨0, P⟩ => ⟨.point P 1, rfl⟩
  | ⟨1, X⟩ => ⟨.line X 1, rfl⟩
  | ⟨2, x⟩ => ⟨.surface (x, 1), rfl⟩
  | ⟨3, u⟩ => ⟨.bulk u, rfl⟩

/-- Every mark other than a crease orients some frame: points, lines and surfaces have two
orientations and none that is degenerate. -/
theorem exists_orientValue_ne_zero {L : Fin 4 → Type u} (m : Mark L)
    (h : ∀ x, m ≠ .crease x) : ∃ vs, m.orientValue vs ≠ 0 := by
  cases m with
  | bulk u => exact ⟨[ex, ey, ez], by simp [Mark.orientValue, ex, ey, ez, det_fin_three]⟩
  | surface x => exact ⟨[ez, ey], by simp [Mark.orientValue, ey, ez]⟩
  | crease x => exact absurd rfl (h x)
  | line X σ => exact ⟨[ez], by simp [Mark.orientValue, ez]⟩
  | point P σ => exact ⟨[], by simp [Mark.orientValue]⟩

/-- A surface, a line and a point can each be drawn with both orientations: some frame is positive
for one of two marks of the same label and negative for the other. -/
theorem exists_opposite_marks {L : Fin 4 → Type u} : ∀ l : Σ i, L i, l.1 ≠ 3 →
    ∃ m m' : Mark L, m.stratum = l ∧ m'.stratum = l ∧
      ∃ vs, m.orientValue vs = 1 ∧ m'.orientValue vs = -1
  | ⟨0, P⟩, _ => ⟨.point P 1, .point P (-1), rfl, rfl, [], by simp [Mark.orientValue]⟩
  | ⟨1, X⟩, _ => ⟨.line X 1, .line X (-1), rfl, rfl, [ez], by simp [Mark.orientValue, ez]⟩
  | ⟨2, x⟩, _ => ⟨.surface (x, 1), .surface (x, -1), rfl, rfl, [ez, ey], by
      simp [Mark.orientValue, ez, ey]⟩
  | ⟨3, _⟩, h => absurd rfl h

/-- A region of bulk is drawn in one way only, with the orientation of the cube. -/
theorem eq_bulk {L : Fin 4 → Type u} (m : Mark L) (v : L 3) (h : m.stratum = ⟨3, v⟩) :
    m = .bulk v := by
  cases m <;> simp [Mark.stratum] at h ⊢
  exact h

/-- Half a turn about the middle coordinate, on vectors. -/
def halfTurn (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![-v 0, v 1, -v 2]

/-- Half a turn about the middle coordinate, which gives the `#`-dual, reverses the orientation
of every plane and every line and keeps that of the bulks and the points. -/
theorem halfTurn_orientation (σ : ℤˣ) (a b c : Fin 3 → ℝ) :
    (Mark.bulk (L := Labels) ()).orientValue [halfTurn a, halfTurn b, halfTurn c] =
        (Mark.bulk (L := Labels) ()).orientValue [a, b, c] ∧
      (Mark.surface (L := Labels) ((), σ)).orientValue [halfTurn a, halfTurn b] =
        (Mark.surface (L := Labels) ((), -σ)).orientValue [a, b] ∧
      (Mark.line (L := Labels) () σ).orientValue [halfTurn a] =
        (Mark.line (L := Labels) () (-σ)).orientValue [a] ∧
      (Mark.point (L := Labels) () σ).orientValue ([].map halfTurn) =
        (Mark.point (L := Labels) () σ).orientValue [] := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp [Mark.orientValue, halfTurn, det_fin_three]
  · simp [Mark.orientValue, halfTurn]; ring
  · simp [Mark.orientValue, halfTurn]

/-- A stack of one surface: the surface in the middle, the bulk it starts from in front and the
one it leads to at the back. -/
theorem stackMark_wall {D : DefectData.{u} 3} (s t : D.Label 2 → D.Label 3) (v : D.Label 3)
    (y : D.Label 2 × ℤˣ) :
    stackMark s t v (evenlySpaced [y]) (1 / 2) = .surface y ∧
      stackMark s t v (evenlySpaced [y]) 1 = .bulk v ∧
      stackMark s t v (evenlySpaced [y]) 0 = .bulk (DefectData₃.signedEnd t s y) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [evenlySpaced, stackMark, slot, List.zipIdx, List.find?, List.countP_cons, bulkAfter]

/-- The plane of a word of one letter, turned by half a turn, is the plane of the reversed
word. -/
theorem halfTurn_wall {D : DefectData.{u} 3} {A : AdjacencyReading D} (x : A.data.D2 × ℤˣ)
    (a b : Fin 3 → ℝ) :
    ((SurfaceWord.single x).reverse.drawing (1 - 1 / 2)).orientValue [a, b] =
      ((SurfaceWord.single x).drawing (1 / 2)).orientValue [halfTurn a, halfTurn b] := by
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (SurfaceWord.single x).reverse.drawing (1 / 2) = .surface (x.1, -x.2) from
      (stackMark_wall _ _ _ _).1,
    show (SurfaceWord.single x).drawing (1 / 2) = .surface x from (stackMark_wall _ _ _ _).1]
  simp [Mark.orientValue, halfTurn]
  ring

/-- The normals at the centres of the six faces point out of the cube. -/
theorem cubeOutward_centres :
    cubeOutward ![1, 1 / 2, 1 / 2] = ex ∧ cubeOutward ![0, 1 / 2, 1 / 2] = -ex ∧
      cubeOutward ![1 / 2, 1, 1 / 2] = ey ∧ cubeOutward ![1 / 2, 0, 1 / 2] = -ey ∧
      cubeOutward ![1 / 2, 1 / 2, 1] = ez ∧ cubeOutward ![1 / 2, 1 / 2, 0] = -ez := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (funext i; fin_cases i <;> simp [cubeOutward, ex, ey, ez] )

/-- Where an edge of the top face is met, the top face has priority. -/
theorem cubeOutward_edge : cubeOutward ![1 / 2, 1, 1] = ez := by
  funext i; fin_cases i <;> simp [cubeOutward, ez]

/-- A point of an upward line on the top face of the cube is positive and on the bottom face
negative: the outward normal comes after the frame of the point. -/
theorem point_signs :
    (Mark.line (L := Labels) () 1).orientValue [cubeOutward ![1 / 2, 1 / 2, 1]] = 1 ∧
      (Mark.line (L := Labels) () 1).orientValue [cubeOutward ![1 / 2, 1 / 2, 0]] = -1 := by
  constructor <;> simp [Mark.orientValue, cubeOutward]

/-- A curve on the top face in a surface of sign `1` runs towards the low end of the middle
coordinate: the frame of curve and outward normal is then positive. -/
theorem curve_sign :
    (Mark.surface (L := Labels) ((), 1)).orientValue [-ey, cubeOutward ![1 / 2, 1 / 2, 1]] = 1 := by
  simp [Mark.orientValue, cubeOutward, ey]

/-- The boundary of the cube has its face centres and not its centre. -/
theorem cubeBoundary_points :
    ![1 / 2, 1 / 2, 1] ∈ cubeBoundary ∧ ![1 / 2, 1 / 2, 1 / 2] ∉ cubeBoundary := by
  constructor <;> norm_num
    [cubeBoundary, Fin.forall_fin_succ, Fin.exists_fin_succ, Matrix.cons_val_two]

open StratifiedComplex

section Drawings

variable {L : Fin 4 → Type u} {c : ℕ} {P : StratifiedComplex L c} {S : Set (Fin 3 → ℝ)}
  {mark : (Fin 3 → ℝ) → Mark L} {normal : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- A straight drawing of a complex, with the same mark and the same vectors throughout each open
simplex, is an isomorphism onto the picture exactly if the picture shows the complex. -/
theorem drawing_chart_iff (h : P.Space ≃ₜ S) (g : ℕ → Fin 3 → ℝ)
    (hg : ∀ x, (h x).1 = ∑ v ∈ P.vertexFinset, x.1 v • g v)
    (hc : ∀ x y : P.Space, P.support x.1 = P.support y.1 →
      mark (h x).1 = mark (h y).1 ∧ normal (h x).1 = normal (h y).1) :
    (∃ φ : P.PictureIso S mark normal, φ.toHomeomorph = h) ↔ P.IsDrawnAs g mark normal := by
  refine ⟨?_, fun H => ⟨⟨h, P, g, .refl P, H, hg⟩, rfl⟩⟩
  rintro ⟨φ, rfl⟩ x q hq
  obtain rfl : (φ.toHomeomorph x).1 = q := (hg x).trans hq.symm
  refine ⟨φ.labelAt_eq x, fun k hk hT => ?_⟩
  obtain ⟨y, hy, hpos⟩ := φ.exists_point_of_isTop hg hk hT
  rwa [(hc y x hy).1, (hc y x hy).2] at hpos

end Drawings

/-- A simplex is shown by marks of one stratum that do not change inside it exactly if this is its
stratum and the edges from the first vertex, followed by the normal vectors inside the simplex, have
its orientation. -/
theorem simplex_isDrawnAs_iff {k c : ℕ} {i : Fin 4} {ε : ℤˣ} {h : k + 1 + c = i + 1}
    {mark : (Fin 3 → ℝ) → Mark Labels} {normal : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
    {g : ℕ → Fin 3 → ℝ} {m : Mark Labels} {vs : List (Fin 3 → ℝ)}
    (hm : ∀ x : (simplex (k + 1) c i ε h).Space, (mark (evalAt _ g x)).stratum = m.stratum ∧
      ((simplex (k + 1) c i ε h).support x.1 = Finset.range (k + 1) →
        mark (evalAt _ g x) = m ∧ normal (evalAt _ g x) = vs)) :
    (simplex (k + 1) c i ε h).IsDrawnAs g mark normal ↔ m.stratum = ⟨i, ()⟩ ∧
      0 < ((ε : ℤ) : ℝ) * m.orientValue ((List.ofFn fun a : Fin k => g (a + 1) - g 0) ++ vs) := by
  constructor
  · intro H
    obtain ⟨x, hx⟩ := exists_support_eq (P := simplex (k + 1) c i ε h) (s := Finset.range (k + 1))
      (by simp [faces, simplex, simplexLabel])
    obtain ⟨h1, h2⟩ := H x _ rfl
    have hk : ((simplex (k + 1) c i ε h).support x.1).card = k + 1 := by rw [hx, Finset.card_range]
    have hT : (simplex (k + 1) c i ε h).IsTop _ := ⟨⟨i, ()⟩, simplex_labelAt x, by rw [hk, h]⟩
    have h3 := h2 k hk hT
    obtain ⟨-, ho, ha⟩ := simplex_top hT hk
    obtain ⟨hx1, hx2⟩ := (hm x).2 hx
    simp only [evalAt] at hx1 hx2
    rw [hx1] at h1 h3
    rw [hx2] at h3
    refine ⟨(Option.some_inj.1 ((simplex_labelAt x).symm.trans h1)).symm, ?_⟩
    simpa only [ho, ha, Fin.val_succ, Fin.val_zero] using h3
  · rintro ⟨hi, hpos⟩ x q rfl
    refine ⟨(simplex_labelAt x).trans (congrArg some ((hm x).1.trans hi).symm), fun k' hk hT => ?_⟩
    obtain ⟨hk', ho, ha⟩ := simplex_top hT hk
    obtain rfl := Nat.succ_injective hk'
    obtain ⟨hx1, hx2⟩ := (hm x).2 (simplex_isTop hT).1
    simp only [evalAt] at hx1 hx2
    rw [hx1, hx2]
    simpa only [ho, ha, Fin.val_succ, Fin.val_zero] using hpos

/-- A vertex has a chart on the origin completed by the vectors `vs` exactly if the mark there
has its stratum and `vs` are positive for its orientation. -/
theorem nonempty_dotChart_iff (i : Fin 4) (ε : ℤˣ) (m : Mark Labels) (vs : List (Fin 3 → ℝ)) :
    Nonempty ((dot i ε).PictureIso {0} (fun _ => m) fun _ => vs) ↔
      m.stratum = ⟨i, ()⟩ ∧ 0 < ((ε : ℤ) : ℝ) * m.orientValue vs := by
  refine Iff.trans ⟨fun ⟨φ⟩ => ⟨φ, Homeomorph.ext fun _ => Subsingleton.elim _ _⟩,
    fun ⟨φ, _⟩ => ⟨φ⟩⟩ ((drawing_chart_iff dotMap (fun _ => 0) (fun x => ?_) fun _ _ _ => ⟨rfl, rfl⟩).trans
      (simplex_isDrawnAs_iff (k := 0) fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩))
  simp [dotMap]

/-- A vertex of bulk has a chart on the origin completed by the standard frame and none with the
frame reversed. -/
theorem bulk_dotChart :
    Nonempty ((dot 3 1).PictureIso {0} (fun _ => Mark.bulk ()) fun _ => [ex, ey, ez]) ∧
      IsEmpty ((dot 3 1).PictureIso {0} (fun _ => Mark.bulk ()) fun _ => [ey, ex, ez]) := by
  refine ⟨(nonempty_dotChart_iff _ _ _ _).2 ⟨rfl, ?_⟩, not_nonempty_iff.1 fun h => ?_⟩
  · simp [bulk_orientation.1]
  · have h' := ((nonempty_dotChart_iff _ _ _ _).1 h).2
    rw [bulk_orientation.2] at h'
    norm_num at h'

/-- A vertex of bulk has no chart on a point of a line. -/
theorem bulk_dotLineChart (σ : ℤˣ) :
    IsEmpty ((dot 3 1).PictureIso {0} (fun _ => Mark.line () σ) fun _ => [ez]) :=
  not_nonempty_iff.1 fun h => absurd
    (congrArg Sigma.fst ((nonempty_dotChart_iff _ _ _ _).1 h).1)
    (by decide : (1 : Fin 4) ≠ 3)

/-- A labelled point with the orientation `ε` is charted exactly on the point of that sign. -/
theorem point_dotChart (ε σ : ℤˣ) :
    Nonempty ((dot 0 ε).PictureIso {0} (fun _ => Mark.point () σ) fun _ => []) ↔ ε = σ := by
  rw [nonempty_dotChart_iff]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [Mark.stratum, Mark.orientValue]

/-- A piece of a vertical plane of sign `σ` is charted exactly with that orientation. -/
theorem surface_dotChart (ε σ : ℤˣ) :
    Nonempty ((dot 2 ε).PictureIso {0} (fun _ => Mark.surface ((), σ)) fun _ => [ez, ey]) ↔
      ε = σ := by
  rw [nonempty_dotChart_iff]
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [Mark.stratum, Mark.orientValue, ey, ez]

/-- Neither a piece of surface that is no graph over the plane of the last two coordinates, nor
one at a crease, nor one with too few vectors is charted, with any sign. -/
theorem degenerate_dotChart (ε σ : ℤˣ) (vs : List (Fin 3 → ℝ)) (a : Fin 3 → ℝ) :
    IsEmpty ((dot 2 ε).PictureIso {0} (fun _ => Mark.surface ((), σ)) fun _ => [ey, ex]) ∧
      IsEmpty ((dot 2 ε).PictureIso {0} (fun _ => Mark.crease ()) fun _ => vs) ∧
      IsEmpty ((dot 2 ε).PictureIso {0} (fun _ => Mark.surface ((), σ)) fun _ => [a]) := by
  simp only [← not_nonempty_iff, nonempty_dotChart_iff]
  simp [Mark.orientValue, ex, ey]

/-- The segment lies on the upright one exactly if the direction from its first to its second
vertex, followed by the normal vectors, is positive for the mark. -/
theorem segment_chart_iff {c : ℕ} {i : Fin 4} {h : 2 + c = i + 1} (m : Mark Labels)
    (vs : List (Fin 3 → ℝ)) :
    (∃ φ : (simplex 2 c i 1 h).PictureIso upright (fun _ => m) (fun _ => vs),
      φ.toHomeomorph = uprightMap) ↔ m.stratum = ⟨i, ()⟩ ∧ 0 < m.orientValue (ez :: vs) := by
  refine (drawing_chart_iff uprightMap (fun v => if v = 1 then ez else 0) uprightMap_apply
    fun _ _ _ => ⟨rfl, rfl⟩).trans
      ((simplex_isDrawnAs_iff (k := 1) fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩).trans (by simp))

/-- The segment rises exactly on a line of sign `1`. -/
theorem upright_chart_iff (σ : ℤˣ) :
    (∃ φ : lineSegment.PictureIso upright (fun _ => Mark.line () σ) (fun _ => []),
      φ.toHomeomorph = uprightMap) ↔ σ = 1 := by
  rw [segment_chart_iff]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [Mark.stratum, Mark.orientValue, ez]

/-- The orientation is read inside the segment and not at its ends, which are no frames. -/
theorem inner_chart_iff (σ σ' : ℤˣ) :
    (∃ φ : lineSegment.PictureIso upright (fun q => Mark.line () (if q 2 = 0 then σ' else σ))
      (fun _ => []), φ.toHomeomorph = uprightMap) ↔ σ = 1 := by
  have h0 : ∀ x : lineSegment.Space, (uprightMap x).1 2 = 0 ↔ 1 ∉ lineSegment.support x.1 :=
    fun x => (not_iff_comm.1 (ne_zero_iff_mem_support x 1)).symm
  refine (drawing_chart_iff uprightMap _ uprightMap_apply fun x y h =>
    ⟨by simp only [h0, h], rfl⟩).trans ((simplex_isDrawnAs_iff (k := 1) (m := .line () σ)
      fun x => ⟨rfl, fun hx => ⟨?_, rfl⟩⟩).trans ?_)
  · exact congrArg (Mark.line (L := Labels) ()) (if_neg fun h =>
      (h0 x).1 ((congrFun (uprightMap_apply x) 2).trans h) (by simp [hx]))
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [Mark.stratum, Mark.orientValue]

/-- An upright arm of a surface, which the normal vector `ey` completes, has the sign `1`: the
normal vector comes after the frame of the arm. -/
theorem normal_last_chart_iff (σ : ℤˣ) :
    (∃ φ : (simplex 2 1 2 1 rfl).PictureIso upright (fun _ => Mark.surface ((), σ)) (fun _ => [ey]),
      φ.toHomeomorph = uprightMap) ↔ σ = 1 := by
  rw [segment_chart_iff]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [Mark.stratum, Mark.orientValue, ey, ez]

/-- No chart carries the segment onto the arc of a parabola: a piecewise linear image of a
segment is straight near some point. -/
theorem isEmpty_parabolaChart (normal : (Fin 3 → ℝ) → List (Fin 3 → ℝ)) :
    IsEmpty (segment.PictureIso parabola (fun _ => Mark.bulk ()) normal) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨u, hu, A, hA⟩ := φ.isPL (bulkPoint ⟨1 / 2, by norm_num, by norm_num⟩)
  have hc : Continuous (bulkPoint : Set.Icc (0 : ℝ) 1 → segment.Space) :=
    continuous_segmentPoint
  have hT : (bulkPoint ⁻¹' u).Infinite := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hu)
    set δ := min ε (1 / 4) with hδ
    have hδ0 : 0 < δ := lt_min hε (by norm_num)
    have hI : (Set.Ico (1 / 2 : ℝ) (1 / 2 + δ)).Infinite := Set.Ico_infinite (by linarith)
    refine Set.Infinite.of_image Subtype.val (hI.mono fun t ht => ?_)
    have h1 : δ ≤ 1 / 4 := min_le_right _ _
    refine ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, hball ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, min_le_left ε (1 / 4)]
  refine hT ((A.finite_toSet.biUnion (t := fun a => {t : Set.Icc (0 : ℝ) 1 |
    (φ.toHomeomorph (bulkPoint t)).1 = a (bulkPoint t).1}) fun a _ => ?_).subset
      fun t ht => ?_)
  swap
  · obtain ⟨a, ha, he⟩ := hA _ ht
    exact Set.mem_biUnion ha he
  · have hinj : ∀ s t : Set.Icc (0 : ℝ) 1,
        (φ.toHomeomorph (bulkPoint s)).1 0 = (φ.toHomeomorph (bulkPoint t)).1 0 → s = t := by
      intro s t h
      have h' : (φ.toHomeomorph (bulkPoint s)).1 = (φ.toHomeomorph (bulkPoint t)).1 := by
        have hs := (φ.toHomeomorph (bulkPoint s)).2
        have ht := (φ.toHomeomorph (bulkPoint t)).2
        funext i
        fin_cases i
        · exact h
        · exact hs.2.1.trans ((congrArg (· ^ 2) h).trans ht.2.1.symm)
        · exact hs.2.2.trans ht.2.2.symm
      have := congrArg (fun x => x.1 1) (φ.toHomeomorph.injective (Subtype.ext h'))
      exact Subtype.ext (by simpa [bulkPoint, segmentPoint] using this)
    have hlin : ∀ t : Set.Icc (0 : ℝ) 1, a (bulkPoint t).1 =
        t.1 • a.linear (Pi.single 1 1 - Pi.single 0 1) + a (Pi.single 0 1) := fun t => by
      have he : (bulkPoint t).1 =
          (t.1 • (Pi.single 1 1 - Pi.single 0 1 : ℕ → ℝ)) +ᵥ (Pi.single 0 1 : ℕ → ℝ) := by
        funext v
        rcases v with _ | _ | v <;> simp [bulkPoint, segmentPoint]; ring
      rw [he, AffineMap.map_vadd, map_smul, vadd_eq_add]
    set B := a.linear (Pi.single 1 1 - Pi.single 0 1)
    set C := a (Pi.single 0 1)
    have key : ∀ t : Set.Icc (0 : ℝ) 1, (φ.toHomeomorph (bulkPoint t)).1 =
        a (bulkPoint t).1 → t.1 * B 1 + C 1 = (t.1 * B 0 + C 0) ^ 2 := fun t ht => by
      have := (φ.toHomeomorph (bulkPoint t)).2.2.1
      rw [ht, hlin] at this
      simpa using this
    refine Set.not_infinite.1 fun hinf => ?_
    obtain ⟨r, hr⟩ := hinf.nonempty
    obtain ⟨s, hs, hsr⟩ := (hinf.sdiff (Set.finite_singleton r)).nonempty
    obtain ⟨t, ht, htn⟩ := (hinf.sdiff ((Set.finite_singleton r).insert s)).nonempty
    simp only [Set.mem_singleton_iff, Set.mem_insert_iff, not_or] at hsr htn
    have hsr' : s.1 - r.1 ≠ 0 := sub_ne_zero.2 fun e => hsr (Subtype.ext e)
    have htr' : t.1 - r.1 ≠ 0 := sub_ne_zero.2 fun e => htn.2 (Subtype.ext e)
    have hts' : t.1 - s.1 ≠ 0 := sub_ne_zero.2 fun e => htn.1 (Subtype.ext e)
    have e1 : B 1 = B 0 * ((s.1 + r.1) * B 0 + 2 * C 0) := mul_left_cancel₀ hsr' (by
      linear_combination key s hs - key r hr)
    have e2 : B 1 = B 0 * ((t.1 + r.1) * B 0 + 2 * C 0) := mul_left_cancel₀ htr' (by
      linear_combination key t ht - key r hr)
    have hB : B 0 * B 0 = 0 := mul_left_cancel₀ hts' (by linear_combination e1 - e2)
    have hB0 : B 0 = 0 := mul_self_eq_zero.1 hB
    refine hsr (hinj s r ?_)
    rw [hs, hr, hlin, hlin]
    simp [hB0]

/-- The triangle, whose frames are read in the order of the points, lies on a surface of sign `1`:
first upwards, then along the middle coordinate. -/
theorem triangle_chart_iff (σ : ℤˣ) :
    (∃ φ : surfaceTriangle.PictureIso triangle (fun _ => Mark.surface ((), σ)) (fun _ => []),
      φ.toHomeomorph = triangleMap) ↔ σ = 1 := by
  refine (drawing_chart_iff triangleMap _ triangleMap_apply fun _ _ _ => ⟨rfl, rfl⟩).trans
    ((simplex_isDrawnAs_iff (k := 2) fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩).trans ?_)
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [Mark.stratum, Mark.orientValue, List.ofFn_succ]

section Interval

/-- The simplices of an interval with a marked middle: the vertex `0` is a stratum of dimension
zero, and the edges from it to `1` and to `2` lie with these ends in a line. -/
def middleLabel (s : Finset ℕ) : Option (Σ i, Labels i) :=
  if s.Nonempty ∧ s ⊆ {0, 1, 2} ∧ ¬(1 ∈ s ∧ 2 ∈ s) then
    some ⟨if s = {0} then 0 else 1, ()⟩ else none

/-- A simplex of the interval that is no vertex is one of the two arms. -/
theorem eq_arm {s : Finset ℕ} (hs : s ⊆ {0, 1, 2}) (h : ¬(1 ∈ s ∧ 2 ∈ s)) :
    s.card ≤ 2 ∧ (s.card = 2 → s = {0, 1} ∨ s = {0, 2}) := by
  have hs' := Finset.mem_powerset.2 hs
  revert h
  revert s
  decide

/-- The interval with a point of orientation `ε` in the middle: the first arm runs away from the
centre and the second towards it. -/
def middlePoint (ε : ℤˣ) : StratifiedComplex Labels 0 where
  label := middleLabel
  label_empty := by simp [middleLabel]
  finite_faces := (Finset.powerset {0, 1, 2}).finite_toSet.subset fun s hs => by
    by_contra h
    simp only [Set.mem_ofPred_eq, middleLabel] at hs
    rw [if_neg fun h' => h (Finset.mem_coe.2 (Finset.mem_powerset.2 h'.2.1))] at hs
    simp at hs
  isSome_of_subset s t hs hts ht := by
    by_contra h
    simp only [middleLabel] at hs h
    rw [if_neg fun h' => h ?_] at hs
    · simp at hs
    · rw [if_pos ⟨ht, hts.trans h'.2.1, fun h'' => h'.2.2 ⟨hts h''.1, hts h''.2⟩⟩]
      rfl
  card_le s x hx := by
    simp only [middleLabel] at hx
    split_ifs at hx with h h'
    · obtain rfl := Option.some_inj.1 hx
      simp [h']
    · obtain rfl := Option.some_inj.1 hx
      exact (eq_arm h.2.1 h.2.2).1.trans_eq (by simp [h'])
  orient s := if s = {0} then ε else if s = {0, 2} then -1 else 1
  orient_eq_one s hs := by
    rw [if_neg, if_neg]
    · rintro rfl
      exact hs ⟨1, ()⟩ (by decide) (by decide)
    · rintro rfl
      exact hs ⟨0, ()⟩ (by decide) (by decide)

variable {ε : ℤˣ}

/-- The vertices of the interval. -/
theorem middlePoint_vertexFinset : (middlePoint ε).vertexFinset = {0, 1, 2} := by
  ext v
  simp only [vertexFinset, Set.Finite.mem_toFinset, vertices, faces, Set.mem_ofPred_eq]
  change (middleLabel {v}).isSome = true ↔ _
  by_cases hv : v ∈ ({0, 1, 2} : Finset ℕ)
  · refine iff_of_true ?_ hv
    rw [middleLabel, if_pos ⟨Finset.singleton_nonempty v, Finset.singleton_subset_iff.2 hv, by
      simp only [Finset.mem_singleton]; omega⟩]
    rfl
  · refine iff_of_false ?_ hv
    rw [middleLabel, if_neg fun h => hv (Finset.singleton_subset_iff.1 h.2.1)]
    simp

/-- A point of the interval has three coordinates of sum one, and the last two are not both
positive. -/
theorem middlePoint_point (x : (middlePoint ε).Space) :
    (∀ v, 3 ≤ v → x.1 v = 0) ∧ x.1 0 + x.1 1 + x.1 2 = 1 ∧ (x.1 1 = 0 ∨ x.1 2 = 0) := by
  refine ⟨fun v hv => x.2.2.1 v ?_, ?_, ?_⟩
  · rw [middlePoint_vertexFinset]; simp; omega
  · have h := x.2.2.2.2
    rw [middlePoint_vertexFinset] at h
    simpa [add_assoc] using h
  · by_contra h
    push Not at h
    have hx := mem_faces.1 x.2.2.2.1
    change (middleLabel _).isSome = true at hx
    have h1 : 1 ∈ (middlePoint ε).support x.1 ∧ 2 ∈ (middlePoint ε).support x.1 := by
      simp [support, middlePoint_vertexFinset, h]
    rw [middleLabel, if_neg fun h' => h'.2.2 h1] at hx
    simp at hx

/-- Three such coordinates are a point. -/
theorem mem_middlePoint {w : ℕ → ℝ} (h0 : ∀ v, 0 ≤ w v) (h3 : ∀ v, 3 ≤ v → w v = 0)
    (h1 : w 0 + w 1 + w 2 = 1) (h : w 1 = 0 ∨ w 2 = 0) : w ∈ (middlePoint ε).points := by
  refine ⟨h0, fun v hv => h3 v ?_, ?_, ?_⟩
  · rw [middlePoint_vertexFinset] at hv; simp at hv; omega
  · refine mem_faces.2 ?_
    change (middleLabel _).isSome = true
    rw [middleLabel, if_pos]
    · rfl
    refine ⟨?_, (Finset.filter_subset _ _).trans middlePoint_vertexFinset.le, fun h' =>
      h.elim (Finset.mem_filter.1 h'.1).2 (Finset.mem_filter.1 h'.2).2⟩
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, support, Finset.filter_eq_empty_iff] at hne
    simp only [middlePoint_vertexFinset, not_not] at hne
    rw [hne (by simp), hne (by simp), hne (by simp)] at h1
    norm_num at h1
  · rw [middlePoint_vertexFinset]
    simpa [add_assoc] using h1

/-- The upright interval of length two about the origin. -/
def axis : Set (Fin 3 → ℝ) :=
  {q | q 0 = 0 ∧ q 1 = 0 ∧ |q 2| ≤ 1}

/-- The first arm runs upwards and the second downwards. -/
def middleMap : (middlePoint ε).Space ≃ₜ axis where
  toFun x := ⟨![0, 0, x.1 1 - x.1 2], rfl, rfl, by
    obtain ⟨-, h1, h | h⟩ := middlePoint_point x <;>
      simp only [Matrix.cons_val] <;> rw [abs_le] <;>
      constructor <;> linarith [x.2.1 0, x.2.1 1, x.2.1 2]⟩
  invFun r := ⟨fun v => if v = 0 then 1 - |r.1 2| else if v = 1 then max (r.1 2) 0 else
      if v = 2 then max (-r.1 2) 0 else 0,
    mem_middlePoint (fun v => by
        have := r.2.2.2
        split_ifs
        exacts [by linarith, le_max_right _ _, le_max_right _ _, le_rfl])
      (fun v hv => by rw [if_neg, if_neg, if_neg] <;> omega)
      (by
        simp only [if_pos, one_ne_zero, if_false, OfNat.ofNat_ne_zero]
        rcases le_total 0 (r.1 2) with h | h
        · simp [abs_of_nonneg h, h]
        · simp [abs_of_nonpos h, h])
      (by
        simp only [one_ne_zero, if_false, if_pos, OfNat.ofNat_ne_zero]
        rcases le_total 0 (r.1 2) with h | h <;> simp [h])⟩
  left_inv x := by
    obtain ⟨h3, h1, h⟩ := middlePoint_point x
    refine Subtype.ext (funext fun v => ?_)
    have h0 : |x.1 1 - x.1 2| = x.1 1 + x.1 2 ∧ max (x.1 1 - x.1 2) 0 = x.1 1 ∧
        max (x.1 2 - x.1 1) 0 = x.1 2 := by
      rcases h with h | h <;> simp [h, x.2.1 1, x.2.1 2, abs_of_nonneg]
    rcases v with _ | _ | _ | v
    · simp [h0.1]; linarith
    · simp [h0.2.1]
    · simp [h0.2.2]
    · simp [h3]
  right_inv r := by
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · exact r.2.1.symm
    · exact r.2.2.1.symm
    · rcases le_total 0 (r.1 2) with h | h <;> simp [h]
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun j => by
    fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact ((continuous_apply 1).comp continuous_subtype_val).sub
        ((continuous_apply 2).comp continuous_subtype_val)) _
  continuous_invFun := by
    have hz : Continuous fun r : axis => r.1 2 := (continuous_apply 2).comp continuous_subtype_val
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    split_ifs
    exacts [continuous_const.sub hz.abs, hz.max continuous_const, hz.neg.max continuous_const,
      continuous_const]

/-- The marks of the interval: a point of sign `σ₀` inside a line of sign `σ`. -/
noncomputable def middleMark (σ₀ σ : ℤˣ) (q : Fin 3 → ℝ) : Mark Labels :=
  if q 2 = 0 then .point () σ₀ else .line () σ

/-- The simplices that are top in their stratum are the middle and the two arms. -/
theorem middlePoint_isTop {s : Finset ℕ} : (middlePoint ε).IsTop s ↔
    s = {0} ∨ s = {0, 1} ∨ s = {0, 2} := by
  constructor
  · rintro ⟨y, hy, hc⟩
    change middleLabel s = some y at hy
    rw [middleLabel] at hy
    by_cases h : s.Nonempty ∧ s ⊆ {0, 1, 2} ∧ ¬(1 ∈ s ∧ 2 ∈ s)
    · by_cases h' : s = {0}
      · exact Or.inl h'
      · rw [if_pos h, if_neg h', Option.some_inj] at hy
        subst hy
        exact Or.inr ((eq_arm h.2.1 h.2.2).2 hc)
    · rw [if_neg h] at hy
      simp at hy
  · rintro (rfl | rfl | rfl)
    exacts [⟨⟨0, ()⟩, show middleLabel {0} = _ by decide, rfl⟩,
      ⟨⟨1, ()⟩, show middleLabel {0, 1} = _ by decide, rfl⟩,
      ⟨⟨1, ()⟩, show middleLabel {0, 2} = _ by decide, rfl⟩]

/-- The coordinates that do not vanish. -/
theorem mem_middlePoint_support {x : (middlePoint ε).Space} {v : ℕ} :
    v ∈ (middlePoint ε).support x.1 ↔ x.1 v ≠ 0 := by
  rw [support, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => by_contra fun hv => h (x.2.2.1 v hv)

/-- The vertices of an edge in their order. -/
theorem orderEmbOfFin_pair {a b : ℕ} (hab : a < b) (hs : ({a, b} : Finset ℕ).card = 1 + 1) :
    ⇑(({a, b} : Finset ℕ).orderEmbOfFin hs) = ![a, b] :=
  (Finset.orderEmbOfFin_unique hs (fun i => by fin_cases i <;> simp)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simpa)).symm

/-- The standard interval with an oriented point inside is charted with the sign of the point and a
rising line, and with no other signs: both arms run upwards. -/
theorem middlePoint_chart_iff (σ₀ σ : ℤˣ) :
    (∃ φ : (middlePoint ε).PictureIso axis (middleMark σ₀ σ) (fun _ => []),
      φ.toHomeomorph = middleMap) ↔ σ₀ = ε ∧ σ = 1 := by
  have h2 : ∀ x : (middlePoint ε).Space, (middleMap x).1 2 = x.1 1 - x.1 2 := fun _ => rfl
  have h0 : ∀ x : (middlePoint ε).Space, (middleMap x).1 2 = 0 ↔
      (middlePoint ε).support x.1 = {0} := fun x => by
    obtain ⟨h3, h1, h⟩ := middlePoint_point x
    constructor
    · intro he
      rw [h2] at he
      have h12 : x.1 1 = 0 ∧ x.1 2 = 0 := by rcases h with h | h <;> constructor <;> linarith
      ext v
      rw [mem_middlePoint_support, Finset.mem_singleton]
      rcases v with _ | _ | _ | v
      · exact iff_of_true (fun h => by linarith [h12.1, h12.2]) rfl
      · simp [h12.1]
      · simp [h12.2]
      · simp [h3]
    · intro hs
      have h0 : ∀ v ≠ 0, x.1 v = 0 := fun v hv => by
        by_contra h
        exact hv (Finset.mem_singleton.1 (hs ▸ mem_middlePoint_support.2 h))
      rw [h2, h0 1 one_ne_zero, h0 2 two_ne_zero, sub_zero]
  let g : ℕ → Fin 3 → ℝ := fun v => if v = 1 then ez else if v = 2 then -ez else 0
  have hg : ∀ x : (middlePoint ε).Space,
      (middleMap x).1 = ∑ v ∈ (middlePoint ε).vertexFinset, x.1 v • g v := fun x => by
    rw [middlePoint_vertexFinset]
    funext j
    fin_cases j <;> simp [middleMap, g, ez, sub_eq_add_neg]
  have val : ∀ (s : Finset ℕ) (k : ℕ) (hk : s.card = k + 1), (middlePoint ε).IsTop s →
      (((middlePoint ε).orient s : ℤ) : ℝ) * (if s = {0} then Mark.point () σ₀ else
        Mark.line (L := Labels) () σ).orientValue ((List.ofFn fun a : Fin k =>
          g (s.orderEmbOfFin hk a.succ) - g (s.orderEmbOfFin hk 0)) ++ []) =
      if s = {0} then ((ε : ℤ) : ℝ) * (σ₀ : ℤ) else (σ : ℤ) := fun s k hk hT => by
    rcases middlePoint_isTop.1 hT with rfl | rfl | rfl
    · obtain rfl : k = 0 := by simpa using hk.symm
      simp [middlePoint, Mark.orientValue]
    all_goals
      obtain rfl : k = 1 := by simpa using hk.symm
      rw [if_neg (by decide), if_neg (by decide), orderEmbOfFin_pair (by norm_num) hk]
      simp [middlePoint, Mark.orientValue, g, ez, show ({0, 1} : Finset ℕ) ≠ {0} by decide,
        show ({0, 1} : Finset ℕ) ≠ {0, 2} by decide, show ({0, 2} : Finset ℕ) ≠ {0} by decide]
  have hm : ∀ x : (middlePoint ε).Space, middleMark σ₀ σ (middleMap x).1 =
      if (middlePoint ε).support x.1 = {0} then .point () σ₀ else .line () σ := fun x => by
    simp only [middleMark, h0]
  refine (drawing_chart_iff middleMap g hg fun x y h => ⟨by rw [hm, hm, h], rfl⟩).trans ?_
  constructor
  · intro H
    have key : ∀ x : (middlePoint ε).Space, (middlePoint ε).IsTop ((middlePoint ε).support x.1) →
        0 < if (middlePoint ε).support x.1 = {0} then ((ε : ℤ) : ℝ) * (σ₀ : ℤ) else (σ : ℤ) :=
      fun x hT => by
        obtain ⟨k, hk⟩ : ∃ k, ((middlePoint ε).support x.1).card = k + 1 :=
          ⟨_, (Nat.succ_pred (Finset.card_pos.2 (nonempty_of_mem_faces x.2.2.2.1)).ne').symm⟩
        have h := (H x _ (hg x)).2 k hk hT
        rwa [hm, val _ k hk hT] at h
    constructor
    · have h := (h0 (middleMap.symm ⟨0, rfl, rfl, by simp⟩)).1 (by simp)
      have h' := key _ (middlePoint_isTop.2 (.inl h))
      rw [if_pos h] at h'
      rcases Int.units_eq_one_or σ₀ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε with rfl | rfl <;> first | rfl | norm_num at h'
    · have h : (middlePoint ε).support ((middleMap (ε := ε)).symm ⟨![0, 0, 1 / 2], rfl, rfl,
          show |(1 / 2 : ℝ)| ≤ 1 by norm_num [abs_of_pos]⟩).1 = {0, 1} := by
        have h3 : (![0, 0, 1 / 2] : Fin 3 → ℝ) 2 = 1 / 2 := rfl
        ext v
        rw [mem_middlePoint_support]
        rcases v with _ | _ | _ | v <;> norm_num [middleMap, h3, abs_of_pos]
      have h' := key _ (middlePoint_isTop.2 (.inr (.inl h)))
      rw [if_neg (by rw [h]; decide)] at h'
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rfl
      · norm_num at h'
  · rintro ⟨rfl, rfl⟩ x q hq
    obtain rfl : (middleMap x).1 = q := (hg x).trans hq.symm
    refine ⟨?_, fun k hk hT => ?_⟩
    · have hx := mem_faces.1 x.2.2.2.1
      change (middleLabel ((middlePoint σ₀).support x.1)).isSome = true at hx
      change middleLabel ((middlePoint σ₀).support x.1) = _
      rw [hm]
      generalize (middlePoint σ₀).support x.1 = s at hx
      rw [middleLabel] at hx ⊢
      split_ifs at hx ⊢ <;> simp_all [Mark.stratum]
    · rw [hm, val _ k hk hT]
      split_ifs
      · rcases Int.units_eq_one_or σ₀ with rfl | rfl <;> norm_num
      · norm_num

end Interval

/-- A broken line, which first leans back and then forwards. -/
def broken : Set (Fin 3 → ℝ) :=
  {q | q 0 = |q 2 - 1 / 2| ∧ q 1 = 0 ∧ q 2 ∈ Set.Icc (0 : ℝ) 1}

/-- The segment on the broken line, its second vertex at the top. -/
noncomputable def brokenMap : lineSegment.Space ≃ₜ broken where
  toFun x := ⟨![|x.1 1 - 1 / 2|, 0, x.1 1], rfl, rfl, (uprightMap x).2.2.2⟩
  invFun r := segmentPoint ⟨r.1 2, r.2.2.2⟩
  left_inv x := uprightMap.symm_apply_apply x
  right_inv r := by
    refine Subtype.ext (funext fun j => ?_)
    fin_cases j
    · simpa [segmentPoint] using r.2.1.symm
    · exact r.2.2.1.symm
    · simp [segmentPoint]
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun j => by
    have h : Continuous fun x : lineSegment.Space => x.1 1 :=
      (continuous_apply 1).comp continuous_subtype_val
    fin_cases j
    exacts [(h.sub continuous_const).abs, continuous_const, h]) _
  continuous_invFun := continuous_segmentPoint.comp (Continuous.subtype_mk
    ((continuous_apply 2).comp continuous_subtype_val) _)

/-- An isomorphism need not be straight on the simplices of the complex: the segment is isomorphic
to the broken line, which rises. -/
theorem exists_brokenChart :
    ∃ φ : lineSegment.PictureIso broken (fun _ => Mark.line () 1) (fun _ => []),
      φ.toHomeomorph = brokenMap := by
  classical
  refine ⟨.ofBarycentres brokenMap (fun x => ⟨Set.univ, Filter.univ_mem,
    {(((LinearMap.proj 1).smulRight (ez + ex) : (ℕ → ℝ) →ₗ[ℝ] Fin 3 → ℝ).toAffineMap -
        AffineMap.const ℝ _ ((1 / 2 : ℝ) • ex)),
      (((LinearMap.proj 1).smulRight (ez - ex) : (ℕ → ℝ) →ₗ[ℝ] Fin 3 → ℝ).toAffineMap +
        AffineMap.const ℝ _ ((1 / 2 : ℝ) • ex))}, fun y _ => ?_⟩) (fun x => simplex_labelAt x)
    fun s k hs p hT hps _ h0 x _ => ?_, rfl⟩
  · have hy : (brokenMap y).1 = ![|y.1 1 - 1 / 2|, 0, y.1 1] := rfl
    rcases le_total (1 / 2) (y.1 1) with h | h
    · refine ⟨_, Finset.mem_insert_self _ _, hy.trans (funext fun j => ?_)⟩
      rw [abs_of_nonneg (sub_nonneg.2 h)]
      fin_cases j <;> simp [ex, ez]
    · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hy.trans
        (funext fun j => ?_)⟩
      rw [abs_of_nonpos (sub_nonpos.2 h)]
      fin_cases j <;> simp [ex, ez, neg_add_eq_sub]
  · obtain ⟨rfl, -⟩ := simplex_isTop hT
    obtain rfl : k = 1 := by simpa using hs.symm
    have hd : frameDet (Finset.range 2) hs (fun a => (p a).1) = (p 1).1 1 - (p 0).1 1 := by
      have h1 := fun a => (simplex_point (p a)).2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1
      rw [frameDet, Matrix.det_fin_two]
      simp only [Matrix.of_apply, show ⇑((Finset.range 2).orderEmbOfFin hs) = ![0, 1] from
        orderEmbOfFin_pair one_pos hs, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (p 1).1 1 * h1 0 - (p 0).1 1 * h1 1
    rw [hd] at h0 ⊢
    simpa [simplex, Mark.orientValue, brokenMap] using mul_self_pos.2 h0

section Cubes

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b}

/-- The cube over every diagram of lines is built: a complex with a chart on the unit cube with
the marks of the diagram. -/
theorem exists_cubeChart (X : StepSequence LineLabel f g) :
    ∃ W : StratifiedComplex D.Label 0, Nonempty
      (W.PictureIso (boxWithHoles ![1, 1, 1] []) (productMark LineLabel.glyph X) fun _ => []) := by
  obtain ⟨P⟩ := nonempty_presentation (LineLabel.isLineOrFold_glyph (A := A))
  obtain ⟨φ, -⟩ := P.idBall_isBall X
  exact ⟨_, ⟨φ⟩⟩

/-- The centre of the unit cube. -/
noncomputable def centre : boxWithHoles ![1, 1, 1] [] :=
  ⟨![1 / 2, 1 / 2, 1 / 2], fun i => by fin_cases i <;> norm_num,
    fun _ h => absurd h List.not_mem_nil⟩

/-- The centre of the front face. -/
noncomputable def frontCentre : boxWithHoles ![1, 1, 1] [] :=
  ⟨![1, 1 / 2, 1 / 2], fun i => by fin_cases i <;> norm_num,
    fun _ h => absurd h List.not_mem_nil⟩

/-- The centre of the back face. -/
noncomputable def backCentre : boxWithHoles ![1, 1, 1] [] :=
  ⟨![0, 1 / 2, 1 / 2], fun i => by fin_cases i <;> norm_num,
    fun _ h => absurd h List.not_mem_nil⟩

/-- The cube of a wall: the wall through the centre with its sign, the phase where it starts in
front and the phase where it leads to at the back. -/
theorem exists_wallCube :
    ∃ (μ : (Fin 3 → ℝ) → Mark SingleWall.wall.Label)
      (W : StratifiedComplex SingleWall.wall.Label 0)
      (φ : W.PictureIso (boxWithHoles ![1, 1, 1] []) μ fun _ => []),
      μ centre.1 = .surface ((), 1) ∧
        W.labelAt (φ.toHomeomorph.symm centre) = some ⟨2, ()⟩ ∧
        W.labelAt (φ.toHomeomorph.symm frontCentre) = some ⟨3, false⟩ ∧
        W.labelAt (φ.toHomeomorph.symm backCentre) = some ⟨3, true⟩ := by
  obtain ⟨A, hs, ht⟩ := SingleWall.exists_reading
  let X : StepSequence LineLabel (SurfaceWord.single (D := A.data) ((), 1)) _ := .nil
  obtain ⟨W, ⟨φ⟩⟩ := exists_cubeChart X
  have hμ := stackMark_wall (D := SingleWall.wall) A.source A.target
    (DefectData₃.signedEnd A.source A.target ((), 1)) ((), 1)
  have hX : ∀ q : Fin 3 → ℝ, productMark LineLabel.glyph X q =
      stackMark A.source A.target (DefectData₃.signedEnd A.source A.target ((), 1))
        (evenlySpaced [((), 1)]) (q 0) := fun _ => rfl
  refine ⟨_, W, φ, (hX _).trans hμ.1, ?_, ?_, ?_⟩ <;>
    rw [φ.labelAt_eq, Homeomorph.apply_symm_apply, hX]
  · exact congrArg (fun m : Mark SingleWall.wall.Label => some m.stratum) hμ.1
  · refine (congrArg (fun m : Mark SingleWall.wall.Label => some m.stratum) hμ.2.1).trans ?_
    simp [DefectData₃.signedEnd, Mark.stratum, hs]
  · refine (congrArg (fun m : Mark SingleWall.wall.Label => some m.stratum) hμ.2.2).trans ?_
    simp [DefectData₃.signedEnd, Mark.stratum, ht]

/-- The book of three pages: the cube over a line on which three walls meet has the line, falling,
through its centre. -/
theorem exists_bookCube :
    ∃ (μ : (Fin 3 → ℝ) → Mark ThreeWalls.data.Label)
      (W : StratifiedComplex ThreeWalls.data.Label 0)
      (φ : W.PictureIso (boxWithHoles ![1, 1, 1] []) μ fun _ => []),
      μ centre.1 = .line () (-1) ∧ W.labelAt (φ.toHomeomorph.symm centre) = some ⟨1, ()⟩ := by
  obtain ⟨A, a, g, l, hl⟩ := ThreeWalls.exists_lineLabel
  let w := SurfaceWord.id (D := A.data) a
  let s : Step LineLabel w g := ⟨a, a, w, w, g, w, l, rfl,
    (SurfaceWord.comp_id g).symm⟩
  obtain ⟨W, ⟨φ⟩⟩ := exists_cubeChart (StepSequence.single s)
  refine ⟨_, W, φ, ?_⟩
  have hμ : productMark LineLabel.glyph (StepSequence.single s) centre.1 = .line () (-1) := by
    norm_num [s, w, productMark, centre, StepSequence.single, StepSequence.drawing,
      StepSequence.drawingAt, StepSequence.gens, Step.drawing, SurfaceWord.id, slot,
      LineLabel.glyph, hl, Matrix.cons_val_two]
    exact congrArg (fun x : Unit => Mark.line (L := ThreeWalls.data.Label) x (-1)) rfl
  exact ⟨hμ, by rw [φ.labelAt_eq, Homeomorph.apply_symm_apply, hμ]; rfl⟩

/-- The cube of a bent plane is built, and the turning points belong to the stratum of the plane. -/
theorem exists_foldCube (x : A.data.D2 × ℤˣ) :
    ∃ (μ : (Fin 3 → ℝ) → Mark D.Label) (W : StratifiedComplex D.Label 0)
      (φ : W.PictureIso (boxWithHoles ![1, 1, 1] []) μ fun _ => []),
      μ centre.1 = .crease x.1 ∧ W.labelAt (φ.toHomeomorph.symm centre) = some ⟨2, x.1⟩ := by
  let X := StepSequence.single (FoldedSequence.birth x (SurfaceWord.id (D := A.data) _))
  obtain ⟨P⟩ := nonempty_presentation (FoldedLabel.isLineOrFold_glyph (A := A))
  obtain ⟨φ, -⟩ := P.idBall_isBall X
  have hμ : productMark FoldedLabel.glyph X centre.1 = .crease x.1 := by
    norm_num [X, productMark, centre, StepSequence.single, StepSequence.drawing,
      StepSequence.drawingAt, StepSequence.gens, Step.drawing, SurfaceWord.id, slot,
      FoldedSequence.birth, SurfaceWord.reverse, FoldedLabel.glyph, Matrix.cons_val_two]
  exact ⟨_, _, φ, hμ, by rw [φ.labelAt_eq, Homeomorph.apply_symm_apply, hμ]; rfl⟩

/-- The positions of parallel planes are symmetric about the middle. -/
theorem slot_flip {n j : ℕ} (hj : j < n) : slot n j = 1 - slot n (n - 1 - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [show j + k + 1 - 1 - j = k by omega, slot, slot]
  push_cast
  field_simp
  ring

/-- The cube of a word, turned by half a turn about the middle coordinate, is the cube of the
reversed word: its planes are met in the reversed order, with the same labels and the turned
orientations, and the bulks between them are the same. -/
theorem halfTurn_word (f : SurfaceWord A.data a b) (x : ℝ) (v w : Fin 3 → ℝ) :
    (f.reverse.drawing (1 - x)).stratum = (f.drawing x).stratum ∧
      (f.reverse.drawing (1 - x)).orientValue [v, w] =
        (f.drawing x).orientValue [halfTurn v, halfTurn w] := by
  have hr : f.reverse.drawing (1 - x) = (f.drawing x).reverseSurface := by
    have hlen : f.reverse.letters.length = f.letters.length := by simp [SurfaceWord.reverse]
    refine (congrArg (fun l => stackMark A.source A.target b l (1 - x))
      (placed_congr fun j hj => ?_)).trans (stackMark_flip f.isChain
        (fun i _ j _ h => ?_) (fun y z h => sub_lt_sub_left h 1) x)
    · exact (congrArg (slot · j) hlen).trans (slot_flip (hj.trans_eq hlen))
    · have : (i : ℝ) < j := by exact_mod_cast h
      simp only [slot]
      gcongr
  rw [hr]
  cases f.drawing x with
  | surface y =>
    refine ⟨rfl, ?_⟩
    simp [Mark.orientValue, halfTurn]
    ring
  | _ => exact ⟨rfl, by simp [Mark.reverseSurface, Mark.orientValue]⟩

/-- A line crossing planes meets only planes and bulks. -/
theorem stack_marks {L : Fin 4 → Type u} (s t : L 2 → L 3) (u : L 3) (l : List ((L 2 × ℤˣ) × ℝ))
    (x : ℝ) : (∃ v, stackMark s t u l x = .bulk v) ∨ ∃ y, stackMark s t u l x = .surface y := by
  rw [stackMark]
  cases l.find? fun p => decide (p.2 = x) with
  | none => exact Or.inl ⟨_, rfl⟩
  | some p => exact Or.inr ⟨_, rfl⟩

/-- In the cube of a 2-morphism every point is one of a bulk, a plane or a line: the cylinder over
its diagram has neither folds nor points. -/
theorem cube_marks (X : StepSequence LineLabel f g) (q : Fin 3 → ℝ) :
    (∃ v, productMark LineLabel.glyph X q = .bulk v) ∨
      (∃ y, productMark LineLabel.glyph X q = .surface y) ∨
      ∃ Z σ, productMark LineLabel.glyph X q = .line Z σ := by
  rw [productMark, StepSequence.drawing]
  generalize (1 - q 1) * (X.gens.length : ℝ) = τ
  induction X generalizing τ with
  | nil => exact (stack_marks _ _ _ _ _).imp_right Or.inl
  | cons p s ih =>
    rw [StepSequence.drawingAt, Step.drawing]
    split_ifs
    exacts [ih _, Or.inr (Or.inr ⟨_, _, rfl⟩), (stack_marks _ _ _ _ _).imp_right Or.inl,
      (stack_marks _ _ _ _ _).imp_right Or.inl]

end Cubes

section Charts

variable {L : Fin 4 → Type u} {c : ℕ} {P Q : StratifiedComplex L c} {S : Set (Fin 3 → ℝ)}
  {mark : (Fin 3 → ℝ) → Mark L} {normal : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- A chart carries each stratum onto the points marked with its index and label. -/
theorem chart_image_stratum (φ : P.PictureIso S mark normal) (l : Σ i, L i) :
    Subtype.val '' (φ.toHomeomorph '' {x | P.labelAt x = some l}) =
      {q ∈ S | (mark q).stratum = l} := by
  ext q
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(φ.toHomeomorph x).2, Option.some_inj.1 ((φ.labelAt_eq x).symm.trans hx)⟩
  · rintro ⟨hq, hl⟩
    exact ⟨⟨q, hq⟩, ⟨φ.toHomeomorph.symm ⟨q, hq⟩, by simp [φ.labelAt_eq, hl], by simp⟩, rfl⟩

/-- The complexes with a chart on a picture are those isomorphic to one of them, and two charts
differ by exactly one isomorphism of complexes. -/
theorem nonempty_chart_iff (φ : P.PictureIso S mark normal) :
    (Nonempty (Q.PictureIso S mark normal) ↔ Q.Equivalent P) ∧
      ∀ ψ : Q.PictureIso S mark normal, ∃! e : Iso Q P,
        ∀ x, φ.toHomeomorph (e.toHomeomorph x) = ψ.toHomeomorph x :=
  have h := fun ψ => FurtherTheory.ChartedSphere.existsUnique_iso ψ φ
  ⟨⟨fun ⟨ψ⟩ => ⟨(h ψ).choose⟩, fun ⟨e⟩ => ⟨φ.comp e⟩⟩, h⟩

/-- A complex with a stratum of full dimension and the same complex with all orientations
reversed are never charted by one homeomorphism. -/
theorem chart_reverse_ne (φ : P.PictureIso S mark normal) (ψ : P.reverse.PictureIso S mark normal)
    {s : Finset ℕ} (hs : P.IsTop s) : ∃ x, ψ.toHomeomorph x ≠ φ.toHomeomorph x := by
  by_contra! h
  obtain ⟨e, he, -⟩ := (nonempty_chart_iff ψ).2 φ
  have hid : ∀ x : P.Space, (e.toHomeomorph x).1 = x.1 := fun x =>
    congrArg Subtype.val (φ.toHomeomorph.injective ((h _).symm.trans (he x)))
  obtain ⟨p, hps, hp⟩ := exists_vertexFrame (rfl : s.card = s.card) hs.mem_faces
  have h1 := e.orientation_eq s s _ rfl rfl p hs (isTop_reverse.2 hs) hps
    (fun a => by rw [hid]; exact hps a)
    (fun w hw => ⟨⟨_, mean_mem_points hs.mem_faces p hps hw⟩, rfl, by simp only [hid]⟩)
    (hp ▸ one_ne_zero) (by simp only [hid]; exact hp ▸ one_ne_zero)
  simp only [hid, orient_reverse hs, hp] at h1
  rcases Int.units_eq_one_or (P.orient s) with h2 | h2 <;> norm_num [h2] at h1

/-- Near each of its points the picture of a chart is star-like, as a union of segments from that
point which up to it lie in one stratum. -/
theorem chart_star (φ : P.PictureIso S mark normal) (q : S) :
    ∃ D ∈ 𝓝 q, ∀ r ∈ D, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ r' ∈ D,
      r'.1 = q.1 + t • (r.1 - q.1) ∧ (mark r'.1).stratum = (mark r.1).stratum := by
  obtain ⟨U, hU, h⟩ := FurtherTheory.exists_star_mem_nhds
    (continuous_subtype_val.comp φ.toHomeomorph.continuous) (φ.isPL (φ.toHomeomorph.symm q))
  refine ⟨φ.toHomeomorph '' U, ?_, Set.forall_mem_image.2 fun y hy t ht => ?_⟩
  · simpa using φ.toHomeomorph.isOpenMap.image_mem_nhds hU
  · obtain ⟨z, hz, hs, hq⟩ := h y hy t ht
    have hl : P.labelAt z = P.labelAt y := congrArg P.label hs
    rw [φ.labelAt_eq, φ.labelAt_eq, Option.some_inj] at hl
    exact ⟨_, Set.mem_image_of_mem _ hz, by simpa using hq, hl⟩

open Classical in
/-- A picture whose marks change infinitely often towards a point has no charts. -/
theorem isEmpty_wildChart {a b : Mark L} (hab : a.stratum ≠ b.stratum) :
    IsEmpty (P.PictureIso axis
      (fun q => if ∃ n : ℕ, q 2 = ((n : ℝ) + 1)⁻¹ then a else b) normal) := by
  refine ⟨fun φ => ?_⟩
  let pt : ∀ n : ℕ, axis := fun n => ⟨![0, 0, ((n : ℝ) + 1)⁻¹], rfl, rfl, by
    change |((n : ℝ) + 1)⁻¹| ≤ 1
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])⟩
  have hlim : Filter.Tendsto pt Filter.atTop (𝓝 ⟨0, rfl, rfl, by simp⟩) := by
    refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun j => ?_)
    fin_cases j
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ _
        tendsto_natCast_atTop_atTop)
  obtain ⟨D, hD, hstar⟩ := chart_star φ ⟨0, rfl, rfl, by simp⟩
  obtain ⟨n, hn⟩ := (hlim.eventually hD).exists
  obtain ⟨r, -, hr, hs⟩ := hstar _ hn (2 * (n + 1) / (2 * n + 3))
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have h2 : r.1 2 = 2 / (2 * n + 3) := by
    rw [hr]
    change 0 + 2 * ((n : ℝ) + 1) / (2 * n + 3) * (((n : ℝ) + 1)⁻¹ - 0) = _
    field_simp
    ring
  rw [if_neg, if_pos ⟨n, rfl⟩] at hs
  · exact hab hs.symm
  · rintro ⟨m, hm⟩
    rw [h2, div_eq_iff (by positivity), inv_mul_eq_div, eq_div_iff (by positivity)] at hm
    have : 2 * (m + 1) = 2 * n + 3 := by exact_mod_cast hm
    omega

end Charts

section Books

variable {L : Fin 4 → Type u} (s t : L 2 → L 3) (a : L 3) (X : L 1) (σ : ℤˣ)
  {l : List (L 2 × ℤˣ)}

open FurtherTheory

/-- For every number of arms and every choice of their signs there are complexes charted on the
star-like disc and on the cylinder over it. -/
theorem exists_starCharts (p : ℕ) (x : Fin p → L 2) (ε : Fin p → ℤˣ) :
    (∃ W : StratifiedComplex L 1, Nonempty (W.PictureIso middleDisc
      (bookMark s t a X σ (List.ofFn fun j => (x j, ε j))) fun _ => [Pi.single 2 1])) ∧
    ∃ W : StratifiedComplex L 0, Nonempty (W.PictureIso (boxWithHoles ![1, 1, 1] [])
      (bookMark s t a X σ (List.ofFn fun j => (x j, ε j))) fun _ => []) :=
  ⟨exists_starDiscChart s t a X σ _, exists_bookChart s t a X σ _⟩

/-- The axis of a book is the labelled line. -/
theorem book_axis (z : ℝ) : bookMark s t a X σ l ![1 / 2, 1 / 2, z] = .line X σ := by
  simp [bookMark]

/-- On the side away from the pages there is only the first bulk. -/
theorem book_back {q : Fin 3 → ℝ} (h : q 1 < 1 / 2) : bookMark s t a X σ l q = .bulk a := by
  rw [bookMark, if_neg fun e => h.ne e.1, if_neg h.not_gt]

/-- Every page is a surface with its label and sign on its own half plane through the axis. -/
theorem book_page {j : ℕ} (hj : j < l.length) {y : ℝ} (hy : 1 / 2 < y) (z : ℝ) :
    bookMark s t a X σ l ![1 / 2 + pageSlope l.length j * (y - 1 / 2), y, z] = .surface l[j] := by
  have h1 : ¬(y = 1 / 2 ∧ 1 / 2 + pageSlope l.length j * (y - 1 / 2) = 1 / 2) :=
    fun h => hy.ne' h.1
  rw [bookMark, if_neg (c := _ ∧ _), if_pos]
  rotate_left
  · exact hy
  · exact h1
  set f := fun i => 1 / 2 + pageSlope l.length i * (y - 1 / 2) with hf
  have hin : (l[j], f j) ∈ placed l f :=
    List.mem_map.2 ⟨(l[j], j), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj), rfl⟩
  change stackMark s t a (placed l f) (f j) = _
  cases e : (placed l f).find? fun p => decide (p.2 = f j) with
  | none => exact absurd (List.find?_eq_none.1 e _ hin) (by simp)
  | some p =>
    simp only [stackMark, e]
    have hp := List.mem_of_find?_eq_some e
    obtain ⟨⟨v, i⟩, hi, rfl⟩ := List.mem_map.1 hp
    have he : f i = f j := by simpa using List.find?_some e
    obtain rfl : i = j := pageSlope_injective l.length
      (mul_right_cancel₀ (sub_ne_zero.2 hy.ne') (by simp only [hf] at he; linarith))
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hi)
    rfl

/-- The product orientation of a page, first away from the axis and then upwards, is positive
exactly for the sign `-1`; that is also the sign of an arm of the disc that runs outwards, as
the chart completes its frame by the upward vector. -/
theorem book_frame (r : ℝ) (v : L 2) (ε : ℤˣ) :
    0 < (Mark.surface (v, ε)).orientValue ([![r, 1, 0]] ++ [Pi.single 2 1]) ↔ ε = -1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [Mark.orientValue]

/-- No complex is charted on a line without pages and on a book with one. -/
theorem isEmpty_chart_pages (x : L 2 × ℤˣ) (P : StratifiedComplex L 0)
    (φ : P.PictureIso (boxWithHoles ![1, 1, 1] []) (bookMark s t a X σ [x]) fun _ => []) :
    IsEmpty (P.PictureIso (boxWithHoles ![1, 1, 1] []) (bookMark s t a X σ []) fun _ => []) := by
  refine ⟨fun ψ => ?_⟩
  let q : boxWithHoles ![1, 1, 1] [] :=
    ⟨![1 / 2 + pageSlope 1 0 * (3 / 4 - 1 / 2), 3 / 4, 1 / 2], fun i => by
      fin_cases i <;> norm_num [pageSlope, slot], fun _ h => absurd h List.not_mem_nil⟩
  have h := φ.labelAt_eq (φ.toHomeomorph.symm q)
  rw [Homeomorph.apply_symm_apply, ψ.labelAt_eq] at h
  have hq : bookMark s t a X σ [x] q.1 = .surface x :=
    book_page (l := [x]) s t a X σ (j := 0) (y := 3 / 4) Nat.zero_lt_one (by norm_num) (1 / 2)
  rw [hq, Option.some_inj] at h
  have hidx := congrArg Sigma.fst h
  simp only [bookMark] at hidx
  split_ifs at hidx <;> simp [stackMark, placed, Mark.stratum, Fin.ext_iff] at hidx

/-- The marks of a book do not change along the open rays from a point of its axis. -/
theorem book_ray {m q : Fin 3 → ℝ} (hm : m 0 = 1 / 2 ∧ m 1 = 1 / 2) {r : ℝ} (hr : 0 < r) :
    bookMark s t a X σ l (m + r • (q - m)) = bookMark s t a X σ l q := by
  have h : ∀ j : Fin 3, (m + r • (q - m)) j = m j + r * (q j - m j) := fun _ => rfl
  have hψ : StrictMono fun x : ℝ => 1 / 2 + r * (x - 1 / 2) := fun x y hxy => by
    simp only
    nlinarith
  have h0 : ∀ x : ℝ, 1 / 2 + r * (x - 1 / 2) = 1 / 2 ↔ x = 1 / 2 := fun x => by
    rw [add_eq_left, mul_eq_zero, or_iff_right hr.ne', sub_eq_zero]
  have h1 : ∀ x : ℝ, 1 / 2 < 1 / 2 + r * (x - 1 / 2) ↔ 1 / 2 < x := fun x => by
    rw [lt_add_iff_pos_right, mul_pos_iff_of_pos_left hr, sub_pos]
  simp only [bookMark, h, hm.1, hm.2, h0, h1]
  rw [← stackMark_map hψ a (placed l _) (q 0),
    map_placed l _ fun x : ℝ => 1 / 2 + r * (x - 1 / 2)]
  congr! 6
  ring

/-- The star-like disc is a cone over its boundary: in every chart, the open ray from the middle to
a point runs in the stratum of that point. -/
theorem discChart_star {P : StratifiedComplex L 1}
    (φ : P.PictureIso middleDisc (bookMark s t a X σ l) fun _ => [Pi.single 2 1]) {x : P.Space}
    (hx : (φ.toHomeomorph x).1 = fun _ => 1 / 2) (y : P.Space) {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ z, P.labelAt z = P.labelAt y ∧ (φ.toHomeomorph z).1 =
      (φ.toHomeomorph x).1 + r • ((φ.toHomeomorph y).1 - (φ.toHomeomorph x).1) := by
  have hy := (φ.toHomeomorph y).2
  have hz : (φ.toHomeomorph x).1 + r • ((φ.toHomeomorph y).1 - (φ.toHomeomorph x).1) ∈
      middleDisc := by
    rw [hx]
    refine ⟨?_, fun i => ?_⟩
    · simp [hy.1]
    · have := hy.2 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Set.mem_Icc] at this ⊢
      constructor <;> nlinarith [hr.1, hr.2, this.1, this.2]
  refine ⟨φ.toHomeomorph.symm ⟨_, hz⟩, ?_, by rw [Homeomorph.apply_symm_apply]⟩
  rw [φ.labelAt_eq, φ.labelAt_eq, Homeomorph.apply_symm_apply,
    book_ray s t a X σ (by simp [hx]) hr.1]

end Books

section Stars

open FurtherTheory

variable {p : ℕ} (ε : Fin p → ℤˣ) (κ δ : ℤˣ)

/-- A neighbourhood of a point has a chart to the star-like disc with `p` rays at equal angles and
the signs `ε`, `κ` and `δ` exactly if it is isomorphic to one stratified disc, and a neighbourhood
of a line to the cylinder over it exactly if it is isomorphic to one stratified cylinder. -/
theorem exists_starDisc :
    (∃ D : StratifiedComplex Labels 1, ∀ N : StratifiedComplex Labels 1,
      Nonempty (N.PictureIso middleDisc (starMark ε κ δ) fun _ => [((δ : ℤ) : ℝ) • Pi.single 2 1]) ↔
        N.Equivalent D) ∧
    ∃ D : StratifiedComplex Labels 0, ∀ N : StratifiedComplex Labels 0,
      Nonempty (N.PictureIso (boxWithHoles ![1, 1, 1] []) (starMark ε κ 1) fun _ => []) ↔
        N.Equivalent D := by
  have hδ : ((δ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 δ.ne_zero
  obtain ⟨D, ⟨φ⟩⟩ := exists_discChart_of_regular
    (isRegularPicture_starMark (ε := ε) (κ := κ) (δ := δ) _) isSemilinear_starMark
    starMark_add_vertical hδ
  obtain ⟨D', ⟨φ'⟩⟩ := exists_chart_of_regular
    (isRegularPicture_starMark (ε := ε) (κ := κ) (δ := 1) _) isSemilinear_starMark
  exact ⟨⟨D, fun N => (nonempty_chart_iff φ).1⟩, D', fun N => (nonempty_chart_iff φ').1⟩

variable {ε κ δ}

/-- The direction away from the centre, followed by the normal vector, is positive on a ray exactly
if the ray has the sign `1`; the centre has the sign `κ`, and the regions turn counterclockwise
exactly if `δ = 1`. -/
theorem star_frames (q : Fin 3 → ℝ) :
    (∀ α, q ∈ rayWall p α → (0 < (starMark ε κ δ q).orientValue
      [rayDirection p α, ((δ : ℤ) : ℝ) • Pi.single 2 1] ↔ ε α = 1)) ∧
    (q 0 = 1 / 2 ∧ q 1 = 1 / 2 →
      (starMark ε κ δ q).orientValue [((δ : ℤ) : ℝ) • Pi.single 2 1] = (κ : ℤ)) ∧
    (¬(q 0 = 1 / 2 ∧ q 1 = 1 / 2) → (∀ α, q ∉ rayWall p α) →
      (starMark ε κ δ q).orientValue [ex, ey, ((δ : ℤ) : ℝ) • Pi.single 2 1] = (δ : ℤ)) := by
  refine ⟨fun α hα => ?_, fun h => ?_, fun h h' => ?_⟩
  · rw [starMark_ray hα]
    have h1 := rayDirection_one_ne_zero α
    rcases Int.units_eq_one_or (ε α) with he | he <;>
        rcases Int.units_eq_one_or δ with rfl | rfl <;>
      rcases h1.lt_or_gt with h | h <;> simp [he, Mark.orientValue, h, h.not_gt]
  · rw [starMark_centre h]
    rcases Int.units_eq_one_or δ with rfl | rfl <;> simp [Mark.orientValue]
  · rw [starMark_region h h']
    simp [Mark.orientValue, ex, ey, det_fin_three]

/-- The value of a frame is linear in its first vector. -/
theorem orientValue_smul_first (m : Mark Labels) (r : ℝ) (v : Fin 3 → ℝ)
    (vs : List (Fin 3 → ℝ)) : m.orientValue (r • v :: vs) = r * m.orientValue (v :: vs) := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> cases m <;>
    simp [Mark.orientValue, det_fin_three] <;> ring

/-- In a straight chart on a star-like disc, an edge that runs on a ray away from the centre, where
it may begin, has the sign of the ray. -/
theorem starDisc_ray {N : StratifiedComplex Labels 1}
    (φ : N.PictureIso middleDisc (starMark ε κ δ) fun _ => [((δ : ℤ) : ℝ) • Pi.single 2 1])
    {g : ℕ → Fin 3 → ℝ} (hg : ∀ x, (φ.toHomeomorph x).1 = ∑ v ∈ N.vertexFinset, x.1 v • g v)
    {a b : ℕ} (hab : a < b) (hs : N.IsTop {a, b}) {α : Fin p} {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r)
    (h0 : g a 0 = 1 / 2 + t * rayDirection p α 0) (h1 : g a 1 = 1 / 2 + t * rayDirection p α 1)
    (hout : g b - g a = r • rayDirection p α) : N.orient {a, b} = ε α := by
  obtain ⟨x, hx, h⟩ := φ.exists_point_of_isTop hg (Finset.card_pair hab.ne) hs
  have hV := subset_vertexFinset hs.mem_faces
  have hxb : 0 < x.1 b := (x.2.1 b).lt_of_ne' ((ne_zero_iff_mem_support x b).2 (by simp [hx]))
  have hsum := sum_eq_one N x hV hx.le
  have hφ : (φ.toHomeomorph x).1 = g a + (x.1 b * r) • rayDirection p α := by
    rw [hg, ← evalAt, evalAt_eq_sum N g x hV hx.le, Finset.sum_pair hab.ne, mul_smul, ← hout]
    rw [Finset.sum_pair hab.ne] at hsum
    rw [eq_sub_of_add_eq hsum]
    module
  have hray : (φ.toHomeomorph x).1 ∈ rayWall p α := by
    refine ⟨t + x.1 b * r, by positivity, ?_, ?_⟩ <;>
      rw [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> linarith
  simp only [orderEmbOfFin_pair hab, List.ofFn_succ, List.ofFn_zero, List.cons_append,
    List.nil_append, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, hout,
    orientValue_smul_first] at h
  have hε := (star_frames (δ := δ) (κ := κ) (ε := ε) (φ.toHomeomorph x).1).1 α hray
  rcases Int.units_eq_one_or (N.orient {a, b}) with ho | ho <;> rw [ho] at h ⊢
  · exact (hε.1 (pos_of_mul_pos_right (by simpa using h) hr.le)).symm
  · refine ((Int.units_eq_one_or (ε α)).resolve_left fun h' => ?_).symm
    have := mul_pos hr (hε.2 h')
    norm_num at h
    linarith

end Stars

end DefectTQFT.GrayPictureSanity
