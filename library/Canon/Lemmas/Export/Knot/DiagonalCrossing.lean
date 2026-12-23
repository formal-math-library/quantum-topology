import Canon.Lemmas.Tangle.SmallCodes
import Canon.Tangle.PlanarDiagram
import Canon.Tangle.Diagram
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Circle

/-!
# The crossing code on the diagonals of a square

Straight paths from the centre of a square to its four corners, for the code with one crossing
and four ends, and the unit circle as a map into the plane.
-/

namespace Export.CodeDrawingTest

open Set TangleB

/-- The four darts at a crossing. -/
theorem dart_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

/-- The two end points on a side. -/
theorem end_cases (p : Fin 2) : p = 0 ∨ p = 1 := by
  revert p
  decide

/-- The corner at which an end point of the crossing code sits. -/
def corner : Fin 2 ⊕ Fin 2 → ℝ × ℝ
  | Sum.inl i => (![-1, 1] i, -1)
  | Sum.inr i => (![-1, 1] i, 1)

/-- The directions of the four darts, counterclockwise from the lower right. -/
def diag (i : ZMod 4) : ℝ × ℝ :=
  if i = 0 then (1, -1) else if i = 1 then (1, 1) else if i = 2 then (-1, 1) else (-1, -1)

/-- The direction of dart `0`. -/
theorem diag_zero : diag 0 = (1, -1) := if_pos rfl

/-- The direction of dart `1`. -/
theorem diag_one : diag 1 = (1, 1) := by
  simp +decide [diag]

/-- The direction of dart `2`. -/
theorem diag_two : diag 2 = (-1, 1) := by
  simp +decide [diag]

/-- The direction of dart `3`. -/
theorem diag_three : diag 3 = (-1, -1) := by
  simp +decide [diag]

/-- The next direction counterclockwise and the opposite one. -/
theorem diag_add (i : ZMod 4) :
    diag (i + 1) = (-(diag i).2, (diag i).1) ∧ diag (i + 2) = -diag i := by
  obtain rfl | rfl | rfl | rfl := dart_cases i <;> simp +decide [diag]

/-- The two diagonals of the square. -/
def cross : Set (ℝ × ℝ) := {q | |q.1| ≤ 1 ∧ (q.2 = q.1 ∨ q.2 = -q.1)}

/-- Crossing data in which the rising diagonal is in front. -/
def risingFront : Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  {d | d.1 = 0 ∧ d.2.1.2 = d.2.1.1 ∧ d.2.2.2 = -d.2.2.1}

/-- The points of the darts of a crossing code. -/
def crossPos (ov : Bool) : (PD.Example.crossing ov).Dart → ℝ × ℝ
  | Sum.inl _ => 0
  | Sum.inr p => corner p

/-- The straight paths of the darts of a crossing code. -/
def crossPath (ov : Bool) : (PD.Example.crossing ov).Dart → ℝ → ℝ × ℝ
  | Sum.inl x => fun s => s • diag x.2
  | Sum.inr p => fun s => (1 - s) • corner p

/-- Every point of a straight path is on the diagonals. -/
theorem crossPath_mem (ov : Bool) (d : (PD.Example.crossing ov).Dart) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : crossPath ov d s ∈ cross := by
  obtain ⟨h0, h1⟩ := hs
  rcases d with ⟨c, i⟩ | p | p
  · obtain rfl | rfl | rfl | rfl := dart_cases i <;> simp [crossPath, cross, diag_zero, diag_one, diag_two, diag_three, abs_le] <;>
      exact ⟨by linarith, by linarith⟩
  all_goals
    obtain rfl | rfl := end_cases p <;> simp [crossPath, cross, corner, abs_le] <;>
      exact ⟨by linarith, by linarith⟩

/-- The straight paths cover the diagonals. -/
theorem iUnion_crossPath (ov : Bool) :
    (⋃ d, crossPath ov d '' Icc (0 : ℝ) 1) = cross := by
  refine Subset.antisymm (iUnion_subset fun d => ?_) fun q hq => mem_iUnion.2 ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact crossPath_mem ov d hs
  · obtain ⟨hq, h | h⟩ := hq
    all_goals obtain hn | hp := le_total q.1 0
    · exact ⟨Sum.inl (0, 3), -q.1, ⟨by linarith, by linarith [(abs_le.1 hq).1]⟩,
        Prod.ext (by simp [crossPath, diag_three]) (by simp [crossPath, diag_three, h])⟩
    · exact ⟨Sum.inl (0, 1), q.1, ⟨hp, (abs_le.1 hq).2⟩,
        Prod.ext (by simp [crossPath, diag_one]) (by simp [crossPath, diag_one, h])⟩
    · exact ⟨Sum.inl (0, 2), -q.1, ⟨by linarith, by linarith [(abs_le.1 hq).1]⟩,
        Prod.ext (by simp [crossPath, diag_two]) (by simp [crossPath, diag_two, h])⟩
    · exact ⟨Sum.inl (0, 0), q.1, ⟨hp, (abs_le.1 hq).2⟩,
        Prod.ext (by simp [crossPath, diag_zero]) (by simp [crossPath, diag_zero, h])⟩

/-- The straight paths are disjoint embedded paths between the centre and the corners, leave
the centre counterclockwise and follow the edges of the code. -/
theorem straight_crossing (ov : Bool) :
    (∀ x : (PD.Example.crossing ov).Crossing × ZMod 4,
      crossPos ov (Sum.inl x) = crossPos ov (Sum.inl (x.1, 0))) ∧
    BijOn (fun c => crossPos ov (Sum.inl (c, 0))) univ {0} ∧
    ((-1 : ℝ) < 1 ∧ (∀ i, (crossPos ov (Sum.inr (Sum.inl i))).2 = -1) ∧
      (∀ j, (crossPos ov (Sum.inr (Sum.inr j))).2 = 1) ∧
      StrictMono (fun i => (crossPos ov (Sum.inr (Sum.inl i))).1) ∧
      StrictMono fun j => (crossPos ov (Sum.inr (Sum.inr j))).1) ∧
    (∀ p, crossPos ov (Sum.inr p) ∉ ({0} : Set (ℝ × ℝ))) ∧
    (∀ d, ContinuousOn (crossPath ov d) (Icc 0 1)) ∧
    (∀ d, crossPath ov d 0 = crossPos ov d) ∧
    (∀ d, ∀ s ∈ Icc (0 : ℝ) 1,
      crossPath ov ((PD.Example.crossing ov).edge d) s = crossPath ov d (1 - s)) ∧
    (∀ d, ∀ s ∈ Ioo (0 : ℝ) 1, crossPath ov d s ∉ ({0} : Set (ℝ × ℝ)) ∧
      ∀ p, crossPath ov d s ≠ crossPos ov (Sum.inr p)) ∧
    (∀ d e, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, crossPath ov d s = crossPath ov e t →
      (d = e ∧ s = t) ∨ (d = (PD.Example.crossing ov).edge e ∧ s = 1 - t)) ∧
    (∀ x, ∃ r : ℝ, 0 < r ∧
      HasDerivWithinAt (crossPath ov (Sum.inl x)) (r • diag x.2) (Ici 0) 0) ∧
    ∀ x : (PD.Example.crossing ov).Crossing × ZMod 4,
      0 < det2 (diag x.2) (diag (x.2 + 1)) ∧ diag (x.2 + 2) = -diag x.2 := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, fun d => ?_, fun d => ?_,
    fun d s hs => ?_, fun d s hs => ?_, fun d e s hs t ht h => ?_, fun x => ?_,
    fun x => ⟨?_, ?_⟩⟩
  · exact ⟨fun _ _ => rfl, fun x _ y _ _ => Subsingleton.elim (α := Fin 1) x y,
      fun q hq => ⟨0, trivial, hq.symm⟩⟩
  · refine ⟨by norm_num, fun i => rfl, fun j => rfl, ?_, ?_⟩ <;>
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_ <;> fin_cases i <;> norm_num [crossPos, corner]
  · rintro (p | p) h <;> obtain rfl | rfl := end_cases p <;> simp [crossPos, corner, Prod.ext_iff] at h
  · rcases d with x | p <;> simp only [crossPath] <;> fun_prop
  · rcases d with x | p <;> simp [crossPath, crossPos]
  · rcases d with ⟨c, i⟩ | p | p
    · fin_cases c
      obtain rfl | rfl | rfl | rfl := dart_cases i <;> simp [crossPath, ExampleData.crossingEdge, diag_zero, diag_one, diag_two, diag_three, corner]
    all_goals
      obtain rfl | rfl := end_cases p <;> simp [crossPath, ExampleData.crossingEdge, diag_zero, diag_one, diag_two, diag_three, corner]
  · obtain ⟨h0, h1⟩ := hs
    refine ⟨?_, fun p => ?_⟩
    · rcases d with ⟨c, i⟩ | p | p
      · obtain rfl | rfl | rfl | rfl := dart_cases i <;> simp [crossPath, diag_zero, diag_one, diag_two, diag_three, Prod.ext_iff] <;> linarith
      all_goals obtain rfl | rfl := end_cases p <;> simp [crossPath, corner, Prod.ext_iff] <;> intros <;> linarith
    · rcases d with ⟨c, i⟩ | q | q
      · rcases p with p | p <;> obtain rfl | rfl := end_cases p <;> obtain rfl | rfl | rfl | rfl := dart_cases i <;>
          simp [crossPath, crossPos, corner, diag_zero, diag_one, diag_two, diag_three, Prod.ext_iff] <;> intros <;> linarith
      all_goals
        rcases p with p | p <;> obtain rfl | rfl := end_cases p <;> obtain rfl | rfl := end_cases q <;>
          simp [crossPath, crossPos, corner, Prod.ext_iff] <;> intros <;> linarith
  · obtain ⟨h0, h1⟩ := hs
    obtain ⟨g0, g1⟩ := ht
    rcases d with ⟨c, i⟩ | p | p <;> rcases e with ⟨c', i'⟩ | p' | p'
    all_goals
      first
        | (fin_cases c; fin_cases c'; obtain rfl | rfl | rfl | rfl := dart_cases i <;> obtain rfl | rfl | rfl | rfl := dart_cases i')
        | (fin_cases c; obtain rfl | rfl | rfl | rfl := dart_cases i <;> obtain rfl | rfl := end_cases p')
        | (fin_cases c'; obtain rfl | rfl := end_cases p <;> obtain rfl | rfl | rfl | rfl := dart_cases i')
        | (obtain rfl | rfl := end_cases p <;> obtain rfl | rfl := end_cases p')
    all_goals
      simp [crossPath, diag_zero, diag_one, diag_two, diag_three, corner, Prod.ext_iff, PD.Example.crossing, ExampleData.crossingEdge] at h ⊢
      linarith
  · refine ⟨1, one_pos, ?_⟩
    simpa [crossPath] using ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).smul_const (diag x.2))
  · obtain ⟨c, i⟩ := x
    obtain rfl | rfl | rfl | rfl := dart_cases i <;> simp [(diag_add _).1, diag_zero, diag_one, diag_two, diag_three, det2]
  · exact (diag_add x.2).2

/-- The diagonals lie strictly between the lines of the corners, except at the corners. -/
theorem cross_mem_Ioo_or_corner (ov : Bool) :
    ∀ q ∈ cross, q.2 ∈ Ioo (-1 : ℝ) 1 ∨ ∃ p, crossPos ov (Sum.inr p) = q := by
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  simp only [abs_le] at hu hv
  by_cases h1 : u = 1
  · obtain rfl | rfl := hv <;> subst h1
    · exact Or.inr ⟨Sum.inr 1, by simp [crossPos, corner]⟩
    · exact Or.inr ⟨Sum.inl 1, by simp [crossPos, corner]⟩
  by_cases h2 : u = -1
  · obtain rfl | rfl := hv <;> subst h2
    · exact Or.inr ⟨Sum.inl 0, by simp [crossPos, corner]⟩
    · exact Or.inr ⟨Sum.inr 0, by simp [crossPos, corner]⟩
  refine Or.inl ?_
  have hl : -1 < u := lt_of_le_of_ne hu.1 (Ne.symm h2)
  have hr : u < 1 := lt_of_le_of_ne hu.2 h1
  obtain rfl | rfl := hv <;> constructor <;> linarith

/-- The path from `(0, 1)` to `(1, 1)` through `(1 / 2, 0)`, with a corner there. -/
def cupPath : PD.Example.cup.Dart → ℝ → ℝ × ℝ
  | Sum.inl x => x.1.elim0
  | Sum.inr (Sum.inl p) => p.elim0
  | Sum.inr (Sum.inr p) => fun s =>
      if p = 0 then (s, |2 * s - 1|) else (1 - s, |2 * s - 1|)

/-- The points of the two darts of the cup. -/
def cupPos : PD.Example.cup.Dart → ℝ × ℝ
  | Sum.inl x => x.1.elim0
  | Sum.inr (Sum.inl p) => p.elim0
  | Sum.inr (Sum.inr p) => (![0, 1] p, 1)

/-- The set of the cup: two segments that meet at `(1 / 2, 0)`. -/
def vee : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 = |2 * q.1 - 1|}

/-- The paths of the cup are disjoint embedded paths between its two end points, follow its
edge and cover the two segments. -/
theorem straight_cup :
    (∀ x : PD.Example.cup.Crossing × ZMod 4,
      cupPos (Sum.inl x) = cupPos (Sum.inl (x.1, 0))) ∧
    BijOn (fun c => cupPos (Sum.inl (c, 0))) univ ∅ ∧
    (∀ d, ContinuousOn (cupPath d) (Icc 0 1)) ∧ (∀ d, cupPath d 0 = cupPos d) ∧
    (∀ d, ∀ s ∈ Icc (0 : ℝ) 1, cupPath (PD.Example.cup.edge d) s = cupPath d (1 - s)) ∧
    (∀ d, ∀ s ∈ Ioo (0 : ℝ) 1, cupPath d s ∉ (∅ : Set (ℝ × ℝ)) ∧
      ∀ p, cupPath d s ≠ cupPos (Sum.inr p)) ∧
    (∀ d e, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, cupPath d s = cupPath e t →
      (d = e ∧ s = t) ∨ (d = PD.Example.cup.edge e ∧ s = 1 - t)) ∧
    (⋃ d, cupPath d '' Icc (0 : ℝ) 1) = vee := by
  refine ⟨fun x => x.1.elim0, ⟨fun c => c.elim0, fun c => c.elim0, empty_subset _⟩, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rintro (x | p | p)
    · exact x.1.elim0
    · exact p.elim0
    · obtain rfl | rfl := end_cases p <;> simp [cupPath] <;> fun_prop
  · rintro (x | p | p)
    · exact x.1.elim0
    · exact p.elim0
    · obtain rfl | rfl := end_cases p <;> simp [cupPath, cupPos]
  · rintro (x | p | p) s -
    · exact x.1.elim0
    · exact p.elim0
    · obtain rfl | rfl := end_cases p <;>
        simp [cupPath, ExampleData.cupEdge] <;> rw [abs_sub_comm] <;> ring_nf
  · rintro (x | p | p) s ⟨h0, h1⟩
    · exact x.1.elim0
    · exact p.elim0
    · refine ⟨notMem_empty _, ?_⟩
      rintro (q | q)
      · exact q.elim0
      · obtain rfl | rfl := end_cases p <;> obtain rfl | rfl := end_cases q <;>
          simp [cupPath, cupPos] <;> intros <;> linarith
  · rintro (x | p | p) (y | q | q) s hs t ht h
    all_goals
      first | exact x.1.elim0 | exact p.elim0 | exact y.1.elim0 | exact q.elim0 | skip
    obtain rfl | rfl := end_cases p <;> obtain rfl | rfl := end_cases q <;>
      simp [cupPath, ExampleData.cupEdge] at h ⊢ <;> linarith [h.1]
  · refine Subset.antisymm (iUnion_subset fun d => ?_) fun q hq => ?_
    · rintro _ ⟨s, ⟨h0, h1⟩, rfl⟩
      rcases d with x | p | p
      · exact x.1.elim0
      · exact p.elim0
      · obtain rfl | rfl := end_cases p
        · exact ⟨⟨by simpa [cupPath] using h0, by simpa [cupPath] using h1⟩, by simp [cupPath]⟩
        · refine ⟨⟨by simp [cupPath]; linarith, by simp [cupPath]; linarith⟩, ?_⟩
          simp [cupPath]
          rw [abs_sub_comm]
          ring_nf
    · exact mem_iUnion.2 ⟨Sum.inr (Sum.inr 0), q.1, hq.1, Prod.ext (by simp [cupPath])
        (by simp [cupPath, hq.2])⟩

/-- The unit circle in the plane. -/
noncomputable def circleMap' : C(Circle, ℝ × ℝ) :=
  ⟨fun z => ((z : ℂ).re, (z : ℂ).im), by fun_prop⟩

end Export.CodeDrawingTest
