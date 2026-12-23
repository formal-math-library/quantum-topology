import Canon.CobordismGeneral.Generation.Proofs.Forms.Birth
import Canon.CobordismGeneral.Generation.Proofs.Star.AxisPoints

/-!
# Charts of star families

A family which is one patch with a fold along an axis is a star when in each member the axis takes
each level inside an interval of the last time exactly once, rising.  It then has a chart.  The
points of the axis are the points submersing onto no two last times, so the first times of the
fold and the values along it with their derivatives do not depend on the chart, and they pass to
the pullbacks along maps of simplices.

## Main definitions

* `CobordismGeneral.Generation.BirthChart p Q σ`: a chart; `foldSet`, `profile`.
* `CobordismGeneral.Generation.BirthChart.reindex`: the chart of a pullback.

## Main results

* `CobordismGeneral.Generation.BirthChart.fold_eq`, `foldSet_eq`: independence of the chart.
* `CobordismGeneral.Generation.BirthChart.foldSet_reindex`: naturality.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Sites (IsStarFold)
open CobordismGeneral.Sites (gridOf IsPatchOf)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a b : SimplexCategory}

/-- A chart of a star family: a chart of the form of a birth with axis `p` on all members, whose
axis is a star in the intervals of the two last times. -/
structure BirthChart (p : Fin (j + 2)) (Q : CriticalData (j + 2) → Prop)
    (σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a) where
  /-- The number of coordinates. -/
  size : ℕ
  /-- The domain. -/
  dom : Set ((Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len)
  /-- The patch. -/
  map : (Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len →
    (Fin size → ℝ) × (Fin (j + 2) → ℝ)
  /-- The last time, on all coordinates. -/
  func : (Fin (j + 2) → ℝ) × Canon.TopologicalSimplex a.len → ℝ
  /-- The shift of the rows along the axis. -/
  shift : ℝ × Canon.TopologicalSimplex a.len → Fin (j + 2) → ℝ
  /-- They are a chart of the form of a birth on all members. -/
  form : IsBirthChart (n := j + 1) p Q σ univ dom map func shift
  /-- The axis in the domain is a star in the intervals of the two last times. -/
  star : IsStarFold (lastTwoGrid (gridOf σ.family.intervals)) (axisProfile p func)
    fun s ↦ {X | (X, s) ∈ axisSet dom (axisLine p)}

namespace BirthChart

variable {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ) {s : Canon.TopologicalSimplex a.len} {X : ℝ}

/-- The map is a patch of all members. -/
theorem isPatch : IsPatchOf σ.family.total univ C.dom C.map := C.form.isPatch

/-- The function is smooth along the fibres. -/
theorem smooth : IsSmoothAlongFibres C.func univ := C.form.smooth

/-- It has a fold along the axis. -/
theorem axis (s : Canon.TopologicalSimplex a.len) :
    IsAxisFunction (fun x ↦ C.func (x, s)) p := C.form.isAxisFunction s

/-- The time before the last is the coordinate of the axis. -/
theorem time_axis : ∀ q ∈ C.dom, (C.map q).2 (Fin.last j).castSucc = q.1 p := fun q hq ↦ by
  have h := C.form.row q hq (Fin.last (p : ℕ)) (by simp)
  rw [show ((Fin.last (p : ℕ)).castLE p.isLt : Fin (j + 2)) = p from Fin.ext rfl,
    C.form.shift_axis, add_zero, show (rowDir (Fin.last (p : ℕ)) : Fin (j + 1 + 1)) =
      (Fin.last j).castSucc from Fin.ext (by simp [val_rowDir_last])] at h
  exact h

/-- The last time is the function. -/
theorem time_last : ∀ q ∈ C.dom, (C.map q).2 (Fin.last (j + 1)) = C.func q := C.form.last

/-- The intervals of the two last times. -/
abbrev grid (_ : BirthChart p Q σ) :
    MovingGrid (Canon.TopologicalSimplex a.len) fun i ↦ k (lastDirections j i) :=
  lastTwoGrid (gridOf σ.family.intervals)

/-- The values of the last time along the fold. -/
abbrev profile : ℝ × Canon.TopologicalSimplex a.len → ℝ := axisProfile p C.func

/-- The first times of the fold in a member. -/
def foldSet (s : Canon.TopologicalSimplex a.len) : Set ℝ :=
  {X | (X, s) ∈ axisSet C.dom (axisLine p)}

/-- The fold is a star. -/
theorem isStarFold : IsStarFold C.grid C.profile C.foldSet := C.star

/-- The fold is a fold curve. -/
theorem isFoldCurve : IsFoldCurve C.grid C.profile (axisSet C.dom (axisLine p)) :=
  C.isPatch.isFoldCurve_axisLine C.smooth C.axis C.time_axis C.time_last

/-- The values along the fold are smooth along fibres. -/
theorem smooth_profile : IsSmoothAlongFibres C.profile univ :=
  isSmoothAlongFibres_axisProfile C.smooth

/-- The point of the family on the axis over a first time. -/
def axisPoint (z : ℝ × Canon.TopologicalSimplex a.len) : Bordism.Ambient (j + 2) :=
  (inclPoint C.size (C.map (axisLine p z, z.2), z.2)).1

/-- The points of the fold are fold points, and no other point is one. -/
theorem mem_foldPoints_iff {e : Bordism.Ambient (j + 2)} :
    e ∈ foldPoints σ.family.total s ↔ ∃ X ∈ C.foldSet s, C.axisPoint (X, s) = e :=
  C.isPatch.mem_foldPoints_iff C.smooth C.axis C.time_axis C.time_last

/-- The two last times of a point of the fold. -/
theorem time_axisPoint (hX : X ∈ C.foldSet s) :
    (C.axisPoint (X, s)).2 (Fin.last j).castSucc = X ∧
      (C.axisPoint (X, s)).2 (Fin.last (j + 1)) = C.profile (X, s) := by
  simp only [axisPoint, inclPoint_eq]
  exact ⟨(C.time_axis _ hX).trans (Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p X),
    C.time_last _ hX⟩

/-! ### Two charts of one family -/

variable (C' : BirthChart p Q σ)

/-- A point of the fold of one chart is one of the other, with the same value. -/
theorem fold_congr (hX : X ∈ C.foldSet s) : X ∈ C'.foldSet s ∧
    C'.axisPoint (X, s) = C.axisPoint (X, s) ∧ C'.profile (X, s) = C.profile (X, s) := by
  obtain ⟨Y, hY, e⟩ := C'.mem_foldPoints_iff.1 (C.mem_foldPoints_iff.2 ⟨X, hX, rfl⟩)
  obtain rfl : Y = X := by rw [← (C'.time_axisPoint hY).1, e, (C.time_axisPoint hX).1]
  exact ⟨hY, e, by rw [← (C'.time_axisPoint hY).2, e, (C.time_axisPoint hX).2]⟩

/-- Two charts have the same first times of the fold. -/
theorem foldSet_eq (s : Canon.TopologicalSimplex a.len) : C'.foldSet s = C.foldSet s :=
  Set.ext fun _ ↦ ⟨fun h ↦ (C'.fold_congr C h).1, fun h ↦ (C.fold_congr C' h).1⟩

/-- **Two charts have the same fold**, with the same values and derivatives along it. -/
theorem fold_eq (hX : X ∈ C.foldSet s) (i : ℕ) :
    iteratedDeriv i (fun Y ↦ C'.profile (Y, s)) X =
      iteratedDeriv i (fun Y ↦ C.profile (Y, s)) X :=
  (eventuallyEq_of_mem ((C.isStarFold.isOpen_at s).mem_nhds hX)
    fun _ hY ↦ (C.fold_congr C' hY).2.2).iteratedDeriv_eq i

/-! ### Pullbacks along maps of simplices -/

variable (f : b ⟶ a)

/-- The chart of a pullback. -/
def reindex : BirthChart p Q (σ.reindex some (fun _ ↦ OrderHom.id) f) where
  size := C.size
  dom := _
  map := _
  func q := C.func (q.1, Canon.TopologicalSimplex.map f q.2)
  shift z := C.shift (z.1, Canon.TopologicalSimplex.map f z.2)
  form := C.form.piece (Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f)
  star :=
    have hmem : ∀ s X, X ∈ C.foldSet (Canon.TopologicalSimplex.map f s) →
        inclPoint C.size (C.map (axisLine p (X, s), Canon.TopologicalSimplex.map f s), s) ∈
          (σ.reindex some (fun _ ↦ OrderHom.id) f).family.total := fun s X hX ↦ by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.isPatch.mem_inter hX).2
      refine mem_iUnion.2 ⟨β, (σ.family.mem_reindex_part_iff f).2 ?_⟩
      simpa [inclPoint_eq, axisLine] using hβ
    { isOpen :=
        ((C.isPatch.piece (Stage.isPiece_reindex 0 σ some (fun _ ↦ OrderHom.id) f)).isOpen).preimage
          (f := fun z : ℝ × Canon.TopologicalSimplex b.len ↦ (axisLine p z, z.2))
          ((continuous_axisLine p).prodMk continuous_snd)
      subset := fun s X hX ↦ C.star.subset _ hX.1
      closed := fun s X hX ↦ by
        have h := C.star.closed (Canon.TopologicalSimplex.map f s)
          ⟨closure_mono (fun Y hY ↦ hY.1) hX.1, hX.2⟩
        exact ⟨h, hmem s X h⟩
      avoid := fun s X hX ↦ C.star.avoid _ X hX.1
      exists_level := fun s i v hv ↦
        (C.star.exists_level (Canon.TopologicalSimplex.map f s) i v hv).imp
          fun X hX ↦ ⟨⟨hX.1, hmem s X hX.1⟩, hX.2⟩
      unique := fun s i v hv X hX Y hY ↦ C.star.unique _ i v hv X hX.1 Y hY.1
      rise := fun s i v hv X hX ↦ C.star.rise _ i v hv X hX.1 }

/-- The fold of the pullback. -/
theorem foldSet_reindex (s : Canon.TopologicalSimplex b.len) :
    (C.reindex f).foldSet s = C.foldSet (Canon.TopologicalSimplex.map f s) := by
  refine Set.ext fun X ↦ ⟨fun hX ↦ hX.1, fun hX ↦ ⟨hX, ?_⟩⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.isPatch.mem_inter hX).2
  refine mem_iUnion.2 ⟨β, (σ.family.mem_reindex_part_iff f).2 ?_⟩
  simpa [inclPoint_eq, axisLine] using hβ

end BirthChart

end CobordismGeneral.Generation
