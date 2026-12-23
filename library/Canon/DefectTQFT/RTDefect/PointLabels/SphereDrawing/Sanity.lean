import Canon.DefectTQFT.RTDefect.PointLabels.SphereDrawing
import Canon.Lemmas.AdditionalLemmas.RTDefect.FramedDrawing
import Canon.Lemmas.FurtherTheory.DefectTQFT.CircleFold
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.FurtherTheory.RTDefect.BulkDrawing
import Canon.Lemmas.FurtherTheory.RTDefect.CupDrawing
import Canon.Lemmas.FurtherTheory.RTDefect.HigherData
import Canon.Lemmas.FurtherTheory.RTDefect.LineDrawing
import Canon.Lemmas.FurtherTheory.RTDefect.ParallelLines
import Canon.Lemmas.FurtherTheory.RTDefect.Puncture
import Canon.Lemmas.FurtherTheory.RTDefect.RegionRibbon
import Canon.Lemmas.FurtherTheory.RTDefect.SphereClasses
import Canon.Lemmas.FurtherTheory.RTDefect.SurfacePuncture
import Canon.Lemmas.FurtherTheory.RTDefect.WallLine
import Canon.Lemmas.FurtherNotions.DefectData.SphereSpace
import Canon.Lemmas.FurtherNotions.RTDefect.MarkRegions
import Canon.Lemmas.FurtherNotions.RTDefect.MarkUnique
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureModule
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureSet
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureUnique
import Canon.Lemmas.FurtherNotions.RTDefect.WallIntervals
import Canon.Lemmas.FurtherNotions.RTDefect.WallSides
import Canon.Lemmas.Supplements.RTDefect.Punctured
import Canon.Lemmas.Supplements.RTDefect.Representatives
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace
import Canon.Lemmas.Supplements.RTDefect.Surfaces

/-!
# Tests for decorated spheres with punctures

* The spheres around points in a region, in a wall and on a line are decorated spheres; with the
  walls of the line turned round the last one is none.
* Seen from outside, a wall has its first region on the left, and a positive wall runs to the
  positive point of a line.
* The points of lines and the chosen points of walls are punctures.  The tangent vector and the
  orientation determine the rest of the decoration.
* The object at a puncture is a multimodule or an algebra, on which the walls act.
* The surfaces `R(S, τ)` of the spheres around points in a region, in a wall and on a line have
  their punctures at the points of the line and of the wall, which they divide into intervals.
* Every decorated sphere has such a surface, for every choice of points on its walls.
* The sphere, the punctures and their tangent vectors determine the rest of the decoration.  The
  surface is the decorated sphere, and its marked points are the punctures.
-/

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open CategoryTheory MonoidalCategory TensorCat MonObj StratifiedComplex
open FurtherTheory.RTDefect FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

section Spheres

/-- A sphere inside a region surrounds points. -/
theorem exists_mem_defectSpheres_region (r : ι) :
    ∃ S, Class.mk S ∈ defectSpheres P E ∧
      ∀ s x, S.label s = some x → x = (⟨3, r⟩ : Σ i, HigherLabel P E i) :=
  ⟨_, (bulkDrawing P E r).mem_defectSpheres, fun _ _ => eq_region_of_label P E⟩

/-- So does a sphere on which there is one circle of a wall between its two regions, and nothing
else. -/
theorem exists_mem_defectSpheres_wall (w : WallLabel P) :
    ∃ S, Class.mk S ∈ defectSpheres P E ∧ ∃ a b c : ℕ, [a, b, c].Nodup ∧
      ∀ s, (S.label s = some ⟨2, w⟩ ↔ s.Nonempty ∧ s ⊂ {a, b, c}) ∧
        ∀ x, S.label s = some x → x = ⟨2, w⟩ ∨ x = ⟨3, w.source⟩ ∨ x = ⟨3, w.target⟩ := by
  refine ⟨_, (wallDrawing E w).mem_defectSpheres, 0, 2, 4, by decide, fun s =>
    ⟨⟨fun h => ?_, fun ⟨h₁, h₂⟩ => label_wallSphere_wall E ?_⟩, fun x => eq_of_label_withWall E⟩⟩
  · obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 h
    have hs := isSome_coneShade.1 (Option.isSome_iff_exists.2 ⟨y, hy⟩)
    refine ⟨hs.1, by_contra fun h' => ?_, hs.2.2.1⟩
    have h₁ := label_wallSphere_region E (w := w) (u := s) (b := decide (6 ∈ s))
      (by rw [coneShade, if_pos hs, if_neg h'])
    exact absurd (Option.some.inj (congrArg (Option.map Sigma.fst) (h.symm.trans h₁)))
      (by decide : (2 : Fin 4) ≠ 3)
  · have h₃ : ¬({6, 8} : Finset ℕ) ⊆ s := fun h => absurd (h.trans h₂.1) (by decide)
    rw [coneShade, if_pos ⟨h₁, h₂.1.trans (by decide), h₂.2, h₃⟩, if_pos h₂.1]

/-- The circle of the walls of a line along its positive loop. -/
private abbrev loopCircle (x : LineLabel P E) : StratifiedComplex (HigherLabel P E) 2 :=
  circleSphere (L := HigherLabel P E) (fun i => ((x.wall i).1, x.sign i))
    fun j => x.region (Fin.ofNat _ (j + 1))

/-- So does a sphere that a line crosses in a negative and in a positive point.  The walls of the
line join them, the positive ones in the direction of the positive point. -/
theorem exists_mem_defectSpheres_line (x : LineLabel P E) :
    ∃ S, Class.mk S ∈ defectSpheres P E ∧ ∃ (pole : ℤˣ → ℕ) (mid : Fin x.size → ℕ), ∀ ε,
      S.label {pole ε} = some ⟨1, x⟩ ∧ S.orient {pole ε} = ε ∧
        ∀ i, S.label {pole ε, mid i} = some ⟨2, (x.wall i).1⟩ ∧
          (IsInward S (pole ε) (mid i) ↔ x.sign i = ε) := by
  let d := lineDrawing x fun _ => x.multimodule
  have h (b : Bool) (i : Fin x.size) := label_end d b (0 : Fin 1) true
    (ends_lineDrawing x (fun _ => x.multimodule) b 0 ▸ List.mem_ofFn.2 ⟨i, rfl⟩)
  have hs : ∀ ε : ℤˣ, (if decide (ε = 1) then 1 else -1) = ε := by decide
  refine ⟨_, d.mem_defectSpheres, fun ε => if decide (ε = 1) then 2 else 0, fun i => 6 * i + 1,
    fun ε => ?_⟩
  obtain ⟨h₁, h₂⟩ := lineSphere_pole x (fun _ => x.multimodule) (decide (ε = 1))
  exact ⟨h₁, h₂.trans (hs ε), fun i => ⟨(h _ i).1, (h _ i).2.trans (Eq.congr_right (hs ε))⟩⟩

/-- The orientations of all strata may be reversed. -/
theorem reverse_mem_defectSpheres {c : Class (HigherLabel P E) 1} (hc : c ∈ defectSpheres P E) :
    c.reverse ∈ defectSpheres P E := by
  obtain ⟨S, rfl, hS⟩ := hc
  exact ⟨_, rfl, hS.reverse⟩

/-- The triangles of such a complex form a sphere. -/
theorem nonempty_homeomorph_sphere {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : Class.mk S ∈ defectSpheres P E) :
    Nonempty (S.Space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨T, h, hT⟩ := hS
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 h
  obtain ⟨f⟩ := FurtherNotions.DefectData.nonempty_homeomorph_sphere hT
  exact ⟨e.toHomeomorph.symm.trans f⟩

/-- Up to subdivision such a complex triangulates a smooth oriented surface. -/
theorem exists_isRealisation {c : Class (HigherLabel P E) 1} (hc : c ∈ defectSpheres P E) :
    ∃ S, Class.mk S = c ∧ ∃ (F : BordismB.ExtendedSurface) (T : TriangulationB F.surface.carrier)
      (v : Fin T.numVertices → ℕ), IsRealisation S T v F.surface.orientation 2 :=
  let ⟨_, hS, hS'⟩ := hc
  let ⟨R, h, hR⟩ := Supplements.exists_equivalent_isRealisable (D := higherData P E) hS'
  ⟨R, (class_mk_eq_mk_iff.2 h).trans hS, hR⟩

/-- The complex without simplices is no sphere. -/
theorem empty_notMem_defectSpheres :
    Class.mk (StratifiedComplex.empty (HigherLabel P E) 1) ∉ defectSpheres P E := by
  rintro ⟨S, h, -, o, hS⟩
  obtain ⟨s, hs⟩ := (equivalence_equivalent.symm hS).exists_label ⟨{0},
    (label_joinSphere_one _ _ _ {0}).trans ((if_neg (by decide)).trans (if_pos (by decide)))⟩
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨t, ht⟩ := (class_mk_eq_mk_iff.1 h).exists_label ⟨_, hx⟩
  exact Option.some_ne_none _ ht.symm

/-- On such a sphere both regions of a wall are next to it. -/
theorem exists_region_of_wall {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : Class.mk S ∈ defectSpheres P E) {w : WallLabel P} (hw : ∃ s, S.label s = some ⟨2, w⟩)
    {r : ι} (hr : r = w.source ∨ r = w.target) : ∃ s, S.label s = some ⟨3, r⟩ := by
  obtain ⟨T, h, hT⟩ := hS
  have e := class_mk_eq_mk_iff.1 h
  exact e.exists_label (exists_regions_of_wall P E hT.1
    ((equivalence_equivalent.symm e).exists_label hw) hr)

/-- Seen from outside, a wall has its first region on the left and the second one on the right. -/
theorem region_beside_wall {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : Class.mk S ∈ defectSpheres P E) {u v t : ℕ} {w : WallLabel P} {r : ι} (huv : u ≠ v)
    (hw : S.label {u, v} = some ⟨2, w⟩) (ht : t ∉ ({u, v} : Finset ℕ))
    (hr : S.label {u, v, t} = some ⟨3, r⟩) :
    r = if S.orient {u, v} * S.orient {u, v, t} = shuffleSign {u, v} {t} then w.source
      else w.target := by
  obtain ⟨_, h, hT⟩ := hS
  exact region_of_triangle (isModelledAt_of_isDefectSphere h hT) huv ht hw hr

/-- At a point of a line on such a sphere an edge in a wall is in one of the walls of the line, and
it is directed to the point exactly if this wall has the sign of the point. -/
theorem exists_isInward_iff_of_line {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : Class.mk S ∈ defectSpheres P E) {x : LineLabel P E} {v u : ℕ} {w : WallLabel P}
    (hv : S.label {v} = some ⟨1, x⟩) (hne : v ≠ u) (hw : S.label {v, u} = some ⟨2, w⟩) :
    ∃ i, (x.wall i).1 = w ∧ (IsInward S v u ↔ x.sign i = S.orient {v}) := by
  obtain ⟨T, h, hT⟩ := hS
  obtain ⟨i, hi, ho⟩ := exists_wall_of_edge P E hv ((equivalence_equivalent.symm
    (class_mk_eq_mk_iff.1 h)).isModelledAt hT.1 hv rfl) hne hw
  refine ⟨i, hi, ?_⟩
  rw [IsInward]
  revert ho
  generalize S.orient {v, u} = a
  generalize shuffleSign {u} {v} = b
  generalize S.orient {v} = c
  generalize x.sign i = d
  revert a b c d
  decide

/-- If the walls of a line are positive, they cannot run from its positive to its negative point. -/
theorem line_notMem_defectSpheres (x : LineLabel P E) (hx : x.size ≠ 0) (hs : ∀ i, x.sign i = 1) :
    Class.mk (joinSphere (L := HigherLabel P E) 1 ⟨1, x⟩ 1 (loopCircle x)) ∉ defectSpheres P E := by
  intro h
  have h3 := three_le_circleSize x.size
  have hv : (loopCircle x).label {0} = some ⟨2, (x.wall ⟨0, by omega⟩).1⟩ :=
    (circleLabel_singleton _ _ (by omega)).trans (congrArg some
      (circleVertexLabel_wall _ _ (⟨0, by omega⟩ : Fin x.size)))
  have he := circleLabel_edge (L := HigherLabel P E) (fun i => ((x.wall i).1, x.sign i))
    (fun j => x.region (Fin.ofNat _ (j + 1))) (i := 0) (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at he
  obtain ⟨⟨hl, ho⟩, -⟩ := FurtherTheory.DefectFold.joinSphere_line (L := HigherLabel P E) x
    (loopCircle x) hv he
  obtain ⟨-, hp, ho'⟩ := isSuspension_joinSphere (L := HigherLabel P E) (x := ⟨1, x⟩) (c := 1) rfl 1
    (loopCircle x)
  obtain ⟨i, -, hi⟩ := exists_isInward_iff_of_line h hp (by decide) (Finset.pair_comm 1 2 ▸ hl)
  have h₁ : (loopCircle x).orient {0} = 1 :=
    (isTop_circleSphere_wall _ _ (by omega) ⟨by omega, rfl⟩).trans (hs _)
  rw [hs, ho', IsInward, Finset.pair_comm] at hi
  rw [hi.2 rfl, h₁] at ho
  exact absurd ho (by decide +kernel)

/-- At a point of a line on such a sphere there are all walls of the line. -/
theorem exists_wall_of_line {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : Class.mk S ∈ defectSpheres P E) {x : LineLabel P E} {v : ℕ}
    (hv : S.label {v} = some ⟨1, x⟩) (i : Fin x.size) :
    ∃ s, v ∈ s ∧ S.label s = some ⟨2, (x.wall i).1⟩ := by
  obtain ⟨T, h, hT⟩ := hS
  obtain ⟨z, o, hz, -, ⟨hl, -⟩ | ⟨j, y, ε, K, rfl, hK, -, hε, -, e⟩⟩ :=
    ((equivalence_equivalent.symm (class_mk_eq_mk_iff.1 h)).isModelledAt hT.1 hv rfl)
  · exact absurd (congrArg (fun y : Σ i, HigherLabel P E i => (y.1 : ℕ))
      (Option.some.inj (hz.symm.trans hv))) (by rw [hl]; norm_num)
  · obtain ⟨rfl, hy⟩ : j = 1 ∧ HEq y x := by
      obtain ⟨h, h'⟩ := Sigma.mk.inj_iff.1 (Option.some.inj (hz.symm.trans hv))
      exact ⟨Fin.castSucc_injective _ h, h'⟩
    obtain rfl := eq_of_heq hy
    obtain rfl := hε one_pos
    have hK : Equivalent (circleSphere (L := HigherLabel P E) (fun a => ((y.wall a).1, y.sign a))
      fun j => y.region (Fin.ofNat _ (j + 1))).reverse K := class_mk_eq_mk_iff.1 hK.symm
    obtain ⟨s, hs⟩ := (equivalence_equivalent.symm e).exists_label (exists_label_joinSphere
      (x := ⟨Fin.castSucc 1, y⟩) le_rfl (hK.exists_label ⟨_, (circleLabel_singleton _ _
        (by rw [circleSize]; omega)).trans (congrArg some (circleVertexLabel_wall _ _ i))⟩))
    simp only [link] at hs
    split_ifs at hs
    exact ⟨_, Finset.mem_insert_self _ _, hs⟩

/-- If all points of lines are marked, an edge in a wall is on one piece of wall between marks at
most. -/
theorem isPiece_unique {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : Class.mk S ∈ defectSpheres P E) {marks : Set ℕ}
    (hm : ∀ v x, S.label {v} = some ⟨1, x⟩ → v ∈ marks) {l l' : List ℕ} {u v : ℕ}
    (hl : IsPiece S marks l) (hl' : IsPiece S marks l') (h : [u, v] <:+: l) (h' : [u, v] <:+: l') :
    l = l' := by
  obtain ⟨T, hT, hT'⟩ := hS
  exact eq_of_isPiece (isModelledAt_of_isDefectSphere hT hT') hm hl hl' h h'

end Spheres

section Punctures

variable {R : Finset ι} {S : StratifiedComplex (HigherLabel P E) 1} {τ : Set (ℕ × ℤˣ)} {p v : ℕ}
  {X X' : StrandLabel P E R} {ε : ℤˣ} {ends ends' : List ℕ}

/-- The punctures of the surface `R(S, τ)` are the points of the lines, with their orientations, and
the points that `τ` has on the walls.  No triangle at the point may have edges in two walls, so that
there is room for the tangent vectors. -/
theorem exists_decoration_iff (hS : IsDefectSphere (higherAdjacency P E) (i := 0) S)
    (hR : ∀ r s, S.label s = some ⟨3, r⟩ → r ∈ R)
    (h : ∀ u w, u ≠ w → IsWallEdge S p u → IsWallEdge S p w → {p, u, w} ∉ S.faces) :
    (∃ (X : StrandLabel P E R) (v : ℕ) (ends : List ℕ), IsPuncture S τ p X v ε ends) ↔
      (∃ x, S.label {p} = some ⟨1, x⟩) ∧ S.orient {p} = ε ∨
        (∃ w, S.label {p} = some ⟨2, w⟩) ∧ (p, ε) ∈ τ :=
  exists_isPuncture_iff hS hR τ h ε

/-- A tangent vector that leaves a wall makes every chosen point of the wall into a puncture.  It is
one of the two normals of the wall. -/
theorem existsUnique_isPuncture_wall (hS : IsDefectSphere (higherAdjacency P E) (i := 0) S)
    {w : WallAmong P R} (hp : S.label {p} = some ⟨2, w.1⟩) (hτ : (p, ε) ∈ τ)
    (hv : ∃ c, S.label {p, v} = some ⟨3, c⟩) :
    ∃! s : ℤˣ, ∃ ends, IsPuncture S τ p (.inr (w, s)) v ε ends :=
  let ⟨_, hv⟩ := hv
  existsUnique_isPuncture hS hp hτ hv

/-- At every puncture the tangent vector and the orientation determine the object and the order of
the walls. -/
theorem isPuncture_unique (hS : Class.mk S ∈ defectSpheres P E) (h : IsPuncture S τ p X v ε ends)
    (h' : IsPuncture S τ p X' v ε ends') : X = X' ∧ ends = ends' :=
  let ⟨_, hT, hT'⟩ := hS
  eq_of_isPuncture (isModelledAt_of_isDefectSphere hT hT') h h'

/-- The tangent vector of a line points into its first region. -/
theorem region_of_isPuncture_line (hS : Class.mk S ∈ defectSpheres P E)
    {x : {x : LineLabel P E // loopRegions x.region ⊆ R}}
    (h : IsPuncture S τ p (.inl x) v ε ends) : S.label {p, v} = some ⟨3, x.1.region 0⟩ := by
  obtain ⟨_, hT, hT'⟩ := hS
  obtain ⟨c, hc⟩ := h.exists_region
  exact hc.trans (congrArg (fun r => some (⟨3, r⟩ : Σ i, HigherLabel P E i))
    (region_of_isPuncture (A := []) (isModelledAt_of_isDefectSphere hT hT') h h.isAround hc))

/-- The normal of a wall points from its first region into the second one. -/
theorem region_of_isPuncture_wall (hS : Class.mk S ∈ defectSpheres P E) {w : WallAmong P R}
    {s : ℤˣ} (h : IsPuncture S τ p (.inr (w, s)) v ε ends) :
    S.label {p, v} = some ⟨3, if s = 1 then w.1.target else w.1.source⟩ := by
  obtain ⟨_, hT, hT'⟩ := hS
  obtain ⟨c, hc⟩ := h.exists_region
  refine hc.trans (congrArg (fun r => some (⟨3, r⟩ : Σ i, HigherLabel P E i))
    ((region_of_isPuncture (A := []) (isModelledAt_of_isDefectSphere hT hT') h h.isAround
      hc).trans ?_))
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [strandRegion]

/-- The sign of a point of a line is its orientation, and there is no choice of the line. -/
theorem eq_of_isPuncture_of_line {x : LineLabel P E} (hp : S.label {p} = some ⟨1, x⟩)
    (h : IsPuncture S τ p X v ε ends) : ε = S.orient {p} ∧ ∃ hR, X = .inl ⟨x, hR⟩ := by
  obtain ⟨hR, rfl⟩ := eq_of_isPuncture_line h hp
  exact ⟨h.label_point.2.symm, hR, rfl⟩

/-- If only positive points of walls are chosen, there are no negative punctures on walls. -/
theorem eq_one_of_isPuncture_of_wall {w : WallLabel P} (hp : S.label {p} = some ⟨2, w⟩)
    (hτ : ∀ q ∈ τ, q.2 = 1) (h : IsPuncture S τ p X v ε ends) :
    ε = 1 ∧ ∃ hR s, X = .inr (⟨w, hR⟩, s) := by
  obtain ⟨hR, s, rfl⟩ := eq_of_isPuncture_wall h hp
  exact ⟨hτ _ h.label_point.2, hR, s, rfl⟩

/-- The tangent vector of a puncture does not run in a wall. -/
theorem not_isWallEdge_of_isPuncture (h : IsPuncture S τ p X v ε ends) : ¬ IsWallEdge S p v := by
  rintro ⟨-, w, hw⟩
  obtain ⟨c, hc⟩ := h.exists_region
  exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
    (Option.some.inj (hw.symm.trans hc))) (by norm_num)

/-- There is no puncture inside a region. -/
theorem not_isPuncture_region {r : ι} (hp : S.label {p} = some ⟨3, r⟩) :
    ¬ IsPuncture S τ p X v ε ends :=
  not_isPuncture_of_region hp

/-- On some sphere with its regions a line has points of both signs that are punctures. -/
theorem exists_isPuncture_line (x : LineLabel P E) (ε : ℤˣ) :
    ∃ S, Class.mk S ∈ defectSpheres P E ∧ ∃ p v ends,
      IsPuncture (I := loopRegions x.region) S ∅ p (.inl ⟨x, subset_rfl⟩) v ε ends := by
  let d := lineDrawing x fun _ => x.multimodule
  obtain ⟨b, rfl⟩ : ∃ b : Bool, ε = if b then 1 else -1 := by
    revert ε
    decide
  have h := d.isPuncture b (0 : Fin 1)
  exact ⟨_, d.mem_defectSpheres, _, _, _, h.label_point, h.exists_region, h.isAround, h.label_ends⟩

/-- The positive walls at a strand act on its object from the left. -/
theorem act_left_of_mem_actions {e : WallAction P E X.obj} (he : e ∈ X.actions) (hs : e.2.1 = 1) :
    let A := (e.1.mon E).X
    η[A] ▷ X.obj ≫ e.2.2 = (λ_ X.obj).hom ∧
      μ[A] ▷ X.obj ≫ e.2.2 = (α_ A A X.obj).hom ≫ A ◁ e.2.2 ≫ e.2.2 :=
  (isSignedAction_actions X he).1 hs

/-- The negative ones act from the right. -/
theorem act_right_of_mem_actions {e : WallAction P E X.obj} (he : e ∈ X.actions)
    (hs : e.2.1 = -1) :
    let A := (e.1.mon E).X
    let r : X.obj ⊗ A ⟶ X.obj := (β_ A X.obj).inv ≫ e.2.2
    X.obj ◁ η[A] ≫ r = (ρ_ X.obj).hom ∧
      X.obj ◁ μ[A] ≫ r = (α_ X.obj A A).inv ≫ r ▷ A ≫ r :=
  (isAction_braidedOpposite_iff (e.1.mon E) _).1
    ((congrArg (IsAction (Mon.braidedOpposite (e.1.mon E)))
      (Iso.hom_inv_id_assoc (β_ (e.1.mon E).X X.obj) e.2.2)).mpr
        ((isSignedAction_actions X he).2 hs))

/-- At a line whose regions are those of the surface there is the multimodule of the line. -/
theorem exists_iso_obj_line (x : LineLabel P E) :
    let X : StrandLabel P E _ := .inl ⟨x, subset_rfl⟩
    ∃ e : X.obj ≅ x.obj,
      List.ofFn (fun i => (⟨x.wall i, x.sign i, x.act i⟩ : WallAction P E x.obj)) =
        X.actions.map fun w => ⟨w.1, w.2.1, (w.1.mon E).X ◁ e.inv ≫ w.2.2 ≫ e.hom⟩ := by
  obtain ⟨e, he⟩ := exists_iso_lineMultimodule_self x
  refine ⟨e, ?_⟩
  rw [StrandLabel.actions, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => congrArg
    (fun z => (⟨x.wall i, x.sign i, z⟩ : WallAction P E x.obj))
      ((congrArg (_ ≫ ·) (he i)).trans (whiskerLeft_inv_hom_assoc _ e _)).symm)

/-- In one category an algebra `A` labels a wall, as `A ⊠ 𝟙`.  At a point of this wall there is the
object `A`, and its algebra, which is `A` too, acts by the multiplication: at the positive end from
the left and at the negative one from the right. -/
theorem exists_iso_obj_algebra [∀ i, RightRigidCategory (C i)] {r : ι} (hr : r ∈ R)
    (h : IsRibbon (θ r)) (A : C r) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ r) h.1; IsDeltaSeparableSymmetric A) :
    let F := regionFunctor E R hr
    ∃ a : SurfaceLabel (P r r), a.obj = (P r r).pairing.obj (A, 𝟙_ (C r)) ∧
      let w : WallAmong P R := ⟨⟨r, r, a⟩, hr, hr⟩
      ∃ φ : (w.mon E).X ≅ F.obj A, ∀ s : ℤˣ, ∃ f g : (w.mon E).X ⊗ (w.mon E).X ⟶ (w.mon E).X,
        StrandLabel.actions (.inr (w, s)) = (if s = 1 then [⟨w, -1, g⟩, ⟨w, 1, f⟩]
          else [⟨w, 1, f⟩, ⟨w, -1, g⟩]) ∧
        f ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫ Functor.LaxMonoidal.μ F A A ≫ F.map μ ∧
        g ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫ Functor.LaxMonoidal.μ F A A ≫
          F.map (if s = 1 then (θ r).inv.app A ▷ A ≫ (β_ A A).inv ≫ μ else (β_ A A).hom ≫ μ) :=
  ⟨_, rfl, exists_iso_surface hr h A hA⟩

/-- Between two regions an algebra `A` of the first one labels a wall too.  At a point of this wall
there is the algebra `A` itself, in the product of the regions. -/
theorem exists_iso_mon_algebra [∀ i, RightRigidCategory (C i)] {r r' : ι} (hr : r ∈ R)
    (hr' : r' ∈ R) (h : ∀ i, IsRibbon (θ i)) (A : C r) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ r) (h r).1; IsDeltaSeparableSymmetric A) (s : ℤˣ) :
    ∃ a : SurfaceLabel (P r r'), a.obj = (P r r').pairing.obj (A, 𝟙_ (C r')) ∧
      let w : WallAmong P R := ⟨⟨r, r', a⟩, hr, hr'⟩
      StrandLabel.obj (.inr (w, s)) = (w.mon E).X ∧
        Nonempty (w.mon E ≅ (regionFunctor E R hr).mapMon.obj ⟨A⟩) :=
  ⟨surfaceLeft P (h r) (h r') A hA, rfl, rfl, ⟨pairOneIso _ _ (P r r') _
    (wallFunctorIso P E _ hr hr') (isMonoidal_wallFunctorIso P E _ hr hr') ⟨A⟩⟩⟩

/-- The algebra `X ⊠ Y` of a wall is `X ⊗ Y` at its points, with `X` from the region that the normal
leaves and `Y` from the one that it enters. -/
theorem nonempty_iso_obj_pair {w : WallAmong P R} {X : C w.1.source} {Y : C w.1.target}
    (h : w.1.surface.obj = (P _ _).pairing.obj (X, Y)) (s : ℤˣ) :
    Nonempty (StrandLabel.obj (.inr (w, s)) ≅
      (regionFunctor E R w.2.1).obj X ⊗ (regionFunctor E R w.2.2).obj Y) :=
  ⟨(wallFunctor P E R w.2.1 w.2.2).mapIso (eqToIso h) ≪≫
    (wallFunctorIso P E R w.2.1 w.2.2).app (X, Y)⟩

/-- The algebra of a wall acts on itself by multiplication at the positive end of the wall. -/
theorem eq_mul_of_mem_actions {w : WallAmong P R} {s : ℤˣ}
    {e : WallAction P E (StrandLabel.obj (.inr (w, s)))}
    (he : e ∈ StrandLabel.actions (.inr (w, s))) (hs : e.2.1 = 1) :
    e = ⟨w, 1, μ[(w.mon E).X]⟩ := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · obtain rfl | he := List.mem_cons.1 he
    · exact absurd (show (-1 : ℤˣ) = 1 from hs) (by decide)
    · exact List.mem_singleton.1 he
  · obtain rfl | he := List.mem_cons.1 he
    · rfl
    · obtain rfl := List.mem_singleton.1 he
      exact absurd (show (-1 : ℤˣ) = 1 from hs) (by decide)

/-- At a point of a wall there is the same as at a line in the wall at which nothing happens. -/
theorem exists_iso_obj_line_of_wall (w : WallAmong P R)
    (hR : ∀ i, i ∈ R ↔ i = w.1.source ∨ i = w.1.target) (h : IsRibbon (regionProduct E R).twist)
    (s : ℤˣ) :
    let X : StrandLabel P E R := .inr (w, s)
    ∃ x : {x : LineLabel P E // loopRegions x.region ⊆ R}, x.1.size = 2 ∧
      ∃ e : StrandLabel.obj (.inl x) ≅ X.obj,
        X.actions = (StrandLabel.actions (.inl x)).map fun w =>
          ⟨w.1, w.2.1, (w.1.mon E).X ◁ e.inv ≫ w.2.2 ≫ e.hom⟩ :=
  let ⟨x, hx, e, h₂, he⟩ := exists_line_of_wall w hR h s
  ⟨⟨x, hx⟩, h₂, e, he⟩

end Punctures

section Surfaces

/-- Around a point in a region there is a sphere without punctures. -/
theorem exists_drawing_region (r : ι) :
    ∃ d : SphereDrawing P E, d.regions = {r} ∧ ∀ b, d.marks b = [] :=
  ⟨(bulkDrawing P E r).toSphereDrawing, rfl, fun _ => rfl⟩

/-- Around a point in a wall there is a circle of this wall.  Two points divide it, one of either
sign. -/
theorem exists_drawing_wall (w : WallLabel P) :
    ∃ d : SphereDrawing P E, ∀ b, (d.marks b).length = 1 ∧ ∀ i, ∃ hR,
      d.sphere.label {(d.marks b)[i]} = some ⟨2, w⟩ ∧
      d.strand b i = .inr (⟨w, hR⟩, 1) ∧ (d.around b i).length = 2 :=
  ⟨(wallDrawing E w).toSphereDrawing, fun b => ⟨rfl, fun i : Fin 1 => ⟨(ownWall w).2, by
    obtain rfl := Subsingleton.elim i 0
    cases b
    · exact label_wallSphere_wall E (u := {2}) (by decide +kernel)
    · exact label_wallSphere_wall E (u := {0}) (by decide +kernel), rfl, rfl⟩⟩⟩

/-- The two points may have the same sign too. -/
theorem exists_drawing_cup (w : WallLabel P) (b : Bool) :
    ∃ d : SphereDrawing P E, (d.marks b).length = 2 ∧ d.marks (!b) = [] ∧
      ∀ i, ∃ hR s, d.strand b i = .inr (⟨w, hR⟩, s) :=
  ⟨(cupDrawing E w true b).toSphereDrawing, by cases b <;> rfl, by cases b <;> rfl, fun i =>
    ⟨(ownWall w).2, _, rfl⟩⟩

/-- Around a point on a line the line arrives at a negative puncture and leaves at a positive one,
where its walls are met. -/
theorem exists_drawing_line (x : LineLabel P E) :
    ∃ d : SphereDrawing P E, ∀ b, (d.marks b).length = 1 ∧ ∀ i, ∃ hR,
      d.sphere.label {(d.marks b)[i]} = some ⟨1, x⟩ ∧
      d.sphere.orient {(d.marks b)[i]} = (if b then 1 else -1) ∧
      d.strand b i = .inl ⟨x, hR⟩ ∧ (d.around b i).length = x.size := by
  refine ⟨(lineDrawing x fun _ => x.multimodule).toSphereDrawing,
    fun b => ⟨rfl, fun i : Fin 1 => ?_⟩⟩
  obtain rfl := Subsingleton.elim i 0
  obtain ⟨h₁, h₂⟩ := lineSphere_pole x (fun _ => x.multimodule) b
  exact ⟨subset_rfl, h₁, h₂, rfl, List.length_ofFn⟩

/-- Around a point of any other kind there is such a surface too. -/
theorem exists_drawing {c : Class (HigherLabel P E) 1} (hc : c ∈ defectSpheres P E) :
    ∃ d : SphereDrawing P E, Class.mk d.sphere = c :=
  Supplements.exists_sphereDrawing_of_mem hc

/-- The oriented points `τ` on the walls of a triangulated sphere may be chosen freely, if every
wall has a puncture.  No triangle may have edges in two walls, so that there is room for the tangent
vectors. -/
theorem exists_drawing_points {S : StratifiedComplex (HigherLabel P E) 1}
    (hS : IsDefectSphere (higherAdjacency P E) (i := 0) S)
    (hS' : ∃ (F : BordismB.ExtendedSurface) (T : TriangulationB F.surface.carrier)
      (v : Fin T.numVertices → ℕ), IsRealisation S T v F.surface.orientation 2)
    (h : ∀ p u w, u ≠ w → IsWallEdge S p u → IsWallEdge S p w → {p, u, w} ∉ S.faces)
    {τ : Set (ℕ × ℤˣ)} (hτ : ∀ q ∈ τ, ∃ w, S.label {q.1} = some ⟨2, w⟩)
    (hn : ∀ p, (p, 1) ∈ τ → (p, -1) ∉ τ)
    (hw : ∀ u w, IsWallEdge S u w → ∃ p, Relation.ReflTransGen (IsWallEdge S) u p ∧
      ((∃ x, S.label {p} = some ⟨1, x⟩) ∨ ∃ ε, (p, ε) ∈ τ)) :
    ∃ d : SphereDrawing P E, d.sphere = S ∧ ∀ b p, p ∈ d.marks b ↔
      (∃ x, S.label {p} = some ⟨1, x⟩) ∧ S.orient {p} = (if b then 1 else -1) ∨
        (p, if b then 1 else -1) ∈ τ :=
  Supplements.exists_sphereDrawing hS hS'
    (Set.eq_empty_iff_forall_notMem.2 fun _ h' => h _ _ _ h'.1 h'.2.1 h'.2.2.1 h'.2.2.2) hτ hn hw

/-- Inside a region any objects may be at the negative punctures and any at the positive ones.  The
morphisms between their products are those of the region. -/
theorem exists_drawing_objects [∀ i, RightRigidCategory (C i)] (h : ∀ i, IsRibbon (θ i)) (r : ι)
    {n : Bool → ℕ} (X : ∀ b, Fin (n b) → C r) (hX : ∀ b i, (θ r).hom.app (X b i) = 𝟙 (X b i)) :
    ∃ (d : SphereDrawing P E) (hr : r ∈ d.regions) (hn : ∀ b, (d.marks b).length = n b),
      (∀ s w, d.sphere.label s ≠ some ⟨2, w⟩) ∧
      (∀ b i, Nonempty ((regionFunctor E d.regions hr).obj (X b (i.cast (hn b))) ≅ d.obj b i)) ∧
      Nonempty ((orderedTensor (X false) ⟶ orderedTensor (X true)) ≃ₗ[k]
        (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))) := by
  have hE : IsRibbon (regionProduct E (insideRegions r 0)).twist :=
    isRibbon_regionProduct _ fun _ => h _
  obtain ⟨d, hn, hd, hw, hx⟩ := exists_parallelDrawing P E r
    (x := fun b i => bulkLine P E r (X b i) hE (hX b i)) fun b i => ⟨rfl, fun _ => rfl⟩
  have hr : r ∈ d.regions := hd ▸ mem_insideRegions r 0
  have hX' (b) (i : Fin (d.marks b).length) :
      Nonempty ((regionFunctor E d.regions hr).obj (X b (i.cast (hn b))) ≅ d.obj b i) := by
    obtain ⟨hR, h⟩ := exists_strand_line d.toSphereDrawing b i (hx b i).1
    exact ⟨((regionInclusionIso E hR r (mem_insideRegions r 0)).app _).symm ≪≫
      eqToIso (congrArg StrandLabel.obj h).symm⟩
  exact ⟨d.toSphereDrawing, hr, hn, hw, hX',
    nonempty_linearEquiv_rows hr (hd.trans (insideRegions_eq r 0)) hn X hX'⟩

/-- If a transparent wall frames the lines, there may be objects with any twist. -/
theorem exists_drawing_framed_objects [∀ i, RightRigidCategory (C i)] (h : ∀ i, IsRibbon (θ i))
    (r : ι) {n : Bool → ℕ} (X : ∀ b, Fin (n b) → C r) :
    ∃ (d : SphereDrawing P E) (hr : r ∈ d.regions) (hn : ∀ b, (d.marks b).length = n b),
      (∀ b i, Nonempty ((regionFunctor E d.regions hr).obj (X b (i.cast (hn b))) ≅ d.obj b i)) ∧
      Nonempty ((orderedTensor (X false) ⟶ orderedTensor (X true)) ≃ₗ[k]
        (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))) :=
  AdditionalLemmas.RTDefect.exists_framedDrawing (isRibbon_regionProduct _ fun _ => h _) X

/-- At a puncture on a line there is this line. -/
theorem exists_strand_of_line (d : SphereDrawing P E) (b : Bool) (i : Fin (d.marks b).length)
    {x : LineLabel P E} (hx : d.sphere.label {(d.marks b)[i]} = some ⟨1, x⟩) :
    ∃ hR, d.strand b i = .inl ⟨x, hR⟩ :=
  exists_strand_line d b i hx

/-- At a puncture on a wall there is this wall. -/
theorem exists_strand_of_wall (d : SphereDrawing P E) (b : Bool) (i : Fin (d.marks b).length)
    {w : WallLabel P} (hw : d.sphere.label {(d.marks b)[i]} = some ⟨2, w⟩) :
    ∃ hR s, d.strand b i = .inr (⟨w, hR⟩, s) :=
  exists_strand_wall d b i hw

/-- There are no punctures inside the regions. -/
theorem label_mark_ne_region (d : SphereDrawing P E) {b : Bool} {v : ℕ} (hv : v ∈ d.marks b)
    (r : ι) : d.sphere.label {v} ≠ some ⟨3, r⟩ :=
  d.label_ne_region hv r

/-- The decorated sphere, the punctures and their tangent vectors determine the rest but for the
choice of the surface. -/
theorem eq_of_tangent {d d' : SphereDrawing P E} (h : d.sphere = d'.sphere)
    (hm : d.marks = d'.marks)
    (ht : ∀ b (i : Fin (d.marks b).length) (j : Fin (d'.marks b).length), (i : ℕ) = j →
      d.tangent b i = d'.tangent b j) :
    ∃ R hR, d' = { d with surface := R, isPunctured := hR } := by
  have key (d : SphereDrawing P E) (b) (i : Fin (d.marks b).length) {τ X ends}
      (h : IsPuncture d.sphere τ (d.marks b)[i] X (d.tangent b i) (if b then 1 else -1) ends) :
      d.strand b i = X ∧ d.around b i = ends := strand_eq_of_isPuncture d b i h
  obtain ⟨S, hS, R, hR, m, hn, hl, hw, X, v, e, hp, F, hF⟩ := d
  obtain ⟨S', hS', R', hR', m', hn', hl', hw', X', v', e', hp', F', hF'⟩ := d'
  obtain rfl : S = S' := h
  obtain rfl : m = m' := hm
  obtain rfl : R = R' := Finset.ext fun i => (hR i).trans (hR' i).symm
  obtain rfl : v = v' := funext fun b => funext fun i => ht b i i rfl
  have h (b) (i : Fin (m b).length) : X b i = X' b i ∧ e b i = e' b i :=
    key ⟨S, hS, R, hR, m, hn, hl, hw, X, v, e, hp, F, hF⟩ b i (hp' b i)
  obtain rfl : X = X' := funext fun b => funext fun i => (h b i).1
  obtain rfl : e = e' := funext fun b => funext fun i => (h b i).2
  exact ⟨F', hF', rfl⟩

open scoped Manifold in
/-- The surface with the punctures is the decorated sphere.  Its marked points are the punctures,
with their signs and with the objects of their lines and walls.  The tangent vector at a puncture is
the velocity of the edge to the next vertex. -/
theorem exists_homeomorph_surface (d : SphereDrawing P E) :
    ∃ (φ : d.sphere.Space ≃ₜ d.surface.surface.carrier)
      (e : (Σ b, Fin (d.marks b).length) ≃ d.surface.marks), ∀ q,
      (e q).1.colour = (d.strand q.1 q.2).obj ∧ (e q).1.positive = q.1 ∧
        ∀ c : ℝ → d.sphere.Space, (∀ t ∈ Set.Icc (0 : ℝ) 1,
          (c t).1 = Pi.single (d.marks q.1)[q.2] (1 - t) + Pi.single (d.tangent q.1 q.2) t) →
            φ (c 0) = (e q).1.pt ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ c) (Set.Icc 0 1) 0
              (ContinuousLinearMap.toSpanSingleton ℝ (e q).1.vec) := by
  obtain ⟨T, v, h, e, he⟩ := d.isPunctured.exists_equiv
    (Supplements.injective_getElem d.nodup_marks) fun ⟨b, i⟩ => by
      obtain ⟨-, star, hl, -, hs, -⟩ := (d.isPuncture b i).isAround
      exact ⟨fun h => ((hs _).1 (hl.subset List.mem_cons_self)).1 h.symm,
        ((hs _).1 (hl.subset List.mem_cons_self)).2⟩
  refine ⟨FieldTheoryResults.RTDefect.realise h, e, fun q => ?_⟩
  obtain ⟨h₁, h₂, a, b, ha, hb, f, hf, hab, hd⟩ := he q
  replace ha : v a = (d.marks q.1)[q.2] := ha
  replace hb : v b = d.tangent q.1 q.2 := hb
  refine ⟨h₁, h₂, fun c hc => ?_⟩
  have key (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : FieldTheoryResults.RTDefect.realise h (c t) = f t := by
    obtain ⟨y, hy, hm⟩ := hab t ht
    refine (FieldTheoryResults.RTDefect.realise_eq h (c t) y fun i => ?_).trans hm
    simp only [hy, hc t ht, ← ha, ← hb, Pi.add_apply, Pi.single_apply, h.2.1.eq_iff]
  have h0 := (key 0 (by simp)).trans hf
  exact ⟨h0, hd.congr_mono key (key 0 (by simp)) subset_rfl⟩

/-- With a wall both its regions are on the sphere. -/
theorem regions_of_wall (d : SphereDrawing P E) {w : WallLabel P}
    (hw : ∃ s, d.sphere.label s = some ⟨2, w⟩) : w.source ∈ d.regions ∧ w.target ∈ d.regions :=
  ⟨(d.mem_regions _).2 (exists_region_of_wall d.mem_defectSpheres hw (.inl rfl)),
    (d.mem_regions _).2 (exists_region_of_wall d.mem_defectSpheres hw (.inr rfl))⟩

/-- The points of lines are among the punctures with their orientation. -/
theorem mem_marks_iff (d : SphereDrawing P E) {v : ℕ} {x : LineLabel P E}
    (hv : d.sphere.label {v} = some ⟨1, x⟩) (b : Bool) :
    v ∈ d.marks b ↔ d.sphere.orient {v} = if b then 1 else -1 := by
  have h := d.mem_marks v x hv
  have hn : ¬ (v ∈ d.marks true ∧ v ∈ d.marks false) := fun h =>
    (List.nodup_append.1 d.nodup_marks).2.2 v h.2 v h.1 rfl
  rcases Int.units_eq_one_or (d.sphere.orient {v}) with e | e <;> rw [e] at h ⊢ <;> cases b
  · exact iff_of_false (fun h' => hn ⟨h, h'⟩) (by decide)
  · exact iff_of_true h rfl
  · exact iff_of_true h rfl
  · exact iff_of_false (fun h' => hn ⟨h', h⟩) (by decide)

/-- Every puncture has one sign and is listed once. -/
theorem card_marks (d : SphereDrawing P E) :
    Nat.card {v // ∃ b, v ∈ d.marks b} = (d.marks false).length + (d.marks true).length := by
  rw [← List.length_append, ← List.toFinset_card_of_nodup d.nodup_marks, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun v => by simp [Bool.exists_bool])

/-- Every wall is divided into open intervals between punctures: along an edge in a wall one comes
to a puncture in either direction, without turning back. -/
theorem exists_interval (d : SphereDrawing P E) {u w : ℕ} (h : IsWallEdge d.sphere u w) :
    ∃ l, [u, w] <+: l ∧ ¬ [u, w, u] <+: l ∧ l.tail.Nodup ∧ l.IsChain (IsWallEdge d.sphere) ∧
      ∀ v ∈ l.tail, (∃ b, v ∈ d.marks b) ↔ l.getLast? = some v :=
  FurtherNotions.RTDefect.exists_interval d h

/-- Without punctures there is no line and no wall on the sphere. -/
theorem forall_label_of_marks_eq_nil (d : SphereDrawing P E) (hd : ∀ b, d.marks b = []) :
    (∀ v x, d.sphere.label {v} ≠ some ⟨1, x⟩) ∧
      ∀ u v, u ≠ v → ∀ w, d.sphere.label {u, v} ≠ some ⟨2, w⟩ := by
  refine ⟨fun v x h => absurd (d.mem_marks v x h) (by simp [hd]), fun u v hne w h => ?_⟩
  obtain ⟨p, b, hp, -⟩ := d.exists_mark u v ⟨hne, w, h⟩
  simp [hd] at hp

/-- Then the whole sphere is in one region. -/
theorem exists_regions_of_marks_eq_nil (d : SphereDrawing P E) (hd : ∀ b, d.marks b = []) :
    ∃ r, d.regions = {r} :=
  exists_regions_eq d hd

end Surfaces

end DefectTQFT.RTDefect

end
