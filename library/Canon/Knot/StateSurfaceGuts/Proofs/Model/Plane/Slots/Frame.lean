/-
The boxes of a box system numbered by the slots of a code.
-/
import Canon.Knot.StateSurface.Proofs.FibreWhite
import Canon.Knot.StateSurface.Proofs.Injective.DiscCircles
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Slots.Remap
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Walls.Cans
import Canon.Lemmas.SkeinStructure.Guts.StripFigure

/-!
# The slots of a code in the boxes

A drawing of the surface of cans whose boxes are those of the system up to half turns places each
slot of the code in a box: a mark in the quadrant on its left and the end of its axis.  The slot
that faces a band has its mark over the end of the strip on one side, the other slot beyond a
state curve.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.SlotFrame`: such a drawing.
* `SkeinStructure.StateSurface.BoxSystem.SlotFrame.mark`,
  `SkeinStructure.StateSurface.BoxSystem.SlotFrame.axisEnd`: the two points of a slot.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.nonempty_slotFrame`
-/

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.StripFigure

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {P : Diagram.PD} {o : P.Orientation}

/-- A drawing of the surface of cans in the boxes of the system, up to half turns. -/
structure SlotFrame (S : X.StateDiscs) (o : P.Orientation) where
  /-- A link over the boxes. -/
  link : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n
  isProjectionOf : D.IsProjectionOf link
  /-- Its visits of the code. -/
  visits : (P.toLinkDiagram o).Visits link.toPeriodOne
  /-- The drawing. -/
  drawing : Drawing link (S.canSurface (1 / 4) one_pos) visits
  /-- The crossing of the diagram at a crossing of the code. -/
  crossing : Fin (P.toLinkDiagram o).numCrossings → D.crossings
  /-- Whether the box of a crossing is used as it is. -/
  flip : Fin (P.toLinkDiagram o).numCrossings → Bool
  bijective : Function.Bijective crossing
  box_eq : ∀ c u, drawing.box c u =
    coordPairL (X.box (crossing c) (sign (flip c) * u.1, sign (flip c) * u.2))

/-- The surface of cans has a drawing in the boxes of the system. -/
theorem nonempty_slotFrame (S : X.StateDiscs) (hP : P.Presents o D) :
    Nonempty (SlotFrame S o) := by
  obtain ⟨L, hL, -, hflat, hbox⟩ := X.exists_link (δ := 1 / 4) (by norm_num)
  obtain ⟨hdisj, hflat', hemb, hdd, hheight, hrim, hband⟩ :=
    S.canSurface_spec one_pos (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hL hflat
  obtain ⟨V, d, x, hx, he⟩ := exists_drawing_of_boxes hP hL hbox hdisj hflat' hemb
    (fun j => ⟨S.canHomeo one_pos j, (S.canHomeo one_pos j).isOpenEmbedding, fun w => rfl⟩)
    hdd hheight hrim hband rfl
  choose ε hε he using he
  refine ⟨L, hL, V, d, x, fun c => decide (ε c = 1), hx, fun c u => ?_⟩
  rw [he]
  rcases hε c with h | h <;> norm_num [h, sign]

/-- The ground of a point over a point of the plane. -/
theorem vertProj_lift (q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    vertProj (PlaneDiagram.lift q t) = q :=
  congrArg Prod.fst (liftHomeo.left_inv (q, t))

/-- The curves of the diagram lie in the graph of the triangles of the axes. -/
theorem range_subset_middleGraph (X : BoxSystem D) (i : Fin n) :
    range (D i) ⊆ X.middleGraph fun p => |p| := by
  rintro _ ⟨r, rfl⟩
  by_cases hb : ∃ x, D i r ∈ X.box x '' square
  · obtain ⟨x, u, hu, e⟩ := hb
    have hu1 := abs_le.2 hu.1
    have hu2 := abs_le.2 hu.2
    refine Or.inr (mem_iUnion.2 ⟨x, (u.1 - u.2, u.1 + u.2), ?_, ?_⟩)
    · rcases X.axes_of_mem x (square_subset_wide hu) e.symm with ⟨h0, -⟩ | ⟨h0, -⟩ <;>
        rw [h0] <;>
        simp only [sub_zero, add_zero, zero_sub, zero_add] <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        first
          | exact abs_le.1 (by simpa using hu1)
          | exact abs_le.1 (by simpa using hu2)
          | (simp only [abs_neg]; exact le_abs_self _)
          | (simp only [abs_neg, neg_neg]; exact neg_abs_le _)
    · rw [← e, boxPlane]
      congr 1
      ext <;> simp
  · exact Or.inl (Or.inl ⟨mem_iUnion.2 ⟨i, r, rfl⟩, fun h => hb (mem_iUnion.1 h)⟩)

namespace SlotFrame

variable {S : X.StateDiscs} (F : SlotFrame S o)
  (z : Fin (P.toLinkDiagram o).numCrossings × Fin 4)

/-- The side of the box of the system on which the mark of a slot lies. -/
def onTop : Bool := F.flip z.1 == Drawing.slotEndSide z.2

/-- The point of the system with coordinates turned to the side of a slot. -/
def point (Q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  X.boxPlane (F.crossing z.1) (sign (F.onTop z) * Q.1, sign (F.onTop z) * Q.2)

/-- The mark in the quadrant on the left of a slot. -/
def mark : EuclideanSpace ℝ (Fin 2) :=
  F.point z (if (P.toLinkDiagram o).FacesBand z then (0, 3 / 2) else (3 / 2, 0))

/-- The end of the axis of a slot. -/
def axisEnd : EuclideanSpace ℝ (Fin 2) :=
  F.point z (1, if (P.toLinkDiagram o).FacesBand z then 1 else -1)

/-- A sign turns the diamond into itself. -/
theorem abs_sign_mul (e : Bool) (r : ℝ) : |sign e * r| = |r| := by cases e <;> simp [sign]

/-- The point of a slot in the coordinates of the drawing. -/
theorem box_eq_point (u : ℝ × ℝ) : F.drawing.box z.1 u = coordPairL (F.point z
    (sign (Drawing.slotEndSide z.2) * (u.1 - u.2),
      sign (Drawing.slotEndSide z.2) * (u.1 + u.2))) := by
  rw [F.box_eq, point, boxPlane, onTop]
  congr 2
  cases F.flip z.1 <;> cases Drawing.slotEndSide z.2 <;> ext <;> simp [sign] <;> ring

/-- The mark is the marked corner of the drawing. -/
theorem box_cornerCoord :
    F.drawing.box z.1 (Drawing.cornerCoord z.2) = coordPairL (F.mark z) := by
  rw [F.box_eq_point, mark]
  obtain ⟨c, s⟩ := z
  congr 2
  fin_cases s <;>
    simp [Drawing.cornerCoord, Drawing.slotEndSide, sign,
      Canon.UnorientedDiagram.FacesBand] <;> norm_num

/-- The end of the axis of a slot in the drawing. -/
theorem box_axisEnd : F.drawing.box z.1
    (![(0, -1), (1, 0), (0, 1), (-1, 0)] z.2) = coordPairL (F.axisEnd z) := by
  rw [F.box_eq_point, axisEnd]
  obtain ⟨c, s⟩ := z
  congr 2
  fin_cases s <;>
    simp [Drawing.slotEndSide, sign, Canon.UnorientedDiagram.FacesBand]

/-- The end of the axis of the next slot, seen from a slot. -/
theorem axisEnd_turn : F.axisEnd ((P.toLinkDiagram o).turn z) =
    F.point z (if (P.toLinkDiagram o).FacesBand z then -1 else 1, 1) := by
  obtain ⟨c, s⟩ := z
  simp only [axisEnd, point, onTop, Canon.UnorientedDiagram.turn]
  congr 1
  fin_cases s <;> cases F.flip c <;>
    simp [Drawing.slotEndSide, sign, Canon.UnorientedDiagram.FacesBand]

variable {z}

/-- A turned point lies in the chart. -/
theorem abs_turned {Q : ℝ × ℝ} (hQ : |Q.1| ≤ 2 ∧ |Q.2| ≤ 2) :
    |sign (F.onTop z) * Q.1| ≤ 2 ∧ |sign (F.onTop z) * Q.2| ≤ 2 := by
  simpa only [abs_sign_mul] using hQ

/-- A turned point with `|p| < 1`, or in the square beyond `|p| = 1`, is off the state curves. -/
theorem point_notMem_stateCurves {Q : ℝ × ℝ} (hu : |Q.1| + |Q.2| < 4) (hp : |Q.1| ≠ 1)
    (h : |Q.1| ≤ 1 ∨ |Q.1| + |Q.2| ≤ 2) : F.point z Q ∉ X.stateCurves := fun hs => by
  refine hp ?_
  have := X.abs_eq_one_of_mem_stateCurves (F.crossing z.1) ⟨?_, ?_⟩ hs
    (by simpa only [abs_sign_mul] using h)
  · simpa only [abs_sign_mul] using this
  all_goals
    rw [abs_div, abs_two, div_lt_iff₀ two_pos]
  · refine lt_of_le_of_lt (abs_add_le _ _) ?_
    simp only [abs_sign_mul]
    linarith
  · refine lt_of_le_of_lt (abs_sub _ _) ?_
    simp only [abs_sign_mul]
    linarith

variable (z)

/-- A mark lies off the diamonds. -/
theorem mark_notMem_diamond (x : D.crossings) :
    F.mark z ∉ X.boxPlane x '' diamond := by
  rintro ⟨Q, hQ, e⟩
  obtain ⟨rfl, rfl⟩ := X.eq_of_boxPlane_eq (abs_le_two_of_mem_diamond hQ)
    (F.abs_turned (z := z) (by split_ifs <;> norm_num)) e
  have h1 := abs_le.2 hQ.1
  have h2 := abs_le.2 hQ.2
  simp only [abs_sign_mul] at h1 h2
  split_ifs at h1 h2 <;> norm_num at *

/-- A mark is off the state curves. -/
theorem mark_notMem_stateCurves : F.mark z ∉ X.stateCurves := by
  rw [mark]
  split_ifs <;> refine F.point_notMem_stateCurves ?_ ?_ ?_ <;> norm_num

/-- A mark is off every middle graph. -/
theorem mark_notMem_middleGraph (A : ℝ → ℝ) : F.mark z ∉ X.middleGraph A := by
  rintro (h | h)
  · exact F.mark_notMem_stateCurves z h
  · obtain ⟨x, Q, hQ, e⟩ := mem_iUnion.1 h
    exact F.mark_notMem_diamond z x ⟨Q, hQ.1, e⟩

/-- The shadow and the state curves of the drawing are those of the system. -/
theorem rims_eq :
    (groundPoint '' F.link.carrier \ ⋃ c, F.drawing.box c '' square) ∪
      ⋃ c, F.drawing.box c '' cornerSegments = coordPairL '' X.stateCurves := by
  have hb : ∀ c, ∀ A : Set (ℝ × ℝ),
      (fun u : ℝ × ℝ => (sign (F.flip c) * u.1, sign (F.flip c) * u.2)) '' A = A →
      F.drawing.box c '' A = coordPairL '' (X.box (F.crossing c) '' A) := fun c A h => by
    conv_rhs => rw [← h]
    rw [image_image, image_image]
    exact image_congr fun u _ => F.box_eq c u
  have hs : ∀ c, (fun u : ℝ × ℝ => (sign (F.flip c) * u.1, sign (F.flip c) * u.2)) '' square =
        square ∧ (fun u : ℝ × ℝ => (sign (F.flip c) * u.1, sign (F.flip c) * u.2)) ''
          cornerSegments = cornerSegments := fun c =>
    (image_halfTurn (by cases F.flip c <;> simp [sign])).2
  rw [stateCurves, image_union, image_sdiff coordPairL_injective,
    image_coordPairL_range F.isProjectionOf, image_iUnion, image_iUnion,
    ← F.bijective.2.iUnion_comp, ← F.bijective.2.iUnion_comp]
  simp only [fun c => hb c _ (hs c).1, fun c => hb c _ (hs c).2]

end SlotFrame

end SkeinStructure.StateSurface.BoxSystem

end
