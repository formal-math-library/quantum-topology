import Canon.HigherCat.LoopAction
import Canon.HigherFusion.Ribbon.BraidedTruncation
import Canon.HigherFusion.Ribbon.Category
import Canon.HigherFusion.Ribbon.FullTurn
import Canon.Lemmas.HigherFusion.Ribbon.CoherentEdge

/-!
# The truncation of a ribbon (∞,1)-category

The truncation `τ≤1` of a ribbon (∞,1)-category `C` is the homotopy category of the levels
`(1, 1, •)` of its underlying delooping, with the braided monoidal structure induced by the two
products and the twist induced by the rotations: the full turn of the cell of one point is a
picture over the interval of parameters that is the identity at both ends, so it sends a value on
the cell to a loop, and the class of that loop is the twist.

The loop is read through the comparison of `C` with its delooping: the two ends of the interval
are operators of cells, and the comparison gives for each a path between the value and the value
over the interval.  The twist is the second path after the inverse of the first.

## Main definitions

* `HigherFusion.fullTurnPicture`: the full turn as a picture.
* `HigherFusion.RotatedPictureExtension.objectClass C a`: the class in the truncation of a value of
  `C` on the cell of one point.
* `HigherFusion.RotatedPictureExtension.FullTurnTwistComparisons C θ`: the comparisons that exhibit
  a braided monoidal structure as induced by `C` and `θ` as the loop of the full turn.
-/

open scoped Matrix Real

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- The rotation matrix of space about the last axis by an angle. -/
def axisMatrix (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos α, -Real.sin α, 0; Real.sin α, Real.cos α, 0; 0, 0, 1]

/-- The rotation of space about the last axis by an angle. -/
def axisRotation (α : ℝ) : Matrix.rotationGroup 3 :=
  ⟨⟨axisMatrix α, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq α]⟩, by
    change (axisMatrix α).det = 1
    rw [Matrix.det_fin_three]
    simp [axisMatrix]
    nlinarith [Real.sin_sq_add_cos_sq α]⟩

/-- The rotations of the full turn over the interval of parameters. -/
def turnRotations : C(ExtSimplex 1, Matrix.rotationGroup 3) :=
  ⟨fun s => axisRotation (turnAngle s), by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_matrix fun i j => ?_
    have := continuous_turnAngle
    fin_cases i <;> fin_cases j <;> simp [axisMatrix] <;> fun_prop⟩

/-- The derivative of the turn, moved in a straight line to the rotation. -/
def turnFrame (x : Fin 3 → ℝ) (α t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - t) • turnMatrix x α + t • axisMatrix α

/-- Along the straight line the determinant stays positive on the square. -/
theorem det_turnFrame_pos {x : Fin 3 → ℝ} (h0 : x 0 ∈ Set.Ioo (-1 : ℝ) 1)
    (h1 : x 1 ∈ Set.Ioo (-1 : ℝ) 1) (α : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < (turnFrame x α t).det := by
  set p0 := planeToSquareDeriv (turnedPlane x α 0)
  set p1 := planeToSquareDeriv (turnedPlane x α 1)
  set q0 := squareToPlaneDeriv (x 0)
  set q1 := squareToPlaneDeriv (x 1)
  have e : (turnFrame x α t).det =
      ((1 - t) * (p0 * q0) + t) * ((1 - t) * (p1 * q1) + t) * Real.cos α ^ 2 +
      ((1 - t) * (p0 * q1) + t) * ((1 - t) * (p1 * q0) + t) * Real.sin α ^ 2 := by
    rw [Matrix.det_fin_three]
    simp [turnFrame, turnMatrix, axisMatrix, p0, p1, q0, q1]
    ring
  have hp : ∀ a : ℝ, 0 < a → 0 < (1 - t) * a + t := fun a ha => by
    rcases ht.1.lt_or_eq with h | h
    · have : 0 ≤ (1 - t) * a := mul_nonneg (by linarith [ht.2]) ha.le
      linarith
    · subst h
      simpa using ha
  have hp0 : 0 < p0 := planeToSquareDeriv_pos _
  have hp1 : 0 < p1 := planeToSquareDeriv_pos _
  have hq0 : 0 < q0 := squareToPlaneDeriv_pos h0
  have hq1 : 0 < q1 := squareToPlaneDeriv_pos h1
  rw [e]
  have A := mul_pos (hp _ (mul_pos hp0 hq0)) (hp _ (mul_pos hp1 hq1))
  have B := mul_pos (hp _ (mul_pos hp0 hq1)) (hp _ (mul_pos hp1 hq0))
  have hc := sq_nonneg (Real.cos α)
  have hs := sq_nonneg (Real.sin α)
  rcases hc.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos A h) (mul_nonneg B.le hs)
  · have : Real.sin α ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq α]
    rw [← h, this]
    linarith

/-- The framing of the full turn: on the strand region the straight lines from the derivatives
to the rotations. -/
def turnFraming : SpacePoint 1 → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  Set.indicator (α := SpacePoint 1) (squareCell 1).tubeSpace
    fun (x : SpacePoint 1) (t : unitInterval) => turnFrame x.1 (turnAngle x.2) (t : ℝ)

/-- On the strand region the framing is the straight line. -/
theorem turnFraming_of_mem {x : SpacePoint 1} (hx : x ∈ (squareCell 1).tubeSpace)
    (t : unitInterval) : turnFraming x t = turnFrame x.1 (turnAngle x.2) (t : ℝ) :=
  congrFun (Set.indicator_of_mem (α := SpacePoint 1) hx
    (fun (x : SpacePoint 1) (t : unitInterval) => turnFrame x.1 (turnAngle x.2) (t : ℝ))) t

/-- The derivatives of the two changes of coordinate at corresponding points are inverse. -/
theorem planeToSquareDeriv_mul {u : ℝ} (h : u ∈ Set.Ioo (-1 : ℝ) 1) :
    planeToSquareDeriv (squareToPlane u) * squareToPlaneDeriv u = 1 := by
  have hc := cos_pos_of_mem_square h
  unfold planeToSquareDeriv squareToPlaneDeriv squareToPlane
  rw [← Real.inv_one_add_tan_sq hc.ne']
  field_simp

/-- The straight lines are a framing of the full turn for the rotations by the angle of the
turn. -/
theorem isFraming_turnFraming : IsFraming fullTurn turnRotations turnFraming := by
  dsimp only [IsFraming]
  refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t _ => ?_, fun x hx => ?_⟩
  · exact congrFun (Set.indicator_of_notMem (α := SpacePoint 1) hx _) t
  · refine ContinuousOn.congr (f := fun p : SpacePoint 1 × unitInterval =>
      turnFrame p.1.1 (turnAngle p.1.2) (p.2 : ℝ)) ?_
      fun p hp => turnFraming_of_mem hp.1 p.2
    intro p hp
    obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 hp.1
    have hS : ∀ i : Fin 3, p.1.1 i ∈ Set.Ioo (-1 : ℝ) 1 →
        ContinuousAt (fun q : SpacePoint 1 × unitInterval => squareToPlane (q.1.1 i)) p ∧
          ContinuousAt
            (fun q : SpacePoint 1 × unitInterval => squareToPlaneDeriv (q.1.1 i)) p := by
      intro i hi
      have hl : ContinuousAt (fun q : SpacePoint 1 × unitInterval => π / 2 * q.1.1 i) p := by
        fun_prop
      refine ⟨(Real.continuousAt_tan.2 (cos_pos_of_mem_square hi).ne').comp_of_eq hl rfl, ?_⟩
      exact continuousAt_const.mul (continuousAt_const.div
        ((Real.continuous_cos.continuousAt.comp hl).pow 2)
        (pow_ne_zero 2 (cos_pos_of_mem_square hi).ne'))
    have hα : ContinuousAt (fun q : SpacePoint 1 × unitInterval => turnAngle q.1.2) p :=
      (continuous_turnAngle.comp' (continuous_snd.comp' continuous_fst)).continuousAt
    have hD : ∀ {g : SpacePoint 1 × unitInterval → ℝ}, ContinuousAt g p →
        ContinuousAt (fun q => planeToSquareDeriv (g q)) p := fun hg =>
      continuousAt_const.mul (continuousAt_const.div
        (continuousAt_const.add (hg.pow 2)) (by positivity))
    obtain ⟨a0, b0⟩ := hS 0 h0
    obtain ⟨a1, b1⟩ := hS 1 h1
    have c0 : ContinuousAt (fun q : SpacePoint 1 × unitInterval =>
        planeToSquareDeriv (turnedPlane q.1.1 (turnAngle q.1.2) 0)) p := by
      refine hD ?_
      simp only [turnedPlane, Matrix.cons_val_zero]
      fun_prop
    have c1 : ContinuousAt (fun q : SpacePoint 1 × unitInterval =>
        planeToSquareDeriv (turnedPlane q.1.1 (turnAngle q.1.2) 1)) p := by
      refine hD ?_
      simp only [turnedPlane, Matrix.cons_val_one, Matrix.cons_val_zero]
      fun_prop
    refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_)
    fin_cases i <;> fin_cases j <;> simp [turnFrame, turnMatrix, axisMatrix] <;> fun_prop
  · refine (turnFraming_of_mem hx _).trans ?_
    change turnFrame x.1 (turnAngle x.2) ((0 : unitInterval) : ℝ) = spaceJacobian fullTurnMap x
    rw [spaceJacobian_fullTurnMap hx]
    simp [turnFrame]
  · refine lt_of_lt_of_eq ?_ (congrArg Matrix.det (turnFraming_of_mem hx t)).symm
    obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 hx
    exact det_turnFrame_pos h0 h1 _ t.2
  · refine (turnFraming_of_mem hx _).trans ?_
    change turnFrame x.1 (turnAngle x.2) ((1 : unitInterval) : ℝ) = axisMatrix (turnAngle x.2)
    simp [turnFrame]

/-- The full turn as a picture: the tube of one full turn, the rotations by the angle of the
turn and, as framing, the straight line from the derivative to the rotation.  It is a loop of
rotations about the last axis, acting on the cell of one point: the source of the twist.  Every loop
of rotations at the identity is homotopic to the constant loop or to the loop of these rotations
(`FurtherNotions.exists_generatingLoop_fullTurnPicture`).

See more: lurie-classification-tft-cobordism-hypothesis p.110
Convention: the loop that induces the twist: the generating loop of the SO(3) whose fixed points are ribbon categories, about the morphism direction, as a picture over the interval of parameters with identity pictures at both ends; preimages turn counterclockwise seen against that direction. -/
def fullTurnPicture : PictureCell.mk (squareCell 1) ⟶ PictureCell.mk (squareCell 0) :=
  ⟨(fullTurn, turnRotations, turnFraming), isFraming_turnFraming⟩

/-- The cell of one point over a simplex, as an object of the category of cells and operators. -/
abbrev squareBox (l : ℕ) : BoxCell :=
  squareCell l

/-- The operator that puts the cell of one point at a vertex of the interval of parameters. -/
def squareVertexOperator (v : Fin 2) : squareBox 0 ⟶ squareBox 1 :=
  ⟨(OrderHom.const (Fin 1) v, fun _ => OrderHom.id), fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩

/-- At both ends the picture of the full turn is the identity picture. -/
theorem squareVertex_comp_fullTurnPicture (v : Fin 2) :
    BoxCell.toPicture.map (squareVertexOperator v) ≫ fullTurnPicture = 𝟙 _ := by
  have ht : (BoxCell.toPicture.map (squareVertexOperator v) ≫ fullTurnPicture).tube =
      𝟙 (squareCell 0) := squareVertexMap_comp_fullTurn v
  have hs : ∀ s : ExtSimplex 0,
      ExtSimplex.map (OrderHom.const (Fin 1) v) s = ExtSimplex.vertex v := fun s => by
    rw [extSimplex_zero_subsingleton s (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
    rfl
  obtain ⟨hc, hn⟩ := turnAngle_vertex v
  have hR : axisMatrix (turnAngle (ExtSimplex.vertex v)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisMatrix, hc, hn]
  refine Picture.ext ht (ContinuousMap.ext fun s => ?_) (funext fun x => funext fun t => ?_)
  · change turnRotations (ExtSimplex.map (OrderHom.const (Fin 1) v) s) * 1 = 1
    exact (mul_one _).trans ((congrArg turnRotations (hs s)).trans (Subtype.ext (Subtype.ext hR)))
  · by_cases hx : x ∈ (squareCell 0).tubeSpace
    · have hm : x ∈ (BoxCell.toPicture.map (squareVertexOperator v) ≫ fullTurnPicture).tube.U := by
        rw [ht]
        exact (TubeMap.id_U (squareCell 0)).symm ▸ hx
      refine (Picture.compFrame_of_mem _ _ hm t).trans ?_
      refine Eq.trans ?_ (congrFun (Set.indicator_of_mem hx
        (1 : SpacePoint 0 → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)) t).symm
      have hy : (CellOperator.tube (squareVertexOperator v)).toTarget x =
          ((x.1, ExtSimplex.vertex v) : SpacePoint 1) :=
        Prod.ext (Set.indicator_of_mem hm.1 Prod.fst) (hs x.2)
      change turnFraming ((CellOperator.tube (squareVertexOperator v)).toTarget x) t *
        (CellOperator.tube (squareVertexOperator v)).U.indicator
          (1 : SpacePoint 0 → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) x t = 1
      refine (congrArg₂ (· * ·) ((congrFun (congrArg turnFraming hy) t).trans
        (turnFraming_of_mem (hy ▸ hm.2) t)) (congrFun (Set.indicator_of_mem hm.1 _) t)).trans ?_
      obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 hx
      have hT : turnMatrix x.1 (turnAngle (ExtSimplex.vertex v)) = 1 := by
        have e0 : planeToSquareDeriv (squareToPlane (x.1 0)) * squareToPlaneDeriv (x.1 0) = 1 :=
          planeToSquareDeriv_mul h0
        have e1 : planeToSquareDeriv (squareToPlane (x.1 1)) * squareToPlaneDeriv (x.1 1) = 1 :=
          planeToSquareDeriv_mul h1
        ext i j
        fin_cases i <;> fin_cases j <;> simp [turnMatrix, turnedPlane, hc, hn, e0, e1]
      simp [turnFrame, hT, hR, ← add_smul]
      rfl
    · exact ((BoxCell.toPicture.map (squareVertexOperator v) ≫ fullTurnPicture).frame_eq_zero x
        (fun h => hx ((TubeMap.id_U (squareCell 0)).le ((congrArg TubeMap.U ht).le h))) t).trans
        (congrFun (Set.indicator_of_notMem hx
          (1 : SpacePoint 0 → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)) t).symm

namespace RotatedPictureExtension

variable (C : RotatedPictureExtension)

/-- The simplicial space whose homotopy category is the truncation. -/
abbrev truncationSpace : NUpleSimplicialSpace.{0} (0 + 1) :=
  (firstDirection C.Y ⦋1⦌).obj (op ⦋1⦌)

/-- The multi-index of the cell of one point is that of the objects of the truncation. -/
theorem toIndex_squareBox :
    BoxCell.toIndex.obj (squareBox 0) = (consFunctor 2).obj
      (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) :=
  funext fun i => by fin_cases i <;> rfl

/-- The values of the delooping at the cell of one point, as the space of objects of the
truncation. -/
def squareObjects : C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0))) ⟶
    C.truncationSpace.obj (op (zeroIndex 1)) :=
  C.Y.map (eqToHom toIndex_squareBox.symm).op

/-- The comparison of `C`, as a family. -/
abbrev comparisonFamily :=
  C.comparison.1

/-- The class in the homotopy category `τ≤1` of an object of `C`, given as a value on the cell of
one point: its image under the comparison with the delooping. In a complete ribbon category this map
makes the components of the space of objects the isomorphism classes of the truncation:
`HigherFusion.RotatedPictureExtension.IsFixedPoint.exists_objectClasses_equiv`.

See more: lurie-classification-tft-cobordism-hypothesis p.110
Convention: only the map on objects from the space of objects to the homotopy category; that category itself, the truncation, is BraidedTruncation. -/
def objectClass (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    BraidedTruncation C.Y :=
  hoCat.mk ((C.squareObjects).app (op ⦋0⦌) (C.comparisonFamily.pointAt (op (squareBox 0)) a))

/-- The operators at the two ends do nothing to the values of the delooping. -/
theorem toIndex_map_squareVertexOperator (v : Fin 2) :
    BoxCell.toIndex.map (squareVertexOperator v) = 𝟙 (BoxCell.toIndex.obj (squareBox 0)) :=
  rfl

/-- The value of the delooping over the interval of parameters, at the value of the full turn at
`a`. -/
def turnedPoint (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    C.truncationSpace.Obj :=
  (C.squareObjects).app (op ⦋0⦌) (C.comparisonFamily.pointAt (op (squareBox 1))
    ((C.G.map fullTurnPicture.op).app (op ⦋0⦌) a))

/-- The value at an end of the interval, as a path of objects of the truncation from the value
over the interval to the value at the cell. -/
def endPath (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) (v : Fin 2) :
    Δ[1] ⟶ C.truncationSpace.zeroSlice _⦋0⦌ :=
  C.comparisonFamily.edgeAt (squareVertexOperator v).op
      ((C.G.map fullTurnPicture.op).app (op ⦋0⦌) a) ≫
    C.squareObjects ≫
      C.truncationSpace.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op

/-- The path starts at the value over the interval. -/
theorem intervalVertex_zero_endPath (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌)
    (v : Fin 2) :
    intervalVertex 0 ≫ C.endPath a v =
      SSet.const (C.truncationSpace.objZero (C.turnedPoint a)) := by
  rw [endPath, ← Category.assoc]
  refine (congrArg (· ≫ _) (C.comparison.2.intervalVertex_zero_edgeAt
    (squareVertexOperator v).op ((C.G.map fullTurnPicture.op).app (op ⦋0⦌) a))).trans ?_
  rw [SSet.const_comp]
  refine congrArg SSet.const (congrArg ((C.squareObjects ≫ _).app (op ⦋0⦌)) ?_)
  exact congrArg (fun g : C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0))) ⟶
      C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0))) => g.app (op ⦋0⦌)
        (C.comparisonFamily.pointAt (op (squareBox 1))
          ((C.G.map fullTurnPicture.op).app (op ⦋0⦌) a)))
    (C.Y.map_id (op (BoxCell.toIndex.obj (squareBox 0))))

/-- The path ends at the value at the cell. -/
theorem intervalVertex_one_endPath (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌)
    (v : Fin 2) :
    intervalVertex 1 ≫ C.endPath a v = SSet.const (C.truncationSpace.objZero
      ((C.squareObjects).app (op ⦋0⦌) (C.comparisonFamily.pointAt (op (squareBox 0)) a))) := by
  rw [endPath, ← Category.assoc]
  refine (congrArg (· ≫ _) (C.comparison.2.intervalVertex_one_edgeAt
    (squareVertexOperator v).op ((C.G.map fullTurnPicture.op).app (op ⦋0⦌) a))).trans ?_
  rw [SSet.const_comp]
  refine congrArg SSet.const (congrArg ((C.squareObjects ≫ _).app (op ⦋0⦌))
    (congrArg (C.comparisonFamily.pointAt (op (squareBox 0))) ?_))
  refine (congrArg (fun g : C.G.obj (op (PictureCell.mk (squareCell 0))) ⟶
      C.G.obj (op (PictureCell.mk (squareCell 0))) => g.app (op ⦋0⦌) a)
    ((C.G.map_comp fullTurnPicture.op (BoxCell.toPicture.map (squareVertexOperator v)).op).symm.trans
      ((congrArg (fun g => C.G.map g.op) (squareVertex_comp_fullTurnPicture v)).trans
        (C.G.map_id _))))

/-- The morphism of the truncation given by the path at an end of the interval. -/
def endHom (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) (v : Fin 2) :
    (hoCat.mk (C.turnedPoint a) : BraidedTruncation C.Y) ⟶ C.objectClass a :=
  hoCat.homOfPath (C.endPath a v) (C.intervalVertex_zero_endPath a v)
    (C.intervalVertex_one_endPath a v)

/-- The comparisons that exhibit a braided monoidal structure on the truncation `τ≤1` as the one
induced by the delooping `C.Y` and an automorphism `θ` of the identity functor as the loop of the
full turn: at each value on the cell of one point the rotations of the full turn send the value to
a value over the interval, and the path from this to the value at the end `0`, followed by `θ`, is
the path to the value at the end `1`.  When the delooping is 2-monoidal there is such a structure
with a twist (`HigherFusion.RotatedPictureExtension.exists_twist`), and both are unique:
`HigherFusion.RotatedPictureExtension.FullTurnTwistComparisons.nonempty_braided_and_eq`.  For a
ribbon (∞,1)-category the twist is a ribbon structure in the usual sense:
`HigherFusion.RibbonCategory.isRibbon_of_fullTurn`.  For the delooping that an ordinary ribbon
category has it is the given twist: `HigherFusion.exists_fullTurnTwistComparisons_sectionRibbon`.

See more: lurie-classification-tft-cobordism-hypothesis p.110
Convention: says which structure and θ are induced, up to isomorphism; that θ is then balanced and self-dual is a theorem (stated with the result), no field; the loop is about the morphism direction, preimages turning counterclockwise seen against it; values at one point reach all objects. -/
structure FullTurnTwistComparisons [MonoidalCategory (BraidedTruncation C.Y)]
    [BraidedCategory (BraidedTruncation C.Y)]
    (θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)) where
  /-- The braided monoidal structure is that of the delooping. -/
  braided : BraidedTruncationComparisons C.Y
  /-- The twist is the loop of the full turn. -/
  twist_eq : ∀ a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌,
    C.endHom a 0 ≫ θ.hom.app (C.objectClass a) = C.endHom a 1

end RotatedPictureExtension

end HigherFusion

end
