import Canon.HigherFusion.Ribbon.Proofs.SectionTurns
import Canon.HigherFusion.Ribbon.Proofs.TransportHom

/-!
# The turn of a gap as a framed path and a transport

The turn of a gap is the path of rotations followed by its framed factor.  So in a pseudosection
on all pictures the path of the turn is the path of the framed factor, which only depends on the
restriction to framed pictures, followed by the transport along the loop of the rotations backwards.

## Main definitions

* `HigherFusion.turnBack`: the loop of rotations of a turn.

## Main results

* `HigherFusion.path_pictureTurning`
-/

universe v u

open scoped Real

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

/-- The path of rotations of the turn at the end of the interval. -/
def turnBack : FramePath 0 :=
  axisPath (angleAlong (OrderHom.const (Fin 1) (1 : Fin 2)))

/-- At the end of the interval the angle is a turn backwards. -/
theorem angleAlong_one {l : ℕ} (s : ExtSimplex l) :
    angleAlong (OrderHom.const (Fin (l + 1)) (1 : Fin 2)) s = -(2 * π) := by
  rw [angleAlong_const]
  simp [turnAngle, ExtSimplex.vertex]

/-- The constant family of it over a point is itself. -/
theorem turnBack_constFamily : turnBack.constFamily 0 = turnBack := by
  rw [FramePath.constFamily, show OrderHom.const (Fin 1) (0 : Fin 1) = OrderHom.id from
    OrderHom.ext _ _ (funext fun t => (Subsingleton.elim _ _))]
  exact FramePath.comap_id _

/-- Its constant families turn backwards. -/
theorem turnBack_constFamily_eq (l : ℕ) :
    turnBack.constFamily l = axisPath (ContinuousMap.const (ExtSimplex l) (-(2 * π))) := by
  rw [FramePath.constFamily, turnBack, comap_axisPath]
  exact congrArg axisPath (ContinuousMap.ext fun s => angleAlong_one _)

variable {X : FramedPictureCell} {e : BoxCell}

/-- Turning forwards and then back does nothing. -/
theorem rotateMap_turnBack_turnShift {d : BoxCellᵒᵖ} (x : (framedSet X).obj d) :
    (rotateMap turnBack (FramedPictureCell.incl.obj X)).app d
        ((framedInclusion X).app d ((turnShift X).app d x)) =
      (framedInclusion X).app d x := by
  refine ULift.ext _ _ (congrArg Quiver.Hom.op ?_)
  change FramePath.picture (J := d.unop.cell) (turnBack.constFamily d.unop.cell.dim) ≫
    FramePath.picture (J := d.unop.cell) _ ≫ FramedPictureCell.incl.map x.down.unop = _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
  refine (FramePath.picture_comp (J := d.unop.cell) _ _).trans ?_
  refine Eq.trans ?_ ((congrArg FramePath.picture axisPath_zero).trans FramePath.picture_one)
  refine congrArg (FramePath.picture (J := d.unop.cell)) ?_
  rw [turnBack_constFamily_eq, axisPath_mul]
  refine congrArg axisPath (ContinuousMap.ext fun s => ?_)
  simp

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}}
  (φ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (indexed M))

/-- The factorisation, followed by a framed picture. -/
theorem picture_comp_gapTurnFactor_comp {J K : BoxCell} {w : J ⟶ K}
    (τ : Fin (J.cell.dim + 1) →o Fin 2) (hw : KeepsGap w) {N : FramedPictureCell}
    (g : BoxCell.toFramed.obj K ⟶ N) :
    FramePath.picture (J := J.cell) (axisPath (angleAlong τ)) ≫
        FramedPictureCell.incl.map (gapTurnFactor w τ hw ≫ g) =
      gapTurn w τ hw ≫ FramedPictureCell.incl.map g :=
  (congrArg (CategoryStruct.comp (FramePath.picture (J := J.cell) (axisPath (angleAlong τ))))
    (FramedPictureCell.incl.map_comp (gapTurnFactor w τ hw) g)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (fun q => q ≫ FramedPictureCell.incl.map g) (picture_comp_gapTurnFactor τ hw)))

/-- The spread factor after its rotations is the spread turn. -/
theorem rotate_spread_framedTurning (he : HasOneGap e) (a : FramedElement e X) {n : ℕ}
    (ρ : Fin (n + 1) →o Fin (a.dim + 1)) (τ : Fin (n + 1) →o Fin 2) :
    ((framedTurning X).spread he a ρ τ).forgetFrame.rotate (axisPath (angleAlong τ)) =
      (pictureTurning (FramedPictureCell.incl.obj X)).spread he a.forgetFrame ρ τ := by
  let w : e.param (a.param.comp ρ) ⟶ e.param a.param :=
    paramOp a.param (a.param.comp ρ) ρ rfl
  have hw : KeepsGap w := he.keepsGap_paramOp rfl
  have h := picture_comp_gapTurnFactor_comp τ hw a.element.down.unop
  show (ParamElement.ofPicture n (a.param.comp ρ)
      (FramePath.picture (J := (e.param (a.param.comp ρ)).cell) (axisPath (angleAlong τ)) ≫
        FramedPictureCell.incl.map (gapTurnFactor w τ hw ≫ a.element.down.unop)) :
        ParamPicture e (FramedPictureCell.incl.obj X)) =
    ParamElement.ofPicture n (a.param.comp ρ)
      (gapTurn w τ hw ≫ FramedPictureCell.incl.map a.element.down.unop)
  exact congrArg (ParamElement.ofPicture n (a.param.comp ρ)) h

/-- **The path of a turn is the path of its framed factor and then the transport back along the
rotations.** -/
theorem path_pictureTurning (he : HasOneGap e) (i : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    Conjugate ((pictureTurning (FramedPictureCell.incl.obj X)).path φ he i
        ((framedInclusion X).app _ x)).hom
      (((framedTurning X).path ((framedShift X).obj φ) he i x).hom ≫
        PseudoSection.Hom.app (φ.transportHom turnBack)
          (d := op (e.param (OrderHom.const (Fin 1) i)))
          ((framedInclusion X).app _ ((turnShift X).app _ x))) := by
  let T := framedTurning X
  let a : FramedElement e X := GapTurning.point i x
  let F : FramedElement e X := T.turn he i x
  let H : FramePath F.forgetFrame.dim := axisPath (angleAlong OrderHom.id)
  have hr : F.forgetFrame.rotate H =
      (pictureTurning (FramedPictureCell.incl.obj X)).turn he i ((framedInclusion X).app _ x) :=
    rotate_spread_framedTurning he a _ _
  have h0 : H.comap (OrderHom.const (Fin 1) (0 : Fin 2)) = 1 := by
    refine ((comap_axisPath _ _).trans (congrArg axisPath (ContinuousMap.ext fun s => ?_))).trans
      axisPath_zero
    change angleAlong OrderHom.id (ExtSimplex.map (OrderHom.const (Fin 1) (0 : Fin 2)) s) = 0
    rw [← angleAlong_comp]
    exact (angleAlong_const (0 : Fin 2) s).trans (by simp [turnAngle, ExtSimplex.vertex])
  have h1 : H.comap (OrderHom.const (Fin 1) (1 : Fin 2)) = turnBack.constFamily 0 := by
    rw [turnBack_constFamily]
    refine (comap_axisPath _ _).trans (congrArg axisPath (ContinuousMap.ext fun s => ?_))
    exact (angleAlong_comp _ _ s).symm
  let p₀ : ParamPicture e (FramedPictureCell.incl.obj X) := F.forgetFrame.vertex (0 : Fin 2)
  have t0a : Conjugate (φ.transport p₀ 1 (0 : Fin 1)).hom
      (φ.transport F.forgetFrame H (0 : Fin 2)).hom :=
    φ.transport_vertex F.forgetFrame H (0 : Fin 2) h0
  have t0b : Conjugate (φ.transport p₀ 1 (0 : Fin 1)).hom
      (𝟙 (φ.read.obj (p₀.vertex (0 : Fin 1)))) :=
    φ.transport_one p₀ (0 : Fin 1)
  have hp : p₀.vertex (0 : Fin 1) = p₀ :=
    ParamElement.vertex_map (F.forgetFrame.vertexHom (0 : Fin 2)) (0 : Fin 1)
  have t0 : Conjugate (φ.transport F.forgetFrame H (0 : Fin 2)).hom (𝟙 (φ.read.obj p₀)) :=
    (t0a.symm.trans t0b).trans (Conjugate.id (congrArg φ.read.obj hp))
  have v1 : F.forgetFrame.vertex (1 : Fin 2) =
      ⟨0, OrderHom.const (Fin 1) i, (framedInclusion X).app _ ((turnShift X).app _ x)⟩ :=
    (ParamElement.mapAlong_vertex (framedInclusion X) F (1 : Fin 2)).trans
      (congrArg (ParamElement.mapAlong (framedInclusion X)) (T.turn_vertex_one he i x))
  have hv : ∀ (b c : ParamPicture e (FramedPictureCell.incl.obj X)) (_ : b = c)
      (r : FramePath b.dim) (r' : FramePath c.dim) (_ : r ≍ r') (p : Fin (b.dim + 1))
      (p' : Fin (c.dim + 1)) (_ : p ≍ p'),
      Conjugate (φ.transport b r p).hom (φ.transport c r' p').hom := by
    rintro b _ rfl r r' h p p' hp
    obtain rfl := eq_of_heq h
    obtain rfl := eq_of_heq hp
    exact Conjugate.refl _
  have t1 : Conjugate (φ.transport F.forgetFrame H (1 : Fin 2)).hom
      (PseudoSection.Hom.app (φ.transportHom turnBack)
        (d := op (e.param (OrderHom.const (Fin 1) i)))
        ((framedInclusion X).app _ ((turnShift X).app _ x))) :=
    ((φ.transport_vertex F.forgetFrame H (1 : Fin 2) h1).symm.trans
      (hv _ _ v1 _ _ HEq.rfl (0 : Fin 1) (0 : Fin 1) HEq.rfl)).trans
        (φ.transportHom_app turnBack i _).symm
  have hk : Conjugate (φ.edge F.forgetFrame (0 : Fin 2) (1 : Fin 2)).hom
      ((framedTurning X).path ((framedShift X).obj φ) he i x).hom :=
    ((φ.edge_precomp (framedInclusion X) F (0 : Fin 2) (1 : Fin 2)).symm).trans
      (T.path_conjugate_edge _ he i x).symm
  refine ((pictureTurning _).path_conjugate_edge φ he i _).trans
    ((φ.edge_conjugate_congr hr.symm rfl rfl).trans ?_)
  exact ((t0.id_comp _).symm.trans
    (Conjugate.of_eq (φ.edge_rotate F.forgetFrame H (0 : Fin 2) (1 : Fin 2)))).trans
      (hk.comp t1)

end HigherFusion

end
