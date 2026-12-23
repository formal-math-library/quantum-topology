import Canon.HigherFusion.Ribbon.Proofs.TurnTransport
import Canon.Lemmas.HigherFusion.Ribbon.TwistedSections

/-!
# The twist clause at framed pictures

The paths of the turns of gaps commute with the transports along paths of frames.  At the cell of
one point this path is the difference of the two ends of the full turn.  As every picture is a
rotation followed by a framed one, a section turns by a natural isomorphism as soon as it does at
the framed pictures, and there this is a condition on the framed path and one transport.

## Main results

* `HigherFusion.path_comp_transportApp`: the paths commute with the transports.
* `HigherFusion.turnsBy_iff_path`: turning by `θ` as an equation for the path of the turn.
* `HigherFusion.turnsBy_iff_framed`: at a framed picture, for the framed path and the transport.
* `HigherFusion.isTwisted_of_framed`: the twist clause holds once it does at framed pictures.
-/

universe v u

open scoped Real

open CategoryTheory MonoidalCategory Opposite HigherBord

noncomputable section

namespace HigherFusion

/-- The loop of rotations of a turn. -/
abbrev turnForward : FramePath 0 :=
  axisPath (ContinuousMap.const (ExtSimplex 0) (2 * π))

section Paths

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X : PictureCell} {e : BoxCell}
  (φ : PseudoSection (pictureSet X) (indexed M))

/-- **The paths of the turns commute with the transports.** -/
theorem path_comp_transportApp (he : HasOneGap e) (η : FramePath 0) (i : Fin (e.cell.dim + 1))
    (x : (pictureSet X).obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    Conjugate (((pictureTurning X).path φ he i x).hom ≫ φ.transportApp η i x)
      (φ.transportApp η i x ≫
        ((pictureTurning X).path φ he i ((rotateMap η X).app _ x)).hom) := by
  let a : ParamPicture e X := GapTurning.point i x
  let ρ : Fin (1 + 1) →o Fin 1 := pairHom (le_refl (0 : Fin 1))
  let ε : Fin (1 + 1) →o Fin 2 := pairHom (show (0 : Fin 2) ≤ 1 by decide)
  let c := a.prism (η.constFamily 0) ρ ε
  have v0 : c.vertex (0 : Fin 2) = a :=
    ((a.prism_vertex _ ρ ε 0).trans (PseudoSection.stagePoint_zero a _ 0)).trans
      (ParamElement.vertex_self x)
  have v1 : c.vertex (1 : Fin 2) = GapTurning.point i ((rotateMap η X).app _ x) :=
    ((a.prism_vertex _ ρ ε 1).trans (PseudoSection.stagePoint_one a _ 0)).trans
      (ParamElement.vertex_self ((rotateMap η X).app _ x))
  have hT : Conjugate (φ.transportApp η i x) (φ.edge c (0 : Fin 2) (1 : Fin 2)).hom :=
    (φ.transportApp_conjugate η i x).trans (φ.transport_conjugate_edge a (η.constFamily 0) 0)
  have key : ∀ (j : Fin (e.cell.dim + 1))
      (y : (pictureSet X).obj (op (e.param (OrderHom.const (Fin 1) j))))
      (z : (pictureSet X).obj (op (e.param (OrderHom.const (Fin 1) i)))),
      (GapTurning.point j y : ParamPicture e X) = GapTurning.point i z →
      Conjugate ((pictureTurning X).path φ he j y).hom ((pictureTurning X).path φ he i z).hom := by
    intro j y z h
    obtain rfl : j = i :=
      congrArg (fun b : ParamPicture e X => b.param (0 : Fin (b.dim + 1))) h
    obtain rfl : y = z := eq_of_heq (congr_arg_heq ParamElement.element h)
    exact Conjugate.refl _
  have h0 : Conjugate
      ((pictureTurning X).path φ he (c.param (0 : Fin 2)) (c.vertex (0 : Fin 2)).element).hom
      ((pictureTurning X).path φ he i x).hom :=
    key _ (c.vertex (0 : Fin 2)).element x v0
  have h1 : Conjugate
      ((pictureTurning X).path φ he (c.param (1 : Fin 2)) (c.vertex (1 : Fin 2)).element).hom
      ((pictureTurning X).path φ he i ((rotateMap η X).app _ x)).hom :=
    key _ (c.vertex (1 : Fin 2)).element _ v1
  exact ((hT.comp h1.symm).trans
    ((Conjugate.of_eq ((pictureTurning X).edge_comp_path φ he c (0 : Fin 2) (1 : Fin 2))).trans
      (h0.comp ((Conjugate.sandwich _ _).trans hT.symm)))).symm

variable {Y : FramedPictureCell}
  (ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj Y)) (indexed M))

/-- **The path of the framed factor is that of the turn and the transport along the turn.** -/
theorem path_pictureTurning_comp_transportHom (he : HasOneGap e) (i : Fin (e.cell.dim + 1))
    (x : (framedSet Y).obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    Conjugate (((pictureTurning (FramedPictureCell.incl.obj Y)).path ψ he i
        ((framedInclusion Y).app _ x)).hom ≫
          PseudoSection.Hom.app (ψ.transportHom turnForward)
            (d := op (e.param (OrderHom.const (Fin 1) i))) ((framedInclusion Y).app _ x))
      ((framedTurning Y).path ((framedShift Y).obj ψ) he i x).hom := by
  let y := (framedInclusion Y).app _ ((turnShift Y).app _ x)
  have hm : turnBack * turnForward = 1 := by
    refine ((axisPath_mul _ _).trans (congrArg axisPath (ContinuousMap.ext fun s => ?_))).trans
      axisPath_zero
    change angleAlong (OrderHom.const (Fin 1) (1 : Fin 2)) s + 2 * π = 0
    rw [angleAlong_one, neg_add_cancel]
  have h1 : ∀ r : FramePath 0, r = 1 →
      Conjugate (PseudoSection.Hom.app (ψ.transportHom r)
          (d := op (e.param (OrderHom.const (Fin 1) i))) y)
        (𝟙 (ψ.paramVal (OrderHom.const (Fin 1) i) y)) := by
    rintro _ rfl
    exact ψ.transportHom_one i y
  have h2 : ∀ z, (rotateMap turnBack (FramedPictureCell.incl.obj Y)).app _ y = z →
      Conjugate (PseudoSection.Hom.app (ψ.transportHom turnForward)
          (d := op (e.param (OrderHom.const (Fin 1) i))) z)
        (PseudoSection.Hom.app (ψ.transportHom turnForward)
          (d := op (e.param (OrderHom.const (Fin 1) i)))
          ((rotateMap turnBack (FramedPictureCell.incl.obj Y)).app _ y)) := by
    rintro _ rfl
    exact Conjugate.refl _
  have hb := (ψ.transportHom_mul turnForward turnBack i y).trans (h1 _ hm)
  exact ((path_pictureTurning ψ he i x).comp (h2 _ (rotateMap_turnBack_turnShift x))).trans
    ((Conjugate.of_eq (Category.assoc _ _ _)).trans
      (((Conjugate.refl _).comp hb).trans (Conjugate.of_eq (Category.comp_id _))))

variable {C : Type*} [Category C] (S : (indexed M).obj (op e) ⥤ C)
  [IsGroupoid ((indexed M).obj (op e))]

/-- Read in a category, the path of the turn is a natural isomorphism of the identity at a picture
once it is at a picture carried to it by a path of frames. -/
theorem map_path_eq_of_rotate (t : 𝟭 C ≅ 𝟭 C) (he : HasOneGap e) (η : FramePath 0)
    (i : Fin (e.cell.dim + 1))
    {x y : (pictureSet X).obj (op (e.param (OrderHom.const (Fin 1) i)))}
    (hy : (rotateMap η X).app _ x = y)
    (h : S.map ((pictureTurning X).path φ he i x).hom =
      t.hom.app (S.obj (φ.paramVal (OrderHom.const (Fin 1) i) x))) :
    S.map ((pictureTurning X).path φ he i y).hom =
      t.hom.app (S.obj (φ.paramVal (OrderHom.const (Fin 1) i) y)) := by
  subst hy
  let T := φ.transportApp η i x
  refine (cancel_epi (S.map T)).1 ?_
  refine Eq.trans ?_ (t.hom.naturality (S.map T)).symm
  exact (S.map_comp _ _).symm.trans ((congrArg S.map
    (Conjugate.eq (path_comp_transportApp φ he η i x)).symm).trans
      ((S.map_comp _ _).trans (congrArg (· ≫ S.map T) h)))

/-- Read in a category, the path of a turn is a morphism when that of its framed factor is the
morphism and the transport along the turn. -/
theorem map_path_eq_iff_framed (he : HasOneGap e) (i : Fin (e.cell.dim + 1))
    (x : (framedSet Y).obj (op (e.param (OrderHom.const (Fin 1) i))))
    (t : S.obj (ψ.paramVal (OrderHom.const (Fin 1) i) ((framedInclusion Y).app _ x)) ⟶
      S.obj (ψ.paramVal (OrderHom.const (Fin 1) i) ((framedInclusion Y).app _ x))) :
    S.map ((pictureTurning (FramedPictureCell.incl.obj Y)).path ψ he i
        ((framedInclusion Y).app _ x)).hom = t ↔
      S.map ((framedTurning Y).path ((framedShift Y).obj ψ) he i x).hom =
        t ≫ S.map (PseudoSection.Hom.app (ψ.transportHom turnForward)
          (d := op (e.param (OrderHom.const (Fin 1) i))) ((framedInclusion Y).app _ x)) := by
  let T : ψ.paramVal (OrderHom.const (Fin 1) i) ((framedInclusion Y).app _ x) ⟶
      ψ.paramVal (OrderHom.const (Fin 1) i) ((rotateMap turnForward _).app _
        ((framedInclusion Y).app _ x)) :=
    PseudoSection.Hom.app (ψ.transportHom turnForward)
      (d := op (e.param (OrderHom.const (Fin 1) i))) ((framedInclusion Y).app _ x)
  have hk := (S.map_comp _ T).symm.trans
    (congrArg S.map (Conjugate.eq (path_pictureTurning_comp_transportHom ψ he i x)))
  have : IsIso T := IsGroupoid.all_isIso T
  have : IsIso (S.map T) := Functor.map_isIso S T
  exact ⟨fun h => hk.symm.trans (congrArg (· ≫ S.map T) h),
    fun h => (cancel_mono (S.map T)).1 (hk.trans h)⟩

end Paths

namespace PseudoSection

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {X : PictureCell}
  (φ : PseudoSection (pictureSet X) (cellGroupoids E))

/-- The move of the interval of parameters to an end is the step there. -/
theorem paramHom_conjugate_step (v : Fin 2) {w x : (pictureSet X).obj (op (squareBox 1))}
    (hw : w = x) {y : (pictureSet X).obj (op (squareBox 0))}
    (h : (pictureSet X).map (turnEnd v) x = y) :
    Conjugate (φ.paramHom (e := squareBox 0) (α := OrderHom.const (Fin 2) (0 : Fin 1))
        (γ := OrderHom.const (Fin 1) (0 : Fin 1)) (OrderHom.const (Fin 1) v) rfl w)
      (φ.step (turnEnd v) h) := by
  subst hw h
  exact ⟨(paramMap_obj _).symm, rfl,
    (Category.comp_id _).symm.trans ((congrArg (· ≫ _) (congrArg (eqToHom _ ≫ ·)
      (Category.comp_id _).symm)).trans (Category.assoc _ _ _))⟩

end PseudoSection

/-- The cell of one point has one gap. -/
theorem hasOneGap_squareBox : HasOneGap (squareBox 0) := fun i hi => by
  fin_cases i <;> first | rfl | exact absurd rfl hi

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] (θ : 𝟭 E ≅ 𝟭 E)

/-- The path at a picture of the cell of one point, in `E`. -/
abbrev squarePath {X : PictureCell} (φ : PseudoSection (pictureSet X) (cellGroupoids E))
    (g : BoxCell.toPicture.obj (squareBox 0) ⟶ X) :
    (squareValue E).obj (φ.obj (d := op (squareBox 0)) (ULift.up g.op)) ⟶
      (squareValue E).obj (φ.obj (d := op (squareBox 0)) (ULift.up g.op)) :=
  (squareValue E).map
    ((pictureTurning X).path φ hasOneGap_squareBox (0 : Fin 1) (ULift.up g.op)).hom

/-- **A section turns by `θ` at a picture when the path of its turn there is `θ`.** -/
theorem turnsBy_iff_path {X : PictureCell} (φ : PseudoSection (pictureSet X) (cellGroupoids E))
    (g : BoxCell.toPicture.obj (squareBox 0) ⟶ X) :
    TurnsBy θ φ (ULift.up (fullTurnPicture ≫ g).op) (ULift.up g.op) (map_turnEnd g) ↔
      squarePath φ g = θ.hom.app ((squareValue E).obj (φ.obj (d := op (squareBox 0))
        (ULift.up g.op))) := by
  let x : (pictureSet X).obj (op (squareBox 0)) := ULift.up g.op
  let c : ParamPicture (squareBox 0) X :=
    (pictureTurning X).turn hasOneGap_squareBox (0 : Fin 1) x
  have hc : c.element = ULift.up (fullTurnPicture ≫ g).op :=
    congrArg (fun q => (ULift.up (q ≫ g).op : (pictureSet X).obj (op (squareBox 1))))
      gapTurn_squareBox
  have hs : ∀ v : Fin 2, Conjugate (φ.read.map (c.vertexHom v))
      (φ.step (turnEnd v) (map_turnEnd g v)) := fun v =>
    (Conjugate.comp_eqToHom _ _).trans (φ.paramHom_conjugate_step v hc (map_turnEnd g v))
  have hp : φ.step (turnEnd 0) (map_turnEnd g 0) ≫
      ((pictureTurning X).path φ hasOneGap_squareBox (0 : Fin 1) x).hom =
        φ.step (turnEnd 1) (map_turnEnd g 1) :=
    Conjugate.eq (((hs 0).symm.comp
      ((pictureTurning X).path_conjugate_edge φ hasOneGap_squareBox (0 : Fin 1) x)).trans
        ((Conjugate.of_eq (IsIso.hom_inv_id_assoc _ _)).trans (hs 1)))
  have hiff : ∀ {C : Type} [Category.{0} C] {u v : C} (a b : u ⟶ v) (q t : v ⟶ v),
      IsIso a → a ≫ q = b → (a ≫ t = b ↔ q = t) := fun a b q t _ h =>
    ⟨fun h' => (cancel_epi a).1 (h.trans h'.symm), fun h' => (congrArg (a ≫ ·) h'.symm).trans h⟩
  exact hiff _ _ (squarePath φ g) _
    (inferInstanceAs (IsIso ((squareValue E).map (φ.step (turnEnd 0) (map_turnEnd g 0)))))
    (((squareValue E).map_comp _ _).symm.trans (congrArg (squareValue E).map hp))

/-- **At a framed picture a section turns by `θ` when the framed path is `θ` and the transport
along the turn.** -/
theorem turnsBy_iff_framed {X : FramedPictureCell}
    (φ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (cellGroupoids E))
    (x : (framedSet X).obj (op ((squareBox 0).param (OrderHom.const (Fin 1) (0 : Fin 1))))) :
    TurnsBy θ φ
        (ULift.up (fullTurnPicture ≫ ((framedInclusion X).app _ x).down.unop).op)
        (ULift.up ((framedInclusion X).app _ x).down.unop.op) (map_turnEnd _) ↔
      (squareValue E).map ((framedTurning X).path ((framedShift X).obj φ) hasOneGap_squareBox
          (0 : Fin 1) x).hom =
        θ.hom.app ((squareValue E).obj (φ.paramVal (e := squareBox 0)
          (OrderHom.const (Fin 1) (0 : Fin 1)) ((framedInclusion X).app _ x))) ≫
            (squareValue E).map (PseudoSection.Hom.app (φ.transportHom turnForward)
              (d := op ((squareBox 0).param (OrderHom.const (Fin 1) (0 : Fin 1))))
              ((framedInclusion X).app _ x)) :=
  (turnsBy_iff_path θ φ _).trans (map_path_eq_iff_framed (e := squareBox 0) (M := gridDiagram E) φ
    (squareValue E) hasOneGap_squareBox (0 : Fin 1) x _)

/-- **A section turns by `θ` as soon as it does at the framed pictures**: as soon as at them the
framed path of the turn is `θ` and the transport along the turn. -/
theorem isTwisted_of_framed {X : FramedPictureCell}
    {φ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (cellGroupoids E)}
    (h : ∀ x : (framedSet X).obj (op ((squareBox 0).param (OrderHom.const (Fin 1) (0 : Fin 1)))),
      (squareValue E).map ((framedTurning X).path ((framedShift X).obj φ) hasOneGap_squareBox
          (0 : Fin 1) x).hom =
        θ.hom.app ((squareValue E).obj (φ.paramVal (e := squareBox 0)
          (OrderHom.const (Fin 1) (0 : Fin 1)) ((framedInclusion X).app _ x))) ≫
            (squareValue E).map (PseudoSection.Hom.app (φ.transportHom turnForward)
              (d := op ((squareBox 0).param (OrderHom.const (Fin 1) (0 : Fin 1))))
              ((framedInclusion X).app _ x))) :
    IsTwisted θ φ := by
  intro f
  obtain ⟨P, h0, h1, hd⟩ := Ribbon.exists_rotationPath f.rot
  let η : FramePath 0 := ⟨f.rot, P, h0, h1, hd⟩
  obtain ⟨g, hg, -⟩ := FramePath.existsUnique_factorisation
    (J := FramedPictureCell.mk (squareCell 0)) η f rfl
  let x : (pictureSet (FramedPictureCell.incl.obj X)).obj (op (squareBox 0)) :=
    ULift.up (FramedPictureCell.incl.map g).op
  have hη : η.constFamily 0 = η := by
    rw [FramePath.constFamily, show OrderHom.const (Fin 1) (0 : Fin 1) = OrderHom.id from
      OrderHom.ext _ _ (funext fun t => Subsingleton.elim _ _)]
    exact FramePath.comap_id η
  have hx : (rotateMap η (FramedPictureCell.incl.obj X)).app (op (squareBox 0)) x =
      ULift.up f.op :=
    ULift.ext _ _ (congrArg Quiver.Hom.op ((congrArg (fun r =>
      FramePath.picture (J := (squareBox 0).cell) r ≫ FramedPictureCell.incl.map g) hη).trans hg))
  refine (turnsBy_iff_path θ φ f).2 ?_
  exact map_path_eq_of_rotate φ (squareValue E) θ hasOneGap_squareBox η (0 : Fin 1) hx
    ((turnsBy_iff_path θ φ _).1 ((turnsBy_iff_framed θ φ (ULift.up g.op)).2 (h _)))

end HigherFusion

end
