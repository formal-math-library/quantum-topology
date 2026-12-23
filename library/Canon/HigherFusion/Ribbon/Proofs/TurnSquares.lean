import Canon.HigherFusion.Ribbon.Proofs.LoopLiftFamily
import Canon.HigherFusion.Ribbon.Proofs.TurnPathChanges
import Canon.HigherFusion.Ribbon.Proofs.TurnTransport
import Canon.HigherFusion.Ribbon.Proofs.TwistTransfer

/-!
# The square of the turn of a gap on framed pictures

The loop of two turns of frames is joined to the constant loop by a family of loops.  So the
square of the turn of a gap of a section on all pictures only depends on the restriction to framed
pictures: it is the framed path of the turn twice, followed by the morphism of the family.  This
square is natural in morphisms, in maps of cells and in operators between cells with one gap.

## Main definitions

* `HigherFusion.twoTurns`: the family.
* `HigherFusion.PseudoSection.framedTurnSquare`: the square on framed pictures.

## Main results

* `HigherFusion.PseudoSection.pictureTurning_sq`
* `HigherFusion.PseudoSection.framedTurnSquare_map`
-/

universe v u

open scoped Real

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

/-- The turn backwards is the loop of the turn of the first plane in the other sense. -/
theorem ofLoop_planeTurn_swap :
    FramePath.ofLoop (planeTurn 1 0 (by decide)) =
      axisPath (ContinuousMap.const (ExtSimplex 0) (-(2 * π))) :=
  FramePath.ext
    (ContinuousMap.ext fun _ => Subtype.ext (Subtype.ext (by
      change (1 : Matrix (Fin 3) (Fin 3) ℝ) = axisMatrix (-(2 * π))
      simp [axisMatrix, ← Matrix.one_fin_three])))
    (ContinuousMap.ext fun y => by
      change Matrix.planeRotation (1 : Fin 3) 0 (Circle.exp (2 * π * (y.2 : ℝ)) : ℂ) =
        axisMatrix ((y.2 : ℝ) * -(2 * π))
      rw [mul_comm (2 * π), mul_neg]
      generalize (y.2 : ℝ) * (2 * π) = θ
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.planeRotation_apply, axisMatrix, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im])

/-- A family of loops from the constant one to the turn backwards twice. -/
def twoTurns : FramePath 1 :=
  FramePath.ofHomotopy (planeTurn_homotopic 1 0 (by decide)).some *
    axisPath (ContinuousMap.const (ExtSimplex 1) (-(2 * π)))

/-- It consists of loops. -/
theorem twoTurns_rot : twoTurns.rot = 1 :=
  ContinuousMap.ext fun _ => Subtype.ext (Subtype.ext (by
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) * axisMatrix (-(2 * π)) = 1
    simp [axisMatrix, ← Matrix.one_fin_three]))

/-- It begins at the constant loop. -/
theorem twoTurns_zero : twoTurns.comap (OrderHom.const (Fin 1) (0 : Fin 2)) = 1 := by
  rw [twoTurns, FramePath.comap_mul, FramePath.comap_zero_ofHomotopy, FramePath.ofLoop_planeTurn,
    comap_axisPath, axisPath_mul]
  exact (congrArg axisPath (ContinuousMap.ext fun s => add_neg_cancel (2 * π))).trans axisPath_zero

/-- It ends at the turn backwards twice. -/
theorem twoTurns_one :
    twoTurns.comap (OrderHom.const (Fin 1) (1 : Fin 2)) = turnBack * turnBack := by
  have h : turnBack = axisPath (ContinuousMap.const (ExtSimplex 0) (-(2 * π))) :=
    turnBack_constFamily.symm.trans (turnBack_constFamily_eq 0)
  rw [twoTurns, FramePath.comap_mul, FramePath.comap_one_ofHomotopy, ofLoop_planeTurn_swap, h]
  rfl

namespace Conjugate

variable {C : Type*} [Category C]

/-- Two paths with returns, squared. -/
theorem sq_eq {x y z : C} {a : x ⟶ x} {a' : y ⟶ y} {k : x ⟶ y} {k' : y ⟶ z} {t : y ⟶ x}
    {t' : z ⟶ y} {F : z ⟶ x} (ha : a = k ≫ t) (ha' : a' = k' ≫ t') (hn : t ≫ a = a' ≫ t)
    (hF : t' ≫ t = F) : a ≫ a = k ≫ k' ≫ F := by
  calc a ≫ a = k ≫ t ≫ a := by rw [ha, Category.assoc]
    _ = k ≫ a' ≫ t := by rw [hn]
    _ = k ≫ k' ≫ F := by rw [ha', Category.assoc, hF]

/-- Two squares side by side. -/
theorem square_comp {x y z x' y' z' : C} {p : x ⟶ y} {q : y ⟶ z} {p' : x' ⟶ y'} {q' : y' ⟶ z'}
    {l : x ⟶ x'} {m : y ⟶ y'} {r : z ⟶ z'} (h : p ≫ m = l ≫ p') (h' : q ≫ r = m ≫ q') :
    (p ≫ q) ≫ r = l ≫ p' ≫ q' := by
  rw [Category.assoc, h', reassoc_of% h]

/-- Three squares of a functor side by side, with ends named up to equalities. -/
theorem functor_squares {D : Type*} [Category D] (F : C ⥤ D) {x y z w : C}
    {x' y' z' w' y'' z'' w'' v u : D} {a : x ⟶ y} {b : y ⟶ z} {c : z ⟶ w}
    {L₀ : F.obj x ⟶ x'} {L₁ : F.obj y ⟶ y'} {L₂ : F.obj z ⟶ z'} {L₃ : F.obj w ⟶ w'}
    {a' : x' ⟶ y''} {b' : y' ⟶ z''} {c' : z' ⟶ w''} {b'' : y'' ⟶ v} {c'' : v ⟶ u}
    (h₁ : Conjugate (F.map a ≫ L₁) (L₀ ≫ a')) (h₂ : Conjugate (F.map b ≫ L₂) (L₁ ≫ b'))
    (h₃ : Conjugate (F.map c ≫ L₃) (L₂ ≫ c')) (hb : Conjugate b' b'') (hc : Conjugate c' c'') :
    Conjugate (F.map (a ≫ b ≫ c) ≫ L₃) (L₀ ≫ a' ≫ b'' ≫ c'') := by
  obtain ⟨rfl, rfl, rfl⟩ := hb
  obtain ⟨rfl, rfl, rfl⟩ := hc
  obtain ⟨_, _, h₁⟩ := h₁
  obtain ⟨_, _, h₂⟩ := h₂
  obtain ⟨_, q, h₃⟩ := h₃
  subst q
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₁ h₂ h₃ ⊢
  refine of_eq ?_
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, h₃, reassoc_of% h₂,
    reassoc_of% h₁]

end Conjugate

/-- Framed pictures are determined by the pictures. -/
theorem framedInclusion_injective {X : FramedPictureCell} {d : BoxCellᵒᵖ}
    {x y : (framedSet X).obj d}
    (h : (framedInclusion X).app d x = (framedInclusion X).app d y) : x = y :=
  ULift.ext _ _ (congrArg Quiver.Hom.op
    (Subtype.ext (congrArg (fun z : (pictureSet _).obj d => z.down.unop) h)))

/-- A map of diagrams of sets commutes with operators. -/
theorem map_natTrans_app {P Q : BoxCellᵒᵖ ⥤ Type} (α : P ⟶ Q) {d d' : BoxCellᵒᵖ} (r : d ⟶ d')
    (y : P.obj d) : Q.map r (α.app d y) = α.app d' (P.map r y) :=
  (NatTrans.naturality_apply α r y).symm

/-- At the constant end the family acts trivially. -/
theorem framedLoopMap_twoTurns_zero {X : FramedPictureCell} {d : BoxCellᵒᵖ}
    (y : (framedSet X).obj d) :
    (framedLoopMap (twoTurns.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
      (FramePath.comap_rot twoTurns_rot _) X).app d y = y := by
  have h : ∀ (η : FramePath 0) (hη : η.rot = 1), η = 1 → (framedLoopMap η hη X).app d y = y := by
    rintro η hη rfl
    rw [framedLoopMap_one]
    rfl
  exact h _ _ twoTurns_zero

/-- At the other end it undoes two turns. -/
theorem framedLoopMap_twoTurns_one {X : FramedPictureCell} {d : BoxCellᵒᵖ}
    (y : (framedSet X).obj d) :
    (framedLoopMap (twoTurns.comap (OrderHom.const (Fin 1) (1 : Fin 2)))
      (FramePath.comap_rot twoTurns_rot _) X).app d
        ((turnShift X).app d ((turnShift X).app d y)) = y := by
  refine framedInclusion_injective ?_
  have h : ∀ (η : FramePath 0) (hη : η.rot = 1), η = turnBack * turnBack →
      (framedInclusion X).app d ((framedLoopMap η hη X).app d
        ((turnShift X).app d ((turnShift X).app d y))) =
      (rotateMap turnBack (FramedPictureCell.incl.obj X)).app d
        ((rotateMap turnBack (FramedPictureCell.incl.obj X)).app d
          ((framedInclusion X).app d ((turnShift X).app d ((turnShift X).app d y)))) := by
    rintro η hη rfl
    exact ULift.ext _ _ (congrArg Quiver.Hom.op ((congrArg (· ≫ _) (FramePath.picture_comp
      (J := d.unop.cell) (turnBack.constFamily _) (turnBack.constFamily _)).symm).trans
        (Category.assoc _ _ _)))
  refine (h _ _ twoTurns_one).trans ?_
  rw [rotateMap_turnBack_turnShift]
  exact rotateMap_turnBack_turnShift y

namespace PseudoSection

open GapTurning ParamElement

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X Y : FramedPictureCell}
  {e e' : BoxCell}

/-- Values at equal elements over a point. -/
theorem paramVal_congr {P : BoxCellᵒᵖ ⥤ Type} (σ : PseudoSection P (indexed M))
    {k : Fin (e.cell.dim + 1)} {x y : P.obj (op (e.param (OrderHom.const (Fin 1) k)))} (h : x = y) :
    σ.paramVal (OrderHom.const (Fin 1) k) x = σ.paramVal (OrderHom.const (Fin 1) k) y :=
  congrArg (σ.paramVal (OrderHom.const (Fin 1) k)) h

section Square

variable (σ : PseudoSection (framedSet X) (indexed M))

/-- The morphisms of a family at equal pictures are conjugate. -/
theorem homotopyApp_congr (H : FramePath 1) (hH : H.rot = 1) (k : Fin (e.cell.dim + 1))
    {x y : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))} (h : x = y) :
    Conjugate (σ.homotopyApp H hH k x) (σ.homotopyApp H hH k y) := by
  subst h
  exact Conjugate.refl _

/-- The morphisms of a family are natural in operators. -/
theorem homotopyApp_liftTo (H : FramePath 1) (hH : H.rot = 1) (u : e' ⟶ e)
    (k : Fin (e'.cell.dim + 1))
    {y : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k))))}
    (h₀ : (framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
      (FramePath.comap_rot hH _) X).app
      _ y = y) :
    Conjugate (((indexed M).map u.op).toFunctor.map (σ.homotopyApp H hH (u.1.1 k) y) ≫
        (σ.liftTo u (OrderHom.const (Fin 1) k) ((framedLoopMap (H.comap (OrderHom.const (Fin 1)
          (1 : Fin 2))) (FramePath.comap_rot hH _) X).app _ y)).hom)
      ((σ.liftTo u (OrderHom.const (Fin 1) k) y).hom ≫
        eqToHom (paramVal_congr σ ((congrArg ((framedSet X).map (restrictMap u
          (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k) OrderHom.id rfl).op)
            h₀.symm).trans (map_natTrans_app _ _ y))) ≫
        σ.homotopyApp H hH k ((framedSet X).map (restrictMap u
          (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
            OrderHom.id rfl).op y)) := by
  refine (comp_liftTo_precomp_conjugate _ σ u (OrderHom.const (Fin 1) k) y _).symm.trans
    ((Conjugate.of_eq (σ.homotopyApp_map H hH u k y)).trans ?_)
  have hl : Conjugate (((precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
        (FramePath.comap_rot hH _) X)).obj σ).liftTo u (OrderHom.const (Fin 1) k) y).hom
      (σ.liftTo u (OrderHom.const (Fin 1) k) y).hom :=
    ((Conjugate.id_comp _ (Conjugate.refl (𝟙 _))).symm.trans
      ((comp_liftTo_precomp_conjugate _ σ u (OrderHom.const (Fin 1) k) y (𝟙 _)).trans
        (Conjugate.id_comp _ (Conjugate.refl (𝟙 _))))).trans (liftTo_conjugate σ u _ h₀)
  exact hl.comp (Conjugate.eqToHom_comp _ _).symm

/-- The morphism that undoes two turns. -/
def undoTurns (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    σ.paramVal (OrderHom.const (Fin 1) k) ((turnShift X).app _ ((turnShift X).app _ x)) ⟶
      σ.paramVal (OrderHom.const (Fin 1) k) x :=
  eqToHom (paramVal_congr σ (framedLoopMap_twoTurns_zero _)).symm ≫
    σ.homotopyApp twoTurns twoTurns_rot k ((turnShift X).app _ ((turnShift X).app _ x)) ≫
      eqToHom (paramVal_congr σ (framedLoopMap_twoTurns_one x))

/-- It is the morphism of the family. -/
theorem undoTurns_conjugate (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (σ.undoTurns k x)
      (σ.homotopyApp twoTurns twoTurns_rot k ((turnShift X).app _ ((turnShift X).app _ x))) :=
  Conjugate.sandwich _ _

/-- **The square of the turn on framed pictures.** -/
def framedTurnSquare (he : HasOneGap e) (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    σ.paramVal (OrderHom.const (Fin 1) k) x ⟶ σ.paramVal (OrderHom.const (Fin 1) k) x :=
  ((framedTurning X).path σ he k x).hom ≫
    ((framedTurning X).path σ he k ((turnShift X).app _ x)).hom ≫ σ.undoTurns k x

variable {σ}

/-- It is natural in morphisms. -/
theorem framedTurnSquare_naturality {τ : PseudoSection (framedSet X) (indexed M)} (f : σ ⟶ τ)
    (he : HasOneGap e) (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    σ.framedTurnSquare he k x ≫ (readHom f).app (point k x) =
      (readHom f).app (point k x) ≫ τ.framedTurnSquare he k x := by
  have h₃ : σ.undoTurns k x ≫ (readHom f).app (point k x) =
      (readHom f).app (point k ((turnShift X).app _ ((turnShift X).app _ x))) ≫
        τ.undoTurns k x :=
    Conjugate.eq (((σ.undoTurns_conjugate k x).comp
      (app_conjugate_congr f (framedLoopMap_twoTurns_one x).symm)).trans
      ((Conjugate.of_eq (homotopyApp_naturality twoTurns twoTurns_rot f k _)).trans
        ((app_conjugate_congr f (framedLoopMap_twoTurns_zero _)).comp
          (τ.undoTurns_conjugate k x).symm)))
  exact Conjugate.square_comp ((framedTurning X).path_naturality σ f he k x)
    (Conjugate.square_comp ((framedTurning X).path_naturality σ f he k _) h₃)

/-- The paths of a restriction along a map of cells are those at the images. -/
theorem path_precomp (g : Y ⟶ X) (he : HasOneGap e) (k : Fin (e.cell.dim + 1))
    (x : (framedSet Y).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate ((framedTurning Y).path ((precomp (framedMap g)).obj σ) he k x).hom
      ((framedTurning X).path σ he k ((framedMap g).app _ x)).hom := by
  refine ((framedTurning Y).path_conjugate_edge _ he k x).trans
    ((σ.edge_precomp (framedMap g) _ 0 1).trans ?_)
  refine (σ.edge_conjugate_congr ?_ rfl rfl).trans
    ((framedTurning X).path_conjugate_edge σ he k _).symm
  exact congrArg (fun q => (⟨1, _, q⟩ : FramedElement e X))
    (ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _)))

/-- It restricts along maps of cells. -/
theorem framedTurnSquare_precomp (g : Y ⟶ X) (he : HasOneGap e) (k : Fin (e.cell.dim + 1))
    (x : (framedSet Y).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (((precomp (framedMap g)).obj σ).framedTurnSquare he k x)
      (σ.framedTurnSquare he k ((framedMap g).app _ x)) := by
  have hs : ∀ y : (framedSet Y).obj (op (e.param (OrderHom.const (Fin 1) k))),
      (framedMap g).app _ ((turnShift Y).app _ y) = (turnShift X).app _ ((framedMap g).app _ y) :=
    fun y => ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _))
  have h₂ : Conjugate ((framedTurning Y).path ((precomp (framedMap g)).obj σ) he k
        ((turnShift Y).app _ x)).hom
      ((framedTurning X).path σ he k ((turnShift X).app _ ((framedMap g).app _ x))).hom :=
    (path_precomp g he k _).trans ((framedTurning X).path_congr σ he rfl (heq_of_eq (hs x)))
  have h₃ : Conjugate (((precomp (framedMap g)).obj σ).undoTurns k x)
      (σ.undoTurns k ((framedMap g).app _ x)) := by
    refine (undoTurns_conjugate _ k x).trans ((homotopyApp_precomp twoTurns twoTurns_rot g σ k
      _).trans (Conjugate.trans ?_ (σ.undoTurns_conjugate k _).symm))
    rw [hs, hs]
    exact Conjugate.refl _
  exact (path_precomp g he k x).comp (h₂.comp h₃)

/-- **It is natural in operators that are the identity on the indices of the gap.** -/
theorem framedTurnSquare_map (u : e' ⟶ e) (he : HasOneGap e) (he' : HasOneGap e')
    (k : Fin (e'.cell.dim + 1)) (hidx : ∀ i : Fin 3, i ≠ 2 → ∀ j, (u.1.2 i j : ℕ) = j)
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 k))))) :
    Conjugate (((indexed M).map u.op).toFunctor.map (σ.framedTurnSquare he (u.1.1 k) x) ≫
        (σ.liftTo u (OrderHom.const (Fin 1) k) x).hom)
      ((σ.liftTo u (OrderHom.const (Fin 1) k) x).hom ≫
        σ.framedTurnSquare he' k ((framedSet X).map (restrictMap u
          (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
            OrderHom.id rfl).op x)) := by
  let F := ((indexed M).map u.op).toFunctor
  let r := (restrictMap u (OrderHom.const (Fin 1) (u.1.1 k)) (OrderHom.const (Fin 1) k)
    OrderHom.id rfl).op
  let s := (turnShift X).app (op (e.param (OrderHom.const (Fin 1) (u.1.1 k))))
  let s' := (turnShift X).app (op (e'.param (OrderHom.const (Fin 1) k)))
  have hs : ∀ y, (framedSet X).map r (s y) = s' ((framedSet X).map r y) :=
    fun y => map_natTrans_app (turnShift X) r y
  have p₁ := (framedTurning X).pathsNatural u k σ he he' hidx x
  have p₂ := (framedTurning X).pathsNatural u k σ he he' hidx (s x)
  have p₂' := ((framedTurning X).path_congr σ he' (i := k) rfl (heq_of_eq (hs x)))
  have hss : (framedSet X).map r (s (s x)) = s' (s' ((framedSet X).map r x)) :=
    (hs (s x)).trans (congrArg s' (hs x))
  have p₃ : Conjugate (F.map (σ.undoTurns (u.1.1 k) x) ≫
        (σ.liftTo u (OrderHom.const (Fin 1) k) x).hom)
      ((σ.liftTo u (OrderHom.const (Fin 1) k) (s (s x))).hom ≫
        eqToHom (paramVal_congr σ hss) ≫ σ.undoTurns k ((framedSet X).map r x)) := by
    refine (((σ.undoTurns_conjugate _ x).map F).comp (liftTo_conjugate σ u
      (OrderHom.const (Fin 1) k) (framedLoopMap_twoTurns_one x).symm)).trans ?_
    refine (homotopyApp_liftTo σ twoTurns twoTurns_rot u k (y := s (s x))
      (framedLoopMap_twoTurns_zero _)).trans ?_
    refine (Conjugate.refl _).comp ((Conjugate.eqToHom_comp _ _).trans (Conjugate.trans
      (homotopyApp_congr σ twoTurns twoTurns_rot k hss)
      ((Conjugate.eqToHom_comp _ _).trans (σ.undoTurns_conjugate k _)).symm))
  exact Conjugate.functor_squares F p₁ p₂ p₃ p₂' (Conjugate.eqToHom_comp _ _)

end Square

variable (σ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (indexed M))

/-- The transport along a turn backwards at a framed element. -/
def turnReturn (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    σ.paramVal (OrderHom.const (Fin 1) k) ((framedInclusion X).app _ ((turnShift X).app _ x)) ⟶
      σ.paramVal (OrderHom.const (Fin 1) k) ((framedInclusion X).app _ x) :=
  Hom.app (σ.transportHom turnBack) ((framedInclusion X).app _ ((turnShift X).app _ x)) ≫
    eqToHom (paramVal_congr σ (rotateMap_turnBack_turnShift x))

/-- The turn is the framed path followed by the transport back. -/
theorem pictureTurning_eq (he : HasOneGap e) (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    ((pictureTurning _).path σ he k ((framedInclusion X).app _ x)).hom =
      ((framedTurning X).path ((framedShift X).obj σ) he k x).hom ≫ σ.turnReturn k x :=
  Conjugate.eq ((path_pictureTurning σ he k x).trans
    ((Conjugate.refl _).comp (Conjugate.comp_eqToHom _ _).symm))

/-- The turns commute with the transports back. -/
theorem turnReturn_comp_pictureTurning (he : HasOneGap e) (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    σ.turnReturn k x ≫ ((pictureTurning _).path σ he k ((framedInclusion X).app _ x)).hom =
      ((pictureTurning _).path σ he k
          ((framedInclusion X).app _ ((turnShift X).app _ x))).hom ≫ σ.turnReturn k x := by
  let y := (framedInclusion X).app (op (e.param (OrderHom.const (Fin 1) k)))
    ((turnShift X).app _ x)
  have hT : Conjugate (σ.turnReturn k x) (σ.transportApp turnBack k y) :=
    (Conjugate.comp_eqToHom _ _).trans
      (Conjugate.of_eq ((σ.transportVertexHom turnBack).readHom_toHom y))
  exact Conjugate.eq ((hT.comp ((pictureTurning _).path_congr σ he rfl
      (heq_of_eq (rotateMap_turnBack_turnShift x).symm))).trans
    ((path_comp_transportApp σ he turnBack k y).symm.trans ((Conjugate.refl _).comp hT.symm)))

/-- Two transports back undo two turns. -/
theorem turnReturn_comp_turnReturn (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    σ.turnReturn k ((turnShift X).app _ x) ≫ σ.turnReturn k x =
      ((framedShift X).obj σ).undoTurns k x := by
  let y := (framedInclusion X).app (op (e.param (OrderHom.const (Fin 1) k)))
    ((turnShift X).app _ ((turnShift X).app _ x))
  have hη : ∀ η η' : FramePath 0, η = η' → Conjugate
      (Hom.app (σ.transportHom η) (d := op (e.param (OrderHom.const (Fin 1) k))) y)
      (Hom.app (σ.transportHom η') (d := op (e.param (OrderHom.const (Fin 1) k))) y) := by
    rintro η _ rfl
    exact Conjugate.refl _
  have hu : Conjugate (((framedShift X).obj σ).undoTurns k x)
      (Hom.app (σ.transportHom (turnBack * turnBack)) y) := by
    refine (undoTurns_conjugate _ k x).trans (Conjugate.trans ?_ (hη _ _ twoTurns_one))
    exact (((hη _ _ twoTurns_zero).trans (σ.transportHom_one k y)).id_comp _).symm.trans
      (σ.transport_comp_homotopyApp twoTurns twoTurns_rot k _)
  refine Conjugate.eq (Conjugate.trans ?_ hu.symm)
  refine Conjugate.trans ?_ (σ.transportHom_mul turnBack turnBack k y)
  exact (Conjugate.comp_eqToHom _ _).comp ((Conjugate.comp_eqToHom _ _).trans
    (app_conjugate_congr (σ.transportHom turnBack)
      (rotateMap_turnBack_turnShift ((turnShift X).app _ x)).symm))

/-- **The square of the turn only depends on the framed pictures.** -/
theorem pictureTurning_sq (he : HasOneGap e) (k : Fin (e.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    ((pictureTurning _).path σ he k ((framedInclusion X).app _ x)).hom ≫
        ((pictureTurning _).path σ he k ((framedInclusion X).app _ x)).hom =
      ((framedShift X).obj σ).framedTurnSquare he k x :=
  Conjugate.sq_eq (σ.pictureTurning_eq he k x) (σ.pictureTurning_eq he k _)
    (σ.turnReturn_comp_pictureTurning he k x) (σ.turnReturn_comp_turnReturn k x)

end PseudoSection

end HigherFusion

end
