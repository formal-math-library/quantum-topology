import Canon.HigherFusion.Ribbon.Proofs.TurnSquares

/-!
# The turns of the gaps of a cell

An operator from a cell with one gap into any cell reads a pseudosection at an element over the
latter as one over the former.  There the turn of the gap is a morphism from the restriction of
the value to that of the value at the shifted element.  These morphisms are natural in morphisms
of pseudosections and compatible with composites of operators; on framed pictures they differ
from those on all pictures by the transports back along a turn.

## Main definitions

* `HigherFusion.GapTurning.sidePath`: the turn of a gap of a cell.

## Main results

* `HigherFusion.GapTurning.sidePath_naturality`, `HigherFusion.GapTurning.sidePath_comp`
* `HigherFusion.GapTurning.map_sidePath`
* `HigherFusion.PseudoSection.sidePath_pictureTurning`
* `HigherFusion.PseudoSection.sidePath_precomp`
-/

universe v u

open CategoryTheory Opposite HigherBord

noncomputable section

namespace HigherFusion

namespace Conjugate

/-- A common end is cancelled. -/
theorem cancel {C : Type*} [Category C] {x y z x' y' z' : C} {a : x ⟶ y} {L : y ⟶ z}
    {b : x' ⟶ y'} {L' : y' ≅ z'} (hy : y = y') (hL : Conjugate L L'.hom)
    (h : Conjugate (a ≫ L) (b ≫ L'.hom)) : Conjugate a b := by
  subst hy
  obtain ⟨_, rfl, rfl⟩ := hL
  obtain ⟨rfl, _, h⟩ := h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  exact of_eq ((cancel_mono L'.hom).1 h)

end Conjugate

namespace GapTurning

open PseudoSection

variable {P : BoxCellᵒᵖ ⥤ Type} (T : GapTurning P)
  {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} (φ : PseudoSection P (indexed M))
  {G G' e e' : BoxCell}

/-- **The turn of a gap of a cell**, from the value at an element to that at the shifted one. -/
def sidePath (v : G ⟶ e) (hG : HasOneGap G) (k : Fin (G.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) (v.1.1 k))))) :
    ((indexed M).map v.op).toFunctor.obj (φ.paramVal (OrderHom.const (Fin 1) (v.1.1 k)) x) ⟶
      ((indexed M).map v.op).toFunctor.obj
        (φ.paramVal (OrderHom.const (Fin 1) (v.1.1 k)) (T.shift.app _ x)) :=
  (φ.liftTo v (OrderHom.const (Fin 1) k) x).hom ≫
    (T.path φ hG k (P.map (restrictMap v (OrderHom.const (Fin 1) (v.1.1 k))
      (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x)).hom ≫
      eqToHom (congrArg (φ.paramVal (OrderHom.const (Fin 1) k))
        (NatTrans.naturality_apply T.shift _ x)) ≫
        (φ.liftTo v (OrderHom.const (Fin 1) k) (T.shift.app _ x)).inv

/-- The turn followed by the isomorphism into the cell with one gap is the path there. -/
theorem sidePath_comp_liftTo (v : G ⟶ e) (hG : HasOneGap G) (k : Fin (G.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) (v.1.1 k))))) :
    Conjugate (T.sidePath φ v hG k x ≫
        (φ.liftTo v (OrderHom.const (Fin 1) k) (T.shift.app _ x)).hom)
      ((φ.liftTo v (OrderHom.const (Fin 1) k) x).hom ≫
        (T.path φ hG k (P.map (restrictMap v (OrderHom.const (Fin 1) (v.1.1 k))
          (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x)).hom) := by
  refine (Conjugate.of_eq ?_).trans ((Conjugate.refl _).comp (Conjugate.comp_eqToHom _
    (congrArg (φ.paramVal (OrderHom.const (Fin 1) k)) (NatTrans.naturality_apply T.shift _ x))))
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))))))

/-- **The turns are natural in morphisms.** -/
theorem sidePath_naturality {ψ : PseudoSection P (indexed M)} (f : φ ⟶ ψ) (v : G ⟶ e)
    (hG : HasOneGap G) (k : Fin (G.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) (v.1.1 k))))) :
    T.sidePath φ v hG k x ≫ ((indexed M).map v.op).toFunctor.map
        (f.app (d := op (e.param (OrderHom.const (Fin 1) (v.1.1 k)))) (T.shift.app _ x)) =
      ((indexed M).map v.op).toFunctor.map
        (f.app (d := op (e.param (OrderHom.const (Fin 1) (v.1.1 k)))) x) ≫
          T.sidePath ψ v hG k x := by
  let r := (restrictMap v (OrderHom.const (Fin 1) (v.1.1 k)) (OrderHom.const (Fin 1) k)
    OrderHom.id rfl).op
  let d' := op (G.param (OrderHom.const (Fin 1) k))
  have hs : P.map r (T.shift.app _ x) = T.shift.app _ (P.map r x) :=
    (NatTrans.naturality_apply T.shift _ x).symm
  have h₁ := T.sidePath_comp_liftTo φ v hG k x
  have h₂ := T.sidePath_comp_liftTo ψ v hG k x
  have h₃ : Conjugate ((T.path φ hG k (P.map r x)).hom ≫
        f.app (d := d') (T.shift.app d' (P.map r x)))
      (f.app (d := d') (P.map r x) ≫ (T.path ψ hG k (P.map r x)).hom) :=
    Conjugate.of_eq (T.path_naturality φ f hG k (P.map r x))
  refine Conjugate.eq (Conjugate.cancel rfl
    (Conjugate.refl (ψ.liftTo v (OrderHom.const (Fin 1) k) (T.shift.app _ x)).hom) ?_)
  refine (Conjugate.of_eq ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (f.naturality r (T.shift.app _ x)).symm).trans (Category.assoc _ _ _).symm))).trans ?_
  refine (h₁.comp (app_conjugate_congr f (d := d') hs)).trans ?_
  refine (Conjugate.of_eq (Category.assoc _ _ _)).trans (((Conjugate.refl _).comp h₃).trans ?_)
  refine (Conjugate.of_eq ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (f.naturality r x)).trans (Category.assoc _ _ _)))).trans ?_
  refine ((Conjugate.refl _).comp h₂.symm).trans (Conjugate.of_eq (Category.assoc _ _ _).symm)

/-- **The turns along a composite are those at the restriction.** -/
theorem sidePath_comp (v : G ⟶ e') (u : e' ⟶ e) (hG : HasOneGap G) (k : Fin (G.cell.dim + 1))
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k)))))) :
    Conjugate (T.sidePath φ (v ≫ u) hG k x ≫ eqToHom
          (Functor.congr_obj (congrArg Cat.Hom.toFunctor ((indexed M).map_comp u.op v.op)) _) ≫
        ((indexed M).map v.op).toFunctor.map
          (φ.liftTo u (OrderHom.const (Fin 1) (v.1.1 k)) (T.shift.app _ x)).hom)
      (((indexed M).map v.op).toFunctor.map
          (φ.liftTo u (OrderHom.const (Fin 1) (v.1.1 k)) x).hom ≫
        T.sidePath φ v hG k (P.map (restrictMap u (OrderHom.const (Fin 1) (u.1.1 (v.1.1 k)))
          (OrderHom.const (Fin 1) (v.1.1 k)) OrderHom.id rfl).op x)) := by
  refine Conjugate.cancel (congrArg (fun q => ((indexed M).map v.op).toFunctor.obj
      (φ.paramVal (OrderHom.const (Fin 1) (v.1.1 k)) q))
        (NatTrans.naturality_apply T.shift _ x).symm)
    (T.liftTo_shift φ v u k x) ?_
  refine (Conjugate.of_eq ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (Category.assoc _ _ _)))).trans ?_
  refine ((Conjugate.refl _).comp ((Conjugate.eqToHom_comp _ _).trans
    (liftTo_comp φ v u k (T.shift.app _ x)).symm)).trans ?_
  refine (T.sidePath_comp_liftTo φ (v ≫ u) hG k x).trans ?_
  refine Conjugate.trans ?_ ((Conjugate.refl _).comp
    (T.sidePath_comp_liftTo φ v hG k _).symm |>.trans (Conjugate.of_eq (Category.assoc _ _ _).symm))
  refine ((liftTo_comp φ v u k x).comp (T.path_congr φ hG rfl
    (heq_of_eq (map_restrictMap_map (P := P) v u k x).symm))).trans ?_
  exact Conjugate.of_eq (Category.assoc _ _ _)

/-- **Operators that are the identity on the indices of the gap carry turns to turns.** -/
theorem map_sidePath (g : G ⟶ G') (v : G' ⟶ e) (hG : HasOneGap G) (hG' : HasOneGap G')
    (k : Fin (G.cell.dim + 1)) (hidx : ∀ i : Fin 3, i ≠ 2 → ∀ j, (g.1.2 i j : ℕ) = j)
    (x : P.obj (op (e.param (OrderHom.const (Fin 1) (v.1.1 (g.1.1 k)))))) :
    Conjugate (((indexed M).map g.op).toFunctor.map (T.sidePath φ v hG' (g.1.1 k) x))
      (T.sidePath φ (g ≫ v) hG k x) := by
  let F := ((indexed M).map g.op).toFunctor
  refine Conjugate.cancel
    (Functor.congr_obj (congrArg Cat.Hom.toFunctor ((indexed M).map_comp v.op g.op)) _).symm
    (liftTo_comp φ g v k (T.shift.app _ x)).symm ?_
  refine (Conjugate.of_eq ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (F.map_comp _ _).symm))).trans ?_
  refine (((T.sidePath_comp_liftTo φ v hG' (g.1.1 k) x).map F).comp
    (liftTo_conjugate φ g (OrderHom.const (Fin 1) k)
      (NatTrans.naturality_apply T.shift _ x).symm)).trans ?_
  refine (Conjugate.of_eq ((congrArg (· ≫ _) (F.map_comp _ _)).trans
    (Category.assoc _ _ _))).trans ?_
  refine ((Conjugate.refl _).comp (T.pathsNatural (u := g) (k := k) φ hG' hG hidx _)).trans ?_
  refine Conjugate.trans ?_ (T.sidePath_comp_liftTo φ (g ≫ v) hG k x).symm
  exact (Conjugate.of_eq (Category.assoc _ _ _).symm).trans ((liftTo_comp φ g v k x).symm.comp
    (T.path_congr φ hG rfl (heq_of_eq (map_restrictMap_map (P := P) g v k x))))

end GapTurning

namespace PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} {X : FramedPictureCell}
  (σ : PseudoSection (pictureSet (FramedPictureCell.incl.obj X)) (indexed M)) {G e : BoxCell}

/-- The isomorphisms along operators of a restriction are those at the images. -/
theorem liftTo_precomp {P Q : BoxCellᵒᵖ ⥤ Type} (α : Q ⟶ P) (φ : PseudoSection P (indexed M))
    (v : G ⟶ e) (k : Fin (G.cell.dim + 1))
    (z : Q.obj (op (e.param (OrderHom.const (Fin 1) (v.1.1 k))))) :
    Conjugate (((precomp α).obj φ).liftTo v (OrderHom.const (Fin 1) k) z).hom
      (φ.liftTo v (OrderHom.const (Fin 1) k) (α.app _ z)).hom :=
  (Conjugate.id_comp _ (Conjugate.refl (𝟙 _))).symm.trans
    ((comp_liftTo_precomp_conjugate α φ v (OrderHom.const (Fin 1) k) z (𝟙 _)).trans
      (Conjugate.id_comp _ (Conjugate.refl (𝟙 _))))

/-- Operators carry shifted framed pictures to the shifts of the restrictions. -/
theorem map_framedInclusion_turnShift {d d' : BoxCellᵒᵖ} (r : d ⟶ d') (x : (framedSet X).obj d) :
    (pictureSet (FramedPictureCell.incl.obj X)).map r
        ((framedInclusion X).app d ((turnShift X).app d x)) =
      (framedInclusion X).app d' ((turnShift X).app d' ((framedSet X).map r x)) :=
  (map_natTrans_app (framedInclusion X) r _).trans
    (congrArg ((framedInclusion X).app _) (map_natTrans_app (turnShift X) r x))

/-- The transports back are natural in operators. -/
theorem map_turnReturn (v : G ⟶ e) (k : Fin (G.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) (v.1.1 k))))) :
    Conjugate (((indexed M).map v.op).toFunctor.map (σ.turnReturn (v.1.1 k) x) ≫
        (σ.liftTo v (OrderHom.const (Fin 1) k) ((framedInclusion X).app _ x)).hom)
      ((σ.liftTo v (OrderHom.const (Fin 1) k)
          ((framedInclusion X).app _ ((turnShift X).app _ x))).hom ≫
        eqToHom (paramVal_congr σ (map_framedInclusion_turnShift _ x)) ≫
        σ.turnReturn k ((framedSet X).map (restrictMap v (OrderHom.const (Fin 1) (v.1.1 k))
          (OrderHom.const (Fin 1) k) OrderHom.id rfl).op x)) := by
  let r := (restrictMap v (OrderHom.const (Fin 1) (v.1.1 k)) (OrderHom.const (Fin 1) k)
    OrderHom.id rfl).op
  let y := (framedInclusion X).app (op (e.param (OrderHom.const (Fin 1) (v.1.1 k))))
    ((turnShift X).app _ x)
  refine ((((Conjugate.comp_eqToHom _ _).map _).comp (GapTurning.liftTo_conjugate σ v
    (OrderHom.const (Fin 1) k) (rotateMap_turnBack_turnShift x).symm)).trans
      (comp_liftTo_precomp_conjugate _ σ v (OrderHom.const (Fin 1) k) y
        (((indexed M).map v.op).toFunctor.map (Hom.app (σ.transportHom turnBack) y))).symm).trans ?_
  refine (Conjugate.of_eq ((σ.transportHom turnBack).naturality r y).symm).trans ?_
  exact (Conjugate.refl _).comp (((app_conjugate_congr (σ.transportHom turnBack)
    (map_framedInclusion_turnShift r x)).trans (Conjugate.comp_eqToHom _ _).symm).trans
      (Conjugate.eqToHom_comp _ _).symm)

/-- **On all pictures the turn of a gap is that on framed pictures and then the transport
back.** -/
theorem sidePath_pictureTurning (v : G ⟶ e) (hG : HasOneGap G) (k : Fin (G.cell.dim + 1))
    (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) (v.1.1 k))))) :
    (pictureTurning _).sidePath σ v hG k ((framedInclusion X).app _ x) =
      (framedTurning X).sidePath ((framedShift X).obj σ) v hG k x ≫
        ((indexed M).map v.op).toFunctor.map (σ.turnReturn (v.1.1 k) x) := by
  let r := (restrictMap v (OrderHom.const (Fin 1) (v.1.1 k)) (OrderHom.const (Fin 1) k)
    OrderHom.id rfl).op
  refine Conjugate.eq (Conjugate.cancel rfl
    (Conjugate.refl (σ.liftTo v (OrderHom.const (Fin 1) k) ((framedInclusion X).app _ x)).hom) ?_)
  refine ((pictureTurning _).sidePath_comp_liftTo σ v hG k _).trans ?_
  refine Conjugate.trans ?_ (((Conjugate.refl _).comp (σ.map_turnReturn v k x).symm).trans
    (Conjugate.of_eq (Category.assoc _ _ _).symm))
  have hl := liftTo_precomp (framedInclusion X) σ v k
  have h₁ := ((((framedTurning X).sidePath_comp_liftTo ((framedShift X).obj σ) v hG k
    x).symm).trans
    ((Conjugate.refl _).comp (hl _))).trans (Conjugate.comp_eqToHom _
      (paramVal_congr σ (map_framedInclusion_turnShift r x))).symm
  refine Conjugate.trans ?_ ((h₁.comp (Conjugate.refl
    (σ.turnReturn k ((framedSet X).map r x)))).trans
    (Conjugate.of_eq ((Category.assoc _ _ _).trans (Category.assoc _ _ _))))
  refine Conjugate.trans ?_ (Conjugate.of_eq (Category.assoc _ _ _).symm)
  exact (hl x).symm.comp (((pictureTurning _).path_congr σ hG rfl
    (heq_of_eq (map_natTrans_app (framedInclusion X) r x))).trans
      (Conjugate.of_eq (σ.pictureTurning_eq hG k _)))

/-- **The turns restrict along maps of cells.** -/
theorem sidePath_precomp {Y : FramedPictureCell} {φ : PseudoSection (framedSet X) (indexed M)}
    (g : Y ⟶ X) (v : G ⟶ e) (hG : HasOneGap G) (k : Fin (G.cell.dim + 1))
    (x : (framedSet Y).obj (op (e.param (OrderHom.const (Fin 1) (v.1.1 k))))) :
    Conjugate ((framedTurning Y).sidePath ((precomp (framedMap g)).obj φ) v hG k x)
      ((framedTurning X).sidePath φ v hG k ((framedMap g).app _ x)) := by
  let r := (restrictMap v (OrderHom.const (Fin 1) (v.1.1 k)) (OrderHom.const (Fin 1) k)
    OrderHom.id rfl).op
  have hs : (framedMap g).app _ ((turnShift Y).app _ x) =
      (turnShift X).app _ ((framedMap g).app _ x) :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _))
  have hl := liftTo_precomp (framedMap g) φ v k
  refine Conjugate.cancel (congrArg (fun q => ((indexed M).map v.op).toFunctor.obj
      (φ.paramVal (OrderHom.const (Fin 1) (v.1.1 k)) q)) hs)
    ((hl _).trans (GapTurning.liftTo_conjugate φ v (OrderHom.const (Fin 1) k) hs)) ?_
  refine (((framedTurning Y).sidePath_comp_liftTo _ v hG k x).trans ?_).trans
    ((framedTurning X).sidePath_comp_liftTo φ v hG k _).symm
  exact (hl x).comp ((path_precomp g hG k _).trans ((framedTurning X).path_congr φ hG rfl
    (heq_of_eq (map_natTrans_app (framedMap g) r x).symm)))

end PseudoSection

end HigherFusion

end
