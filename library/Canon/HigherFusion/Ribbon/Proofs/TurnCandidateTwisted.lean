import Canon.HigherFusion.Ribbon.Proofs.LoopLiftClosure
import Canon.HigherFusion.Ribbon.Proofs.SectionExistence
import Canon.HigherFusion.Ribbon.Proofs.TurnCandidateNatural
import Canon.HigherFusion.Ribbon.Proofs.TwistedTurns

/-!
# The candidates in twisted sections

In a twisted section the candidate for the lift of the turn is the transport along the loop of one
turn: the path of a framed turn is that of the turn, which is the twist, and the transport.  So
the transport is a turn at every element of every cell.

## Main results

* `HigherFusion.IsTwisted.turnCandidate_conjugate`: on cells with one gap and one height.
* `HigherFusion.IsTwisted.isTurn_transportHom`: it is a turn everywhere.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}

/-- The twist and its inverse on the unit squares cancel. -/
theorem gapTwist_comp_symm (t : 𝟭 E ≅ 𝟭 E) {k : (Fin 3 → SimplexCategory)ᵒᵖ}
    (z : ((gridDiagram E).obj k : Cat)) :
    gridDiagram.gapTwist t z ≫ gridDiagram.gapTwist t.symm z = 𝟙 z :=
  gridDiagram.hom_ext_gap fun r s u => by
    rw [(gridDiagram.gap r s u).map_comp, gridDiagram.map_gap_gapTwist,
      gridDiagram.map_gap_gapTwist, (gridDiagram.gap r s u).map_id]
    exact t.hom_inv_id_app _

/-- On a cell of one gap and one height a morphism is its value at the square. -/
theorem eq_gapTwist_of_oneGapValue {n : ℕ} {I : ∀ i, IntSimplex (unitLength i) n}
    {hI : ∀ i, IsSeparatedFamily (I i)} {z : (indexed (gridDiagram E)).obj (op (unitBox I hI))}
    {f : z ⟶ z} (h : (oneGapValue I hI).map f = θ.hom.app ((oneGapValue I hI).obj z)) :
    f = gridDiagram.gapTwist (k := op (BoxCell.toIndex.obj (unitBox I hI))) θ z :=
  gridDiagram.hom_ext_gap fun r s t => by
    rw [gridDiagram.map_gap_gapTwist]
    obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h

section general

open PseudoSection

variable {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0}} {Y : FramedPictureCell}
  (ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj Y)) (indexed M)) {e : BoxCell}
  (he : HasOneGap e)

/-- A morphism to a restriction commutes with the lifts to the vertices. -/
theorem valApp_comp_vertexLift_precomp {P : BoxCellᵒᵖ ⥤ Type} {φ : PseudoSection P (indexed M)}
    {L : P ⟶ P} (F : φ ⟶ (precomp L).obj φ) (h : P.obj (op e)) (k : Fin (e.cell.dim + 1)) :
    Conjugate ((φ.vertexLift h k).hom ≫ Hom.valApp F (vertexOf h k))
      (Hom.valApp F h ≫ (((precomp L).obj φ).vertexLift h k).hom) :=
  Conjugate.of_eq (GapTurning.valApp_comp_vertexLift F h k)

/-- Forgetting the frames carries the shift to the action of the turn. -/
theorem framedInclusion_turnShift {d : BoxCellᵒᵖ} (x : (framedSet Y).obj d) :
    (framedInclusion Y).app d ((turnShift Y).app d x) =
      (rotateMap turnForward (FramedPictureCell.incl.obj Y)).app d ((framedInclusion Y).app d x) :=
  rfl

/-- When the paths of the turns are a natural family, that of a framed turn is the transport
followed by it. -/
theorem framedPath_of_picturePath (t : 𝟭 ((indexed M).obj (op e) : Cat) ⟶ 𝟭 _)
    (h : ∀ i y, ((pictureTurning (FramedPictureCell.incl.obj Y)).path ψ he i y).hom =
      t.app (ψ.paramVal (OrderHom.const (Fin 1) i) y))
    (i : Fin (e.cell.dim + 1))
    (x : (framedSet Y).obj (op (e.param (OrderHom.const (Fin 1) i)))) :
    Conjugate ((framedTurning Y).path ((framedShift Y).obj ψ) he i x).hom
      (Hom.valApp (ψ.transportHom turnForward) ((framedInclusion Y).app _ x) ≫
        t.app (((precomp (rotateMap turnForward _)).obj ψ).paramVal
          (OrderHom.const (Fin 1) i) ((framedInclusion Y).app _ x))) := by
  refine (path_pictureTurning_comp_transportHom ψ he i x).symm.trans (Conjugate.of_eq ?_)
  rw [h]
  exact (t.naturality _).symm

/-- So is the path at an element. -/
theorem framedElementPath_of_picturePath (t : 𝟭 ((indexed M).obj (op e) : Cat) ⟶ 𝟭 _)
    (h : ∀ i y, ((pictureTurning (FramedPictureCell.incl.obj Y)).path ψ he i y).hom =
      t.app (ψ.paramVal (OrderHom.const (Fin 1) i) y))
    (x : (framedSet Y).obj (op e)) :
    Conjugate ((framedTurning Y).elementPath ((framedShift Y).obj ψ) he x).hom
      (Hom.valApp (ψ.transportHom turnForward) ((framedInclusion Y).app _ x) ≫
        t.app (((precomp (rotateMap turnForward _)).obj ψ).val
          ((framedInclusion Y).app _ x))) := by
  let L := rotateMap turnForward (FramedPictureCell.incl.obj Y)
  let y := (framedInclusion Y).app (op e) x
  refine Conjugate.cancel_right
    (((framedShift Y).obj ψ).vertexLift ((turnShift Y).app (op e) x) 0)
    (((precomp L).obj ψ).vertexLift y 0)
    ((vertexLift_precomp_conjugate (framedInclusion Y) ψ _ 0).trans
      ((Conjugate.of_eq_congr (fun w => (ψ.vertexLift w 0).hom) (framedInclusion_turnShift x)).trans
        (vertexLift_precomp_conjugate L ψ y 0).symm)) ?_
  refine ((framedTurning Y).elementPath_comp_vertexLift_zero _ he x).trans ?_
  refine ((vertexLift_precomp_conjugate (framedInclusion Y) ψ x 0).comp
    ((framedPath_of_picturePath ψ he t h 0 (vertexOf x 0)).trans ((Conjugate.of_eq_congr
      (fun w => Hom.valApp (ψ.transportHom turnForward) w)
        (app_vertexOf (framedInclusion Y) x 0)).comp
      (Conjugate.of_eq_congr (fun w => t.app w) (congrArg
        (((precomp L).obj ψ).paramVal (OrderHom.const (Fin 1) 0))
          (app_vertexOf (framedInclusion Y) x 0)))))).trans ?_
  refine (Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_
  refine ((valApp_comp_vertexLift_precomp (ψ.transportHom turnForward) y 0).comp
    (Conjugate.refl _)).trans ?_
  refine (Conjugate.of_eq (Category.assoc _ _ _)).trans ?_
  exact ((Conjugate.refl _).comp (Conjugate.of_eq (t.naturality _))).trans
    (Conjugate.of_eq (Category.assoc _ _ _).symm)

omit he in
/-- A morphism to a restriction, read through a map of diagrams of sets, is natural. -/
theorem map_app_precomp {P Q : BoxCellᵒᵖ ⥤ Type} (α : Q ⟶ P) {L : P ⟶ P}
    {φ : PseudoSection P (indexed M)} (F : φ ⟶ (precomp L).obj φ) {d d' : BoxCellᵒᵖ} (f : d ⟶ d')
    (x x' : Q.obj d) (hx : α.app d x' = L.app d (α.app d x))
    {T : ((precomp α).obj φ).obj x ⟶ ((precomp α).obj φ).obj x'}
    (hT : Conjugate T (Hom.app F (α.app d x))) :
    Conjugate (((indexed M).map f).toFunctor.map T ≫ (((precomp α).obj φ).iso f x').hom)
      ((((precomp α).obj φ).iso f x).hom ≫ Hom.app F (α.app d' (Q.map f x))) := by
  refine ((Conjugate.map _ hT).comp (((precomp_iso_conjugate α φ f x').trans
    (Conjugate.of_eq_congr (fun w => (φ.iso f w).hom) hx)).trans
      (precomp_iso_conjugate L φ f (α.app d x)).symm)).trans
        ((Conjugate.of_eq (F.naturality f (α.app d x)).symm).trans ?_)
  exact (precomp_iso_conjugate α φ f x).symm.comp
    (app_conjugate_congr F (NatTrans.naturality_apply α f x).symm)

end general

variable {Y : FramedPictureCell}
  {ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj Y)) (cellGroupoids E)}

/-- The twist on the unit squares as a natural family. -/
def gapTwistNat (t : 𝟭 E ≅ 𝟭 E) (c : BoxCell) :
    𝟭 ((indexed (gridDiagram E)).obj (op c) : Cat) ⟶ 𝟭 _ where
  app z := gridDiagram.gapTwist (k := op (BoxCell.toIndex.obj c)) t z
  naturality _ _ f := gridDiagram.gapTwist_naturality t f

/-- A twisted section has its turns' paths equal to the twist. -/
theorem IsTwisted.path_eq_gapTwistNat (hψ : IsTwisted θ ψ) {c : BoxCell} (hc : HasOneGap c)
    (hl : c.cell.len = ![1, 1, 0]) (i : Fin (c.cell.dim + 1))
    (y : (pictureSet (FramedPictureCell.incl.obj Y)).obj
      (op (c.param (OrderHom.const (Fin 1) i)))) :
    ((pictureTurning (FramedPictureCell.incl.obj Y)).path (M := gridDiagram E) ψ hc i y).hom =
      (gapTwistNat θ c).app
        (PseudoSection.paramVal (M := gridDiagram E) ψ (OrderHom.const (Fin 1) i) y) := by
  obtain ⟨n, k, I, hI⟩ := c
  subst hl
  exact eq_gapTwist_of_oneGapValue (hI := fun i _ _ h u => hI i _ _ h u) (hψ.turnsAt i y)

/-- The twist and its inverse cancel after a morphism. -/
theorem comp_gapTwistNat_symm {c : BoxCell} {v w w' : (indexed (gridDiagram E)).obj (op c)}
    (f : v ⟶ w) {f' : v ⟶ w'} (hw : w = w') (hf : Conjugate f' (f ≫ (gapTwistNat θ c).app w)) :
    Conjugate (f' ≫ (gapTwistNat θ.symm c).app w') f := by
  subst hw
  rw [hf.eq]
  exact Conjugate.of_eq ((Category.assoc _ _ _).trans
    ((congrArg (f ≫ ·) (gapTwist_comp_symm θ w)).trans (Category.comp_id f)))

/-- **In a twisted section the candidate is the transport along the turn.** -/
theorem IsTwisted.turnCandidate_conjugate (hψ : IsTwisted θ ψ) {c : BoxCell}
    (hl : c.cell.len = ![1, 1, 0]) (y : (framedSet Y).obj (op c)) :
    Conjugate (turnCandidate θ ((framedShift Y).obj ψ) (hasOneGap_of_len hl) y)
      (PseudoSection.Hom.valApp (PseudoSection.transportHom (M := gridDiagram E) ψ turnForward)
        (e := c) ((framedInclusion Y).app _ y)) :=
  comp_gapTwistNat_symm _
    (congrArg ψ.obj (framedInclusion_turnShift y)).symm
    (framedElementPath_of_picturePath (M := gridDiagram E) ψ (hasOneGap_of_len hl)
      (gapTwistNat θ c) (hψ.path_eq_gapTwistNat (hasOneGap_of_len hl) hl) y)

/-- **The transport along the turn is a turn at every element of every cell.** -/
theorem IsTwisted.isTurn_transportHom (hψ : IsTwisted θ ψ) {e : BoxCell}
    (x : (framedSet Y).obj (op e)) :
    IsTurn θ ((framedShift Y).obj ψ) x
      (PseudoSection.Hom.app (PseudoSection.transportHom (M := gridDiagram E) ψ turnForward)
        ((framedInclusion Y).app (op e) x)) := fun _ hl u =>
  (map_app_precomp (M := gridDiagram E) (framedInclusion Y)
      (PseudoSection.transportHom (M := gridDiagram E) ψ turnForward) u.op x _
      (framedInclusion_turnShift x) (Conjugate.refl _)).trans
    ((Conjugate.refl _).comp (hψ.turnCandidate_conjugate hl ((framedSet Y).map u.op x)).symm)

end HigherFusion

end
