import Canon.HigherCat.HomotopyRightKan.Witnesses.Criterion
import Canon.HigherFusion.Ribbon.Category.Sanity
import Canon.HigherFusion.Ribbon.FixedPoint
import Canon.HigherFusion.Ribbon.FixedPoint.RigidBraided.Sanity
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Equivariant
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.TurnedCalculus
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Unique
import Canon.Lemmas.FurtherTheory.RibbonTurns.HalfTurn
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Group
import Canon.Lemmas.HigherFusion.Ribbon.CompleteUnderlying
import Canon.Lemmas.HigherFusion.Ribbon.Examples.FixedPoint
import Canon.Lemmas.HigherFusion.Ribbon.Examples.FlaggedExample
import Canon.Lemmas.HigherFusion.Ribbon.Examples.StrandCount
import Canon.Lemmas.HigherFusion.Ribbon.TwoRepresentables

/-!
# Tests of fixed points

The point and the twice delooped integers are ribbon categories, and every homotopy fixed point is
that of a ribbon category, whose diagram on pictures is unique up to weak equivalence.  This diagram
determines the fixed point up to homotopy, and the integers and the trivial group have different
ones.  A fixed point has a complete underlying category and extends from representables to their
sums; a flagged group is none.  Every rotation acts on the framed pictures by turning their frames,
and a ribbon category identifies its graphical calculus with the turned one.  The turns act on the
calculi of every triple simplicial space, and a space underlies a ribbon category exactly when it is
rigid braided and has a calculus with an equivariance for this action, which then determines the
extension.  The half turn about the axis of composition acts by reversing the two delooping
directions.
-/

namespace HigherFusion.FixedPoint.Sanity

open CategoryTheory Simplicial Opposite HigherBord HigherCat MonoidalCategory
open Category.Sanity

noncomputable section

/-- The point is complete, so ribbon categories exist. -/
theorem isFixedPoint_pointRibbon : pointRibbon.IsFixedPoint := by
  refine .of_reindex isKMonoidal_pointY.1 isKMonoidal_pointY.2 fun K => ?_
  refine isWeakEquivalence_of_subsingleton _
    (fun c => HigherBord.subsingleton_coherentNat _ _ (fun _ q => subsingleton_unit q) c)
    (fun c => HigherBord.subsingleton_coherentNat _ _ (fun _ q => subsingleton_unit q) c)
    fun c => ⟨?_⟩
  exact (coherentNat _ _).map (SimplexCategory.isTerminalZero.from c.unop).op
    (coherentNat.ofNatTrans { app := fun _ => SSet.const PUnit.unit })

/-- The ribbon category of the integers is complete. -/
theorem isFixedPoint_integers : (GroupExample.ribbon ℤ).IsFixedPoint :=
  GroupExample.isFixedPoint_ribbon

/-- The twice delooped integers are a ribbon category. -/
theorem exists_ribbonCategory_integers :
    ∃ D : RibbonCategory, D.toRotatedPictureExtension = GroupExample.ribbon ℤ :=
  GroupExample.isFixedPoint_ribbon

/-- The homotopy fixed points form an ∞-groupoid, since the rigid braided categories do: no fibrant
replacement is needed. -/
theorem kanComplex_homotopyFixedPoints :
    SSet.KanComplex (homotopyFixedPoints Supplements.rotations Supplements.Brd) :=
  have := Supplements.kanComplex_brd
  CobordismLurie.Equivariant.kanComplex_equivariantHom fun _ p =>
    smulApp_universalSpace_injective Supplements.rotations p

/-- Every homotopy fixed point of the rotations on rigid braided monoidal (∞,1)-categories is that
of a ribbon category: a diagram on pictures presents it. -/
theorem exists_ribbonCategory_fixedPoint
    (x : (homotopyFixedPoints Supplements.rotations Supplements.Brd) _⦋0⦌) :
    ∃ D : RibbonCategory, D.fixedPoint = x := by
  obtain ⟨C, hY, ha, hk, hx⟩ := Supplements.exists_extension_presents x
  exact ⟨{ C with
    isKMonoidal := hY
    isComplete := hY.1.2.2.1 (Fin.last 2) le_rfl
    hasAdjoints := ha
    isRightKanExtension := hk
    fixedPoint := x
    presents := hx }, rfl⟩

/-- Two ribbon categories have the same homotopy fixed point, up to homotopy, exactly when their
diagrams on pictures are weakly equivalent: a fixed point determines the diagram presenting it. -/
theorem mk_fixedPoint_eq_iff (D D' : RibbonCategory) :
    SSet.π₀.mk D.fixedPoint = SSet.π₀.mk D'.fixedPoint ↔
      ∃ w : D.G ⟶ cobar D'.G, ∀ J, IsWeakEquivalence (w.app J) :=
  D.presents.mk_eq_iff D'.presents (isInjectivelyFibrant_cobar D'.kanComplex) (cobar.unit D'.G)
    (cobar.isWeakEquivalence_unit_app D'.G)

/-- The homotopy fixed point of a ribbon category is the one that its diagram gives, up to
homotopy. -/
theorem mk_fixedPoint_eq (D : RibbonCategory) : SSet.π₀.mk D.fixedPoint =
    SSet.π₀.mk (Supplements.Brd.fixedPoint (cobar D.G) (Supplements.isCalculusFamily_constant
      D.toRotatedPictureExtension D.isKMonoidal D.hasAdjoints D.isRightKanExtension)) :=
  D.presents.mk_eq (Supplements.presents_fixedPoint _) D.kanComplex

/-- The homotopy fixed point of a twice delooped group is that of the labellings of pictures by the
elements of the group. -/
theorem mk_fixedPoint_group {A : Type} [AddCommGroup A] {D : RibbonCategory}
    (hD : D.toRotatedPictureExtension = GroupExample.ribbon A) : SSet.π₀.mk D.fixedPoint =
      SSet.π₀.mk (Supplements.Brd.fixedPoint (GroupExample.ribbon A).G
        (Supplements.RigidBraided.Sanity.isCalculusFamily_group A)) :=
  D.presents.mk_eq ((congrArg (fun C => Supplements.Presents C.G _) hD).mpr
    ⟨_, 𝟙 _, _, fun _ => isWeakEquivalence_id _, rfl⟩) D.kanComplex

/-- The twice delooped integers and the trivial category have homotopy fixed points in different
components: a diagram does not go with every fixed point. -/
theorem mk_fixedPoint_ne (D D' : RibbonCategory)
    (hD : D.toRotatedPictureExtension = GroupExample.ribbon ℤ)
    (hD' : D'.toRotatedPictureExtension = GroupExample.ribbon PUnit) :
    SSet.π₀.mk D.fixedPoint ≠ SSet.π₀.mk D'.fixedPoint := fun h =>
  Supplements.RigidBraided.Sanity.π₀_mk_group_ne <| congrArg
    (SSet.mapπ₀ (homotopyFixedPoints.forget Supplements.rotations Supplements.Brd))
    ((mk_fixedPoint_group hD').symm.trans (h.symm.trans (mk_fixedPoint_group hD)))

/-- Two flags on each label of a group give a flagged ribbon category that is no ribbon
category: a flagged one need not be complete. -/
theorem not_exists_ribbonCategory_flagged :
    ¬ ∃ D : RibbonCategory, D.toRotatedPictureExtension = FlaggedExample.ribbon (ZMod 2) := by
  rintro ⟨D, hD⟩
  have h := D.isKMonoidal.1.2.2.1 (Fin.last 2) le_rfl
  rw [hD] at h
  exact FlaggedExample.not_satisfiesCSS_category _ h

/-- The rigidity of a ribbon category: its delooping has adjoints. -/
theorem hasAdjoints_underlying (D : RibbonCategory) : HasAdjoints D.Y :=
  D.hasAdjoints

/-- In a complete ribbon category restriction to the operators of cells loses nothing out of the
pictures into two cells: extension is asked at representables only, and passes to their sums. -/
theorem isWeakEquivalence_reindex_two {C : RotatedPictureExtension} (hC : C.IsFixedPoint)
    (K L : FramedPictureCell) :
    IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op
      (pairSum (yoneda.obj K) (yoneda.obj L) ⋙ SimplicialObject.const Type)
      (FramedPictureCell.incl.op ⋙ C.G)) :=
  isWeakEquivalence_reindex_pair (fun _ => C.kanComplex _)
    ((isHomotopyRightKanExtension_id_iff (f := BoxCell.toFramed)
      (G := FramedPictureCell.incl.op ⋙ C.G) fun _ => C.kanComplex _).1 hC.isRightKanExtension)
    K L

/-- A fixed point has a complete underlying category: at every level of the delooping directions
the map from objects to invertible morphisms is a weak equivalence. -/
theorem isWeakEquivalence_toInvSpace_of_isFixedPoint {C : RotatedPictureExtension}
    (hC : C.IsFixedPoint) (k : Fin 3 → SimplexCategory) :
    IsWeakEquivalence (toInvSpace (C.Y.slice (Fin.last 2) (zeroAfter (Fin.last 2) k))) :=
  hC.isWeakEquivalence_toInvSpace k

/-- Two flags on each label of a group give a flagged ribbon category that is not complete: being
complete is more than being flagged. -/
theorem not_isFixedPoint_flagged : ¬ (FlaggedExample.ribbon (ZMod 2)).IsFixedPoint :=
  fun h => FlaggedExample.not_satisfiesCSS_category _ (h.isKMonoidal.1.2.2.1 (Fin.last 2) le_rfl)

/-- The values of the flagged category of the integers extend to all pictures and are no graphical
calculus: being the Kan extension from the cells is more than extending the values on them. -/
theorem not_isRightKanExtension_flagged :
    ¬ IsHomotopyRightKanExtension BoxCell.toFramed
      (𝟙 (BoxCell.toFramed.op ⋙ FramedPictureCell.incl.op ⋙ (FlaggedExample.ribbon ℤ).G)) :=
  fun h => FlaggedExample.not_isWeakEquivalence_reindex
    ((isHomotopyRightKanExtension_id_iff (f := BoxCell.toFramed)
      (G := FramedPictureCell.incl.op ⋙ (FlaggedExample.ribbon ℤ).G)
      fun _ => (FlaggedExample.ribbon ℤ).kanComplex _).1 h
      (FramedPictureCell.mk FlaggedExample.pointBox))

/-- A flagged ribbon category whose underlying category has no adjoints is not complete. -/
theorem not_isFixedPoint_of_not_hasAdjoints (C : RotatedPictureExtension) (h : ¬ HasAdjoints C.Y) :
    ¬ C.IsFixedPoint :=
  fun hC => h hC.hasAdjoints

/-- For every rotation and every cell some picture only turns the frame by that rotation. -/
theorem exists_turningPicture (r : Matrix.rotationGroup 3) (J : PictureCell) :
    ∃ f : J ⟶ J, Picture.tube f = 𝟙 J.cell ∧ ∀ s, Picture.rot f s = r := by
  obtain ⟨γ⟩ := FusionFieldTheory.joined_one_rotationGroup 3 r
  have hU : (𝟙 J.cell : TubeMap J.cell J.cell).U = J.cell.tubeSpace := TubeMap.id_U J.cell
  have hγ : Continuous fun t => rotationMatrix (γ t) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous)
  have hf : IsFraming (𝟙 J.cell) (ContinuousMap.const _ r)
      (J.cell.tubeSpace.indicator fun _ t => rotationMatrix (γ t)) := by
    refine ⟨fun x hx t => ?_, ?_, fun x hx => ?_, fun x hx t _ => ?_, fun x hx => ?_⟩
    · rw [Set.indicator_of_notMem (hU ▸ hx)]
      rfl
    · exact (hγ.comp continuous_snd).continuousOn.congr fun p hp =>
        congrFun (Set.indicator_of_mem (hU.le hp.1) _) p.2
    · rw [Set.indicator_of_mem (hU.le hx)]
      rw [γ.source]
      exact (TubeMap.spaceJacobian_indicator_fst (TubeMap.id J.cell).isOpen hx).symm
    · rw [Set.indicator_of_mem (hU.le hx)]
      exact lt_of_lt_of_eq one_pos (γ t).2.symm
    · rw [Set.indicator_of_mem (hU.le hx)]
      exact congrArg rotationMatrix γ.target
  exact ⟨⟨(𝟙 J.cell, ContinuousMap.const _ r, _), hf⟩, rfl, fun _ => rfl⟩

/-- The action of the rotations and its fixed points: a rotation turns framed pictures into framed
pictures by conjugation with pictures that only turn the frames by it, an autofunctor of the
framed pictures, and in a ribbon category the graphical calculus is isomorphic to its turned
one. -/
theorem exists_rotationAction (D : RibbonCategory) (r : Matrix.rotationGroup 3) :
    ∃ (Φ : FramedPictureCell ⥤ FramedPictureCell)
      (η : FramedPictureCell.incl ≅ Φ ⋙ FramedPictureCell.incl),
      (∀ J, Φ.obj J = J) ∧ (∀ J s, Picture.rot (η.hom.app J) s = r) ∧
        Nonempty (Φ.op ⋙ FramedPictureCell.incl.op ⋙ D.G ≅ FramedPictureCell.incl.op ⋙ D.G) := by
  choose f hf hr using fun J : FramedPictureCell => exists_turningPicture r (PictureCell.mk J.cell)
  let e : ∀ J : FramedPictureCell, FramedPictureCell.incl.obj J ≅ FramedPictureCell.incl.obj J :=
    fun J => @asIso _ _ _ _ (f J) (isIso_of_tube_eq_id (f J) (hf J))
  have hinv : ∀ J s, Picture.rot (e J).inv s = r⁻¹ := by
    intro J s
    have h := DFunLike.congr_fun (congrArg Picture.rot (e J).hom_inv_id) s
    rw [Picture.Sanity.comp_rot] at h
    change Picture.rot (e J).inv (ExtSimplex.map (Picture.tube (f J)).param s) *
      Picture.rot (f J) s = 1 at h
    have hp : ExtSimplex.map (Picture.tube (f J)).param s = s := by
      rw [hf J]
      exact ExtSimplex.map_id s
    exact eq_inv_of_mul_eq_one_left
      ((congrArg₂ (fun a b => Picture.rot (e J).inv a * b) hp (hr J s)).symm.trans h)
  have hconj : ∀ {J K : FramedPictureCell} (g : J ⟶ K),
      Picture.rot ((e J).inv ≫ FramedPictureCell.incl.map g ≫ (e K).hom) = 1 := by
    intro J K g
    refine ContinuousMap.ext fun s => ?_
    rw [Picture.Sanity.comp_rot, Picture.Sanity.comp_rot,
      show Picture.rot (FramedPictureCell.incl.map g) = 1 from g.2, ContinuousMap.one_apply,
      ContinuousMap.one_apply, mul_one, hinv]
    exact Eq.trans (congrArg (· * r⁻¹) (show Picture.rot (e K).hom _ = r from hr K _))
      (mul_inv_cancel r)
  let Φ : FramedPictureCell ⥤ FramedPictureCell :=
    { obj := fun J => J
      map := fun {J K} g => ⟨(e J).inv ≫ FramedPictureCell.incl.map g ≫ (e K).hom, hconj g⟩
      map_id := fun J => Subtype.ext (by
        change (e J).inv ≫ FramedPictureCell.incl.map (𝟙 J) ≫ (e J).hom = 𝟙 _
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id])
      map_comp := fun {J K L} g g' => Subtype.ext (by
        change (e J).inv ≫ FramedPictureCell.incl.map (g ≫ g') ≫ (e L).hom =
          ((e J).inv ≫ FramedPictureCell.incl.map g ≫ (e K).hom) ≫
            ((e K).inv ≫ FramedPictureCell.incl.map g' ≫ (e L).hom)
        simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]) }
  let η : FramedPictureCell.incl ≅ Φ ⋙ FramedPictureCell.incl :=
    NatIso.ofComponents e fun {J K} g => by
      change FramedPictureCell.incl.map g ≫ (e K).hom =
        (e J).hom ≫ (e J).inv ≫ FramedPictureCell.incl.map g ≫ (e K).hom
      rw [Iso.hom_inv_id_assoc]
  exact ⟨Φ, η, fun _ => rfl, fun J s => hr J s, ⟨Functor.isoWhiskerRight (NatIso.op η) D.G⟩⟩

/-- The action is defined on all calculi, fixed or not: each path of rotations from the identity
turns a calculus of a triple simplicial space into a calculus of the same space, the paths act
through their product and the constant path does nothing. -/
theorem exists_turnAction_calculi {Y : NUpleSimplicialSpace.{0} 3}
    (Γ : FramedPictureKanExtension Y) (q r : FurtherTheory.RibbonTurns.framePaths) :
    (∃ Γ' : FramedPictureKanExtension Y,
      Γ'.G = (FurtherTheory.RibbonTurns.turnFramed q).op ⋙ Γ.G) ∧
      FurtherTheory.RibbonTurns.turnFramed 1 = 𝟭 FramedPictureCell ∧
      FurtherTheory.RibbonTurns.turnFramed (q * r) =
        FurtherTheory.RibbonTurns.turnFramed r ⋙ FurtherTheory.RibbonTurns.turnFramed q :=
  ⟨FurtherTheory.RibbonTurns.exists_turnedCalculus Γ q,
    FurtherTheory.RibbonTurns.turnFramed_one, FurtherTheory.RibbonTurns.turnFramed_mul q r⟩

/-- A ribbon category is the same as a rigid braided category whose calculus is equivariant for
the turns: an isomorphism with each turned calculus, coherent in families of turns. -/
theorem exists_ribbonCategory_iff_equivariant (Y : NUpleSimplicialSpace.{0} 3) :
    (∃ D : RibbonCategory, D.Y = Y) ↔ IsKMonoidal 2 0 Y ∧ HasAdjoints Y ∧
      ∃ Γ : FramedPictureKanExtension Y,
        Nonempty (FurtherTheory.RibbonTurns.Equivariance Γ.G) :=
  FurtherTheory.RibbonTurns.exists_ribbonCategory_iff Y

/-- The extension of a ribbon category is no more than the equivariance of its calculus. -/
theorem extend_equivariance (D : RibbonCategory) :
    (FurtherTheory.RibbonTurns.Equivariance.ofExtension D.G).extend = D.G :=
  FurtherTheory.RibbonTurns.extend_ofExtension D.G

/-- The half turn about the axis of composition acts by opposites (Lurie, Remark 4.4.10 (i)): in a
ribbon category the values on cells are identified, naturally in the operators, with those on the
cells in which the two delooping directions run backwards and the direction of composition
forwards. -/
theorem exists_halfTurn_reversal (D : RibbonCategory) :
    (∀ {J K : BoxCell} (e : J ⟶ K) (j : Fin (J.cell.len 0 + 1)),
      ((FurtherTheory.RibbonTurns.flipDirections.map e).1.2 0 j : ℕ) +
        (e.1.2 0 (Fin.rev j) : ℕ) = K.cell.len 0) ∧
      (∀ {J K : BoxCell} (e : J ⟶ K) (j : Fin (J.cell.len 1 + 1)),
        ((FurtherTheory.RibbonTurns.flipDirections.map e).1.2 1 j : ℕ) +
          (e.1.2 1 (Fin.rev j) : ℕ) = K.cell.len 1) ∧
      (∀ {J K : BoxCell} (e : J ⟶ K) (j : Fin (J.cell.len 2 + 1)),
        ((FurtherTheory.RibbonTurns.flipDirections.map e).1.2 2 j : ℕ) = (e.1.2 2 j : ℕ)) ∧
      Nonempty ((FurtherTheory.RibbonTurns.flipDirections ⋙ BoxCell.toPicture).op ⋙ D.G ≅
        BoxCell.toPicture.op ⋙ D.G) := by
  refine ⟨fun {J K} e j => ?_, fun {J K} e j => ?_, fun _ _ => rfl,
    ⟨(Functor.isoWhiskerRight (NatIso.op FurtherTheory.RibbonTurns.halfTurnIso) D.G).symm⟩⟩
  · exact (congrArg (· + _) (Fin.val_rev _)).trans
      ((by omega : ∀ a n : ℕ, a < n + 1 → n + 1 - (a + 1) + a = n) _ _ (e.1.2 0 (Fin.rev j)).isLt)
  · exact (congrArg (· + _) (Fin.val_rev _)).trans
      ((by omega : ∀ a n : ℕ, a < n + 1 → n + 1 - (a + 1) + a = n) _ _ (e.1.2 1 (Fin.rev j)).isLt)

end

end HigherFusion.FixedPoint.Sanity
