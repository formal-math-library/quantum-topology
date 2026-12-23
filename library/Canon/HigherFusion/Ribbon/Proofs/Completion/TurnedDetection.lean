import Canon.HigherFusion.Ribbon.Proofs.Completion.CoherentExtensionFibrant
import Canon.HigherFusion.Ribbon.Proofs.Completion.Turned
import Canon.HigherFusion.Ribbon.Proofs.FramedDetection

/-!
# Turned maps are detected over simplices of rotations

A framed picture into a cell without gaps is an operator on the parameters, so the turned cells
without gaps are coreflective in the turned cells.  Hence a map extended to all pictures and
restricted to boxes is inverted as soon as its turnings are, over each simplex of rotations.

## Main definitions

* `StatementNotions.RibbonCompletion.gaplessTurned`

## Main results

* `StatementNotions.RibbonCompletion.isWeakEquivalence_precomp_extension`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open HigherFusion
open Canon (mapSpace)

noncomputable section

namespace StatementNotions.RibbonCompletion

/-- A simplex of rotations. -/
abbrev RotationSimplex : Type :=
  Σ n : ℕ, C(ExtSimplex n, Matrix.rotationGroup 3)

/-- The cell without gaps turned by a simplex of rotations. -/
abbrev gaplessTurned (b : RotationSimplex) : Turned :=
  ⟨FramedPictureCell.mk (gapless b.1), b.2⟩

/-- The turned cells without gaps, as a category. -/
abbrev GaplessTurned : Type :=
  InducedCategory Turnedᵒᵖ fun b : RotationSimplex => op (gaplessTurned b)

/-- The framed picture without strands over an operator. -/
def emptyFramed (J K : FramedPictureCell) (p : Fin (J.cell.dim + 1) →o Fin (K.cell.dim + 1)) :
    J ⟶ K :=
  ⟨emptyPicture (FramedPictureCell.incl.obj J) (FramedPictureCell.incl.obj K) p 1, rfl⟩

/-- Turned pictures into a cell without gaps with the same operator are equal. -/
theorem hom_ext_of_gapless {T : Turned} {b : RotationSimplex} {f g : T ⟶ gaplessTurned b}
    (h : f.1.1.tube.param = g.1.1.tube.param) : f = g :=
  Subtype.ext (Subtype.ext (picture_ext_of_empty (U_eq_empty_of_gapless f.1.1)
    (U_eq_empty_of_gapless g.1.1) h (f.1.2.trans g.1.2.symm)))

/-- The operator of a composite turned picture. -/
theorem param_comp {S T U : Turned} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).1.1.tube.param = g.1.1.tube.param.comp f.1.1.tube.param :=
  rfl

/-- Maps into a turned cell without gaps are those out of the one of the same rotations. -/
def gaplessTurnedEquiv (b : GaplessTurned) (T : Turnedᵒᵖ) :
    ((inducedFunctor fun b : RotationSimplex => op (gaplessTurned b)).obj b ⟶ T) ≃
      (b ⟶ (⟨T.unop.base.cell.dim, T.unop.rot⟩ : GaplessTurned)) where
  toFun f := InducedCategory.homMk (Quiver.Hom.op
    (⟨emptyFramed (FramedPictureCell.mk (gapless T.unop.base.cell.dim))
      (FramedPictureCell.mk (gapless b.1)) f.unop.1.1.tube.param, f.unop.2⟩ :
      gaplessTurned ⟨T.unop.base.cell.dim, T.unop.rot⟩ ⟶ gaplessTurned b))
  invFun g := ((⟨emptyFramed T.unop.base (FramedPictureCell.mk (gapless T.unop.base.cell.dim))
      OrderHom.id, (pullRot_id T.unop.rot).symm⟩ :
      T.unop ⟶ gaplessTurned ⟨T.unop.base.cell.dim, T.unop.rot⟩) ≫ g.hom.unop).op
  left_inv f := Quiver.Hom.unop_inj (hom_ext_of_gapless (by
    refine (param_comp _ _).trans ?_
    exact OrderHom.comp_id f.unop.1.1.tube.param))
  right_inv g := InducedCategory.hom_ext (Quiver.Hom.unop_inj (hom_ext_of_gapless (by
    refine (param_comp _ _).trans ?_
    exact OrderHom.comp_id g.hom.unop.1.1.tube.param)))

/-- The identification is natural in the cell without gaps. -/
theorem gaplessTurnedEquiv_naturality (a b : GaplessTurned) (T : Turnedᵒᵖ) (f : a ⟶ b)
    (g : (inducedFunctor fun b : RotationSimplex => op (gaplessTurned b)).obj b ⟶ T) :
    gaplessTurnedEquiv a T
        ((inducedFunctor fun b : RotationSimplex => op (gaplessTurned b)).map f ≫ g) =
      f ≫ gaplessTurnedEquiv b T g :=
  InducedCategory.hom_ext (Quiver.Hom.unop_inj (hom_ext_of_gapless rfl))

variable {X X' : FramedPictureCellᵒᵖ ⥤ SSet.{0}}

/-- **Extended maps are inverted on boxes as soon as the turned maps are over each simplex of
rotations.** -/
theorem isWeakEquivalence_precomp_extension {H : BoxCellᵒᵖ ⥤ SSet.{0}}
    (hH : ∀ J, SSet.KanComplex (H.obj J)) (g : X ⟶ X')
    (h : ∀ b : RotationSimplex, HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft BoxCell.toFramed.op (Turned.proj.op.lan.map
        (Functor.whiskerLeft Turned.twist.op g ▷ mapSpace.corep (op (gaplessTurned b))))) H)) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft BoxCell.toPicture.op (FramedPictureCell.incl.op.lan.map g)) H) := by
  let Z := coherentRan BoxCell.toFramed.op H
  have hZ : Canon.IsInjectivelyFibrant Z := isInjectivelyFibrant_coherentRan _ hH
  have hZ' : Canon.IsInjectivelyFibrant (Turned.proj.op ⋙ Z) :=
    isInjectivelyFibrant_comp_of_factorisation
      (fun J => ⟨_, _, _, Turned.hasUniqueFactorisations_proj J⟩) hZ
  have hd := isWeakEquivalence_precomp_of_adjunction
    (Adjunction.adjunctionOfEquivRight gaplessTurnedEquiv gaplessTurnedEquiv_naturality) hZ'
    (Functor.whiskerLeft Turned.twist.op g) fun b => by
      obtain ⟨e⟩ := nonempty_arrowIso_lan_map Turned.proj.op
        (Functor.whiskerLeft Turned.twist.op g ▷ mapSpace.corep (op (gaplessTurned b))) Z
      exact (isWeakEquivalence_iff_of_arrowIso e).1
        ((isWeakEquivalence_precomp_coherentRan_iff _ _).2 (h b))
  refine (isWeakEquivalence_precomp_coherentRan_iff (H := H) BoxCell.toFramed.op
    (Functor.whiskerLeft FramedPictureCell.incl.op (FramedPictureCell.incl.op.lan.map g))).1 ?_
  obtain ⟨e⟩ := nonempty_arrowIso_lan_map Turned.proj.op (Functor.whiskerLeft Turned.twist.op g) Z
  obtain ⟨i⟩ := Turned.nonempty_arrowIso_restrict_lan g
  exact (isWeakEquivalence_precomp_iff_of_arrowIso i Z).1
    ((isWeakEquivalence_iff_of_arrowIso e).2 hd)

end StatementNotions.RibbonCompletion

end
