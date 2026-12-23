import Canon.HigherFusion.Ribbon.Proofs.Completion.RotationPaths

/-!
# Invariance under turning the frames

Over a simplex of rotations the turned values on boxes are, straightened along a path of frames,
the values times the operators on parameters.  So for a diagram on boxes with invariant lifts, a
map on framed pictures inverted on boxes stays inverted on boxes after extension to all pictures:
inverting does not depend on the frames.

## Main definitions

* `StatementNotions.RibbonCompletion.slice`: the identification over a simplex of rotations.

## Main results

* `StatementNotions.RibbonCompletion.isWeakEquivalence_precomp_extension_of_framed`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open HigherFusion
open Canon (mapSpace)

noncomputable section

namespace StatementNotions.RibbonCompletion

variable (b : RotationSimplex) (X : FramedPictureCellᵒᵖ ⥤ SSet.{0})

/-- The turned values over a simplex of rotations. -/
abbrev turnedValues : Turnedᵒᵖ ⥤ SSet.{0} :=
  (Turned.twist.op ⋙ X) ⊗ mapSpace.corep (op (gaplessTurned b))

/-- The turned values over a simplex of rotations, summed on boxes. -/
abbrev turnedSlice : BoxCellᵒᵖ ⥤ SSet.{0} :=
  BoxCell.toFramed.op ⋙ Turned.proj.op.lan.obj (turnedValues b X)

/-- The turned cell with an operator, mapped to the cell without gaps. -/
def sliceArrow (J : Cell) (α : Fin (J.dim + 1) →o Fin (b.1 + 1)) :
    turnedAlong b J α ⟶ gaplessTurned b :=
  ⟨emptyFramed (FramedPictureCell.mk J) (FramedPictureCell.mk (gapless b.1)) α, rfl⟩

variable {b X} in
/-- The straightened value over an operator. -/
def slicePoint {J : Cell} (α : Fin (J.dim + 1) →o Fin (b.1 + 1)) {L : SimplexCategoryᵒᵖ}
    (x : (X.obj (op (FramedPictureCell.mk J))).obj L) :
    ((turnedValues b X).obj (op (turnedAlong b J α))).obj L :=
  ((X.map (straighten b J α).hom.op).app L x, (sliceArrow b J α).op)

/-- The summand of an operator in the sum. -/
def sliceSummand (J : Cell) (α : Fin (J.dim + 1) →o Fin (b.1 + 1)) :
    (turnedValues b X).obj (op (turnedAlong b J α)) ⟶
      (Turned.proj.op.lan.obj (turnedValues b X)).obj (op (FramedPictureCell.mk J)) :=
  (Turned.proj.op.lanUnit.app (turnedValues b X)).app (op (turnedAlong b J α))

/-- The summand is the one of the chosen arrows. -/
theorem lanInjection_turnedValues (J : Cell) (α : Fin (J.dim + 1) →o Fin (b.1 + 1)) :
    lanInjection (F := Turned.proj)
        (c := fun σ => (⟨FramedPictureCell.mk J, σ⟩ : Turned))
        (r := fun _ => 𝟙 (FramedPictureCell.mk J)) (turnedValues b X) (pullRot b.2 α) =
      sliceSummand b X J α :=
  (congrArg ((Turned.proj.op.lanUnit.app (turnedValues b X)).app (op (turnedAlong b J α)) ≫ ·)
    ((Turned.proj.op.lan.obj (turnedValues b X)).map_id (op (FramedPictureCell.mk J)))).trans
      (Category.comp_id _)

variable {X}

/-- The straightened values are natural in the simplex. -/
theorem map_slicePoint {J : Cell} (α : Fin (J.dim + 1) →o Fin (b.1 + 1))
    {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : (X.obj (op (FramedPictureCell.mk J))).obj L) :
    slicePoint α ((X.obj (op (FramedPictureCell.mk J))).map f x) =
      ((turnedValues b X).obj (op (turnedAlong b J α))).map f (slicePoint α x) :=
  by
    refine Prod.ext ?_ rfl
    exact NatTrans.naturality_apply (X.map (straighten b J α).hom.op) f x

/-- The straightened values are natural in the operators of cells. -/
theorem map_operator_slicePoint {J K : Cell} (e : CellOperator K J)
    (α : Fin (J.dim + 1) →o Fin (b.1 + 1)) {L : SimplexCategoryᵒᵖ}
    (x : (X.obj (op (FramedPictureCell.mk J))).obj L) :
    slicePoint (α.comp e.1.1) ((X.map (framedOperator e).op).app L x) =
      ((turnedValues b X).map (turnedOperator b e α).op).app L (slicePoint α x) := by
  refine Prod.ext ?_ (Quiver.Hom.unop_inj (hom_ext_of_gapless rfl))
  have h₁ := X.map_comp (framedOperator e).op (straighten b K (α.comp e.1.1)).hom.op
  have h₂ := X.map_comp (straighten b J α).hom.op (Turned.twistMap (turnedOperator b e α)).op
  rw [← op_comp, twist_straighten b e α, op_comp] at h₁
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h₁.symm.trans h₂) L) x

/-- The summands are natural in the operators of cells. -/
theorem sliceSummand_map {J K : Cell} (e : CellOperator K J)
    (α : Fin (J.dim + 1) →o Fin (b.1 + 1)) :
    (turnedValues b X).map (turnedOperator b e α).op ≫ sliceSummand b X K (α.comp e.1.1) =
      sliceSummand b X J α ≫
        (Turned.proj.op.lan.obj (turnedValues b X)).map (framedOperator e).op :=
  (Turned.proj.op.lanUnit.app (turnedValues b X)).naturality (turnedOperator b e α).op

variable (X)

/-- Simplices of the values times operators, as values in the sum. -/
def sliceApp (J : BoxCellᵒᵖ) :
    ((BoxCell.toFramed.op ⋙ X) ⊗ discreteDiagram (operators boxParam ⦋b.1⦌)).obj J ⟶
      (turnedSlice b X).obj J where
  app L := ↾fun p => (sliceSummand b X J.unop.cell p.2.toOrderHom).app L
    (slicePoint p.2.toOrderHom p.1)
  naturality _ L' f := ConcreteCategory.hom_ext _ _ fun ⟨x, α⟩ =>
    (congrArg ((sliceSummand b X J.unop.cell α.toOrderHom).app L')
      (map_slicePoint b α.toOrderHom f x)).trans
        (NatTrans.naturality_apply (sliceSummand b X J.unop.cell α.toOrderHom) f _)

/-- **The identification over a simplex of rotations.** -/
def slice : (BoxCell.toFramed.op ⋙ X) ⊗ discreteDiagram (operators boxParam ⦋b.1⦌) ⟶
    turnedSlice b X where
  app := sliceApp b X
  naturality _ K e := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun ⟨x, α⟩ =>
    (congrArg ((sliceSummand b X K.unop.cell (α.toOrderHom.comp e.unop.1.1)).app L)
      (map_operator_slicePoint b e.unop α.toOrderHom x)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (sliceSummand_map b e.unop α.toOrderHom) L) (slicePoint α.toOrderHom x))

/-- The identification is bijective. -/
theorem isIso_slice : IsIso (slice b X) := by
  have : ∀ J, IsIso ((slice b X).app J) := fun J => by
    have : ∀ L, IsIso (((slice b X).app J).app L) := fun L => by
      refine (isIso_iff_bijective _).2 ?_
      have hb := bijective_lanElement
        (Turned.hasUniqueFactorisations_proj (FramedPictureCell.mk J.unop.cell))
        (turnedValues b X) L
      have hX : ∀ α, Function.Bijective
          ((X.map (straighten b J.unop.cell α).hom.op).app L) := fun α => by
        have : IsIso (straighten b J.unop.cell α).hom.op := inferInstance
        exact (isIso_iff_bijective _).1 inferInstance
      refine (congrArg Function.Bijective (funext fun p => ?_)).mp (hb.comp
        (f := fun p : ((BoxCell.toFramed.op ⋙ X).obj J).obj L ×
            (operators boxParam ⦋b.1⦌).obj J =>
          (⟨pullRot b.2 p.2.toOrderHom, slicePoint p.2.toOrderHom p.1⟩ :
            Σ σ, ((turnedValues b X).obj
              (op (⟨FramedPictureCell.mk J.unop.cell, σ⟩ : Turned))).obj L)) ⟨?_, ?_⟩)
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (lanInjection_turnedValues b X J.unop.cell p.2.toOrderHom) L) _
      · rintro ⟨x, α⟩ ⟨y, β⟩ h
        have key : ∀ (p q : Σ σ, ((turnedValues b X).obj
            (op (⟨FramedPictureCell.mk J.unop.cell, σ⟩ : Turned))).obj L),
            p = q → p.2.2.unop.1.1.tube.param = q.2.2.unop.1.1.tube.param := by
          rintro p q rfl
          rfl
        have key' : ∀ (α β : Fin (J.unop.cell.dim + 1) →o Fin (b.1 + 1))
            (x y : (X.obj (op (FramedPictureCell.mk J.unop.cell))).obj L), α = β →
            (⟨pullRot b.2 α, slicePoint α x⟩ : Σ σ, ((turnedValues b X).obj
              (op (⟨FramedPictureCell.mk J.unop.cell, σ⟩ : Turned))).obj L) =
              ⟨pullRot b.2 β, slicePoint β y⟩ → x = y := by
          rintro α _ x y rfl h
          exact (hX α).1 (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).1
        have hαβ : α.toOrderHom = β.toOrderHom := key _ _ h
        exact Prod.ext (key' _ _ x y hαβ h) (SimplexCategory.Hom.ext _ _ hαβ)
      · have key : ∀ (α : Fin (J.unop.cell.dim + 1) →o Fin (b.1 + 1))
            (σ : C(ExtSimplex J.unop.cell.dim, Matrix.rotationGroup 3))
            (v : ((turnedValues b X).obj
              (op (⟨FramedPictureCell.mk J.unop.cell, σ⟩ : Turned))).obj L),
            σ = pullRot b.2 α → v.2.unop.1.1.tube.param = α →
            ∃ x, (⟨pullRot b.2 α, slicePoint α x⟩ : Σ σ, ((turnedValues b X).obj
              (op (⟨FramedPictureCell.mk J.unop.cell, σ⟩ : Turned))).obj L) = ⟨σ, v⟩ := by
          rintro α _ v rfl hv
          obtain ⟨x, hx⟩ := (hX α).2 v.1
          exact ⟨x, congrArg (Sigma.mk _)
            (Prod.ext hx (Quiver.Hom.unop_inj (hom_ext_of_gapless hv.symm)))⟩
        rintro ⟨σ, v⟩
        obtain ⟨x, hx⟩ := key v.2.unop.1.1.tube.param σ v v.2.unop.2 rfl
        exact ⟨(x, SimplexCategory.Hom.mk v.2.unop.1.1.tube.param), hx⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

variable {X} {X' : FramedPictureCellᵒᵖ ⥤ SSet.{0}}

/-- The identification is natural in the diagram. -/
theorem slice_naturality (g : X ⟶ X') :
    slice b X ≫ Functor.whiskerLeft BoxCell.toFramed.op (Turned.proj.op.lan.map
        (Functor.whiskerLeft Turned.twist.op g ▷ mapSpace.corep (op (gaplessTurned b)))) =
      (Functor.whiskerLeft BoxCell.toFramed.op g ▷
          discreteDiagram (operators boxParam ⦋b.1⦌)) ≫ slice b X' := by
  refine NatTrans.ext (funext fun J => SSet.hom_ext fun L =>
    ConcreteCategory.hom_ext _ _ fun ⟨x, α⟩ => ?_)
  have h₁ : sliceSummand b X J.unop.cell α.toOrderHom ≫ (Turned.proj.op.lan.map
      (Functor.whiskerLeft Turned.twist.op g ▷ mapSpace.corep (op (gaplessTurned b)))).app
        (op (FramedPictureCell.mk J.unop.cell)) =
      (Functor.whiskerLeft Turned.twist.op g ▷ mapSpace.corep (op (gaplessTurned b))).app _ ≫
        sliceSummand b X' J.unop.cell α.toOrderHom :=
    (NatTrans.congr_app (Turned.proj.op.lanUnit.naturality
      (Functor.whiskerLeft Turned.twist.op g ▷ mapSpace.corep (op (gaplessTurned b))))
      (op (turnedAlong b J.unop.cell α.toOrderHom))).symm
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ L)
    (slicePoint α.toOrderHom x)).trans ?_
  refine congrArg ((sliceSummand b X' J.unop.cell α.toOrderHom).app L) ?_
  refine Prod.ext ?_ rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (g.naturality (straighten b J.unop.cell α.toOrderHom).hom.op) L) x

omit b

/-- **A map of diagrams on framed pictures inverted on boxes by a diagram with invariant lifts
stays inverted when extended to all pictures.** -/
theorem isWeakEquivalence_precomp_extension_of_framed {H : BoxCellᵒᵖ ⥤ SSet.{0}}
    (hH : ∀ J, SSet.KanComplex (H.obj J)) (hL : HasInvariantLifts boxParam H) (g : X ⟶ X')
    (hg : HigherCat.IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerLeft BoxCell.toFramed.op g) H)) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft BoxCell.toPicture.op (FramedPictureCell.incl.op.lan.map g)) H) := by
  refine isWeakEquivalence_precomp_extension hH g fun b => ?_
  have := isIso_slice b X
  have := isIso_slice b X'
  rw [isWeakEquivalence_coherentNat_precomp_iff] at hg ⊢
  refine (isWeakEquivalence_precomp_iff_of_arrowIso (Arrow.isoMk
    (asIso (slice b X)) (asIso (slice b X')) (slice_naturality b g)) _).1 ?_
  exact isWeakEquivalence_precomp_whiskerRight_operators
    (Canon.InjectiveReplacement.isInjectivelyFibrant hH) hL.injectiveReplacement _ _ hg

end StatementNotions.RibbonCompletion

end
