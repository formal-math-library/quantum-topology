/-
Values of coloured boundaries along parameters, against those of the cells they are joined to.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.JoinedPins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ReferenceHalves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.LoopColours
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.StillJoined
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.StillTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point

/-!
# Transported families

Boundaries over parameters are maps into the power by the parameters, where a value is a cell up
to homotopy of the whole family: so it keeps the loops of all parameters, up to one conjugation.
Boundaries joined over rows which stand still stay so in the power. So the value along the
parameters of coloured boundaries on curves whose colours are constant in space, at any row of any
label, is that of the cells they are joined to, moved by the comparisons of the two ends.

## Main results

* `FusionFieldTheory.CircleValue.IsJoinedStill.exists_familyHomotopy`: **joined in powers.**
* `FusionFieldTheory.CircleValue.exists_rowValue_transportedFamily`: **transported families.**
* `FusionFieldTheory.SelectedPointData.exists_rowValue_colouredLoop`: **coloured loops.**
-/

open CategoryTheory Simplicial Opposite Canon.Bordism
open MonoidalCategory (tensorRight tensoringRight)
open MonoidalClosed (pre)
open HigherCat hiding cellIndex pinned mapSpace decalage
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast colouredFrameType)
open FusionFieldTheory.Codiagonal (joinIndex joinRight onLevels shiftLevels colLevels lineIndex
  pointIndex)
open FusionFieldTheory.Extension
open SimplexCategory (δ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Family

open MonoidalCategory CartesianMonoidalCategory MonoidalClosed

variable {J : Type} [SmallCategory J] {X Y Y' : J ⥤ SSet.{0}} {S K K' : SSet.{0}}

/-- A family pulled back along a map of parameters, in the power by the new ones. -/
theorem familyHom_parameters (Φ : X ⋙ tensorRight S ⟶ Y) (l : K ⟶ S) :
    familyHom (Functor.whiskerLeft X ((tensoringRight SSet.{0}).map l) ≫ Φ) (𝟙 K) =
      familyHom Φ l := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change curry ((β_ K (X.obj d)).hom ≫ X.obj d ◁ 𝟙 K ≫ X.obj d ◁ l ≫ Φ.app d) = _
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

/-- The power restricted along parameters has the restricted family. -/
theorem familyHom_restrict (Φ : X ⋙ tensorRight S ⟶ Y) (l : K ⟶ S) (l' : K' ⟶ K) :
    familyHom Φ l ≫ Functor.whiskerLeft Y (pre l') = familyHom Φ (l' ≫ l) := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change curry _ ≫ (pre l').app (Y.obj d) = curry _
  rw [curry_pre_app, MonoidalCategory.whiskerLeft_comp,
    BraidedCategory.braiding_naturality_left_assoc,
    Category.assoc]

/-- A map into the power is the family it gives. -/
theorem familyHom_uncurryFamily (V : X ⟶ Y ⋙ ihom S) :
    familyHom (uncurryFamily V) (𝟙 S) = V := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change curry ((β_ S (X.obj d)).hom ≫ X.obj d ◁ 𝟙 S ≫ (β_ (X.obj d) S).hom ≫
    uncurry (V.app d)) = V.app d
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, SymmetricCategory.symmetry_assoc,
    curry_uncurry]

/-- A homotopy of families on parameters, read with the time before the parameters. -/
def timeFamily (H : (X ⋙ tensorRight K) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y) :
    (X ⋙ tensorRight (Δ[1] : SSet.{0})) ⋙ tensorRight K ⟶ Y where
  app d := lift (fst _ _ ▷ K) (fst _ _ ≫ snd _ _) ≫ H.app d
  naturality d d' a := by
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (H.naturality a))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ H.app d') ?_
    change ((X.map a ▷ (Δ[1] : SSet.{0})) ▷ K) ≫ lift (fst _ _ ▷ K) (fst _ _ ≫ snd _ _) =
      lift (fst _ _ ▷ K) (fst _ _ ≫ snd _ _) ≫ (X.map a ▷ K) ▷ (Δ[1] : SSet.{0})
    ext <;> simp

/-- At an end of time it is the family at that end. -/
theorem familyHom_timeFamily_end
    {H : (X ⋙ tensorRight K) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y}
    {A : X ⋙ tensorRight K ⟶ Y} {v : (Δ[1] : SSet.{0}) _⦋0⦌}
    (h : ∀ d, lift (𝟙 _) (SSet.const v) ≫ H.app d = A.app d)
    (d : J) :
    lift (𝟙 (X.obj d)) (SSet.const v) ≫
        (familyHom (timeFamily H) (𝟙 K)).app d = (familyHom A (𝟙 K)).app d := by
  change _ ≫ curry _ = curry _
  rw [← curry_natural_left, ← h d]
  refine congrArg curry ?_
  simp only [timeFamily, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have key : K ◁ lift (𝟙 (X.obj d)) (SSet.const v) ≫
      (β_ K (X.obj d ⊗ (Δ[1] : SSet.{0}))).hom ≫
        lift (fst (X.obj d) (Δ[1] : SSet.{0}) ▷ K) (fst _ _ ≫ snd _ _) =
      (β_ K (X.obj d)).hom ≫ lift (𝟙 (X.obj d ⊗ K)) (SSet.const v) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
    · simp [SSet.comp_const]
  exact (reassoc_of% key) (H.app d)

end Family

end FusionFieldTheory.Extension

namespace FusionFieldTheory.CircleValue

section Joined

open MonoidalCategory CartesianMonoidalCategory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {X : Local.Diagram 1} {K : SSet.{0}}
  {φ : forgetLast ⋙ X ⟶ model C}
  {A B : joinIndex ⋙ (X ⋙ tensorRight K) ⟶ onLevels shiftLevels ⋙ model C}

/-- **Joined in powers.**  Families joined over rows which stand still and forget the parameters
are joined in the power by the parameters over the constant rows. -/
theorem IsJoinedStill.exists_familyHomotopy
    (h : IsJoinedStill p (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj X K) ≫ φ) A B) :
    ∃ H : joinIndex ⋙ (X ⋙ tensorRight (Δ[1] : SSet.{0})) ⟶
        onLevels shiftLevels ⋙ (model C ⋙ ihom K),
      (∀ d, SSet.ι₀ ≫ H.app d = (familyHom (X := joinIndex ⋙ X) A (𝟙 K)).app d) ∧
        (∀ d, SSet.ι₁ ≫ H.app d = (familyHom (X := joinIndex ⋙ X) B (𝟙 K)).app d) ∧
        H ≫ headRestrict (model C ⋙ ihom K) =
          pointFrom _ ≫ unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) K ∧
        H ≫ tailRestrict (model C ⋙ ihom K) =
          Functor.whiskerRight joinRight (X ⋙ tensorRight (Δ[1] : SSet.{0})) ≫
            Functor.whiskerLeft forgetLast (Canon.mapSpace.proj X Δ[1]) ≫
              φ ≫ constPower (model C) K := by
  obtain ⟨H, h₀, h₁, hh, ht⟩ := h
  refine ⟨familyHom (timeFamily (X := joinIndex ⋙ X) H) (𝟙 K),
    familyHom_timeFamily_end (X := joinIndex ⋙ X) (H := H) (A := A)
      (v := SSet.stdSimplex.obj₀Equiv.symm 0) h₀,
    familyHom_timeFamily_end (X := joinIndex ⋙ X) (H := H) (A := B)
      (v := SSet.stdSimplex.obj₀Equiv.symm 1) h₁, ?_, ?_⟩
  · refine (familyHom_comp _ (headRestrict (model C)) _).symm.trans ?_
    refine (congrArg (familyHom · (𝟙 K)) (?_ : _ = Canon.mapSpace.proj _ K ≫
      pointFrom (joinIndex ⋙ (X ⋙ tensorRight (Δ[1] : SSet.{0}))) ≫ unitVertices C p)).trans
        ((familyHom_proj _ _).trans (Category.assoc _ _ _))
    refine NatTrans.ext (funext fun d ↦ ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.congr_app hh d)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (unitVertices C p).app d)
      (toUnit_unique _ _)).trans (Category.assoc _ _ _))
  · refine (familyHom_comp _ (tailRestrict (model C)) _).symm.trans ?_
    refine (congrArg (familyHom · (𝟙 K)) (?_ : _ = Canon.mapSpace.proj _ K ≫
      Functor.whiskerRight joinRight (X ⋙ tensorRight (Δ[1] : SSet.{0})) ≫
        Functor.whiskerLeft forgetLast (Canon.mapSpace.proj X Δ[1]) ≫ φ)).trans
          ((familyHom_proj _ _).trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
    refine NatTrans.ext (funext fun d ↦ ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.congr_app ht d)).trans ?_)
    have key : ∀ {U V : SSet.{0}} (f : U ⟶ V) {Z : SSet.{0}} (g : V ⟶ Z),
        lift (fst U (Δ[1] : SSet.{0}) ▷ K) (fst _ _ ≫ snd _ _) ≫
          (f ▷ K) ▷ (Δ[1] : SSet.{0}) ≫ fst _ _ ≫ fst _ _ ≫ g =
        fst _ K ≫ f ▷ (Δ[1] : SSet.{0}) ≫ fst _ _ ≫ g := fun f _ g ↦ by simp
    exact key (X.map (joinRight.app d)) (φ.app d)

end Joined

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {X : Local.Diagram 1} {K : SSet.{0}}
  {φ : forgetLast ⋙ X ⟶ model C}
  {A B : joinIndex ⋙ (X ⋙ tensorRight K) ⟶ onLevels shiftLevels ⋙ model C}
  {m : ℕ} {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom K))}
  {e a b : LabelBicat hM (m : SegalGamma)}
  {u : levelPoint (pinned (labelCells (model C ⋙ ihom K) m)) 0}

/-- **Transported families.**  A value along the parameters at a row is that of the family joined
to it over rows which stand still, moved by the comparisons at the two ends. -/
theorem exists_rowValue_transportedFamily
    (h : IsJoinedStill p (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj X K) ≫ φ) A B)
    (hu : imageAt (pinnedι _) u = headValue
      ((unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) K).app
          (Index.mk m (cellIndex 0 0)) ≫
        (model C ⋙ ihom K).map (headCell m 0 0)) 0)
    {κ : (X.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {R : a ⟶ b}
    (hR : mapPoint (pinnedι _) R.edge =
      (curveCells (φ ≫ constPower (model C) K) m 1 0).app (op ⦋0⦌) κ)
    {Fa : e ⟶ a} {Fb : e ⟶ b} {V : Fa ≫ R ⟶ Fb}
    (hV : IsRowValue (familyHom (X := joinIndex ⋙ X) A (𝟙 K)) u κ V) :
    ∃ (Fa' : e ⟶ a) (Fb' : e ⟶ b) (wa : Fa ≅ Fa') (wb : Fb ≅ Fb'),
      IsRowValue (familyHom (X := joinIndex ⋙ X) B (𝟙 K)) u κ
        (wa.inv ▷ R ≫ V ≫ wb.hom) := by
  obtain ⟨H, h₀, h₁, hh, ht⟩ := h.exists_familyHomotopy
  have hH := isStrictBoundary_of_eq
    (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj X Δ[1]) ≫ φ ≫ constPower (model C) K)
    H _ hh ht m
  have hmark : markOf (pinnedMark _) u = e.mark := by
    have he : startOf Fa.edge = u := (congrArg (levelMap · Fa.edge) (by decide)).trans
      ((hV.isBoundary.1.column 0).trans (degenerateColumn_zero _))
    exact he ▸ Fa.start_eq
  obtain ⟨Fa', wa, hFa', hwa⟩ := exists_stillTransport hH hu h₀ h₁ hmark
    (imageAt_ends_of_row hR).1 hV.isBoundary.1
  obtain ⟨Fb', wb, hFb', hwb⟩ := exists_stillTransport hH hu h₀ h₁ hmark
    (imageAt_ends_of_row hR).2 hV.isBoundary.2
  exact ⟨Fa', Fb', wa, wb, hV.stillTransport hH hu h₀ h₁ hR hwa hwb hFa' hFb'⟩

omit X K φ A B hM in
/-- **Coloured families.**  Where coloured boundaries are joined over still rows, on curves with
colours constant in space, to the family pulled back along parameters, their value along the
parameters at a row is that of the family, moved by the comparisons at the two ends. -/
theorem exists_rowValue_colouredFamily (hC : IsTarget C) {Y : Type} [TopologicalSpace Y]
    {K L : SSet.{0}} {φ : forgetLast ⋙ curves ⟶ model C}
    {W : joinIndex ⋙ (curves ⋙ tensorRight K) ⟶ onLevels shiftLevels ⋙ model C}
    {W' : joinIndex ⋙ CobordismLow.Opens.fieldBord (colouredFrameType Y) ⟶
      onLevels shiftLevels ⋙ model C}
    {k : L ⟶ extComplex Y} {l : L ⟶ K}
    (hj : IsJoinedStill p (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves L) ≫ φ)
      (Functor.whiskerLeft joinIndex (colourCurves k) ≫ W')
      (Functor.whiskerLeft joinIndex
        (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l)) ≫ W))
    {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom L))}
    {e a b : LabelBicat hM (m : SegalGamma)}
    {u : levelPoint (pinned (labelCells (model C ⋙ ihom L) m)) 0}
    (hu : imageAt (pinnedι _) u = headValue
      ((unitVertices C p ≫ constPower (onLevels colLevels ⋙ model C) L).app
          (Index.mk m (cellIndex 0 0)) ≫
        (model C ⋙ ihom L).map (headCell m 0 0)) 0)
    {κ : (curves.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {R : a ⟶ b}
    (hR : mapPoint (pinnedι _) R.edge =
      (curveCells (φ ≫ constPower (model C) L) m 1 0).app (op ⦋0⦌) κ)
    {Fa : e ⟶ a} {Fb : e ⟶ b} {V : Fa ≫ R ⟶ Fb}
    (hV : IsRowValue (familyHom (X := joinCurves) W l) u κ V) :
    ∃ (Fa' : e ⟶ a) (Fb' : e ⟶ b) (wa : Fa ≅ Fa') (wb : Fb ≅ Fb'),
      IsRowValue (familyHom (X := joinCurves)
        (Functor.whiskerLeft joinIndex (colourCurves k) ≫ W') (𝟙 L)) u κ
          (wa.inv ▷ R ≫ V ≫ wb.hom) := by
  refine exists_rowValue_transportedFamily (X := curves) (hj.symm hC) hu hR ?_
  rw [← familyHom_parameters (X := joinCurves) W l] at hV
  exact hV

end FusionFieldTheory.CircleValue

namespace FusionFieldTheory

open CircleValue (curves joinCurves colourCurves IsJoinedStill)
open HigherBord
open TensorCat hiding IsInvertible
open TensorCat.FinTensorCat (vect)
open HigherCat.NUpleSimplicialSpace (truncation)
open TwoDim
open CobordismGeneral.Values (planeVertex)
open FusionFieldTheory.Dualizable (labelReading)

/-- The top of a square of curves is carried to the top of their images. -/
theorem TwoDim.imageCurve_topCurve {F : Local.Diagram 1} (q : curves ⟶ F)
    (s : Slices.directionSimplices _⦋0⦌) :
    imageCurve q (TwoDim.topCurve (𝟙 curves) s) = TwoDim.topCurve q s :=
  rfl

/-- **The cells of curves in powers.**  Along parameters over lifts they are the collapsed family
restricted along them. -/
theorem LiftFamily.familyHom_joinCells {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
    {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G]
    (LF : LiftFamily u p G) {M : SSet.{0}}
    (l : M ⟶ Codiagonal.lifts (Codiagonal.proj C) (rowsBase u)) :
    familyHom (X := joinCurves) LF.joinCells l =
      Functor.whiskerLeft joinIndex CircleValue.collapse ≫ LF.collapsed ≫
        Functor.whiskerLeft (onLevels shiftLevels) (Functor.whiskerLeft (model C) (pre l)) := by
  refine Eq.trans ?_ ((congrArg (· ≫ _) (familyHom_uncurryFamily
    (X := joinCurves) (Y := onLevels shiftLevels ⋙ model C)
    (Functor.whiskerLeft joinIndex CircleValue.collapse ≫ LF.collapsed))).trans
      (Category.assoc _ _ _))
  exact ((familyHom_restrict (X := joinCurves) LF.joinCells (𝟙 _) l).trans
    (congrArg _ (Category.comp_id _))).symm

/-- **Values pulled to coloured cells.**  A value of the collapsed family at the image of a row of
curves gives, along parameters over lifts, that of coloured boundaries joined to the cells of the
lifts, moved by the comparisons at the two ends. -/
theorem LiftFamily.exists_rowValue_coloured {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
    {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G]
    (LF : LiftFamily u p G) (hC : IsTarget C) {M : SSet.{0}}
    {l : M ⟶ Codiagonal.lifts (Codiagonal.proj C) (rowsBase u)} {Y : Type} [TopologicalSpace Y]
    {W' : joinIndex ⋙ CobordismLow.Opens.fieldBord (colouredFrameType Y) ⟶
      onLevels shiftLevels ⋙ model C} {kY : M ⟶ extComplex Y}
    (hj : IsJoinedStill p
      (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves M) ≫ strictHom u)
      (Functor.whiskerLeft joinIndex (colourCurves kY) ≫ W')
      (Functor.whiskerLeft joinIndex
        (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l)) ≫ LF.joinCells))
    {m : ℕ}
    {hK : IsSymmetricMonoidalComplete (Functor.curry.obj
      (model C ⋙ ihom (Codiagonal.lifts (Codiagonal.proj C) (rowsBase u))))}
    {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom M))}
    {q : levelPoint (pinned (labelCells (model C) m)) 0}
    (hq : imageAt (pinnedι _) q = headValue
      ((CircleValue.unitVertices C p).app (Index.mk m (cellIndex 0 0)) ≫
        (model C).map (CircleValue.headCell m 0 0)) 0)
    {κ : (curves.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {e a b : LabelBicat hK (m : SegalGamma)}
    {Fa : e ⟶ a} {R : a ⟶ b} {Fb : e ⟶ b} {V : Fa ≫ R ⟶ Fb}
    (hV : IsRowValue LF.collapsed (targetPin (constPower (model C) _) q)
      (imageCurve CircleValue.collapse κ) V) :
    let ψ := Functor.whiskerLeft (model C) (pre l)
    let Tm := targetMap hK hM (Functor.curry.map ψ) (m : SegalGamma)
    ∃ (Fa' : Tm.obj e ⟶ Tm.obj a) (Fb' : Tm.obj e ⟶ Tm.obj b) (wa : Tm.map Fa ≅ Fa')
      (wb : Tm.map Fb ≅ Fb'),
      IsRowValue (familyHom (X := joinCurves)
        (Functor.whiskerLeft joinIndex (colourCurves kY) ≫ W') (𝟙 M))
        (targetPin ψ (targetPin (constPower (model C) _) q)) κ
        (wa.inv ▷ Tm.map R ≫
          ((targetHomCompNat (Functor.curry.map ψ) rfl rfl rfl).inv.app (Fa, R) ≫
            (targetHom (Functor.curry.map ψ) rfl rfl).map V) ≫ wb.hom) := by
  intro ψ Tm
  have hV' := hV.map_target ψ (hM' := hM) rfl rfl rfl
  have h' := (isRowValue_whiskerLeft_iff CircleValue.collapse _).2 hV'
  rw [← LF.familyHom_joinCells l] at h'
  have hh := CircleValue.collapsed_head_tail_pre LF.collapsedTheory_collapse
    LF.collapsed_head LF.collapsed_tail l
  have hrow := h'.mapPoint_row (isStrictBoundary_of_eq
    (F := curves) (strictHom u ≫ constPower (model C) M) _ _
      (by rw [LF.familyHom_joinCells l]; exact hh.1)
      (by rw [LF.familyHom_joinCells l]; exact hh.2) m)
  refine CircleValue.exists_rowValue_colouredFamily hC hj ?_ hrow h'
  refine (imageAt_targetPin ψ _).trans ((congrArg (imageAt (targetCells ψ m))
    ((imageAt_targetPin _ q).trans (congrArg (imageAt (targetCells _ m)) hq))).trans ?_)
  refine Eq.trans ?_ (congrArg (fun t ↦ headValue t 0)
    (?_ : (((CircleValue.unitVertices C p).app (Index.mk m (cellIndex 0 0)) ≫
      (model C).map (CircleValue.headCell m 0 0)) ≫ (constPower (model C) _).app _) ≫
        ψ.app _ = _))
  · rfl
  · rw [Category.assoc, ← NatTrans.comp_app, constPower_comp_pre, Category.assoc,
      (constPower (model C) M).naturality]
    rfl

variable {k : Type} [Field k] [CharZero k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {P : TCPresentation k A} {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)} {hD₃ : IsSymmetricMonoidalComplete D}
  {ι : D ⟶ A}
  {u : (coherentNat (forgetLast ⋙ CobordismLow.Opens.fieldBord (frameType 1 1))
    (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : TensorCat.FinTensorCat.{0, 0, 1} k}
  {T : TensorCat.FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E}
  {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
  {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
  {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
  {f₁ : a ⟶ b} {f₂ : b ⟶ a}
  {h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1}
  {h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2}
  {c : TensorCat.FinBimodCat k (vect k) E}

/-- **Coloured loops.**  The value on the circle of coloured boundaries joined to the cells of the
lifts, with its colours moved along a loop of parameters over a loop of lifts, is the selected arc
of that loop, moved by the comparisons at the two ends. -/
theorem SelectedPointData.exists_rowValue_colouredLoop
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    {Y : Type} [TopologicalSpace Y]
    {W' : joinIndex ⋙ CobordismLow.Opens.fieldBord (colouredFrameType Y) ⟶
      onLevels shiftLevels ⋙ model (D ⋙ truncation 2 1)}
    (kY : circle ⟶ extComplex Y) (γ : G)
    (hj : IsJoinedStill pp
      (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves circle) ≫ strictHom u)
      (Functor.whiskerLeft joinIndex (colourCurves kY) ≫ W')
      (Functor.whiskerLeft joinIndex
        (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map (S.lifting.loop γ))) ≫
          S.lifting.joinCells))
    {v₁ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1) ⋙ ihom circle))) 0}
    {e : LabelBicat (isSymmetricMonoidalComplete_modelPower circle hC) oneLabel}
    (hv : imageAt (pinnedι _) v₁ = headValue (unitHead circle D pp 1) 0)
    (hve : markOf (pinnedMark _) v₁ = e.mark) :
    ∃ (Q Q₁ Q₂ : e ⟶ (circleLabels hC).obj a) (wa : Q ≅ Q₁) (wb : Q ≅ Q₂),
      IsInvertible Q ∧
      IsRowValue (familyHom (X := joinCurves)
        (Functor.whiskerLeft joinIndex (colourCurves kY) ≫ W') (𝟙 circle)) v₁
        (cutsAt (δ (1 : Fin 3)) (topCurve (𝟙 curves) planeVertex))
        (wa.inv ▷ (circleLabels hC).map S.long ≫
          (Bicategory.whiskerLeft (c := (circleLabels hC).obj a) Q (S.arc γ) ≫ (ρ_ Q).hom) ≫
            wb.hom) := by
  have hfam : familyHom (X := joinCurves) S.lifting.joinCells (S.lifting.loop γ) =
      Functor.whiskerLeft joinIndex CircleValue.collapse ≫ S.family γ := by
    rw [S.family_eq γ]
    exact S.lifting.familyHom_joinCells _
  obtain ⟨Q, hQ, hV⟩ := S.rowValue γ hv hve
  rw [TwoDim.arcCurve_topCut] at hV
  have hV' : IsRowValue (familyHom (X := joinCurves) S.lifting.joinCells (S.lifting.loop γ)) v₁
      (cutsAt (δ (1 : Fin 3)) (topCurve (𝟙 curves) planeVertex))
      (Bicategory.whiskerLeft (c := (circleLabels hC).obj a) Q (S.arc γ) ≫ (ρ_ Q).hom) := by
    rw [hfam, isRowValue_whiskerLeft_iff, ← cutsAt_imageCurve]
    exact hV
  have hrow := hV'.mapPoint_row (isStrictBoundary_of_eq
    (F := curves) (strictHom u ≫ constPower (model (D ⋙ truncation 2 1)) circle) _ _
      (by rw [hfam]; exact S.family_head γ) (by rw [hfam]; exact S.family_tail γ) 1)
  obtain ⟨Q₁, Q₂, wa, wb, h⟩ := CircleValue.exists_rowValue_colouredFamily
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC) hj hv hrow hV'
  exact ⟨Q, Q₁, Q₂, wa, wb, hQ, h⟩

set_option maxHeartbeats 1600000 in
-- The values in three powers are long types.
/-- **Coloured families of loops.**  Along parameters over lifts the value on the circle of
coloured boundaries joined to the cells of the lifts is the restriction of the value of the family
over all lifts, moved once by the comparisons at the two ends. -/
theorem SelectedPointData.exists_rowValue_colouredBase
    (S : SelectedPointData P hA₂ (hN := hN) hC hD₃ (ι := ι) u g π ω T pp L h₁ h₂ c)
    {Y : Type} [TopologicalSpace Y] {M : SSet.{0}}
    {W' : joinIndex ⋙ CobordismLow.Opens.fieldBord (colouredFrameType Y) ⟶
      onLevels shiftLevels ⋙ model (D ⋙ truncation 2 1)}
    (kY : M ⟶ extComplex Y)
    (l : M ⟶ Codiagonal.lifts (Codiagonal.proj (D ⋙ truncation 2 1)) (rowsBase u))
    (hj : IsJoinedStill pp
      (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves M) ≫ strictHom u)
      (Functor.whiskerLeft joinIndex (colourCurves kY) ≫ W')
      (Functor.whiskerLeft joinIndex
        (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l)) ≫ S.lifting.joinCells)) :
    let ψ := Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre l)
    let Φ := powerLabels (Codiagonal.lifts (Codiagonal.proj (D ⋙ truncation 2 1)) (rowsBase u)) hC
    let Tm := targetMap (isSymmetricMonoidalComplete_modelPower _ hC)
      (isSymmetricMonoidalComplete_modelPower M hC) (Functor.curry.map ψ) oneLabel
    ∃ (q : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0)
      (Q : Φ.obj a ⟶ Φ.obj a) (Q₁ Q₂ : Tm.obj (Φ.obj a) ⟶ Tm.obj (Φ.obj a))
      (wa : Tm.map Q ≅ Q₁) (wb : Tm.map Q ≅ Q₂),
      IsInvertible Q ∧
      IsRowValue (familyHom (X := joinCurves)
        (Functor.whiskerLeft joinIndex (colourCurves kY) ≫ W') (𝟙 M))
        (targetPin ψ (m := 1) (targetPin (constPower (model (D ⋙ truncation 2 1)) _) (m := 1) q))
        (cutsAt (δ (1 : Fin 3)) (topCurve (𝟙 curves) planeVertex))
        (wa.inv ▷ Tm.map (Φ.map S.long) ≫
          ((targetHomCompNat (Functor.curry.map ψ) rfl rfl rfl).inv.app (Q, Φ.map S.long) ≫
            (targetHom (Functor.curry.map ψ) rfl rfl).map
              (Bicategory.whiskerLeft (c := Φ.obj a) Q S.arcBase ≫ (ρ_ Q).hom)) ≫ wb.hom) := by
  intro ψ Φ Tm
  obtain ⟨q, Q, hq, -, hQ, hV⟩ := S.arcBase_rowValue
  rw [TwoDim.arcCurve_topCut, ← TwoDim.imageCurve_topCurve, cutsAt_imageCurve] at hV
  obtain ⟨Q₁, Q₂, wa, wb, h⟩ := S.lifting.exists_rowValue_coloured
    (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC) hj
    (hM := isSymmetricMonoidalComplete_modelPower M hC) hq hV
  exact ⟨q, Q, Q₁, Q₂, wa, wb, hQ, h⟩

end FusionFieldTheory

end
