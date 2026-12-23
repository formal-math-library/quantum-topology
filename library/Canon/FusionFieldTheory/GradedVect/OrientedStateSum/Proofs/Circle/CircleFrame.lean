/-
The boundaries of the undercategory at the lifts of a family, back in the first model.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ExactBoundary
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.RowedFibres

/-!
# The frame of coloured circles

A map out of the model of a target into another target and a map of models back, whose composite
keeps the unit, send the universal boundaries of the undercategory of the second to boundaries in
the model of the first.  On curves which are those of the exact lifts of a family of shifted cells
these are the shifted cells of the family, in the fibre over rows along a path of rows which depends
only on the rows of the family, not on the parameters.

## Main results

* `FusionFieldTheory.CircleValue.exists_joinedRows_of_unit_comp`: cells moved by a map of the model
  which keeps the unit.
* `FusionFieldTheory.CircleValue.exists_frameBoundary`: **the boundaries of the frame.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels decalage rowCells joinIndex
  joinRight joinRestrict pointIndex unitColumn)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}

/-- A map of models sends the unit at a point to that at a point over which it lies. -/
theorem unitVertices_map (σ : model B ⟶ model C) {p' : ((B.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
    (h : (σ.app (((0 : ℕ) : SegalGamma), op pointIndex)).app (op ⦋0⦌) (modelUnit p') =
      modelUnit p) :
    unitVertices B p' ≫ Functor.whiskerLeft (onLevels colLevels) σ = unitVertices C p := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  let u : ((((0 : ℕ) : SegalGamma), op pointIndex) : Index 2) ⟶ (onLevels colLevels).obj d :=
    (SegalGamma.unitHom d.1, Quiver.Hom.op fun i ↦
      SimplexCategory.const (colLevels.obj d.2.unop i) (pointIndex i) (Fin.last _))
  have key : ∀ {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
      (x : ((D.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌),
      (unitVertices D x).app d = SSet.const (modelUnit x) ≫ (model D).map u := fun {D} x ↦ by
    refine (congrArg (SSet.const x ≫ ·)
      ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)).naturality u)).trans ?_
    rw [← Category.assoc, SSet.const_comp]
    rfl
  refine Eq.trans ?_ (key p).symm
  refine (congrArg (· ≫ σ.app _) (key p')).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (σ.naturality u)).trans ((Category.assoc _ _ _).symm.trans ?_)))
  exact congrArg (· ≫ _) ((SSet.const_comp _ _).trans (congrArg SSet.const h))

/-- Cells joined over still rows go to such cells along a map of models keeping the unit. -/
theorem IsJoinedStill.map (σ : model B ⟶ model C)
    {p' : ((B.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
    (hσ : unitVertices B p' ≫ Functor.whiskerLeft (onLevels colLevels) σ = unitVertices C p)
    {X : Local.Diagram 1} {T : forgetLast ⋙ X ⟶ model B}
    {U V : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model B} (h : IsJoinedStill p' T U V) :
    IsJoinedStill p (T ≫ σ) (U ≫ Functor.whiskerLeft (onLevels shiftLevels) σ)
      (V ≫ Functor.whiskerLeft (onLevels shiftLevels) σ) := by
  obtain ⟨H, h₀, h₁, hh, ht⟩ := h
  refine ⟨H ≫ Functor.whiskerLeft (onLevels shiftLevels) σ,
    fun d ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ.app _) (h₀ d)),
    fun d ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ.app _) (h₁ d)), ?_, ?_⟩
  · rw [Category.assoc, Functor.whiskerLeft_comp_whiskerRight, ← Category.assoc, hh,
      Category.assoc, hσ]
  · refine (Category.assoc _ _ _).trans ((congrArg (H ≫ ·)
      (Functor.whiskerLeft_comp_whiskerRight _ σ)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) ht).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

/-- A map of the model which keeps the unit is joined to the identity by a homotopy which moves
all cells over rows to themselves, their rows along it. -/
theorem exists_joinedRows_of_unit_comp (hC : IsTarget C) (θ : model C ⟶ model C)
    (hθ : Canon.InjectiveReplacement.unit (Functor.uncurry.obj C) ≫ θ =
      Canon.InjectiveReplacement.unit _) :
    ∃ K : model C ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C,
      (∀ d, SSet.ι₀ ≫ K.app d = θ.app d) ∧ (∀ d, SSet.ι₁ ≫ K.app d = 𝟙 _) ∧
      ∀ {X : Local.Diagram 1} {W : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C}
        {φ : forgetLast ⋙ X ⟶ model C}
        (_ : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
        (_ : W ≫ tailRestrict (model C) = Functor.whiskerRight joinRight X ≫ φ),
        ∃ H : joinIndex ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C,
          (∀ d, SSet.ι₀ ≫ H.app d =
              (W ≫ Functor.whiskerLeft (onLevels shiftLevels) θ).app d) ∧
            (∀ d, SSet.ι₁ ≫ H.app d = W.app d) ∧
            H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
            H ≫ tailRestrict (model C) =
              Functor.whiskerRight joinRight (X ⋙ tensorRight (Δ[1] : SSet.{0})) ≫
                Functor.whiskerRight φ (tensorRight (Δ[1] : SSet.{0})) ≫ K := by
  have hM : Canon.IsInjectivelyFibrant (model C) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x
  let η := Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)
  have := Canon.InjectiveReplacement.mono_unit (Functor.uncurry.obj C)
  obtain ⟨K, h₀, h₁, hK⟩ := exists_homotopy_rel η
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _) hM
    (a := θ) (b := 𝟙 _) (hθ.trans (Category.comp_id _).symm)
  let I := tensorRight (Δ[1] : SSet.{0})
  refine ⟨K, h₀, h₁, fun {X W φ} hh ht ↦ ?_⟩
  refine ⟨Functor.whiskerRight W I ≫ Functor.whiskerLeft (onLevels shiftLevels) K,
    fun d ↦ (ι_whiskerRight_comp W (Functor.whiskerLeft (onLevels shiftLevels) K) d).1.trans
      (congrArg (W.app d ≫ ·) (h₀ _)),
    fun d ↦ (ι_whiskerRight_comp W (Functor.whiskerLeft (onLevels shiftLevels) K) d).2.trans
      ((congrArg (W.app d ≫ ·) (h₁ _)).trans (Category.comp_id _)), ?_, ?_⟩
  · have hz : Functor.whiskerRight (unitVertices C p) I ≫
        Functor.whiskerLeft (onLevels colLevels) K =
          Canon.mapSpace.proj ((Functor.const (Index 2)).obj (𝟙_ SSet.{0})) Δ[1] ≫
            unitVertices C p := by
      refine NatTrans.ext (funext fun d ↦ ?_)
      let c := (SSet.const p : 𝟙_ SSet.{0} ⟶ _) ≫ (unitColumn C).app d
      have e := congrArg ((c ▷ (Δ[1] : SSet.{0})) ≫ ·)
        (NatTrans.congr_app hK ((onLevels colLevels).obj d))
      refine Eq.trans ?_ (e.trans ?_)
      · change (SSet.const p ≫ (unitColumn C).app d ≫ η.app _) ▷ (Δ[1] : SSet.{0}) ≫ K.app _ = _
        rw [← Category.assoc, comp_whiskerRight, Category.assoc]
        rfl
      · change (c ▷ (Δ[1] : SSet.{0})) ≫ fst _ _ ≫ η.app _ ≫ θ.app _ = _
        rw [← NatTrans.comp_app η θ, hθ, ← Category.assoc, whiskerRight_fst, Category.assoc]
        simp only [c, unitVertices, Category.assoc]
        rfl
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (show Functor.whiskerLeft (onLevels shiftLevels) K ≫ headRestrict (model C) =
        Functor.whiskerRight (headRestrict (model C)) I ≫
          Functor.whiskerLeft (onLevels colLevels) K from
        NatTrans.ext (funext fun d ↦ (K.naturality _).symm))).trans ?_)
    rw [← Category.assoc, ← Functor.whiskerRight_comp, hh, Functor.whiskerRight_comp,
      Category.assoc, hz, ← Category.assoc]
    exact congrArg (· ≫ _) (pointFrom_unique _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (show Functor.whiskerLeft (onLevels shiftLevels) K ≫ tailRestrict (model C) =
        Functor.whiskerRight (tailRestrict (model C)) I ≫ K from
        NatTrans.ext (funext fun d ↦ (K.naturality _).symm))).trans ?_)
    rw [← Category.assoc, ← Functor.whiskerRight_comp, ht, Functor.whiskerRight_comp,
      Category.assoc]
    rfl

variable {K₀ : SSet.{0}} (W : joinCurves ⋙ tensorRight K₀ ⟶ onLevels shiftLevels ⋙ model C)
  {φ : forgetLast ⋙ curves ⟶ model C}
  (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K₀ ≫ rowTrack φ)

set_option maxHeartbeats 400000 in
include hh ht in
/-- **The boundaries of the frame.** There are rows and shifted cells on the undercategory of a
target, in the component of shifted cells of its restrictions, whose rows are those of the
projection to the base.  A map of models back, keeping the unit, sends them on the curves of exact
lifts of a family to cells with rows which do not depend on the parameters, which along a path of
these rows are in the component of the cells of the family in the fibre over its rows. -/
theorem exists_frameBoundary (hC : IsTarget C) (hB : IsTarget B)
    (hrows : IsSymmetricMonoidal (rowCells B)) (ρ : model C ⟶ Functor.uncurry.obj B)
    (σ : model B ⟶ model C)
    (hσ : Canon.InjectiveReplacement.unit (Functor.uncurry.obj C) ≫ ρ ≫
      Canon.InjectiveReplacement.unit _ ≫ σ = Canon.InjectiveReplacement.unit _) :
    ∃ (e : joinIndex ⋙ underDiagram B ⟶ model (decalage B))
      (g : model (decalage B) ⟶ onLevels shiftLevels ⋙ model B)
      (φb : forgetLast ⋙ baseDiagram B ⟶ model B)
      (WB : joinIndex ⋙ underDiagram B ⟶ onLevels shiftLevels ⋙ model B)
      (Φ₀ : forgetLast ⋙ curves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C),
      Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
          Functor.whiskerLeft joinIndex (fromTotal (decalage B)) ≫ joinRestrict (decalage B) ∧
        g ≫ headRestrict (model B) = pointFrom _ ≫ unitVertices B (pushedUnit ρ p) ∧
        IsShiftedUpToPath g ∧
        WB ≫ headRestrict (model B) = pointFrom _ ≫ unitVertices B (pushedUnit ρ p) ∧
        WB ≫ tailRestrict (model B) = Functor.whiskerRight joinRight (underDiagram B) ≫
          Functor.whiskerLeft forgetLast (underProj B) ≫ φb ∧
        Functor.whiskerLeft forgetLast (baseRows B) ≫ φb = firstRowCells B ∧
        ((∀ d, SSet.ι₀ ≫ Φ₀.app d =
            (φ ≫ ρ ≫ Canon.InjectiveReplacement.unit _ ≫ σ).app d) ∧
          ∀ d, SSet.ι₁ ≫ Φ₀.app d = φ.app d) ∧
        (∀ m a b z, SSet.π₀.mk ((shiftedValue WB m a b).app (op ⦋0⦌) z) =
          SSet.π₀.mk ((shiftedValue (e ≫ g) m a b).app (op ⦋0⦌) z)) ∧
        unitVertices B (pushedUnit ρ p) ≫ Functor.whiskerLeft (onLevels colLevels) σ =
          unitVertices C p ∧
        let u := strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _))
        let Φ := Functor.whiskerRight (Canon.mapSpace.proj (forgetLast ⋙ curves) K₀)
          (tensorRight (Δ[1] : SSet.{0})) ≫ Φ₀
        ∃ (hS : (Functor.whiskerLeft joinIndex u ≫ WB ≫
              Functor.whiskerLeft (onLevels shiftLevels) σ) ≫ headRestrict (model C) =
            pointFrom _ ≫ unitVertices C p)
          (hSt : (Functor.whiskerLeft joinIndex u ≫ WB ≫
              Functor.whiskerLeft (onLevels shiftLevels) σ) ≫ tailRestrict (model C) =
            Functor.whiskerRight joinRight (curves ⋙ tensorRight K₀) ≫
              (Functor.whiskerLeft forgetLast u ≫
                Functor.whiskerLeft forgetLast (underProj B) ≫ φb) ≫ σ)
          (g₀ : ∀ d, SSet.ι₀ ≫ Φ.app d = ((Functor.whiskerLeft forgetLast u ≫
            Functor.whiskerLeft forgetLast (underProj B) ≫ φb) ≫ σ).app d)
          (g₁ : ∀ d, SSet.ι₁ ≫ Φ.app d =
            (Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫ φ).app d)
          (ht₀ : W ≫ tailRestrict (model C) =
            Functor.whiskerRight joinRight (curves ⋙ tensorRight K₀) ≫
              Canon.mapSpace.proj (forgetLast ⋙ curves) K₀ ≫ φ),
          componentOf (rowsPathPoint (X := curves ⋙ tensorRight K₀) hS hSt Φ g₀ g₁) =
            componentOf (stillRowsPoint (X := curves ⋙ tensorRight K₀) hh ht₀) := by
  obtain ⟨e, g, φb, WB, he, hgh, hg, hWh, hWt, hφb, hW, hex⟩ :=
    exists_exactBoundary (p := p) ρ hB hrows
  have hu : unitVertices B (pushedUnit ρ p) ≫ Functor.whiskerLeft (onLevels colLevels) σ =
      unitVertices C p :=
    unitVertices_map σ (by
      have hp := ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app hσ (((0 : ℕ) : SegalGamma), op pointIndex)) (op ⦋0⦌)) p
      have hu : ∀ {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
          (x : ((D.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌),
          modelUnit x = ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)).app
            (((0 : ℕ) : SegalGamma), op pointIndex)).app (op ⦋0⦌) x := fun {D} x ↦
        ConcreteCategory.congr_hom (NatTrans.congr_app (uncurry_map_toModel_app D
          (((0 : ℕ) : SegalGamma), op pointIndex)) (op ⦋0⦌)) x
      rw [hu, pushedUnit, hu]
      exact hp)
  let θ := ρ ≫ Canon.InjectiveReplacement.unit _ ≫ σ
  obtain ⟨K, hK₀, hK₁, hK⟩ := exists_joinedRows_of_unit_comp (p := p) hC θ hσ
  let I := tensorRight (Δ[1] : SSet.{0})
  let u := strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _))
  let π := Canon.mapSpace.proj (forgetLast ⋙ curves) K₀
  let T := Functor.whiskerLeft forgetLast u ≫ Functor.whiskerLeft forgetLast (underProj B) ≫ φb
  have ht₀ : W ≫ tailRestrict (model C) =
      Functor.whiskerRight joinRight (curves ⋙ tensorRight K₀) ≫ π ≫ φ :=
    ht.trans (NatTrans.ext (funext fun d ↦ (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ.app d) (whiskerRight_fst (curves.map (joinRight.app d)) K₀).symm).trans
        (Category.assoc _ _ _))))
  -- the curves of the lifts have the pushed rows, and exactly the pushed cells
  have hAh := whiskerLeft_comp_head (X := curves ⋙ tensorRight K₀) u hWh
  have hAt := whiskerLeft_comp_tail (X := curves ⋙ tensorRight K₀) u hWt
  have hj := isJoinedStill_of_eqvGen hB hAh hAt (hex W hh ht)
  have hT : T = π ≫ φ ≫ ρ ≫ Canon.InjectiveReplacement.unit _ := by
    refine eq_of_whiskerRight_joinRight (hj.ends.2.2.symm.trans ?_)
    rw [Category.assoc, Functor.whiskerLeft_comp_whiskerRight, ← Category.assoc, ht₀]
    simp only [Category.assoc]
    rfl
  have hj' := hj.map σ hu
  have hθ : (W ≫ Functor.whiskerLeft (onLevels shiftLevels)
      (ρ ≫ Canon.InjectiveReplacement.unit _)) ≫ Functor.whiskerLeft (onLevels shiftLevels) σ =
        W ≫ Functor.whiskerLeft (onLevels shiftLevels) θ := by
    rw [Category.assoc, ← Functor.whiskerLeft_comp, Category.assoc]
  rw [hθ, Category.assoc] at hj'
  obtain ⟨⟨hS, hSt⟩, hWθ, hWθt⟩ := hj'.ends
  let Φ := Functor.whiskerRight π I ≫ Functor.whiskerRight φ I ≫ K
  have g₀ : ∀ d, SSet.ι₀ ≫ Φ.app d = (T ≫ σ).app d := fun d ↦ by
    refine (ι_whiskerRight_comp π _ d).1.trans ?_
    rw [(ι_whiskerRight_comp φ K d).1, hK₀, hT]
    simp only [θ, NatTrans.comp_app, Category.assoc]
  have g₁ : ∀ d, SSet.ι₁ ≫ Φ.app d = (π ≫ φ).app d := fun d ↦ by
    refine (ι_whiskerRight_comp π _ d).2.trans ?_
    rw [(ι_whiskerRight_comp φ K d).2, hK₁]
    exact congrArg (π.app d ≫ ·) (Category.comp_id _)
  refine ⟨e, g, φb, WB, Functor.whiskerRight φ I ≫ K, he, hgh, hg, hWh, hWt, hφb,
    ⟨fun d ↦ (ι_whiskerRight_comp φ K d).1.trans (congrArg (φ.app d ≫ ·) (hK₀ d)),
      fun d ↦ (ι_whiskerRight_comp φ K d).2.trans
        ((congrArg (φ.app d ≫ ·) (hK₁ d)).trans (Category.comp_id _))⟩, hW, hu,
    hS, hSt, g₀, g₁, ht₀, (hj'.componentOf_rowsPathPoint hS hSt hWθ hWθt Φ g₀ g₁).trans ?_⟩
  obtain ⟨H, h₀, h₁, hHh, hHt⟩ := hK (X := curves ⋙ tensorRight K₀) hh ht₀
  refine componentOf_rowsPathPoint hWθ hWθt hh ht₀ g₀ g₁ h₀ h₁ hHh (hHt.trans ?_)
  rw [Functor.whiskerRight_comp, Category.assoc]

end FusionFieldTheory.CircleValue

end
