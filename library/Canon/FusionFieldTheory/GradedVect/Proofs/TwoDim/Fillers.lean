/-
Boundaries of dimension at least three fill in the fibre over a theory of constant colour.
-/
import Canon.CobordismGeneral.Values.Proofs.Base.DimensionTwo
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.CurveEvaluation
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.RotationFixedPoint
import Canon.FusionFieldTheory.Proofs.FixedPoints.EvaluationShift
import Canon.FusionFieldTheory.Proofs.FixedPoints.RetractFibres
import Canon.Lemmas.HigherCat.Anodyne
import Canon.Lemmas.HigherCat.KanEdge

/-!
# The fibre over coloured curves is a homotopy one-type

The value at the base point is a weak equivalence on theories of the plane. On theories of
coloured curves it is evaluation, at one direction, of the families of objects over the connected
space of directions. So when the boundaries of dimension at least five fill in the objects, those
of dimension at least three fill in the fibres of restriction to coloured curves.

* `FusionFieldTheory.TwoDim.liftsFrom_restrictCurves`: the fibres.
* `FusionFieldTheory.TwoDim.exists_filler_constantFibre`: the form used by the fixed points.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism HomotopicalAlgebra
open CobordismLow.Slices (Directions directionSimplices forgetLast colourPoints pointCurves
  elementMap baseDirection)
open Canon (mapSpace)

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.TwoDim

/-- Boundaries of dimension one fill in the directions. -/
theorem exists_filler_directions (F : (∂Δ[1] : SSet.{0}) ⟶ directionSimplices) :
    ∃ g : Δ[1] ⟶ directionSimplices, ∂Δ[1].ι ≫ g = F := by
  have := extSing.kanComplex Directions
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq directionSimplices
    (CobordismLow.Slices.π₀_mk_directionSimplices_eq
      (SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 2) ≫ F))
      (SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2) ≫ F)))
  refine ⟨SSet.yonedaEquiv.symm e.edge, SSet.boundary.hom_ext fun j => ?_⟩
  rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  fin_cases j
  · exact e.tgt_eq
  · exact e.src_eq

/-- The base point is the point of a curve with the direction of the last time. -/
theorem pointCurves_comp_colourPoints :
    pointCurves ≫ CobordismLow.Local.insertParam
        (forgetLast ⋙ CobordismLow.Local.corep (CobordismLow.objectIndex 1))
        (L := directionSimplices) (ContinuousMap.const (ExtSimplex 0) baseDirection) ≫
      colourPoints Directions = elementMap basePair := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colourPoints Directions)
    (CobordismLow.Local.elementMap_comp _ _)).trans ((CobordismLow.Local.elementMap_comp _ _).trans
      (congrArg elementMap (Prod.ext ?_ rfl))))
  exact CobordismLow.Slices.elementMap_app_id (F := Functor.uncurry.obj (PBordFrGamma 1 1))
    (d := CobordismLow.objectIndex 1) (PBordFrGamma.point 1)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Restriction to coloured curves followed by evaluation at the base direction is a weak
equivalence: on theories of the plane it is the value at the framed point. -/
theorem isWeakEquivalence_restrictCurves_insertParam (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    HigherCat.IsWeakEquivalence (restrictCurves C ≫
      ((Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).hom ≫
        mapSpace.precomp (colourPoints Directions) (CobordismLow.Local.model C)) ≫
      mapSpace.precomp (CobordismLow.Local.insertParam
        (forgetLast ⋙ CobordismLow.Local.corep (CobordismLow.objectIndex 1))
        (L := directionSimplices) (ContinuousMap.const (ExtSimplex 0) baseDirection))
        (CobordismLow.Local.model C)) := by
  let M := CobordismLow.Local.model C
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hZ := CobordismLow.Local.isInjectivelyFibrant_model hT
  have : ∀ X, SSet.KanComplex (mapSpace X M) := fun X => Canon.mapSpace.kanComplex hZ
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have := HigherCat.Bridge.kanComplex_coherentNat
    (CobordismLow.Opens.fieldBord (frameType 2 2)) hK
  have : IsIso pointCurves := CobordismLow.Slices.isIso_pointCurves
  let X := forgetLast ⋙ CobordismLow.Local.corep (CobordismLow.objectIndex 1)
  let v : directionSimplices _⦋0⦌ := ContinuousMap.const (ExtSimplex 0) baseDirection
  let a : coherentNat curveSource (Functor.uncurry.obj C) ⟶
      mapSpace (X ⋙ tensorRight directionSimplices) M :=
    (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).hom ≫
      mapSpace.precomp (colourPoints Directions) M
  let e := mapSpace.precomp (CobordismLow.Local.insertParam X v) M
  have hpoint : HigherCat.IsWeakEquivalence (mapSpace.precomp pointCurves M) :=
    (Bridge.isWeakEquivalence_iff _).1
      ((CobordismLow.Local.isLocal_of_isIso pointCurves).isWeakEquivalence hT)
  refine HigherCat.IsWeakEquivalence.of_comp_right hpoint ?_
  have e₁ : (restrictCurves C ≫ a ≫ e) ≫ mapSpace.precomp pointCurves M =
      (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom ≫
        mapSpace.precomp (elementMap (CobordismGeneral.Values.planePoint) ≫
          (CobordismLow.Slices.regularSub (fieldStructure (frameType 2 2))).ι) M := by
    rw [restrictCurves, show a = _ ≫ _ from rfl, Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (coherentNat.precomp _ _), Bridge.precomp_coherentNatIso, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp,
      ← Canon.mapSpace.precomp_comp]
    refine congrArg (mapSpace.precomp · M) ?_
    refine (congrArg (· ≫ curveProduct)
      ((Category.assoc _ _ _).trans pointCurves_comp_colourPoints)).trans ?_
    refine (CobordismLow.Local.elementMap_comp _ _).trans (Eq.trans ?_
      (CobordismLow.Local.elementMap_comp _ _).symm)
    exact congrArg elementMap
      (curveProduct_app_basePair.trans CobordismGeneral.Values.planePoint_ι.symm)
  rw [e₁]
  exact (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
    (CobordismGeneral.Values.isWeakEquivalence_precomp_planePoint hC hD))

/-- **The fibres of restriction to coloured curves** fill the boundaries of dimension at least
three when the objects fill those of dimension at least five. -/
theorem liftsFrom_restrictCurves (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hObj : ∀ n, 5 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶
        (Functor.uncurry.obj C).obj (CobordismLow.objectIndex 2),
      ∃ s, ∂Δ[n].ι ≫ s = F) :
    LiftsFrom (hoPullback.snd (restrictCurves C) (𝟙 _)) 3 := by
  let M := CobordismLow.Local.model C
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hZ := CobordismLow.Local.isInjectivelyFibrant_model hT
  have : ∀ X, SSet.KanComplex (mapSpace X M) := fun X => Canon.mapSpace.kanComplex hZ
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have := HigherCat.Bridge.kanComplex_coherentNat curveSource hK
  have := HigherCat.Bridge.kanComplex_coherentNat
    (CobordismLow.Opens.fieldBord (frameType 2 2)) hK
  let X := forgetLast ⋙ CobordismLow.Local.corep (CobordismLow.objectIndex 1)
  let v : directionSimplices _⦋0⦌ := ContinuousMap.const (ExtSimplex 0) baseDirection
  have : IsIso pointCurves := CobordismLow.Slices.isIso_pointCurves
  -- the objects, as maps out of the point
  let o : mapSpace (CobordismLow.Local.corep (CobordismLow.objectIndex 2)) M ⟶
      (Functor.uncurry.obj C).obj (CobordismLow.objectIndex 2) :=
    (CobordismLow.Local.evalModel C _).hom ≫ Canon.InjectiveReplacement.counit _ _
  have ho : HigherCat.IsWeakEquivalence o := (Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.of_isIso _).comp
      (CobordismLow.DimensionOne.isWeakEquivalence_counit _ _))
  have hpoint : HigherCat.IsWeakEquivalence (mapSpace.precomp pointCurves M) :=
    (Bridge.isWeakEquivalence_iff _).1
      ((CobordismLow.Local.isLocal_of_isIso pointCurves).isWeakEquivalence hT)
  have hobj : ∀ n, 5 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶ mapSpace X M,
      ∃ s, ∂Δ[n].ι ≫ s = F := fun n hn F => by
    have := hK (CobordismLow.objectIndex 2)
    exact ((hpoint.comp ho).exists_comp_eq_iff _).2 (hObj n hn) F
  -- evaluation of theories of coloured curves at the base point
  let a : coherentNat curveSource (Functor.uncurry.obj C) ⟶
      mapSpace (X ⋙ tensorRight directionSimplices) M :=
    (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).hom ≫
      mapSpace.precomp (colourPoints Directions) M
  have ha : HigherCat.IsWeakEquivalence a := (isWeakEquivalence_of_isIso _).comp
    ((Bridge.isWeakEquivalence_iff _).1
      (CobordismLow.Slices.isWeakEquivalence_precomp_colourPoints Directions hC hD))
  let e := mapSpace.precomp (CobordismLow.Local.insertParam X v) M
  have : SSet.KanComplex directionSimplices := extSing.kanComplex Directions
  have : Mono (CobordismLow.Local.insertParam X v) := by
    have : ∀ d, Mono ((CobordismLow.Local.insertParam X v).app d) := fun d =>
      (SplitMono.mk (fst _ _) (lift_fst _ _)).mono
    exact NatTrans.mono_of_mono_app _
  have : Fibration e := Canon.mapSpace.fibration_precomp _ hZ
  have he : LiftsFrom (hoPullback.snd e (𝟙 _)) 4 :=
    (liftsFrom_hoPullback_snd_iff_liftsFrom e).2 (liftsFrom_precomp_insertParam hZ v 1
      (fun k h₁ h₂ F => by
        obtain rfl : k = 1 := le_antisymm h₂ h₁
        exact exists_filler_directions F) hobj)
  have hg : LiftsFrom (hoPullback.snd (a ≫ e ≫ mapSpace.precomp pointCurves M) (𝟙 _)) 4 :=
    (liftsFrom_hoPullback_snd_iff (f' := e ≫ mapSpace.precomp pointCurves M) (α := a) (k := 𝟙 _)
      (Category.comp_id _) ha (isWeakEquivalence_of_isIso _)).2
      ((liftsFrom_hoPullback_snd_iff (f := e) (α := 𝟙 _) (k := mapSpace.precomp pointCurves M)
        (Category.id_comp _).symm (isWeakEquivalence_of_isIso _) hpoint).1 he)
  refine liftsFrom_hoPullback_snd_of_comp _ _ ?_ hg
  rw [← Category.assoc a, ← Category.assoc (restrictCurves C)]
  exact (isWeakEquivalence_restrictCurves_insertParam hC hD).comp hpoint

/-- **Boundaries of dimension at least three fill in the fibre over a theory of constant
colour.** -/
theorem exists_filler_constantFibre (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hObj : ∀ n, 5 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶
        (Functor.uncurry.obj C).obj (CobordismLow.objectIndex 2),
      ∃ s, ∂Δ[n].ι ≫ s = F)
    (z : (coherentNat (forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1))
      (Functor.uncurry.obj C)) _⦋0⦌) (n : ℕ) (hn : 3 ≤ n)
    (F : (∂Δ[n] : SSet.{0}) ⟶ constantFibre C z) :
    ∃ s : Δ[n] ⟶ constantFibre C z, ∂Δ[n].ι ≫ s = F := by
  let r₀ : Δ[0] ⟶ coherentNat curveSource (Functor.uncurry.obj C) :=
    SSet.const ((constantColour C).app (op ⦋0⦌) z)
  obtain ⟨_, sq⟩ : ∃ t, IsPullback t (hoPullback.snd (restrictCurves C) r₀)
      (hoPullback.snd (restrictCurves C) (𝟙 _)) r₀ := by
    have h : ∃ t, IsPullback t (hoPullback.snd (restrictCurves C) (r₀ ≫ 𝟙 _))
        (hoPullback.snd (restrictCurves C) (𝟙 _)) r₀ :=
      ⟨_, isPullback_hoPullback_map_snd r₀ (restrictCurves C) (𝟙 _)⟩
    rwa [Category.comp_id] at h
  have := ((liftsFrom_restrictCurves hC hD hObj).of_isPullback sq) n hn
  have csq : CommSq F (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι
      (hoPullback.snd (restrictCurves C) r₀) (SSet.stdSimplex.isTerminalObj₀.from _) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨csq.lift, csq.fac_left⟩

end FusionFieldTheory.TwoDim
