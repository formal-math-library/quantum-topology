import Canon.CobordismGeneral.Assembly.Proofs.FieldModel
import Canon.CobordismGeneral.FramedFunctions.Proofs.Lifting
import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.Slices.Proofs.RegularLabels
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Point

/-!
# Framed functions as a retract of all framed bordisms

A class of critical data with larger labels, whose image under a linear map of labels consists of
data of framed functions, maps to the bordisms with a framed function as last time.  When every
family deforms into the class relative to the boundary, forgetting all labels on the class is
local, so maps out of all framed bordisms are a retract of those out of framed functions,
compatibly with evaluation at the point, which has no critical point.

## Main definitions

* `CobordismGeneral.FramedFunctions.mapLabels π`: the labels changed by a linear map.
* `CobordismGeneral.FramedFunctions.mapLabel π`: the data changed by it.
* `CobordismGeneral.FramedFunctions.toFramedSub π hQ`: the class in the framed functions.

## Main results

* `CobordismGeneral.FramedFunctions.constLabel_framesPoint_mem`: the point is in every class.
* `CobordismGeneral.FramedFunctions.isLocal_toFramedSub_forgetLabels`.
* `CobordismGeneral.FramedFunctions.isWeakEquivalence_evalPoint_of_deformations`.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat HigherBord
open CobordismLow
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord fieldBordMap value)
open CobordismGeneral.Assembly (framesPoint)

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n : ℕ} {L : Type} [TopologicalSpace L] [AddCommGroup L] [Module ℝ L]
  (π : L →L[ℝ] (Fin (n + 1) → Fin (n + 1) → ℝ)) {Q : CriticalData (n + 1) L → Prop}

/-- Frames keep and labels go by a linear map to lists of covectors. -/
def mapLabels : fieldBord (labelType (n + 1) L) ⟶ fieldBord (labelType (n + 1)) :=
  fieldBordMap (D := labelType (n + 1) L) (E := labelType (n + 1))
    ⟨fun v ↦ (v.1, π v.2), continuous_fst.prodMk (π.continuous.comp continuous_snd)⟩ fun _ _ h ↦ h

/-- Critical data with the label changed by a linear map. -/
def mapLabel (J : CriticalData (n + 1) L) : CriticalData (n + 1) where
  hessian := J.hessian
  cubic := J.cubic
  slope := J.slope
  label := π J.label

/-- A class of data which becomes framed gives bordisms with a framed function as last time. -/
theorem mapLabels_mem_framedSub
    (hQ : ∀ J, Q J → CriticalData.IsInFiltration (n + 2) (mapLabel π J))
    {d : Local.Index (n + 1)} {l : SimplexCategoryᵒᵖ}
    (z : ((criticalSub Q).toDiagram.obj d).obj l) :
    (Generation.framedSub n).Mem (((mapLabels π).app d).app l z.1) :=
  fun p c hc hcrit ↦ hQ _ (z.2 p c hc hcrit)

/-- The class in the bordisms with a framed function as last time. -/
def toFramedSub
    (hQ : ∀ J, Q J → CriticalData.IsInFiltration (n + 2) (mapLabel π J)) :
    (criticalSub Q).toDiagram ⟶ (Generation.framedSub n).toDiagram :=
  Local.Sub.lift ((criticalSub Q).ι ≫ mapLabels π) _ fun z ↦
    mapLabels_mem_framedSub π hQ z

/-- The class maps to framed functions over the bordisms with a frame. -/
theorem toFramedSub_comp_forgetLabels
    (hQ : ∀ J, Q J → CriticalData.IsInFiltration (n + 2) (mapLabel π J)) :
    toFramedSub π hQ ≫ (Generation.framedSub n).ι ≫ forgetLabels (n + 1) =
      (criticalSub Q).ι ≫ forgetLabels (n + 1) :=
  rfl

/-- Zero labels are kept. -/
theorem constLabel_mapLabels :
    constLabel (0 : L) ≫ mapLabels π = Slices.zeroLabels (n + 1) := by
  ext d l z
  exact StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ Prod.ext rfl (map_zero π)

omit [Module ℝ L] in
/-- The point with zero labels has no critical point of the last time, so its data are in every
class. -/
theorem constLabel_framesPoint_mem (Q : CriticalData (n + 1) L → Prop) :
    (criticalSub Q).Mem (((constLabel (0 : L)).app (objectIndex (n + 1))).app (op ⦋0⦌)
      (framesPoint (n + 1))) := by
  intro p c hc hcrit
  exact absurd hcrit ((forall_frameChart_iff_surjects
    (((constLabel (0 : L)).app (objectIndex (n + 1))).app (op ⦋0⦌)
      (framesPoint (n + 1))) p).2
        (CobordismLow.Slices.continuousPoint_mem_regularSub n p.1 p.2) c hc)

variable [ContinuousSMul ℝ L]

/-- **The class is local over all framed bordisms.** If every family with boundary in the class
deforms relative to it into the class, forgetting the labels on the class, through framed
functions, is local. -/
theorem isLocal_toFramedSub_forgetLabels
    (hQ : ∀ J, Q J → CriticalData.IsInFiltration (n + 2) (mapLabel π J))
    (h : ∀ {d : Local.Index (n + 1)} {l : ℕ}
      (x : ((fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌),
      (∀ s : Canon.TopologicalSimplex l, (∃ i, s i = 0) → HasCriticalPointsIn Q
        (atParam (b := ⦋l⦌) (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)
          s)) →
      ∃ (y : ((fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌)
        (G : Tower.Deformation (b := ⦋l⦌)
          (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _) y),
        G.KeepsOver (HasCriticalPointsIn Q) {s | ∃ i, s i = 0} ∧
        HasCriticalPointsIn Q (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)) :
    Local.IsLocal (toFramedSub π hQ ≫
      (Generation.framedSub n).ι ≫ forgetLabels (n + 1)) := by
  rw [toFramedSub_comp_forgetLabels]
  exact isLocal_criticalSub_forgetLabels h

/-- **Evaluation at the point from framed functions.** If every family deforms relative to the
boundary into a class of data that become framed and evaluation at the point with zero labels is
a weak equivalence on the maps out of framed functions into `C`, then evaluation of framed field
theories at the point is one. -/
theorem isWeakEquivalence_evalPoint_of_deformations
    (hQ : ∀ J, Q J → CriticalData.IsInFiltration (n + 2) (mapLabel π J))
    (h : ∀ {d : Local.Index (n + 1)} {l : ℕ}
      (x : ((fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌),
      (∀ s : Canon.TopologicalSimplex l, (∃ i, s i = 0) → HasCriticalPointsIn Q
        (atParam (b := ⦋l⦌) (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _)
          s)) →
      ∃ (y : ((fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌)
        (G : Tower.Deformation (b := ⦋l⦌)
          (x : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _) y),
        G.KeepsOver (HasCriticalPointsIn Q) {s | ∃ i, s i = 0} ∧
        HasCriticalPointsIn Q (y : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (x : ((Generation.framedSub n).toDiagram.obj (objectIndex (n + 1))) _⦋0⦌)
    (hx : x.1 = ((Slices.zeroLabels (n + 1)).app (objectIndex (n + 1))).app (op ⦋0⦌)
      (framesPoint (n + 1)))
    (heval : HigherCat.IsWeakEquivalence (coherentNat.evalAt
      (F := (Generation.framedSub n).toDiagram) (G := Functor.uncurry.obj C)
      (objectIndex (n + 1)) x)) :
    HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (n + 1) C) := by
  let y : ((criticalSub Q).toDiagram.obj (objectIndex (n + 1))) _⦋0⦌ :=
    ⟨_, constLabel_framesPoint_mem Q⟩
  have hy : ((toFramedSub π hQ).app (objectIndex (n + 1))).app (op ⦋0⦌) y = x :=
    Subtype.ext ((ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (constLabel_mapLabels π) (objectIndex (n + 1))) (op ⦋0⦌)) _).trans hx.symm)
  refine Assembly.isWeakEquivalence_evalPoint_of_isLocal_comp C hC
    (φ := (Generation.framedSub n).ι ≫ forgetLabels (n + 1))
    (ψ := toFramedSub π hQ) (isLocal_toFramedSub_forgetLabels π hQ h) y ?_ (hy.symm ▸ heval)
  rw [toFramedSub_comp_forgetLabels]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (constLabel_forgetLabels (n := n + 1) (0 : L)) (objectIndex (n + 1))) (op ⦋0⦌)) _

end CobordismGeneral.FramedFunctions
