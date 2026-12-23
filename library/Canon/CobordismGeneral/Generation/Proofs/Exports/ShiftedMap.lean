import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedData
import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedGrid
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthMap
import Canon.CobordismGeneral.Generation.Proofs.Models.Pair

/-!
# Cancelling pairs in the shifted placement as maps

The configuration of a pair with the square of the first time of the plane, over orthonormal
vectors, gives a map of the part over the cube into the end of the step of the index above the
number of the negative vectors.  Its long box moves through the birth along the interval.

## Main definitions

* `CobordismGeneral.Generation.shiftedMap`: the configuration.
* `CobordismGeneral.Generation.shiftedBend`: the moving long box.

## Main results

* `CobordismGeneral.Generation.faceGrid_shiftedGrid`: the intervals of the last two directions.
* `CobordismGeneral.Generation.start_shiftedBend`: the moving box starts in the configuration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.Sites
open CobordismLow.Local (Index corep part Sub longVertices)
open CobordismLow.Local.DiagonalCylinder (start)
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ} {P : Type} [TopologicalSpace P]

/-- In the last two directions a face of the shifted intervals has those over the cube. -/
theorem faceGrid_shiftedGrid {p : Fin 2 → SimplexCategory} (D : MovingGrid P fun r ↦ (p r).len)
    {d : Index (j + 3)} (z : Index.mk 1 (prefixIndex (j + 1) p) ⟶ d) {r : Fin (j + 3)}
    (hr : j ≤ (r : ℕ)) :
    (faceGrid (shiftedGrid D j) z).lo r = (faceGrid (prefixGrid D (j + 1)) z).lo r ∧
      (faceGrid (shiftedGrid D j) z).hi r = (faceGrid (prefixGrid D (j + 1)) z).hi r := by
  constructor <;> funext x <;>
    simp [MovingGrid.reindex, (shiftedGrid_of_le D hr).1, (shiftedGrid_of_le D hr).2]

/-- **The faces of the configuration are profile models.** -/
theorem isProfileModel_shiftedPair {V : C(P, FramingSpace (c + 2) (j + 3))} (hc : c ≤ j + 1)
    {d : Index (j + 3)} (z : Index.mk 1 (cubePairIndex (j + 1)) ⟶ d)
    (hz : Local.face z ∈ cubeRegion (j + 1)) :
    IsProfileModel (faceGrid (shiftedGrid (pairGrid P) j) z) (timedRows V)
      (planeProfile (shiftedProfile fun q ↦ pairProfile 0 q.1)) (modelForm V c)
      (standardFrame (j + 2) P) (colour z) :=
  isProfileModel_planeProfile
    (isSmoothAlongFibres_shiftedProfile (IsSmoothAlongFibres.of_contDiff (by
      unfold pairProfile; fun_prop)))
    hc (isPlanarModel_shiftedPair hc z hz)

/-- **The faces of the moving long box are profile models.** -/
theorem isProfileModel_shiftedLong {V : C(P × unitInterval, FramingSpace (c + 2) (j + 3))}
    (hc : c ≤ j + 1) {d : Index (j + 3)} (z : Index.mk 1 (cubeIndex (j + 3)) ⟶ d) :
    IsProfileModel
      (faceGrid ((shiftedGrid (pairGrid (P × unitInterval)) j).reindex
        fun r ↦ (cubeBox (j + 1) longVertices r).toOrderHom) z)
      (timedRows V) (planeProfile (shiftedProfile fun q : ℝ × (P × unitInterval) ↦
        pairProfile q.2.2 q.1)) (modelForm V c) (standardFrame (j + 2) (P × unitInterval))
      (colour z) :=
  isProfileModel_planeProfile
    (isSmoothAlongFibres_shiftedProfile
      (IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ pairProfile z.2 z.1)
        (by unfold pairProfile; fun_prop) (φ := fun p : P × unitInterval ↦ (p.2 : ℝ))
        (continuous_subtype_val.comp continuous_snd) univ))
    hc (isPlanarModel_shiftedLong hc z)

variable [T2Space P] (V : C(P, FramingSpace (c + 2) (j + 3))) (hc : c ≤ j + 1)
  (hV : ∀ p i l, (V p).1 i ⬝ᵥ (V p).1 l = if i = l then 1 else 0)

include hV in
/-- **The critical points of the configuration** are in the end of the step. -/
theorem hasCriticalPointsIn_shiftedPair {d : Index (j + 3)}
    (z : Index.mk 1 (cubePairIndex (j + 1)) ⟶ d) (hz : Local.face z ∈ cubeRegion (j + 1))
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) :
    HasCriticalPointsIn (CriticalData.IsInFiltration (c + 2))
      ((isProfileModel_shiftedPair (V := V) hc z hz).family
        (shiftedLabel V).continuous.continuousOn g) := by
  by_cases ho : (colour z).isSome
  swap
  · refine (isProfileModel_shiftedPair (V := V) hc z hz).hasCriticalPointsIn
      (fun _ ↦ (shiftedLabel V).continuous.continuousOn) g fun i _ _ _ _ _ _ _ _ ↦ ?_
    rw [Option.not_isSome_iff_eq_none.1 ho] at i
    exact i.elim0
  exact (isPlanarModel_shiftedPair hc z hz ho).hasCriticalPointsIn_shifted_isInFiltration
    (IsSmoothAlongFibres.of_contDiff (by unfold pairProfile; fun_prop)) hV g
    fun _ w _ _ _ _ ↦ lt_of_lt_of_eq three_pos (iteratedDeriv_pairProfile _ (w 1)).2.2.symm

omit V hV in
/-- **The critical points of the moving long box** are in the end of the step. -/
theorem hasCriticalPointsIn_shiftedLong {W : C(P × unitInterval, FramingSpace (c + 2) (j + 3))}
    (hW : ∀ p i l, (W p).1 i ⬝ᵥ (W p).1 l = if i = l then 1 else 0) {d : Index (j + 3)}
    (z : Index.mk 1 (cubeIndex (j + 3)) ⟶ d) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P × unitInterval)) :
    HasCriticalPointsIn (CriticalData.IsInFiltration (c + 2))
      ((isProfileModel_shiftedLong (V := W) hc z).family
        (shiftedLabel W).continuous.continuousOn g) := by
  by_cases ho : (colour z).isSome
  swap
  · refine (isProfileModel_shiftedLong (V := W) hc z).hasCriticalPointsIn
      (fun _ ↦ (shiftedLabel W).continuous.continuousOn) g fun i _ _ _ _ _ _ _ _ ↦ ?_
    rw [Option.not_isSome_iff_eq_none.1 ho] at i
    exact i.elim0
  exact (isPlanarModel_shiftedLong hc z ho).hasCriticalPointsIn_shifted_isInFiltration
    (IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ pairProfile z.2 z.1)
      (by unfold pairProfile; fun_prop) (φ := fun p : P × unitInterval ↦ (p.2 : ℝ))
      (continuous_subtype_val.comp continuous_snd) univ) hW g
    fun s w _ _ _ _ ↦ by
      change 0 < iteratedDeriv 3 (pairProfile (s.2 : ℝ)) (w 1)
      rw [(iteratedDeriv_pairProfile _ _).2.2]
      exact three_pos

variable {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The configuration of a pair in the shifted placement.** -/
def shiftedMap :
    (part (cubeRegion (j + 1))).toDiagram ⋙ tensorRight S ⟶
      (filtration (j + 2) (c + 2)).toDiagram :=
  Sub.lift
    (profileMap (shiftedLabel V) (part (cubeRegion (j + 1))).ι
      (fun x ↦ isProfileModel_shiftedPair (V := V) hc x.1 x.2) Rd)
    (filtration (j + 2) (c + 2))
    fun y ↦ hasCriticalPointsIn_shiftedPair V hc hV y.1.1 y.1.2 (Rd.read y.2)

/-- A simplex of the configuration is the family of the model. -/
theorem shiftedMap_app {d : Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (y : (((part (cubeRegion (j + 1))).toDiagram ⋙ tensorRight S).obj d).obj l) :
    ((((shiftedMap V hc hV Rd).app d).app l y).1 :
      StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      (isProfileModel_shiftedPair (V := V) hc y.1.1 y.1.2).family
        (shiftedLabel V).continuous.continuousOn (Rd.read y.2) (a := l.unop) :=
  rfl

/-- **The long box moving along the interval through the birth.** -/
def shiftedBend :
    (corep (Index.mk 1 (cubeIndex (j + 3))) ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶
      (filtration (j + 2) (c + 2)).toDiagram :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (tensorRightTensor S Δ[1]).inv ≫
    Sub.lift
      (profileMap (shiftedLabel (V.comp ContinuousMap.fst)) (𝟙 _)
        (fun x ↦ isProfileModel_shiftedLong (V := V.comp ContinuousMap.fst) hc x) Rd.cylinder)
      (filtration (j + 2) (c + 2))
      fun y ↦ hasCriticalPointsIn_shiftedLong hc (fun p ↦ hV p.1) y.1 (Rd.cylinder.read y.2)

/-- A simplex of the moving box. -/
theorem shiftedBend_app {d : Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Index.mk 1 (cubeIndex (j + 3))) ⋙ tensorRight S) ⋙
      tensorRight Δ[1]).obj d).obj l) :
    ((((shiftedBend V hc hV Rd).app d).app l z).1 :
      StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      (isProfileModel_shiftedLong (V := V.comp ContinuousMap.fst) hc z.1.1).family
        (shiftedLabel (V.comp ContinuousMap.fst)).continuous.continuousOn
        ((Rd.read z.1.2).prodMk (edgeParam z.2)) (a := l.unop) :=
  rfl

/-- **The moving box starts at the long box of the configuration.** -/
theorem start_shiftedBend :
    start _ ≫ shiftedBend V hc hV Rd =
      Functor.whiskerRight (longRegion (j + 1)) (tensorRight S) ≫ shiftedMap V hc hV Rd := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    Subtype.ext ?_)
  refine (shiftedBend_app V hc hV Rd _).trans (Eq.trans ?_ (shiftedMap_app V hc hV Rd
    ((((longRegion (j + 1)).app d).app l y.1), y.2)).symm)
  have ht : ∀ s, edgeParam (((start (corep (Index.mk 1 (cubeIndex (j + 3))) ⋙
      tensorRight S)).app d).app l y).2 s = 0 := fun s ↦ Subtype.ext (edgeParam_ι₀ y s)
  refine IsProfileModel.family_congr _ _ _ _ _ _ (colour_faceHom_comp _ _).symm
    (funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun s ↦ ?_)
      (funext fun i ↦ funext fun s ↦ ?_)) (fun u s ↦ ?_) fun u s _ ↦ ⟨rfl, rfl⟩
  · refine (congrArg (fun t ↦ ((shiftedGrid (pairGrid (P × unitInterval)) j).reindex
      fun r ↦ (cubeBox (j + 1) longVertices r).toOrderHom).lo r _ ((Rd.read y.2 s), t))
        (ht s)).trans ?_
    exact congrArg ((if (r : ℕ) < j then (2 : ℝ) else 1) * ·)
      (pairCubeGrid_eq (Rd.read y.2 s, (0 : unitInterval)) (Rd.read y.2 s) (j + 1) r _).1
  · refine (congrArg (fun t ↦ ((shiftedGrid (pairGrid (P × unitInterval)) j).reindex
      fun r ↦ (cubeBox (j + 1) longVertices r).toOrderHom).hi r _ ((Rd.read y.2 s), t))
        (ht s)).trans ?_
    exact congrArg ((if (r : ℕ) < j then (2 : ℝ) else 1) * ·)
      (pairCubeGrid_eq (Rd.read y.2 s, (0 : unitInterval)) (Rd.read y.2 s) (j + 1) r _).2
  · refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last =>
      simp only [profileTimes_last, planeProfile, shiftedProfile]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
      exact congrArg (fun t : unitInterval ↦ pairProfile t _) (ht s).symm
    | cast r => simp only [profileTimes_castSucc]; rfl

end CobordismGeneral.Generation
