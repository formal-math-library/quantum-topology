import Canon.CobordismGeneral.Generation.Proofs.Exports.MirroredCorner

/-!
# Turning the corner round along an interval of parameters

Over the product of the parameters with the interval the turning runs from one to minus one.  Where
it is one the turned corner is the corner of the pair, member by member.

## Main definitions

* `CobordismGeneral.Generation.turning`: the turning along the interval.
* `CobordismGeneral.Generation.turnedCylinder`: the turned corners along it.

## Main results

* `CobordismGeneral.Generation.family_turned_one`, `turnedCylinder_app`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index part pairIndex vertexMap)
open CobordismLow.Sites (pairGrid pairProfile)

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] [T2Space P] [T2Space Q]
  (c : C(P, ℝ)) (hc : ∀ s, c s ∈ Icc (-1 : ℝ) 1)

/-- **Where the turning is one, the turned corner is the corner of the pair.** -/
theorem family_turned_one {d : Index (j + 2)} (z : Index.mk 1 (cubePairIndex j) ⟶ d)
    (hz : Local.face z ∈ cubeCorner j) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) (g' : C(Canon.TopologicalSimplex a.len, Q))
    (hcg : ∀ s, c (g s) = 1) (B : C(P, FramingSpace 1 (j + 2))) (B' : C(Q, FramingSpace 1 (j + 2)))
    (hB : ∀ s, B' (g' s) = B (g s))
    (h : IsBirthModel 1 (faceGrid (pairCubeGrid Q j) z) (fun q ↦ pairProfile 0 q.1) (colour z)) :
    ((isTurnedFace_cubeCorner c hc j z hz).isBirthModel.isProfileModel_standardFrame B le_rfl
          (by omega)).family (turnedLabel B c).continuous.continuousOn g =
      (h.isProfileModel_standardFrame B' le_rfl (by omega)).family
        (framingLabel B').continuous.continuousOn g' := by
  refine IsProfileModel.family_congr _ _ _ _ _ _ rfl ?_ (fun u s ↦ ?_) fun u s _ ↦ ⟨rfl, ?_⟩
  · funext r
    by_cases hr : r = cutDir j
    · subst hr
      refine IntervalFamily.ext (funext fun x ↦ funext fun s ↦ ?_)
        (funext fun x ↦ funext fun s ↦ ?_)
      · change (prefixGrid (turnedGrid c hc) j).lo (cutDir j) (vertexMap z (cutDir j) x) (g s) =
          (prefixGrid (pairGrid Q) j).lo (cutDir j) (vertexMap z (cutDir j) x) (g' s)
        rw [(prefixGrid_cutVertex _ j _).1, (prefixGrid_cutVertex _ j _).1]
        exact (congrArg (turnedLo · _) (hcg s)).trans (congrFun turnedLo_one _)
      · change (prefixGrid (turnedGrid c hc) j).hi (cutDir j) (vertexMap z (cutDir j) x) (g s) =
          (prefixGrid (pairGrid Q) j).hi (cutDir j) (vertexMap z (cutDir j) x) (g' s)
        rw [(prefixGrid_cutVertex _ j _).2, (prefixGrid_cutVertex _ j _).2]
        exact (congrArg (turnedHi · _) (hcg s)).trans (congrFun turnedHi_one _)
    · exact IntervalFamily.ext
        (funext fun _ ↦ funext fun s ↦ (prefixGrid_turnedGrid_of_ne c hc (g' s) (g s) hr _).1.symm)
        (funext fun _ ↦ funext fun s ↦ (prefixGrid_turnedGrid_of_ne c hc (g' s) (g s) hr _).2.symm)
  · refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last => simp [foldProfile, hB, hcg, turnedProfile_one]
    | cast r => simp [hB]
  · simp [turnedLabel, hcg, framingLabel, hB]

variable (P)

/-- The turning, from one to minus one along the interval. -/
def turning : C(P × unitInterval, ℝ) :=
  ⟨fun q ↦ 1 - 2 * (q.2 : ℝ), by fun_prop⟩

omit [T2Space P] in
/-- It stays between minus one and one. -/
theorem turning_mem (q : P × unitInterval) : turning P q ∈ Icc (-1 : ℝ) 1 := by
  have := q.2.2
  simp only [turning, ContinuousMap.coe_mk, mem_Icc] at this ⊢
  constructor <;> linarith

variable {P} (j) (B : C(P, FramingSpace 1 (j + 2))) {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P)

/-- **The corner turned round along the interval**, in the bordisms of index zero. -/
def turnedCylinder : ((part (cubeCorner j)).toDiagram ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶
    (filtration (j + 1) 1).toDiagram :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (tensorRightTensor S Δ[1]).inv ≫
    turnedCornerMap (turning P) (turning_mem P) j (cylinderFraming B) Rd.cylinder

/-- A simplex of the cylinder. -/
theorem turnedCylinder_app {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (y : ((((part (cubeCorner j)).toDiagram ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj l) :
    ((((turnedCylinder j B Rd).app d).app l y).1 :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      ((isTurnedFace_cubeCorner (turning P) (turning_mem P) j y.1.1.1
          y.1.1.2).isBirthModel.isProfileModel_standardFrame (cylinderFraming B) le_rfl
          (by omega)).family (turnedLabel (cylinderFraming B) (turning P)).continuous.continuousOn
        ((Rd.read y.1.2).prodMk (edgeParam y.2)) (a := l.unop) :=
  rfl

end CobordismGeneral.Generation
