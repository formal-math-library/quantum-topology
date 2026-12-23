import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedData
import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedReflection
import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedCylinder

/-!
# Turning the corner of a shifted birth along an interval of parameters

Over the product of the parameters with the interval the turning runs from one to minus one, the
second vector of the plane times the turning being the label.  The cylinder starts at the corner of
the birth and ends at that of the birth with the last vector negated, read backwards.

## Main definitions

* `CobordismGeneral.Generation.shiftedCylinder`: the turned corners along the interval.

## Main results

* `start_shiftedCylinder_app`, `finish_shiftedCylinder_app`: its two ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index part pairIndex)
open CobordismLow.Local.DiagonalCylinder (start finish)
open CobordismLow.Sites (pairGrid pairProfile)
open CobordismGeneral.Values (reverseStructured)

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

variable [T2Space P] [T2Space Q]

/-- **Shifted models with the same data at two simplices of parameters have the same family.** -/
theorem family_shifted_congr {d : Index (j + 3)} (z : Index.mk 1 (cubePairIndex (j + 1)) ⟶ d)
    {D : MovingGrid P fun r ↦ (pairIndex r).len} {D' : MovingGrid Q fun r ↦ (pairIndex r).len}
    {μ : ℝ × P → ℝ} {μ' : ℝ × Q → ℝ} {B : C(P, FramingSpace (c + 2) (j + 3))}
    {B' : C(Q, FramingSpace (c + 2) (j + 3))}
    (h : IsProfileModel (faceGrid (shiftedGrid D j) z) (timedRows B)
      (planeProfile (shiftedProfile μ)) (modelForm B c) (standardFrame (j + 2) P) (colour z))
    (h' : IsProfileModel (faceGrid (shiftedGrid D' j) z) (timedRows B')
      (planeProfile (shiftedProfile μ')) (modelForm B' c) (standardFrame (j + 2) Q) (colour z))
    (w : C(P, Coord 2)) (w' : C(Q, Coord 2)) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) (g' : C(Canon.TopologicalSimplex a.len, Q))
    (hlo : ∀ r x s, D.lo r x (g s) = D'.lo r x (g' s))
    (hhi : ∀ r x s, D.hi r x (g s) = D'.hi r x (g' s))
    (hμ : ∀ x s, μ' (x, g' s) = μ (x, g s)) (hB : ∀ s, B' (g' s) = B (g s))
    (hw : ∀ s, w' (g' s) = w (g s)) :
    h.family (saddleLabel B w).continuous.continuousOn g =
      h'.family (saddleLabel B' w').continuous.continuousOn g' := by
  refine IsProfileModel.family_congr _ _ _ _ _ _ rfl ?_ (fun u s ↦ ?_) fun u s _ ↦ ⟨rfl, ?_⟩
  · refine funext fun r ↦ IntervalFamily.ext (funext fun x ↦ funext fun s ↦ ?_)
      (funext fun x ↦ funext fun s ↦ ?_)
    · exact congrArg ((if (r : ℕ) < j then (2 : ℝ) else 1) * ·)
        (prefixGrid_congr (fun r x ↦ ⟨hlo r x s, hhi r x s⟩) (j + 1) r _).1
    · exact congrArg ((if (r : ℕ) < j then (2 : ℝ) else 1) * ·)
        (prefixGrid_congr (fun r x ↦ ⟨hlo r x s, hhi r x s⟩) (j + 1) r _).2
  · refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last => simp [planeProfile, shiftedProfile, hμ, hB]
    | cast r => simp [hB]
  · funext i
    change dite _ _ _ = dite _ _ _
    simp only [hB, hw]

variable (P) in
/-- The second axis of the plane times the turning. -/
def turningAxis : C(P × unitInterval, Coord 2) :=
  ⟨fun q ↦ Pi.single 1 (turning P q), (continuous_single 1).comp (turning P).continuous⟩

variable (hc : c ≤ j + 1) (V : C(P, FramingSpace (c + 2) (j + 3)))
  (hV : ∀ p i l, (V p).1 i ⬝ᵥ (V p).1 l = if i = l then 1 else 0) {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P)

/-- **The corner of a shifted birth turned round along the interval.** -/
def shiftedCylinder : ((part (cubeCorner (j + 1))).toDiagram ⋙ tensorRight S) ⋙ tensorRight Δ[1] ⟶
    (filtration (j + 2) (c + 1)).toDiagram :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (tensorRightTensor S Δ[1]).inv ≫
    shiftedTurnedMap (turning P) (turning_mem P) hc (V.comp ContinuousMap.fst) (turningAxis P)
      (fun p ↦ hV p.1) Rd.cylinder

/-- A simplex of the cylinder. -/
theorem shiftedCylinder_app {d : Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (y : ((((part (cubeCorner (j + 1))).toDiagram ⋙ tensorRight S) ⋙ tensorRight Δ[1]).obj d).obj
      l) :
    ((((shiftedCylinder hc V hV Rd).app d).app l y).1 :
      StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      (isProfileModel_shiftedTurned (turning P) (turning_mem P) hc (V.comp ContinuousMap.fst)
          y.1.1.1 y.1.1.2).family (saddleLabel (V.comp ContinuousMap.fst)
            (turningAxis P)).continuous.continuousOn
        ((Rd.read y.1.2).prodMk (edgeParam y.2)) (a := l.unop) :=
  rfl

variable {d : Index (j + 3)} {l : SimplexCategoryᵒᵖ}
  (y : (((part (cubeCorner (j + 1))).toDiagram ⋙ tensorRight S).obj d).obj l)

/-- **The cylinder starts at the corner of the birth.** -/
theorem start_shiftedCylinder_app
    (h : IsProfileModel (faceGrid (shiftedGrid (pairGrid P) j) y.1.1) (timedRows V)
      (planeProfile (shiftedProfile fun q ↦ pairProfile 0 q.1)) (modelForm V c)
      (standardFrame (j + 2) P) (colour y.1.1)) :
    ((((start _ ≫ shiftedCylinder hc V hV Rd).app d).app l y).1 :
      StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      h.family (shiftedLabel V).continuous.continuousOn (Rd.read y.2) (a := l.unop) := by
  refine (shiftedCylinder_app hc V hV Rd (((start _).app d).app l y)).trans ?_
  have ht : ∀ s, turning P ((Rd.read y.2).prodMk
      (edgeParam (((start ((part (cubeCorner (j + 1))).toDiagram ⋙ tensorRight S)).app d).app l
        y).2) s) = 1 := fun s ↦ by
    change (1 : ℝ) - 2 * ((edgeParam (((SSet.ι₀).app l y).2) s : unitInterval) : ℝ) = 1
    rw [edgeParam_ι₀ y s]
    norm_num
  refine family_shifted_congr _ _ h _ _ _ _ (fun r x s ↦ ?_) (fun r x s ↦ ?_) (fun x s ↦ ?_)
    (fun _ ↦ rfl) fun s ↦ ?_
  · induction r using Fin.cases with
    | zero => exact (congrArg (turnedLo · x) (ht s)).trans (congrFun turnedLo_one x)
    | succ r => rfl
  · induction r using Fin.cases with
    | zero => exact (congrArg (turnedHi · x) (ht s)).trans (congrFun turnedHi_one x)
    | succ r => rfl
  · exact ((congrArg (turnedProfile · x) (ht s)).trans (turnedProfile_one x)).symm
  · exact (congrArg (fun x : ℝ ↦ (Pi.single 1 x : Coord 2)) (ht s)).symm

/-- **It ends at the corner of the birth with the last vector negated, read backwards.** -/
theorem finish_shiftedCylinder_app
    (h : IsProfileModel (faceGrid (shiftedGrid (pairGrid P) j) (turnPair (j + 1) y.1.1))
      (timedRows (flipLast V)) (planeProfile (shiftedProfile fun q ↦ pairProfile 0 q.1))
      (modelForm (flipLast V) c) (standardFrame (j + 2) P) (colour (turnPair (j + 1) y.1.1))) :
    ((((finish _ ≫ shiftedCylinder hc V hV Rd).app d).app l y).1 :
      StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      reverseStructured (cutDir (j + 1))
        (h.family (shiftedLabel (flipLast V)).continuous.continuousOn (Rd.read y.2)
          (a := l.unop)) := by
  refine (shiftedCylinder_app hc V hV Rd (((finish _).app d).app l y)).trans ?_
  have ht : ∀ s, turning P ((Rd.read y.2).prodMk
      (edgeParam (((finish ((part (cubeCorner (j + 1))).toDiagram ⋙ tensorRight S)).app d).app l
        y).2) s) = -1 := fun s ↦ by
    change (1 : ℝ) - 2 * ((edgeParam (((SSet.ι₁).app l y).2) s : unitInterval) : ℝ) = -1
    rw [edgeParam_ι₁ y s]
    norm_num
  let f : C(P, ℝ) := ContinuousMap.const P (-1)
  have hf : ∀ s, f s ∈ Icc (-1 : ℝ) 1 := fun _ ↦ ⟨le_rfl, by norm_num [f]⟩
  refine Eq.trans ?_ (reverse_shiftedPair V hV hc f hf (ContinuousMap.const P (Pi.single 1 (-1)))
    (ContinuousMap.const P (Pi.single 1 1)) (fun _ ↦ by simp) y.1.1 y.1.2 h (Rd.read y.2)
    fun _ ↦ rfl).symm
  refine family_shifted_congr _ _ _ _ _ _ _ (fun r x s ↦ ?_) (fun r x s ↦ ?_) (fun x s ↦ ?_)
    (fun _ ↦ rfl) fun s ↦ ?_
  · induction r using Fin.cases with
    | zero => exact congrArg (turnedLo · x) (ht s)
    | succ r => rfl
  · induction r using Fin.cases with
    | zero => exact congrArg (turnedHi · x) (ht s)
    | succ r => rfl
  · exact (congrArg (turnedProfile · x) (ht s)).symm
  · exact (congrArg (fun x : ℝ ↦ (Pi.single 1 x : Coord 2)) (ht s)).symm

end CobordismGeneral.Generation
