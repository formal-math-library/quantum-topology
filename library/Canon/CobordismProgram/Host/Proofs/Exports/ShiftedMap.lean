import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedMap
import Canon.CobordismProgram.Host.Proofs.LevelLabels

/-!
# Cancelling pairs in the shifted placement as maps, in a host

The configuration of a pair with the square of the first time of the plane, over orthonormal
vectors, gives a map of the part over the cube into the end of the step of the index above the
number of the negative vectors. Its long box moves through the birth along the interval. This is
shown here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat

open CobordismLow CobordismLow.Sites

open CobordismLow.Local (Index corep part Sub longVertices)

open CobordismLow.Local.DiagonalCylinder (start)

open CobordismLow.Opens (fieldBord)

noncomputable section

open CobordismGeneral CobordismGeneral.Generation

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {P : Type} [TopologicalSpace P]

variable [T2Space P] (V : C(P, FramingSpace (c + 2) (j + 3))) (hc : c ≤ j + 1)
  (hV : ∀ p i l, (V p).1 i ⬝ᵥ (V p).1 l = if i = l then 1 else 0) (hVl : IsLevelFraming V)

variable {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The configuration of a pair in the shifted placement.** -/
def shiftedMap :
    (part (cubeRegion (j + 1))).toDiagram ⋙ tensorRight S ⟶
      (filtration (j + 2) (c + 2)).toDiagram :=
  Sub.lift
    (profileMap (shiftedLabel V) (part (cubeRegion (j + 1))).ι
      (fun x ↦ isProfileModel_shiftedPair (V := V) hc x.1 x.2) Rd)
    (filtration (j + 2) (c + 2))
    fun y ↦ Host.profile _ hVl (hVl.isLevelLabel_saddleLabel _) (Rd.read y.2)
      (hasCriticalPointsIn_shiftedPair V hc hV y.1.1 y.1.2 (Rd.read y.2))

/-- A simplex of the configuration is the family of the model. -/
theorem shiftedMap_app {d : Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (y : (((part (cubeRegion (j + 1))).toDiagram ⋙ tensorRight S).obj d).obj l) :
    ((((shiftedMap V hc hV hVl Rd).app d).app l y).1 :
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
      fun y ↦ Host.profile _ (B := V.comp ContinuousMap.fst) (fun p ↦ hVl p.1)
        (IsLevelFraming.isLevelLabel_saddleLabel (fun p ↦ hVl p.1) _) (Rd.cylinder.read y.2)
        (hasCriticalPointsIn_shiftedLong hc (fun p ↦ hV p.1) y.1 (Rd.cylinder.read y.2))

/-- A simplex of the moving box. -/
theorem shiftedBend_app {d : Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Index.mk 1 (cubeIndex (j + 3))) ⋙ tensorRight S) ⋙
      tensorRight Δ[1]).obj d).obj l) :
    ((((shiftedBend V hc hV hVl Rd).app d).app l z).1 :
      StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      (isProfileModel_shiftedLong (V := V.comp ContinuousMap.fst) hc z.1.1).family
        (shiftedLabel (V.comp ContinuousMap.fst)).continuous.continuousOn
        ((Rd.read z.1.2).prodMk (edgeParam z.2)) (a := l.unop) :=
  rfl

/-- **The moving box starts at the long box of the configuration.** -/
theorem start_shiftedBend :
    start _ ≫ shiftedBend V hc hV hVl Rd =
      Functor.whiskerRight (longRegion (j + 1)) (tensorRight S) ≫ shiftedMap V hc hV hVl Rd := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    Subtype.ext ?_)
  refine (shiftedBend_app V hc hV hVl Rd _).trans (Eq.trans ?_ (shiftedMap_app V hc hV hVl Rd
    ((((longRegion (j + 1)).app d).app l y.1), y.2)).symm)
  have ht : ∀ s, edgeParam (((start (corep (Index.mk 1 (cubeIndex (j + 3))) ⋙
      tensorRight S)).app d).app l y).2 s = 0 := fun s ↦ Subtype.ext (edgeParam_ι₀ y s)
  refine IsProfileModel.family_congr _ _ _ _ _ _ (CobordismGeneral.Generation.colour_faceHom_comp _
      _).symm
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

end CobordismProgram.Host
