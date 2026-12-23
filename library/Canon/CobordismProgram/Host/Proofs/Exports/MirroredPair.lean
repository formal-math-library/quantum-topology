import Canon.CobordismGeneral.Generation.Proofs.Exports.MirroredPair
import Canon.CobordismProgram.Host.Proofs.Exports.TurnedCylinder
import Canon.CobordismProgram.Host.Proofs.LevelFraming

/-!
# The corners of the configuration and of the mirrored one, in a host

The configuration of indices zero and one with the time before the last reversed is a configuration
in the diagram opposite in that direction. At the opposite framing its corner, listed backwards, is
the end of the turned corners which start at the corner of the configuration, so in the last two
directions the two corners have one component. This is shown here in the classes of a host, for
models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat

open CobordismLow

open CobordismLow.Local (Index part insertParam pairIndex pairCorner pairRegion vertexMap)

open CobordismLow.Opens (fieldBord)

open CobordismLow.Sites (singReading pairProfile)

open CobordismGeneral.Values (timeReversal revIndex lastTwo)

noncomputable section

open CobordismGeneral CobordismGeneral.Generation

namespace CobordismProgram.Host

variable [Host]

variable {k n : ℕ}

section Ends

variable {j : ℕ} {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
  (x : ((part (cubeCorner j)).toDiagram.obj d).obj l)
  (x' : ((part (cubeRegion j)).toDiagram.obj d).obj l)
  (u : (framingSimplices 1 (j + 1)).obj l) (e : (Δ[1] : SSet.{0}).obj l)

/-- **At time zero the turned corner is the corner of the configuration.** -/
theorem turnedCylinder_zero (hx : x'.1 = x.1) (he : ∀ s, (edgeParam e s : ℝ) = 0) :
    (((turnedCylinder j ((pairFraming j 0).comp appendZero)
      (IsLevelFraming.orthLast (B := appendZero) appendZero_apply_last) (singReading _)).app d).app
          l ((x, u), e)).1 =
      ((pairFamilies j 0 (by omega)).app d).app l (x', (levelSimplices 1 (j + 1)).app l u) := by
  refine (turnedCylinder_app j _ _ _ _).trans ?_
  have h := isBirthModel_pairFamilies j 0 (l := l) x'
  refine Eq.trans ?_ (pairFamilies_app j 0 (by omega) _).symm
  refine Eq.trans (family_turned_one (turning _) (turning_mem _) x.1 x.2
    (((singReading _).read u).prodMk (edgeParam e)) ((singReading _).read ((levelSimplices 1 (j +
        1)).app l u)) (fun s ↦ ?_)
    (cylinderFraming ((pairFraming j 0).comp appendZero)) (pairFraming j 0) (fun s ↦ rfl) (hx ▸ h))
        ?_
  · change 1 - 2 * (edgeParam e s : ℝ) = 1
    rw [he]
    norm_num
  · exact family_eq_of_eq (framingLabel (pairFraming j 0)) (D := pairCubeGrid _ j) _ _ hx.symm _

/-- **At time one it is the corner of the configuration at the opposite parameter reversed.** -/
theorem turnedCylinder_one (hx : x'.1 = turnPair j x.1) (he : ∀ s, (edgeParam e s : ℝ) = 1) :
    (((turnedCylinder j ((pairFraming j 0).comp appendZero)
      (IsLevelFraming.orthLast (B := appendZero) appendZero_apply_last) (singReading _)).app d).app
          l ((x, u), e)).1 =
      ((timeReversal (cutDir j)).app d).app l
        (((pairFamilies j 0 (by omega)).app d).app l (x', oppositeParam ((levelSimplices 1 (j +
            1)).app l u))) := by
  refine (turnedCylinder_app j _ _ _ _).trans ?_
  have h := isBirthModel_pairFamilies j 0 (l := l) x'
  refine Eq.trans ?_ (congrArg (Values.reverseStructured (cutDir j))
    (pairFamilies_app j 0 (by omega) (x', oppositeParam ((levelSimplices 1 (j + 1)).app l u)))).symm
  refine Eq.trans (reverseStructured_turn x.1 x.2 (turning _) (turning_mem _)
    (((singReading _).read u).prodMk (edgeParam e)) ((singReading _).read (oppositeParam
        ((levelSimplices 1 (j + 1)).app l u)))
    (fun s ↦ ?_) (cylinderFraming ((pairFraming j 0).comp appendZero)) (pairFraming j 0) (fun s ↦
        ?_)
    (hx ▸ h)).symm ?_
  · change 1 - 2 * (edgeParam e s : ℝ) = -1
    rw [he]
    norm_num
  · change (orthLast ((singReading _).read (oppositeParam ((levelSimplices 1 (j + 1)).app l u))
      s)).1 =
      -(orthLast (appendZero ((singReading _).read u s))).1
    rw [orthLast_one, orthLast_one]
    rfl
  · exact congrArg (Values.reverseStructured (cutDir j))
      (family_eq_of_eq (framingLabel (pairFraming j 0)) (D := pairCubeGrid _ j) _ _ hx.symm _)

end Ends

end CobordismProgram.Host

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

open CobordismGeneral.Generation

variable [Host] {j : ℕ} {t : (framingSimplices 1 (j + 1)) _⦋0⦌}
  {t' : (framingSimplices 1 (j + 2)) _⦋0⦌}

/-- **The corners of the configuration and of the mirrored one at the opposite parameter have one
component.** -/
theorem π₀_cornerShift_mirroredReading
    (ht : t' = oppositeParam ((levelSimplices 1 (j + 1)).app _ t))
    (v : (part (cubeRegion j)).toDiagram ⟶ (filtration (j + 1) 2).toDiagram)
    (hv : v ≫ (filtration (j + 1) 2).ι = insertParam _ ((levelSimplices 1 (j + 1)).app _ t) ≫
        pairFamilies j 0 (by omega))
    (v' : (part (cubeRegion j)).toDiagram ⟶
      revIndex (cutDir j) ⋙ (filtration (j + 1) 2).toDiagram)
    (hv' : v' ≫ Functor.whiskerLeft (revIndex (cutDir j)) (filtration (j + 1) 2).ι =
      insertParam _ t' ≫ pairFamilies j 0 (by omega) ≫ timeReversal (cutDir j)) :
    SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ mirroredReading (cubeAll pairRegion j ≫ v'))) =
      SSet.π₀.mk (mapSpace.ofHom (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))) ≫
          toLastTwo j (cubeAll pairRegion j ≫ v))) := by
  subst ht
  refine π₀_mk_cornerShift_mirroredReading v v' (mapSpace.π₀_mk_ofHom_of_homotopy
    (Functor.whiskerRight (insertParam (part (cubeCorner j)).toDiagram t) (tensorRight Δ[1]) ≫
      turnedCylinder j ((pairFraming j 0).comp appendZero)
      (IsLevelFraming.orthLast (B := appendZero) appendZero_apply_last) (singReading _) ≫
        Local.Sub.homOfLE (monotone_filtration (Nat.le_succ 1)))
    (fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
    (fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)).symm
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv d) l)
      ⟨z.1, cubeCorner_le_region j z.2⟩).symm
    exact turnedCylinder_zero z ⟨z.1, cubeCorner_le_region j z.2⟩ _ _ rfl fun s ↦ edgeParam_ι₀ z s
  · refine Eq.trans ?_ (congrArg Subtype.val (turnedReading_app v' z)).symm
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv' d) l)
      ⟨turnPair j z.1, cubeCorner_le_region j (face_turn_mem_cubeCorner z.1 z.2)⟩).symm
    exact turnedCylinder_one z
      ⟨turnPair j z.1, cubeCorner_le_region j (face_turn_mem_cubeCorner z.1 z.2)⟩ _ _ rfl
      fun s ↦ edgeParam_ι₁ z s

end CobordismProgram.Host
