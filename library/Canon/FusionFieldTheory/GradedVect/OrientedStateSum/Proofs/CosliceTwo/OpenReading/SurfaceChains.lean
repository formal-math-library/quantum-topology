/-
The chain of the closed surfaces of a theory among the strict values of surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StrictSurfaceValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.NaturalSurfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesChain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubObjects
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ColourlessLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.StepsEquivalences

/-!
# Chains of closed surfaces of a theory

The levels of the two-level coslice have a point at the unit label.  For closed cells above those of
a theory, the natural surfaces of its lines have strict values moving at the start, and when the
lines forget the colours up to homotopy the join of the natural paths of values is a chain of the
surfaces of closed cells in these values.

## Main results

* `FusionFieldTheory.CosliceTwo.nonempty_levelsTotal_zero`: the point at the unit label.
* `FusionFieldTheory.CosliceTwo.exists_surfaceChain`: **the chain of a theory.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.Local (IsTarget)
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (toUnit)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3}

/-- The levels have a point at the unit label. -/
theorem nonempty_levelsTotal_zero (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) :
    Nonempty (((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌) := by
  obtain ⟨c, -⟩ := (bijective_mapπ₀_of_isWeakEquivalence
    (isWeakEquivalence_toUnit_totalEval_zero (isTarget_levels hZ hZ' (op ⦋0⦌)) ⦋0⦌)).2
      (SSet.π₀.mk PUnit.unit)
  obtain ⟨z, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨z⟩

/-- **The chain of a theory among strict values.** The natural surfaces of the lines of a theory
have strict values, and the chain of the surfaces of its closed cells in them. -/
theorem exists_surfaceChain (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
    {P P' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {F : P ⟶ P'} {s : P' ⟶ P}
    (hs : s ≫ F = 𝟙 P')
    (hs₀ : F.app ((0 : ℕ) : SegalGamma) ≫ s.app ((0 : ℕ) : SegalGamma) = 𝟙 _)
    (T : (symmMonoidalFun P (familyObj (levels Z))).Obj)
    (mc : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (closedCells 2 (n := 0) (familyObj (levels Z))).obj (op (zeroIndex 0)))
    (hmc : HomotopyClass.mk (mc ≫ (closedCellsMap 2 (n := 0)
        (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z)))).app
          (op (zeroIndex 0))) =
      HomotopyClass.mk ((closedCellsMap 2 (n := 0) (symmMonoidalFun.strictify (n := 0 + 2) T)).app
        (op (zeroIndex 0))))
    (hforget : ∀ {g : lineDiagram (gammaUnit P) ⟶ surfaces Z 1 (totalUnitPoint z₀)},
      SameClass (g ≫ surfaceLines z₀ ≫
          gammaLines (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z))) ≫
            Canon.InjectiveReplacement.unit _)
        (gammaLines (symmMonoidalFun.strictify T) ≫ Canon.InjectiveReplacement.unit _) →
      SameClass (g ≫ baseLines z₀) (gammaLines F ≫ gammaLines s ≫ g ≫ baseLines z₀)) :
    ∃ (p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌)
      (w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌)
      (_ : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
        ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)
      (g : lineDiagram (gammaUnit P) ⟶ surfaces Z 1 (totalUnitPoint z₀))
      (hgU : unitLines (gammaUnit P) ≫ g = toUnit _ ≫ pointFromZero p)
      (j : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
        (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌))
      (_ : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z 1 (totalUnitPoint z₀)).map i.op = SSet.const p)
      (k : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
        (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌) ⊗
          (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌))
      (hk : j ≫ valueEnds (surfaces Z 1 (totalUnitPoint z₀)) =
        k ≫ ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
      (D : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⊗ Δ[1] ⟶
        hoPullback (valueEnds (surfaces Z 1 (totalUnitPoint z₀)))
          ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
      (y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌)
      (V : SquareValues (endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)))
        (closedSteps (Z := Z) 1 (unitStep y 1)))
      (Vs : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
        (closedSteps (Z := Z) m (unitStep y m))),
      SquareValues.IsJoined (Vs 1) V ∧
      (∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
        SquareValues.IsCarried (Vs m) (Vs m')
          (endsLabel f (levelsFamily_map_totalPoint f
            (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
          (closedLabel f y)) ∧
      (∀ {W : SSet.{0}} (a : SimplexCategory)
          (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel a))),
        HomotopyClass.mk (((x ≫ g.app (op a)) ≫ lineOfSurface z₀ a) ≫
            gammaLinesMap (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z)))
              (op (lineLevel a))) =
          HomotopyClass.mk (x ≫ gammaLinesMap (symmMonoidalFun.strictify T) (op (lineLevel a)))) ∧
      (∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
        (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
        (a : W ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
          ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
        (ha : x ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
          (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
        c ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha → c ≫ j = x ≫ g.app (op ⦋1⦌)) ∧
      SameClass (g ≫ surfaceLines z₀ ≫
          gammaLines (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z))) ≫
            Canon.InjectiveReplacement.unit _)
        (gammaLines (symmMonoidalFun.strictify T) ≫ Canon.InjectiveReplacement.unit _) ∧
      SameClass (g ≫ baseLines z₀) (gammaLines F ≫ gammaLines s ≫ g ≫ baseLines z₀) ∧
      SSet.ι₀ ≫ D = toRelTwo (gammaUnit P) ≫ relTwoRead g (toUnit _) hgU ∧
      SSet.ι₁ ≫ D = hoPullback.lift hk ∧
      (∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
        (x : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
        (a : W ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
          ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
        (ha : x ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
          (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
        c ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha →
          c ▷ Δ[1] ≫ D = CartesianMonoidalCategory.fst _ _ ≫ c ≫ toRelTwo (gammaUnit P) ≫
            relTwoRead g (toUnit _) hgU) ∧
      MovesAtStart V ∧
      (∀ a : SimplexCategoryᵒᵖ, (firstLine.op ⋙ closedSteps 1 (unitStep y 1)).map
            (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ V.head.app a =
          CartesianMonoidalCategory.fst _ _ ≫ (firstLine.op ⋙ closedSteps 1 (unitStep y 1)).map
            (SimplexCategory.const a.unop ⦋0⦌ 0).op) ∧
      V.base = ((closedStepsPoint 1 (unitStep y 1)).app (op (zeroIndex 2))).app (op ⦋0⦌)
        PUnit.unit ∧
      chainsInto ◁ surfacePointOf p ≫ V.value = toUnit _ ≫ pointMapOf _ V.base ∧
      (∀ g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1,
        SameClass
          (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
          (baseClosedHub Z) →
        SameClass ((atChain 0 _ ≫ V.value) ≫
            closedHubMap (m := 1) (y := y) (p := endsPoint 1 (unitStep y 1)) rfl)
          (endsBase z₀ ≫ g)) ∧
      ∃ (q : lineDiagram (gammaUnit P) ⟶
          Canon.pathDiagram (values (closedSteps (Z := Z) 1 (unitStep y 1))))
        (K : ChainData (surfaceMaps j) (atChain 0 _ ≫ V.value) (surfacePointOf p)
          (surfacePointOf p ≫ atChain 0 _ ≫ V.value) (atChain 0 _ ≫ V.value)
          ((closedCellsMap 2 (n := 0) F).app (op (zeroIndex 0)))
          ((surfaceMaps ((closedCellsMap 2 (n := 0) s).app (op (zeroIndex 0)) ≫ j)).postcomp
            (atChain 0 _ ≫ V.value))),
        q ≫ Canon.pathDiagram.eval _ 0 = g ≫ surfaceValues (atChain 0 _ ≫ V.value) ∧
        q ≫ Canon.pathDiagram.eval _ 1 =
          (gammaLines (F ≫ s) ≫ g) ≫ surfaceValues (atChain 0 _ ≫ V.value) ∧
        gammaLines s ≫ q =
          (gammaLines s ≫ g ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _ ∧
        K.read = 𝟙 _ ∧ K.path = (atChain 0 _ ≫ V.value) ≫ constPaths _ ∧
        ∀ (c : ((closedCells 2 (n := 0) P).obj (op (zeroIndex 0))) _⦋0⦌)
          (x : ((relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌))) _⦋0⦌)
          (a : Δ[0] ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
            ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
          (ha : SSet.const x ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
            (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
          (SSet.const c : Δ[0] ⟶ _) ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha →
            ∀ {H : HigherCat.decalage (firstLine.op ⋙ closedSteps (Z := Z) 1 (unitStep y 1)) ⋙
                tensorRight (Δ[1] : SSet.{0}) ⟶
                firstLine.op ⋙ closedSteps (Z := Z) 1 (unitStep y 1)}
              (hH : IsHead H) {μ : levelPoint (stepSpace (closedSteps (Z := Z) 1 (unitStep y 1))) 0}
              (hμ : markOfMap (surfacePointOf p ≫ atChain 0 _ ≫ V.value) = μ)
              (hR : (pathMaps q x).HasVertices fun _ ↦ μ),
              Handles.memberPath (K.joinHomotopy hH hμ) c = pinnedSide hH hR := by
  obtain ⟨p, w, hpw, g, j, hj₀, hgU, hgm, hj, -, hjg, hg, hgU', ks, hks, D, hD₀, hD₁, hD⟩ :=
    exists_naturalSurfaces (z₀ := z₀) hZ hZ'
      (fun m K => symmMonoidalFun.kanComplex_resolution_obj_obj (n := 0 + 2)
        (familyObj (levels Z)) m K)
      (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z)))
      (fun m K => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app (n := 0 + 2)
        (familyObj (levels Z)) m K)
      (symmMonoidalFun.strictify (n := 0 + 2) T) mc hmc
  obtain ⟨y, Vs, V, -, -, hc, hJ, hV, hhead, hb, hp, hhub, r, hr⟩ :=
    exists_strictSurfaceValues hZ hZ' hpw
  obtain ⟨q, K, hK⟩ := exists_valuesChain (isInjectivelyFibrant_closedSteps 1 _ hZ') hr hs hs₀
    (x := surfacePointOf p) (markOfMap_pointMapOf_vertex _) hgU' hj hks hD₀ hD₁ hD (hforget hg)
  exact ⟨p, w, hpw, g, hgU', j, hj, ks, hks, D, y, V, Vs, hJ, hc, hgm, hjg, hg, hforget hg, hD₀,
    hD₁, hD, hV, hhead, hb, hp,
    hhub, q, K, hK⟩

end FusionFieldTheory.CosliceTwo
