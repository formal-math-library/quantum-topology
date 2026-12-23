/-
The vector of the sphere of one colour among the natural surfaces of a selected theory.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.SelectedTheory
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.BaseFamilyTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.LowestSpherePath
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereLabels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereNaturalVector
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.ColouredCells

/-!
# The sphere of one colour at a selected point

Let a theory on coloured surfaces in the levels of a part forget to the stabilised theory of
space, and let the sphere painted with one colour be the long face of a painted cell of length
two as in `SelectedPointData.exists_sphereLabels`.  Then among natural surfaces of the theory, at
values joined to carried ones, the vector of the sphere is not zero.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.closedVector_colouredCell_ne_zero`: **the vector of
  the sphere of one colour.**
-/

open Bundle Set CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherBord
open HigherCat hiding cellIndex pairIndex mapSpace pinned
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat TensorCat.FinBimodCat
open Canon.Bordism (structureClassType frameType)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values (planeVertex)
open FusionFieldTheory.Extension (Signs frameAt modelUnit modelHom)
open FusionFieldTheory.TwoDim (idleValue cornerSquare fromFieldModel)
open FusionFieldTheory.Codiagonal (pairIndex)
open TensorCat.FinTensorCat (vect)
open scoped MonoidalCategory CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {X' : Type} [TopologicalSpace X'] {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {Ξ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  (hΞ : Stabilise.IsStabilisingIso Ξ) {B : Type} [TopologicalSpace B]
  {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)
  {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
    (closedSteps (Z := Z) m (unitStep y m))}
  {U : SquareValues (endsDomain Z 1 (totalPoint Z 1 (unitPointAt z₀ 1)))
    (closedSteps (Z := Z) 1 (unitStep y 1))}
  (hJ : IsJoined (V 1) U) (hm : MovesAtStart U)
  (hV : ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
    IsCarried (V m) (V m')
      (endsLabel f (levelsFamily_map_totalPoint f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
      (closedLabel f y))
  {g₁ : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ stepCells Z 1 ⦋1⦌}
  (hg₁ : SameClass ((atChain 0 _ ≫ U.value) ≫
      hoPullbackFunctor.fst (stepEnds Z 1) (pointMapOf _ (endsPoint 1 (unitStep y 1))))
    (endsBase z₀ ≫ g₁))
  (hκ : SameClass
    (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g₁)
    (hoPullbackFunctor.fst _ _ ≫ baseRowsValue Z 1 ⦋1⦌))
  {k : Type} [Field k] [IsAlgClosed k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {e : (A.obj (0 : ℕ)).Obj} (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
  {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (kF : ∀ m K, SSet.KanComplex ((F.obj m).obj K))
  {α : symmMonoidalFun.resolution A ⟶ F}
  (hα : ∀ m K, HigherCat.IsWeakEquivalence ((α.app m).app K))
  (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
  (hω : IsCartesianOnEdges (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
    (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _))))
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  (hdD : HasDuals D) {ι : D ⟶ A} (Φ : D ⟶ HigherCat.Bridge.ofGammaSpace Z)
  (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
  (hΦω : Φ ≫ ω = ι ≫ symmMonoidalFun.resolutionUnit A ≫ α)
  {r : doubleBase (firstTwo.obj Z) ⟶ Functor.curry.obj (model (D ⋙ truncation 2 1))}
  (hr : Functor.whiskerRight Φ (truncation 2 1) ≫ doubleUnit (firstTwo.obj Z) ≫ r =
    modelUnit (D ⋙ truncation 2 1))
  (T : (symmMonoidalFun (n := 0 + 2) (colouredPlanar E B) (familyObj (levels Z))).Obj)
  {Zs : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3) A).Obj}
  (hforget : SSet.π₀.mk (X := (symmMonoidalFun (colouredPlanar E B)
        (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core)
      (symmMonoidalFun.postcompObj
        (Colour.levelsForget r ≫ modelHom (Functor.whiskerRight ι (truncation 2 1))) T) =
    SSet.π₀.mk (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1))
      (planarTheory ((Stabilise.truncationPrecomp (Stabilise.stabiliseTruncated 2 2
        (Stabilise.colourStabilisation B Ξ)
        (Stabilise.isStabilisingIso_colourStabilisation B hΞ)) A).app (op ⦋0⦌) Zs))))
  (g : lineDiagram (gammaUnit (colouredPlanar E B)) ⟶ surfaces Z 1 (totalUnitPoint z₀))
  (hg : ∀ {W : SSet.{0}} (a : SimplexCategory)
      (x : W ⟶ (relHom (gammaUnit (colouredPlanar E B))).obj (op (lineLevel a))),
    HomotopyClass.mk (((x ≫ g.app (op a)) ≫ lineOfSurface z₀ a) ≫
        gammaLinesMap (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z)))
          (op (lineLevel a))) =
      HomotopyClass.mk (x ≫ gammaLinesMap (symmMonoidalFun.strictify T) (op (lineLevel a))))
  {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
  {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
  (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
    ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)
  {j : (closedCells 2 (n := 0) (colouredPlanar E B)).obj (op (zeroIndex 0)) ⟶
    (surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)}
  (hjg : ∀ {W : SSet.{0}}
    (c : W ⟶ (closedCells 2 (n := 0) (colouredPlanar E B)).obj (op (zeroIndex 0)))
    (x : W ⟶ (relHom (gammaUnit (colouredPlanar E B))).obj (op (lineLevel ⦋1⦌)))
    (a : W ⟶ (((colouredPlanar E B).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
      (((colouredPlanar E B).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
    (ha : x ≫ lineEnds (gammaUnit (colouredPlanar E B)) =
      a ≫ ((relUnit (gammaUnit (colouredPlanar E B))).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (gammaUnit (colouredPlanar E B))).app (op (lineLevel ⦋0⦌)))),
    c ≫ toRelTwo (gammaUnit (colouredPlanar E B)) = hoPullback.lift ha →
      c ≫ j = x ≫ g.app (op ⦋1⦌))
  (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z 1 (unitPointAt z₀ 1)).map i.op = SSet.const p)

include hZ' hJ hm hV hg₁ hκ hobj kF hα hω hD hdD hΦ hΦω hr hforget hg hpw hjg in
/-- **The vector of the sphere of one colour is not zero**: of a surface of the plane which,
painted, is the long face of a painted cell of length two whose short faces have the values of
one oriented theory with still idle square at the two discs and, without the colours, the squares
of two functors with only scalar transformations. -/
theorem closedVector_colouredCell_ne_zero :
    let hW := isMarked_pinned
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).1
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).2
    ∀ {n : ℕ} {D' : NUpleSimplicialSpace.{0} (n + 1)}
      (Λ : hoCat D' ⥤ (regular (vect k) ⟶ regular (vect k)))
      {R : (U.pointObj (hW := hW) p ⟶ U.pointEnd p) ⥤
        (regular (vect k) ⟶ regular (vect k))} [R.IsEquivalence]
      {Eo : (U.pointObj (hW := hW) p ⟶ U.pointObj p) ⥤
        (regular (vect k) ⟶ regular (vect k))}
      (ν : postcomp (U.pointObj (hW := hW) p) (U.pointCircle p) ⋙ R ⟶ Eo) [IsIso ν]
      (u : 𝟙 (regular (vect k)) ⟶ R.obj (U.pointCircle (hW := hW) p)) [IsIso u]
      (f : (closedCells 2 (n := 0) (colouredPlanar E B)).obj (op (zeroIndex 0)) ⟶
        D'.obj (op (zeroIndex (n + 1))))
      (θ : ∀ c, Eo.obj (U.closedSide (hW := hW) hj c) ⟶
        Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)))
      {σ : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌}
      (hσ : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) σ) (b : B),
      let c := colouredCell hσ (fun _ => b) fun _ => continuousOn_const
      IsIso (θ c) →
      Nonempty (Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)) ≅ 𝟙 (regular (vect k))) →
    ∀ (q₀ : (lengthCells (planar E) ⦋2⦌) _⦋0⦌),
      closedCells.HasUnitFaces 1 (n := 1) (colouredPlanar E B) (lineLevel ⦋2⦌)
        (Stabilise.paint b q₀) →
      (((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1)
          (lineHom (SimplexCategory.δ (1 : Fin 3)))).op).app (op ⦋0⦌) (Stabilise.paint b q₀) =
        Stabilise.paint b σ →
    ∀ {Qd : FinBimodCat k (vect k) (vect k)} [IsSemisimple Qd.carrier]
      {sd : regular (vect k) ⟶ Qd} {td : Qd ⟶ regular (vect k)},
      (∀ x : sd ⟶ sd, ∃ a : k, x = a • 𝟙 sd) → (∀ x : td ⟶ td, ∃ a : k, x = a • 𝟙 td) →
      SSet.π₀.mk (((Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app
            (op ⦋1⦌)).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
            (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
              ((((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1)
                (lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app (op ⦋0⦌) q₀)).app (op ⦋0⦌)
              ((Stabilise.truncationPrecomp (Stabilise.stabiliseTruncated 2 2 Ξ hΞ) A).app
                (op ⦋0⦌) Zs))) = SSet.π₀.mk (Handles.labelSquare P sd) →
      SSet.π₀.mk (((Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app
            (op ⦋1⦌)).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
            (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
              ((((planar E).obj (1 : ℕ)).map (loopIndexMap 1 (n := 1)
                (lineHom (SimplexCategory.δ (0 : Fin 3)))).op).app (op ⦋0⦌) q₀)).app (op ⦋0⦌)
              ((Stabilise.truncationPrecomp (Stabilise.stabiliseTruncated 2 2 Ξ hΞ) A).app
                (op ⦋0⦌) Zs))) = SSet.π₀.mk (Handles.labelSquare P td) →
    ∀ (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
        (Functor.uncurry.obj (familyObj (levels Z)))) _⦋0⦌)
      (ψ : (coherentNat (fieldBord (frameType 2 2))
        (Functor.uncurry.obj (familyObj (levels Z)))) _⦋0⦌),
      SSet.π₀.mk ((fromFieldModel (familyObj (levels Z))).app (op ⦋0⦌)
          ((coherentNat.precomp (frameAt (QuotientGroup.mk 1 : Signs 2)) _).app (op ⦋0⦌) W)) =
        SSet.π₀.mk ((fromFieldModel (familyObj (levels Z))).app (op ⦋0⦌) ψ) →
      (∃ x : (((familyObj (levels Z)).obj (1 : ℕ)).obj (op (pairIndex ⦋1⦌ ⦋1⦌))) _⦋0⦌,
        HasStillSide x ∧
          SSet.π₀.mk ((idleValue (strictHom ψ)).app (op ⦋0⦌) (cornerSquare planeVertex)) =
            SSet.π₀.mk ((Colour.modelSquare (familyObj (levels Z))).app (op ⦋0⦌) x)) →
      Normalisation.HasDiscValue T ((((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1
        (n := 1) (lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app (op ⦋0⦌)
          (Stabilise.paint b q₀)) W →
      Normalisation.HasReversedValue T ((((colouredPlanar E B).obj (1 : ℕ)).map (loopIndexMap 1
        (n := 1) (lineHom (SimplexCategory.δ (0 : Fin 3)))).op).app (op ⦋0⦌)
          (Stabilise.paint b q₀)) W →
      U.closedVector Λ ν u hj f θ c ≠ 0 := by
  intro hW n D' Λ R _ Eo ν _ u _ f θ σ hσ b c hθ hline q₀ hq hqb Qd _ sd td hs ht h₂ h₀ W ψ hWψ
    hy hdisc hrev
  have hT₁ : CobordismLow.Local.IsTarget (firstTwo.obj Z) :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ))
  have hq₁ := hasUnitFaces_lineHom (SimplexCategory.δ (1 : Fin 3)) hq
  have h₁ : closedCells.HasUnitFaces 1 (n := 1) (colouredPlanar E B) (lineLevel ⦋1⦌)
      (Stabilise.paint b σ) := hqb ▸ hq₁
  have hjc : j.app (op ⦋0⦌) c = (g.app (op ⦋1⦌)).app (op ⦋0⦌)
      (lineCell (colouredPlanar E B) _ hq₁) := by
    refine (app_ofCell_eq g j hjg _ _ h₁).trans ?_
    congr 2
    exact hqb.symm
  have hq₀ : (((planarForget E B).app ((1 : ℕ) : SegalGamma)).app
      (op (loopIndex 1 (n := 1) (lineLevel ⦋2⦌)))).app (op ⦋0⦌) (Stabilise.paint b q₀) = q₀ :=
    StableStrTuple.forgetColour_colour q₀ _ _
  rw [← hq₀] at h₂ h₀
  exact closedVector_ne_zero_of_naturalSurfaces hZ hZ' hJ hm hV hg₁ hκ P hobj kF hα ω hω
    (isTarget_baseFamily hT₁) hT₁
    (fun m K =>
      ((CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hD).2 m).2.1 K.unop)
    Φ hΦ hΦω hr T g hg Λ
    (hasDuals_levels hZ hZ' (Colour.hasDuals_of_isWeakEquivalence (by norm_num) hD
      (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hZ) Φ hΦ hdD))
    hpw ν u hj f θ c (Stabilise.paint b q₀) hq hjc hline
    (Stabilise.planarForget_comp_stabiliseTruncated hΞ) Zs hforget hs ht h₂ h₀ W ψ hWψ hy hdisc
    hrev

end FusionFieldTheory.CosliceTwo.SquareValues
