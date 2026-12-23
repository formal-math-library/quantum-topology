/-
The vector of a cut sphere whose short faces have the squares of two bimodule functors.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedInvertible
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SideSquares
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereSides

/-!
# The vector of a cut sphere

Let a surface of length two over a closed surface lie, in the base, over a line of a part of a
presented target whose cell has the value of a planar theory at a cell with short faces at the
squares of two functors with only scalar transformations.  Then both sides are read with only
scalar transformations, so the vector is not zero when the first half is invertible and neither
half is null.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.closedVector_ne_zero_of_cutSphere`: **the vector of a
  cut sphere.**
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat TensorCat.FinBimodCat
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Handles (IsNullHom HomReading)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

/-- The first short face of a cut runs from the first vertex to the middle one. -/
theorem mkOfLe_zero_one : SimplexCategory.mkOfLe (n := 2) 0 1 (by decide) =
    SimplexCategory.δ (2 : Fin 3) := by decide

/-- The second short face of a cut runs from the middle vertex to the last one. -/
theorem mkOfLe_one_two : SimplexCategory.mkOfLe (n := 2) 1 2 (by decide) =
    SimplexCategory.δ (0 : Fin 3) := by decide

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)
  {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
    (closedSteps (Z := Z) m (unitStep y m))}
  {U : SquareValues (endsDomain Z 1 (totalPoint Z 1 (unitPointAt z₀ 1)))
    (closedSteps (Z := Z) 1 (unitStep y 1))}
  (hU : U.base = (V 1).base) (hm : MovesAtStart U)
  (hV : ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
    IsCarried (V m) (V m')
      (endsLabel f (levelsFamily_map_totalPoint f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
      (closedLabel f y))
  {g : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ stepCells Z 1 ⦋1⦌}
  (hg : SameClass ((atChain 0 _ ≫ U.value) ≫
      hoPullbackFunctor.fst (stepEnds Z 1) (pointMapOf _ (endsPoint 1 (unitStep y 1))))
    (endsBase z₀ ≫ g))
  (hκ : SameClass
    (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ g)
    (hoPullbackFunctor.fst _ _ ≫ baseRowsValue Z 1 ⦋1⦌))
  {k : Type} [Field k] [IsAlgClosed k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {e : (A.obj (0 : ℕ)).Obj} (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
  {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (kF : ∀ m K, SSet.KanComplex ((F.obj m).obj K))
  {α : symmMonoidalFun.resolution A ⟶ F}
  (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K))
  (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
  (hω : IsCartesianOnEdges (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
    (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _))))
  {D₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ι : D₀ ⟶ A}
  (Φ₀ : D₀ ⟶ HigherCat.Bridge.ofGammaSpace Z)
  (hΦω : Φ₀ ≫ ω = ι ≫ symmMonoidalFun.resolutionUnit A ≫ α)

include hZ' hg hκ hΦω in
/-- **The side over a face with the square of a functor**: it has the component of that square in
the hub of the circle. -/
theorem sideComponent_eq_of_face {hW : IsMarked (pinnedMark (stepSpace
      (closedSteps (Z := Z) 1 (unitStep y 1))))} {N : ℕ}
    (φ : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋N⦌)) _⦋0⦌)
    (x : ((relHom (gammaUnit (D₀ ⋙ truncation 2 1))).obj (op (lineLevel ⦋N⦌))) _⦋0⦌)
    (hx : SSet.π₀.mk ((lineOfSurface z₀ ⦋N⦌ ≫
        (relHomMap ((familyObjMap (levelsBase Z)).app ((0 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).app ((1 : ℕ) : SegalGamma))
          ((familyObjMap (levelsBase Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
            (op (lineLevel ⦋N⦌))).app (op ⦋0⦌) φ) =
      SSet.π₀.mk (((relHomMap ((doubleUnit (firstTwo.obj Z)).app ((0 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).app ((1 : ℕ) : SegalGamma))
        ((doubleUnit (firstTwo.obj Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
          (op (lineLevel ⦋N⦌))).app (op ⦋0⦌)
            ((gammaLinesMap (Functor.whiskerRight Φ₀ (truncation 2 1))
              (op (lineLevel ⦋N⦌))).app (op ⦋0⦌) x)))
    {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (S : (symmMonoidalFun R (A ⋙ truncation 2 1)).Obj) (q : (lengthCells R ⦋N⦌) _⦋0⦌)
    (hv : SSet.π₀.mk ((((Functor.whiskerRight ι (truncation 2 1)).app ((1 : ℕ) : SegalGamma)).app
          (op (loopIndex 1 (n := 1) (lineLevel ⦋N⦌)))).app (op ⦋0⦌)
            ((gammaLineEdge (D₀ ⋙ truncation 2 1) ⦋N⦌).app (op ⦋0⦌) x)) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
        (op (loopIndex 1 (n := 1) (lineLevel ⦋N⦌))) q).app (op ⦋0⦌) S))
    (f i j : Fin (N + 1)) (hij : i ≤ j) (hj : j ≤ f) {M M' : FinBimodCat k (vect k) (vect k)}
    (s : M ⟶ M') (c : ⦋1⦌ ⟶ ⦋N⦌) (hc : SimplexCategory.mkOfLe i j hij = c)
    (hface : SSet.π₀.mk (((Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app
          (op ⦋1⦌)).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
          (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
            (((R.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom c)).op).app (op ⦋0⦌) q)).app
              (op ⦋0⦌) S)) =
      SSet.π₀.mk (Handles.labelSquare P s)) :
    sideComponent (hW := hW) ω U φ f i j hij hj =
      Handles.squareComponent P ((symmMonoidalFun.resolutionUnit A ≫ α).app (1 : ℕ)) s := by
  subst hc
  exact (U.π₀_mk_sideArr_hub_of_value hZ' (hW := hW) hg hκ ω Φ₀ hΦω x hx _ hv f i j hij
    hj).trans (Normalisation.squareComponent_eq_of_face P _ S q i j hij s hface)

variable {n : ℕ} {D : NUpleSimplicialSpace.{0} (n + 1)}
  (Λ : hoCat D ⥤ (regular (vect k) ⟶ regular (vect k)))
  {p : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋0⦌)) _⦋0⦌}

include hm hU hV hobj kF hα hω hZ' hg hκ hΦω in
/-- **The vector of a cut sphere.** Let the surface lie in the base over a line of a part, whose
cell has the value of a theory at a cell with short faces at the squares of `s` and `t`, which
have only scalar transformations.  If the circle of the point is invertible, the first half
invertible and neither half null, the vector is not zero. -/
theorem closedVector_ne_zero_of_cutSphere :
    let hW := isMarked_pinned
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).1
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).2
    ∀ {R : (U.pointObj (hW := hW) p ⟶ U.pointEnd p) ⥤
        (regular (vect k) ⟶ regular (vect k))} [R.IsEquivalence]
      {E : (U.pointObj (hW := hW) p ⟶ U.pointObj p) ⥤
        (regular (vect k) ⟶ regular (vect k))}
      (ν : postcomp (U.pointObj (hW := hW) p) (U.pointCircle p) ⋙ R ⟶ E) [IsIso ν]
      (u : 𝟙 (regular (vect k)) ⟶ R.obj (U.pointCircle (hW := hW) p)) [IsIso u]
      {W : SSet.{0}} {j : W ⟶ (surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)}
      (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z 1 (unitPointAt z₀ 1)).map i.op = SSet.const p)
      (f : W ⟶ D.obj (op (zeroIndex (n + 1))))
      (θ : ∀ c, E.obj (U.closedSide (hW := hW) hj c) ⟶
        Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)))
      (c : W _⦋0⦌) [IsIso (θ c)]
      (φ : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋2⦌)) _⦋0⦌),
      ((surfaces Z 1 (unitPointAt z₀ 1)).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) φ =
        j.app (op ⦋0⦌) c →
      Nonempty (Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)) ≅ 𝟙 (regular (vect k))) →
      CobordismLow.DimensionTwo.DualPart.IsInvertible (U.pointCircle (hW := hW) p) →
      ∀ (x : ((relHom (gammaUnit (D₀ ⋙ truncation 2 1))).obj (op (lineLevel ⦋2⦌))) _⦋0⦌),
      SSet.π₀.mk ((lineOfSurface z₀ ⦋2⦌ ≫
          (relHomMap ((familyObjMap (levelsBase Z)).app ((0 : ℕ) : SegalGamma))
            ((familyObjMap (levelsBase Z)).app ((1 : ℕ) : SegalGamma))
            ((familyObjMap (levelsBase Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
              (op (lineLevel ⦋2⦌))).app (op ⦋0⦌) φ) =
        SSet.π₀.mk (((relHomMap ((doubleUnit (firstTwo.obj Z)).app ((0 : ℕ) : SegalGamma))
          ((doubleUnit (firstTwo.obj Z)).app ((1 : ℕ) : SegalGamma))
          ((doubleUnit (firstTwo.obj Z)).naturality (SegalGamma.unitHom (1 : ℕ)))).app
            (op (lineLevel ⦋2⦌))).app (op ⦋0⦌)
              ((gammaLinesMap (Functor.whiskerRight Φ₀ (truncation 2 1))
                (op (lineLevel ⦋2⦌))).app (op ⦋0⦌) x)) →
      ∀ {R₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
        (S : (symmMonoidalFun R₀ (A ⋙ truncation 2 1)).Obj) (q : (lengthCells R₀ ⦋2⦌) _⦋0⦌),
      SSet.π₀.mk ((((Functor.whiskerRight ι (truncation 2 1)).app ((1 : ℕ) : SegalGamma)).app
            (op (loopIndex 1 (n := 1) (lineLevel ⦋2⦌)))).app (op ⦋0⦌)
              ((gammaLineEdge (D₀ ⋙ truncation 2 1) ⦋2⦌).app (op ⦋0⦌) x)) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
          (op (loopIndex 1 (n := 1) (lineLevel ⦋2⦌))) q).app (op ⦋0⦌) S) →
      ∀ {Q : FinBimodCat k (vect k) (vect k)} [IsSemisimple Q.carrier]
        {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)},
      (∀ x : s ⟶ s, ∃ r : k, x = r • 𝟙 s) → (∀ x : t ⟶ t, ∃ r : k, x = r • 𝟙 t) →
      SSet.π₀.mk (((Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app
            (op ⦋1⦌)).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
            (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
              (((R₀.obj (1 : ℕ)).map
                (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app
                  (op ⦋0⦌) q)).app (op ⦋0⦌) S)) = SSet.π₀.mk (Handles.labelSquare P s) →
      SSet.π₀.mk (((Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app
            (op ⦋1⦌)).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
            (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
              (((R₀.obj (1 : ℕ)).map
                (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (0 : Fin 3)))).op).app
                  (op ⦋0⦌) q)).app (op ⦋0⦌) S)) = SSet.π₀.mk (Handles.labelSquare P t) →
      (∀ (ha : U.circleObj (hW := hW) (surfaceData φ) 0 = U.pointObj p)
          (he : U.circleObj (hW := hW) (surfaceData φ) 2 = U.pointObj p)
          (ho : U.lastObj (hW := hW) (surfaceData φ) = U.pointEnd p)
          (hi : (U.pointCircle (hW := hW) p).edge =
            (U.circleArr (hW := hW) (surfaceData φ) 0 0 le_rfl).edge)
          (hl : (U.pointCircle (hW := hW) p).edge =
            (U.circleArr (hW := hW) (surfaceData φ) 2 2 le_rfl).edge)
          (b : U.circleObj (hW := hW) (surfaceData φ) 1 ⟶ U.pointEnd p)
          (hb : b.edge = (U.circleArr (hW := hW) (surfaceData φ) 1 1 le_rfl).edge),
        IsIso (U.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb) ∧
        ¬IsNullHom (U.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb) ∧
        ¬IsNullHom (U.surfaceHomAt (surfaceData φ) 1 2 (by decide) rfl he ho hb hl)) →
      U.closedVector Λ ν u hj f θ c ≠ 0 := by
  intro hW R _ E ν _ u _ W j hj f θ c _ φ hφ hline hp x hx R₀ S q hv Q _ s t hs ht h₂ h₀ hhalves
  have hmove : IsIso (U.moveSide (hW := hW) (surfaceData φ) 1 2 0 1 (by decide) (by decide)
      le_rfl) :=
    U.isIso_moveSide hZ hm hW _ 1 2 0 1 _ _ le_rfl
  obtain ⟨ha, he, ho, hi, hl, -, b, hb, -⟩ := U.exists_closedHom_triangle hj c φ hφ hmove
  obtain ⟨hiso, hδ, hγ⟩ := hhalves ha he ho hi hl b hb
  obtain ⟨E', hEq, ⟨u₀⟩, hend, hend'⟩ := exists_sideSquaresReading hZ hV P hobj kF α hα ω hω U hU
    hs ht p hp φ ha he
    (sideComponent_eq_of_face hZ' hg hκ P ω Φ₀ hΦω φ x hx S q hv 1 0 1 (by decide) le_rfl s _
      mkOfLe_zero_one h₂)
    (sideComponent_eq_of_face hZ' hg hκ P ω Φ₀ hΦω φ x hx S q hv 2 1 2 (by decide) le_rfl t _
      mkOfLe_one_two h₀)
  have := hEq 0 2
  have := hEq 1 2
  exact U.closedVector_ne_zero_of_isIso Λ ν u hj f θ c φ hφ hmove hline E' u₀ ha he ho hi hl
    b hb hend hend' hiso hδ hγ

end FusionFieldTheory.CosliceTwo.SquareValues
