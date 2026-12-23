/-
The vector of a cut sphere among the natural surfaces of a theory of coloured surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseLineValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.DeadHalves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereVector
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.StillDisc
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.UnitCircle

/-!
# The vector of a cut sphere among natural surfaces

A theory in the levels of a part gives surfaces natural in the lines, read at values joined to
values following the changes of label, so with the same dead surfaces.  When such a theory forgets,
below, to a stabilised theory in the target, the surface of a cell of length two lies over a line
of the part with the value of the stabilised theory at the cell without its colours.  So its
vector is not zero when the short faces have the squares of two functors with only scalar
transformations and the values of one oriented theory at the two discs, whose framed theory is
still at the cap.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.not_isNullHom_halves_of_naturalSurfaces`: the halves
  over the two discs are not null.
* `FusionFieldTheory.CosliceTwo.SquareValues.closedVector_ne_zero_of_naturalSurfaces`: **the
  vector of a cut sphere among natural surfaces.**
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Simplicial Opposite HigherBord
open HigherCat hiding cellIndex pairIndex mapSpace
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat TensorCat.FinBimodCat
open Canon.Bordism (structureClassType frameType)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (IsTarget model)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values (planeVertex)
open FusionFieldTheory.Extension (Signs frameAt modelUnit modelHom)
open FusionFieldTheory.TwoDim (idleValue cornerSquare fromFieldModel)
open FusionFieldTheory.Handles (IsNullHom)
open FusionFieldTheory.Codiagonal (pairIndex)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Normalisation

/-- A theory has at a cell of length one the value of an oriented theory at the reversed disc. -/
abbrev HasReversedValue {P C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (R : (symmMonoidalFun P C).Obj) (q : (CosliceTwo.lengthCells P ⦋1⦌) _⦋0⦌)
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj C)) _⦋0⦌) : Prop :=
  SSet.π₀.mk (((Dualizable.placeInv (C.obj (1 : ℕ)) (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
      ((symmMonoidalFun.evalAt C
        (op (loopIndex 1 (n := 1) (CosliceTwo.lineLevel ⦋1⦌))) q).app (op ⦋0⦌) R)) =
    SSet.π₀.mk (Handles.discValue W reversedDisc)

/-- A line over the line of a cell with a value at the reversed disc has this value as square. -/
theorem π₀_mk_lineSquare_of_hasReversedValue
    {P C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    {R : (symmMonoidalFun P C).Obj} {q : (CosliceTwo.lengthCells P ⦋1⦌) _⦋0⦌}
    {W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj C)) _⦋0⦌}
    (hq : closedCells.HasUnitFaces 1 (n := 1) P (CosliceTwo.lineLevel ⦋1⦌) q)
    (y : ((relHom (CosliceTwo.gammaUnit C)).obj (op (CosliceTwo.lineLevel ⦋1⦌))) _⦋0⦌)
    (hy : SSet.π₀.mk ((CosliceTwo.gammaLinesMap (symmMonoidalFun.resolutionUnit C)
        (op (CosliceTwo.lineLevel ⦋1⦌))).app (op ⦋0⦌) y) =
      SSet.π₀.mk ((CosliceTwo.gammaLinesMap (symmMonoidalFun.strictify R)
        (op (CosliceTwo.lineLevel ⦋1⦌))).app (op ⦋0⦌) (CosliceTwo.lineCell P q hq)))
    (hR : HasReversedValue R q W) :
    SSet.π₀.mk (Handles.lineSquare (C := C) (m := 1) y) =
      SSet.π₀.mk (Handles.discValue W reversedDisc) :=
  (π₀_mk_lineSquare_of_strictify R q hq y hy).trans hR

end FusionFieldTheory.Normalisation

namespace FusionFieldTheory.CosliceTwo

/-- The lines of surfaces at the label one are the lines of surfaces. -/
theorem lineOfSurfaceAt_one {Z : Canon.GammaSpace.{0} 3}
    (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌) (a : SimplexCategory) :
    lineOfSurfaceAt z₀ 1 a = lineOfSurface z₀ a :=
  rfl

end FusionFieldTheory.CosliceTwo

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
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
  (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K))
  (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
  (hω : IsCartesianOnEdges (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
    (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _))))
  (hB : ∀ n, IsTarget ((baseFamily (firstTwo.obj Z)).obj n))
  (hF : IsTarget (firstTwo.obj Z))
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (kD : ∀ (m : SegalGamma) K, SSet.KanComplex (((D ⋙ truncation 2 1).obj m).obj K))
  {ι : D ⟶ A} (Φ : D ⟶ HigherCat.Bridge.ofGammaSpace Z)
  (hΦ : ∀ m K, IsWeakEquivalence ((Φ.app m).app K))
  (hΦω : Φ ≫ ω = ι ≫ symmMonoidalFun.resolutionUnit A ≫ α)
  {r : doubleBase (firstTwo.obj Z) ⟶ Functor.curry.obj (model (D ⋙ truncation 2 1))}
  (hr : Functor.whiskerRight Φ (truncation 2 1) ≫ doubleUnit (firstTwo.obj Z) ≫ r =
    modelUnit (D ⋙ truncation 2 1))
  {R₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  (T : (symmMonoidalFun (n := 0 + 2) R₀ (familyObj (levels Z))).Obj)
  (g : lineDiagram (gammaUnit R₀) ⟶ surfaces Z 1 (totalUnitPoint z₀))
  (hg : ∀ {W : SSet.{0}} (a : SimplexCategory)
      (x : W ⟶ (relHom (gammaUnit R₀)).obj (op (lineLevel a))),
    HomotopyClass.mk (((x ≫ g.app (op a)) ≫ lineOfSurface z₀ a) ≫
        gammaLinesMap (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z)))
          (op (lineLevel a))) =
      HomotopyClass.mk (x ≫ gammaLinesMap (symmMonoidalFun.strictify T) (op (lineLevel a))))
  {n : ℕ} {D' : NUpleSimplicialSpace.{0} (n + 1)}
  (Λ : hoCat D' ⥤ (regular (vect k) ⟶ regular (vect k)))
  (hd : HasDuals (familyObj (levels Z)))

include hm hJ hV hobj kF hα hω hg hd hZ hZ' in
/-- **The halves of the surface of a cell with the values of one oriented theory at the two discs
are not null**, when the first is invertible and the circle of the point is not zero. -/
theorem not_isNullHom_halves_of_naturalSurfaces :
    let hW := isMarked_pinned
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).1
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).2
    ∀ {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
      {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌},
      (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
        ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w →
    ∀ {W' : SSet.{0}} {j : W' ⟶ (surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)},
      (∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z 1 (unitPointAt z₀ 1)).map i.op = SSet.const p) →
    ∀ (c : W' _⦋0⦌) (q : (lengthCells R₀ ⦋2⦌) _⦋0⦌)
      (hq : closedCells.HasUnitFaces 1 (n := 1) R₀ (lineLevel ⦋2⦌) q),
      j.app (op ⦋0⦌) c = (g.app (op ⦋1⦌)).app (op ⦋0⦌) (lineCell R₀
        (((R₀.obj (1 : ℕ)).map
          (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (1 : Fin 3)))).op).app (op ⦋0⦌) q)
        (hasUnitFaces_lineHom _ hq)) →
    ∀ (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2)))
        (Functor.uncurry.obj (familyObj (levels Z)))) _⦋0⦌),
      Normalisation.HasDiscValue T (((R₀.obj (1 : ℕ)).map
        (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app (op ⦋0⦌) q)
          W →
      Normalisation.HasReversedValue T (((R₀.obj (1 : ℕ)).map
        (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (0 : Fin 3)))).op).app (op ⦋0⦌) q)
          W →
      ¬IsZero (U.pointCircle (hW := hW) p) →
      (let φ := (g.app (op ⦋2⦌)).app (op ⦋0⦌) (lineCell R₀ q hq)
       ∀ (ha : U.circleObj (hW := hW) (surfaceData φ) 0 = U.pointObj p)
          (he : U.circleObj (hW := hW) (surfaceData φ) 2 = U.pointObj p)
          (ho : U.lastObj (hW := hW) (surfaceData φ) = U.pointEnd p)
          (hi : (U.pointCircle (hW := hW) p).edge =
            (U.circleArr (hW := hW) (surfaceData φ) 0 0 le_rfl).edge)
          (hl : (U.pointCircle (hW := hW) p).edge =
            (U.circleArr (hW := hW) (surfaceData φ) 2 2 le_rfl).edge)
          (b : U.circleObj (hW := hW) (surfaceData φ) 1 ⟶ U.pointEnd p)
          (hb : b.edge = (U.circleArr (hW := hW) (surfaceData φ) 1 1 le_rfl).edge),
        IsIso (U.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb) →
        ¬IsNullHom (U.surfaceHomAt (surfaceData φ) 0 1 (by decide) ha rfl ho hi hb) ∧
        ¬IsNullHom (U.surfaceHomAt (surfaceData φ) 1 2 (by decide) rfl he ho hb hl)) := by
  intro hW p w hpw W' j hj c q hq hjc W hWdisc hWrev hne φ' ha he ho hi hl b hb hiso
  obtain ⟨hC, Θ, -, hΘ, hΘn⟩ :=
    Handles.exists_circleHubs P.monoidal.1 P.monoidal.2 e kF α hα
  have hT' : ∀ n, IsTarget ((levels Z).obj n) := fun n ↦ isTarget_levels hZ hZ' n
  have hs' := isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ
  have hY := isInjectivelyFibrant_closedSteps (Z := Z) 1 (unitStep y 1) hZ'
  have hwn : WhiskersNull (MarkedBicat hW) := whiskersNull_closedSteps P hobj (hC (1 : ℕ))
    (Θ (1 : ℕ)) (hΘ _) (hr := hs'.1) (hc := hs'.2) _ hω
  have hline' : ∀ i : Fin 3, SSet.π₀.mk
      ((gammaLinesMap (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels Z)))
        (op (lineLevel ⦋1⦌))).app (op ⦋0⦌) ((lineOfSurfaceAt z₀ 1 ⦋1⦌).app (op ⦋0⦌)
          (((surfaces Z 1 (totalUnitPoint z₀)).map (SimplexCategory.δ i).op).app (op ⦋0⦌)
            ((g.app (op ⦋2⦌)).app (op ⦋0⦌) (lineCell R₀ q hq))))) =
      SSet.π₀.mk ((gammaLinesMap (symmMonoidalFun.strictify T) (op (lineLevel ⦋1⦌))).app (op ⦋0⦌)
        (lineCell R₀ _ (hasUnitFaces_lineHom (SimplexCategory.δ i) hq))) := fun i ↦ by
    rw [map_app_lineCell g _ q hq (hasUnitFaces_lineHom _ hq), lineOfSurfaceAt_one]
    have := π₀_mk_app_eq_of_mk_eq (hg ⦋1⦌ (SSet.const (X := Δ[0]) (lineCell R₀ _
      (hasUnitFaces_lineHom (SimplexCategory.δ i) hq)))) (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    simp only [NatTrans.comp_app_apply, SSet.const_app_vertex] at this
    exact this
  exact not_isNullHom_halves hZ hZ'
    (fun _ _ h ↦ isDeadLine_iff_of_π₀_eq hZ hm hwn hT' h)
    (fun ℓ φ hφ h ↦ IsDeadLine.of_triangle_line hZ hwn hT' hm ℓ φ hφ h) hd W _
    (fun φ h h' ↦ (hJ.isDead_iff hY (hr := hs'.1) (hc := hs'.2) _ 0 1 (by decide)).1
      (IsDeadLine.fold_of_starts hZ hV P hobj hC hΘ hΘn ω hω φ h
        ((hJ.isDead_iff hY (hr := hs'.1) (hc := hs'.2) _ 0 1 (by decide)).2 h'))) hpw hj c
    ((map_app_lineCell g _ q hq (hasUnitFaces_lineHom _ hq)).trans hjc.symm)
    (Normalisation.π₀_mk_lineSquare_of_hasDiscValue (C := familyObj (levels Z)) _ _ (hline' 2)
      hWdisc)
    (Normalisation.π₀_mk_lineSquare_of_hasReversedValue (C := familyObj (levels Z)) _ _ (hline' 0)
      hWrev) ha he ho hi hl b hb hiso hne

include hm hJ hV hg₁ hκ hobj kF hα hω hB hF kD hΦ hΦω hr hg hZ' hd in
/-- **The vector of a cut sphere among natural surfaces.** The surface of a cell of length two has
non-zero vector at its long face when its point lies over a unit, the faces of the cell without
colours have in the stabilised theory the squares of `s` and `t`, and the faces have in the theory
the values of one oriented theory at the two discs, whose framed theory is still at the cap. -/
theorem closedVector_ne_zero_of_naturalSurfaces :
    let hW := isMarked_pinned
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).1
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).2
    ∀ {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
      {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌},
      (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
        ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w →
    ∀ {R : (U.pointObj (hW := hW) p ⟶ U.pointEnd p) ⥤
        (regular (vect k) ⟶ regular (vect k))} [R.IsEquivalence]
      {E : (U.pointObj (hW := hW) p ⟶ U.pointObj p) ⥤
        (regular (vect k) ⟶ regular (vect k))}
      (ν : postcomp (U.pointObj (hW := hW) p) (U.pointCircle p) ⋙ R ⟶ E) [IsIso ν]
      (u : 𝟙 (regular (vect k)) ⟶ R.obj (U.pointCircle (hW := hW) p)) [IsIso u]
      {W' : SSet.{0}} {j : W' ⟶ (surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋1⦌)}
      (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z 1 (unitPointAt z₀ 1)).map i.op = SSet.const p)
      (f : W' ⟶ D'.obj (op (zeroIndex (n + 1))))
      (θ : ∀ c, E.obj (U.closedSide (hW := hW) hj c) ⟶
        Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)))
      (c : W' _⦋0⦌) [IsIso (θ c)]
      (q : (lengthCells R₀ ⦋2⦌) _⦋0⦌)
      (hq : closedCells.HasUnitFaces 1 (n := 1) R₀ (lineLevel ⦋2⦌) q),
      j.app (op ⦋0⦌) c = (g.app (op ⦋1⦌)).app (op ⦋0⦌) (lineCell R₀
        (((R₀.obj (1 : ℕ)).map
          (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (1 : Fin 3)))).op).app (op ⦋0⦌) q)
        (hasUnitFaces_lineHom _ hq)) →
      Nonempty (Λ.obj (hoCat.mk (f.app (op ⦋0⦌) c)) ≅ 𝟙 (regular (vect k))) →
    ∀ {Q₀ : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
      {P₃ : SegalGamma ⥤ NUpleSimplicialSpace.{0} (2 + 1)} {pf : R₀ ⟶ Q₀}
      {s₃ : Q₀ ⟶ P₃ ⋙ truncation 2 1} {T₃ : R₀ ⟶ P₃ ⋙ truncation 2 1},
      pf ≫ s₃ = T₃ →
    ∀ (Z₃ : (symmMonoidalFun P₃ A).Obj),
      SSet.π₀.mk (X := (symmMonoidalFun R₀
            (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core)
          (symmMonoidalFun.postcompObj
            ((forget Z ≫ r) ≫ modelHom (Functor.whiskerRight ι (truncation 2 1))) T) =
        SSet.π₀.mk (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1))
          ((Stabilise.truncationPrecomp T₃ A).app (op ⦋0⦌) Z₃)) →
    ∀ {Q : FinBimodCat k (vect k) (vect k)} [IsSemisimple Q.carrier]
      {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)},
      (∀ x : s ⟶ s, ∃ a : k, x = a • 𝟙 s) → (∀ x : t ⟶ t, ∃ a : k, x = a • 𝟙 t) →
      SSet.π₀.mk (((Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app
            (op ⦋1⦌)).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
            (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
              (((Q₀.obj (1 : ℕ)).map
                (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app
                  (op ⦋0⦌) (((pf.app ((1 : ℕ) : SegalGamma)).app
                    (op (loopIndex 1 (n := 1) (lineLevel ⦋2⦌)))).app (op ⦋0⦌) q))).app (op ⦋0⦌)
              ((Stabilise.truncationPrecomp s₃ A).app (op ⦋0⦌) Z₃))) =
        SSet.π₀.mk (Handles.labelSquare P s) →
      SSet.π₀.mk (((Dualizable.placeInv ((A ⋙ truncation 2 1).obj (1 : ℕ)) (op ⦋1⦌)).app
            (op ⦋1⦌)).app (op ⦋0⦌)
          ((symmMonoidalFun.evalAt (A ⋙ truncation 2 1)
            (op (loopIndex 1 (n := 1) (lineLevel ⦋1⦌)))
              (((Q₀.obj (1 : ℕ)).map
                (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (0 : Fin 3)))).op).app
                  (op ⦋0⦌) (((pf.app ((1 : ℕ) : SegalGamma)).app
                    (op (loopIndex 1 (n := 1) (lineLevel ⦋2⦌)))).app (op ⦋0⦌) q))).app (op ⦋0⦌)
              ((Stabilise.truncationPrecomp s₃ A).app (op ⦋0⦌) Z₃))) =
        SSet.π₀.mk (Handles.labelSquare P t) →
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
      Normalisation.HasDiscValue T (((R₀.obj (1 : ℕ)).map
        (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (2 : Fin 3)))).op).app (op ⦋0⦌) q)
          W →
      Normalisation.HasReversedValue T (((R₀.obj (1 : ℕ)).map
        (loopIndexMap 1 (n := 1) (lineHom (SimplexCategory.δ (0 : Fin 3)))).op).app (op ⦋0⦌) q)
          W →
      U.closedVector Λ ν u hj f θ c ≠ 0 := by
  intro hW p w hpw R _ E ν _ u _ W' j hj f θ c _ q hq hjc hline Q₀ P₃ pf s₃ T₃ hpf Z₃ hT Q _ s t
    hs ht h₂ h₀ W ψ hWψ hy hWdisc hWrev
  obtain ⟨x, hx, hv⟩ :=
    exists_baseLineValue_forget hB hF kD Φ hΦ hr T g hg hpf Z₃ hT q hq
  refine closedVector_ne_zero_of_cutSphere hZ hZ' hJ.base hm hV hg₁ hκ P hobj kF hα ω hω Φ hΦω Λ ν u
    hj f θ c ((g.app (op ⦋2⦌)).app (op ⦋0⦌) (lineCell R₀ q hq))
    ((map_app_lineCell g _ q hq (hasUnitFaces_lineHom _ hq)).trans hjc.symm) hline
    (hJ.isInvertible_circle (hr := (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).1)
      (hc := (isSegalSpace_stepSpace_closedSteps 1 (unitStep y 1) hZ).2)
      (isInjectivelyFibrant_closedSteps 1 _ hZ') (surfaceData p) 0
      (isInvertible_pointCircle_of_unitLine
        (hr := (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).1)
        (hc := (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).2)
        hZ hZ' hV p w hpw))
    x hx _ _ hv hs ht h₂ h₀
    fun ha he ho hi hl b hb => ?_
  have hiso : IsIso (U.surfaceHomAt
      (surfaceData ((g.app (op ⦋2⦌)).app (op ⦋0⦌) (lineCell R₀ q hq))) 0 1 (by decide) ha rfl ho
        hi hb) := by
    obtain ⟨x', hx'⟩ := Normalisation.exists_π₀_mk_point_of_naturalSurfaces hZ hZ' W ψ hWψ hy z₀
      T g hg q hq (hasUnitFaces_lineHom _ hq) hWdisc
    exact U.isIso_surfaceHomAt_of_still (hW := hW) hZ _ (by decide) hx' ha rfl ho hi hb
  have hne : ¬IsZero (U.pointCircle (hW := hW) p) := fun h ↦
    Boundary.id_id_regular_vect_ne_zero (k := k)
      (((Handles.isZero_map R h).of_iso (asIso u)).eq_of_src _ _)
  exact ⟨hiso, not_isNullHom_halves_of_naturalSurfaces hZ hZ' hJ hm hV P hobj kF hα ω hω T g hg hd
    hpw hj c q hq hjc W hWdisc hWrev hne ha he ho hi hl b hb hiso⟩

end FusionFieldTheory.CosliceTwo.SquareValues
