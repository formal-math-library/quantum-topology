/-
The loops of the hub at the object of a strict point of surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HubValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PointReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HubModel
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubObjects

/-!
# The loops at the object of a strict point

The object of a strict point in the hub of a model of the target lies on the empty leg, so its
loops are read in the inverse of the looped target.  As the circle of the point is invertible, this
reading extends to the arrows from the object to the end of the circle, with a first vector at the
circle.

## Main results

* `FusionFieldTheory.Handles.exists_carriedReading`: readings along an invertible circle.
* `FusionFieldTheory.Handles.exists_pointLoops`: **the reading at a strict point.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open TensorCat
open FusionFieldTheory.Dualizable (pt isMarked_cells)
open CartesianMonoidalCategory (toUnit)

noncomputable section

namespace FusionFieldTheory.Handles

open CosliceTwo (chainsInto surfacePointOf pointMapOf)
open CosliceTwo.SimplexFamily (homMap)

section Carried

open CategoryTheory.Bicategory CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

variable {H : NUpleSimplicialSpace.{0} 2} {hH : IsCompleteNFoldSegal H} {x : H.Obj}
  {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type} {τ : W _⦋0⦌ ⟶ discreteSpace S}
  {h : IsMarked τ} (M : MarkMap h (isMarked_cells hH)) {a o : MarkedBicat h}
  (ha : M.pseudofunctor.obj a = pt hH x)
  {C : Type*} [Category C] (L' : (pt hH x ⟶ pt hH x) ⥤ C)

/-- **A reading on the arrows from a point to the end of an invertible circle**, which composed
with the circle is the given one on loops. -/
theorem exists_carriedReading {f : a ⟶ o} (hf : IsInvertible f) {one : C}
    (u₀ : one ≅ L'.obj (𝟙 (pt hH x))) :
    ∃ (R : (pt hH x ⟶ M.pseudofunctor.obj o) ⥤ C)
      (_ : postcomp a f ⋙ homMap M ha rfl ⋙ R ≅ homMap M ha ha ⋙ L'),
      Nonempty (one ≅ (homMap M ha rfl ⋙ R).obj f) := by
  have key : ∀ {b : MarkedBicat (isMarked_cells hH)} (hb : M.pseudofunctor.obj a = b)
      (L : (b ⟶ b) ⥤ C), (one ≅ L.obj (𝟙 b)) →
      ∃ (R : (b ⟶ M.pseudofunctor.obj o) ⥤ C)
        (_ : postcomp a f ⋙ homMap M hb rfl ⋙ R ≅ homMap M hb hb ⋙ L),
        Nonempty (one ≅ (homMap M hb rfl ⋙ R).obj f) := by
    rintro b rfl L u
    obtain ⟨g, ⟨i⟩, ⟨i'⟩⟩ := BicatCoslice.isInvertible_map M.pseudofunctor hf
    let F := M.pseudofunctor
    refine ⟨postcomp (F.obj a) g ⋙ L, ?_, ⟨u ≪≫ L.mapIso i⟩⟩
    refine Functor.isoWhiskerRight (NatIso.ofComponents (fun t ↦ F.mapComp t f)
        (fun {t t'} η ↦ ?_) : postcomp a f ⋙ homMap M rfl rfl ≅
        homMap M rfl rfl ⋙ postcomp (F.obj a) (F.map f)) (postcomp (F.obj a) g ⋙ L) ≪≫
      Functor.isoWhiskerLeft (homMap M rfl rfl) (Functor.isoWhiskerRight
        (associatorNatIsoLeft (F.obj a) (F.map f) g ≪≫
          (postcomposing (F.obj a) (F.obj a) (F.obj a)).mapIso i.symm ≪≫
            rightUnitorNatIso (F.obj a) (F.obj a)) L)
    exact CosliceTwo.SimplexFamily.map_whiskerRight_homMapComp M rfl rfl rfl
      (c₃' := F.map f) rfl η
  exact key ha L' u₀

end Carried


variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {e : (A.obj (0 : ℕ)).Obj} (P : TCPresentation k A) (hP : P.IsStrictAtUnit e)
  {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)
  {FZ : Canon.GammaSpace.{0} 3} (hFZ : Canon.IsInjectivelyFibrant FZ)
  (α : symmMonoidalFun.resolution A ⟶ ofGammaSpace FZ)
  (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K))
  (ω : ofGammaSpace Z ⟶ ofGammaSpace FZ)
  {z₀ : ((CosliceTwo.levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((CosliceTwo.stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  (V : CosliceTwo.SquareValues
    (CosliceTwo.endsDomain Z 1 (CosliceTwo.totalPoint Z 1 (CosliceTwo.totalUnitPoint z₀)))
    (CosliceTwo.closedSteps (Z := Z) 1 (CosliceTwo.unitStep y 1)))
  {p : ((CosliceTwo.surfaces Z 1 (CosliceTwo.totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
  (hstrict : chainsInto ◁ surfacePointOf p ≫ V.value = toUnit _ ≫ pointMapOf _ V.base)
  (hbase : V.base = ((CosliceTwo.closedStepsPoint 1 (CosliceTwo.unitStep y 1)).app
    (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit)
  {Λ : hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) ⥤
    (FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k))}

include hP hZ hZ' hFZ hα hstrict hbase in
-- the hub of the model is a large term to compare
set_option maxHeartbeats 800000 in
/-- **The loops at a strict point read in the inverse of the looped target.** -/
theorem exists_pointLoops
    (hΛ : haveI := isEquivalence_loopedTarget P hP
      Nonempty (Λ ≅ (loopedTarget P hP).inv)) :
    haveI := (isCompleteNFoldSegal_hub P hP (F := ofGammaSpace FZ)
      (fun _ _ => hFZ.kanComplex_obj _) α hα).2
    ∃ (hH : IsCompleteNFoldSegal (modelHub (ofGammaSpace FZ)))
      (hr : ∀ a, IsSegalSpace ((CosliceTwo.stepSpace
        (CosliceTwo.closedSteps (Z := Z) 1 (CosliceTwo.unitStep y 1))).obj a))
      (hc : ∀ b, IsSegalSpace (CosliceTwo.stepSpace
        (CosliceTwo.closedSteps (Z := Z) 1 (CosliceTwo.unitStep y 1)) ⋙ (evaluation _ _).obj b))
      (u : (modelHub (ofGammaSpace FZ)).Obj)
      (c : (Functor.const _).obj Δ[0] ⟶
        (((ofGammaSpace FZ).obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌)
      (hu : c ≫ surfaceEmptyLeg (ofGammaSpace FZ) = (modelHub (ofGammaSpace FZ)).objPoint u ≫
        (curryMap (𝟙 (modelHub (ofGammaSpace FZ)))).app (op ⦋0⦌))
      (_ : ∀ q : (consFunctor 1).obj (⦋0⦌, zeroIndex 1) ⟶ CosliceTwo.hubPlace.obj (zeroIndex 2),
        c.app (op (zeroIndex 1)) = SSet.const
          ((((((ofGammaSpace FZ).obj (0 : ℕ)).curry.obj (op ⦋1⦌))).map q.op).app (op ⦋0⦌)
            (CosliceTwo.closedHubCell ω y)))
      (pF : closedCells 2 (n := 1) (ofGammaSpace FZ) =
        legsHom (surfaceEmptyLeg (ofGammaSpace FZ)) (surfaceEmptyLeg (ofGammaSpace FZ))),
      let M := markMapToHub hH hr hc (CosliceTwo.hubLabel 1 y ≫
        HigherCat.Bridge.cellsMap 1
          (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _)))
      let Λ' := hoCat.map (eqToHom pF.symm) ⋙
        (loopedTarget P hP ⋙ hoCat.map (closedCellsMap 2 (n := 1) α)).inv
      ∃ (ha : M.pseudofunctor.obj (V.pointObj p) = pt hH u),
        Nonempty (hoCat.map (closedCellsMap 2 (n := 1) α ≫ eqToHom pF) ⋙ Λ' ≅ Λ) ∧
        ∃ (R₀ : (pt hH u ⟶ M.pseudofunctor.obj (V.pointEnd p)) ⥤
            (FinBimodCat.regular (FinTensorCat.vect k) ⟶
              FinBimodCat.regular (FinTensorCat.vect k)))
          (_ : Bicategory.postcomp (V.pointObj p) (V.pointCircle p) ⋙
              CosliceTwo.SimplexFamily.homMap M ha rfl ⋙ R₀ ≅
            CosliceTwo.SimplexFamily.homMap M ha ha ⋙ legsLoops hH hu ⋙ Λ'),
          Nonempty (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)) ≅
            (CosliceTwo.SimplexFamily.homMap M ha rfl ⋙ R₀).obj (V.pointCircle p)) := by
  have hH : IsCompleteNFoldSegal (modelHub (ofGammaSpace FZ)) :=
    (isCompleteNFoldSegal_hub P hP (F := ofGammaSpace FZ)
    (fun _ _ => hFZ.kanComplex_obj _) α hα).1
  have hs := CosliceTwo.isSegalSpace_stepSpace_closedSteps (Z := Z) 1
    (CosliceTwo.unitStep y 1) hZ
  obtain ⟨u, c, hu, ha, hcq⟩ := V.exists_hubObject hstrict ω hH hs.1 hs.2 hbase
  refine ⟨hH, hs.1, hs.2, u, c, hu, hcq, relLooping_two (n := 1) _, ha, ?_⟩
  obtain ⟨hε, ⟨u₀⟩⟩ := nonempty_hubLoops_values P hP (F := ofGammaSpace FZ)
    (fun _ _ => hFZ.kanComplex_obj _) α hα (isInjectivelyFibrant_modelHub hFZ) (hH := hH) hu
    (relLooping_two (n := 1) _) hΛ
  have hcirc := V.isInvertible_pointCircle_of_strict hstrict hZ' (hr := hs.1) (hc := hs.2)
  obtain ⟨R₀, ν, u₁⟩ := exists_carriedReading _ ha _ hcirc u₀
  refine ⟨hε, R₀, ?_, ?_⟩
  · exact ν
  · exact u₁

end FusionFieldTheory.Handles
