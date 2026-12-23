import Canon.Lemmas.CobordismProgram.CalabiYau.Cancel
import Canon.Lemmas.CobordismProgram.CalabiYau.PathIso
import Canon.Lemmas.CobordismProgram.CalabiYau.CounitTransfer
import Canon.Lemmas.CobordismProgram.CalabiYau.MovingLift

/-!
# Moving fixed points are counits

A fixed point of the rotations that moves with the disc differs from that of the theory only in
the spheres, which have one vertex and one edge.  So on each cut disc it has the value of the
theory, and it is a counit as soon as the theory's is.

## Main results

* `CobordismProgram.isCounitLift_movingLift`: the moving fixed point of a theory with a counit
  is a counit.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord Bundle
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)} (hA : IsSymmetricMonoidalComplete A)
  (α : ncPart E ⟶ A)
  (hC : IsSymmetricMonoidalComplete (movingTarget A (roundDiscs E : SSet.{0})))

variable (E) in
/-- The constant diagram of the round discs on the shape of a 2-morphism with unital sides. -/
abbrev discsDiagram : Ends × UnitalArrowShape ⥤ SSet.{0} :=
  (Functor.const _).obj (roundDiscs E : SSet.{0})

omit hC in
/-- Lifts with one theory, one value on a disc and one path to its circle have one value on the
cut disc. -/
theorem isCutDiscValue_congr {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
    {hC : IsSymmetricMonoidalComplete C} {x x' : (circleLifts E C hC) _⦋0⦌}
    {k : (roundDiscs E : SSet.{0}) _⦋0⦌}
    {T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌}
    {v : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)}
    (ht : (circleLifts.theory E C hC).app _ x = (circleLifts.theory E C hC).app _ x')
    (he : (coherentNat.evalAt (F := discsDiagram E) (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
        cTop k).app _ ((circleLifts.family E C hC).app _ x) =
      (coherentNat.evalAt (F := discsDiagram E) (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
        cTop k).app _ ((circleLifts.family E C hC).app _ x'))
    (hp : pathMap ((evalEdge (F := discsDiagram E) (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
        topArrow k).app _ ((circleLifts.family E C hC).app _ x)) =
      pathMap ((evalEdge (F := discsDiagram E) (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
        topArrow k).app _ ((circleLifts.family E C hC).app _ x')))
    (h : IsCutDiscValue E C hC x' k T v) : IsCutDiscValue E C hC x k T v := by
  simp only [IsCutDiscValue] at h ⊢
  rw [ht]
  erw [he, hp]
  exact h

variable (A E) in
/-- The product of `A` with the spheres over the round discs. -/
abbrev discsTarget : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1) :=
  movingTarget A (roundDiscs E : SSet.{0})

/-- The theory `α` in that product. -/
abbrev discsTheory : ncPart E ⟶ discsTarget E A :=
  α ≫ movingSection A (roundDiscs E : SSet.{0})

/-- The theory of the moving lift is that of the theory in the product. -/
theorem movingLift_theory_evalDiscs :
    (circleLifts.theory E (discsTarget E A) hC).app _ (movingLift α hC) =
      (circleLifts.theory E (discsTarget E A) hC).app _
        ((evalDiscs E (discsTarget E A) hC).app _ (symmMonoidalFun.ofNatTrans (discsTheory α))) :=
  (movingLift_theory α hC).trans
    (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (movingTheory α))
      (pullback.lift_snd _ _ _ :
        evalDiscs E (discsTarget E A) hC ≫ circleLifts.theory E (discsTarget E A) hC = _)).symm

/-- The family of the lift of the theory in the product has its values on the discs. -/
theorem evalDiscs_movingTheory_family :
    (circleLifts.family E (discsTarget E A) hC).app _
        ((evalDiscs E (discsTarget E A) hC).app _ (symmMonoidalFun.ofNatTrans (discsTheory α))) =
      (discValues E (discsTarget E A)).app _ (movingTheory α) :=
  congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (movingTheory α))
    (pullback.lift_fst _ _ _ : evalDiscs E (discsTarget E A) hC ≫
      circleLifts.family E (discsTarget E A) hC = discValues E (discsTarget E A))

/-- The moving lift has the value of the theory on every disc. -/
theorem movingLift_evalAt (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    (coherentNat.evalAt (F := discsDiagram E)
      (G := unitalCellIndex ⋙ Functor.uncurry.obj (discsTarget E A)) cTop k).app _
        ((circleLifts.family E (discsTarget E A) hC).app _ (movingLift α hC)) =
      (coherentNat.evalAt (F := discsDiagram E)
      (G := unitalCellIndex ⋙ Functor.uncurry.obj (discsTarget E A)) cTop k).app _
        ((circleLifts.family E (discsTarget E A) hC).app _
          ((evalDiscs E (discsTarget E A) hC).app _
            (symmMonoidalFun.ofNatTrans (discsTheory α)))) := by
  rw [movingLift_family, evalDiscs_movingTheory_family]
  exact evalAt_congr _
    (Functor.whiskerLeft unitalCellIndex
      (Functor.uncurry.map (snd A (sphereGammaTarget (roundDiscs E : SSet.{0})))))
    (postcomp_fst_replaceSecond _ _) cTop (tensor_component_ext (d := unitalCellIndex.obj cTop))
    (subsingleton_sphereGammaTarget _ (unitalCellIndex.obj cTop) 0 zero_lt_two) k

/-- It has the path of the theory from every disc to its circle. -/
theorem movingLift_evalEdge (k : (roundDiscs E : SSet.{0}) _⦋0⦌) :
    pathMap ((evalEdge (F := discsDiagram E)
        (G := unitalCellIndex ⋙ Functor.uncurry.obj (discsTarget E A))
        topArrow k).app _ ((circleLifts.family E (discsTarget E A) hC).app _ (movingLift α hC))) =
      pathMap ((evalEdge (F := discsDiagram E)
        (G := unitalCellIndex ⋙ Functor.uncurry.obj (discsTarget E A))
        topArrow k).app _ ((circleLifts.family E (discsTarget E A) hC).app _
          ((evalDiscs E (discsTarget E A) hC).app _
            (symmMonoidalFun.ofNatTrans (discsTheory α))))) := by
  rw [movingLift_family, evalDiscs_movingTheory_family]
  exact pathMap_evalEdge_congr _
    (Functor.whiskerLeft unitalCellIndex
      (Functor.uncurry.map (snd A (sphereGammaTarget (roundDiscs E : SSet.{0})))))
    (postcomp_fst_replaceSecond _ _) topArrow (tensor_component_ext (d := unitalCellIndex.obj cLow))
    (subsingleton_sphereGammaTarget _ (unitalCellIndex.obj cLow) 1 one_lt_two) k

/-- Its value on a cut disc is the image of the disc under the theory. -/
theorem isCutDiscValue_movingLift (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)
    (hcut : IsCircleCut E k T) :
    IsCutDiscValue E (discsTarget E A) hC (movingLift α hC) k T
      (HoArrow.ofEdge ((((discsTarget E A).obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
        ((((discsTheory α).app (1 : ℕ)).app cellTop.2).app _ k.1))) :=
  isCutDiscValue_congr (movingLift_theory_evalDiscs α hC) (movingLift_evalAt α hC k)
    (movingLift_evalEdge α hC k)
    (isCutDiscValue_ofNatTrans (E := E) (C := discsTarget E A) hC (discsTheory α) k T hcut)

/-- Its value on a cut is that of the theory. -/
theorem cutValue_movingLift (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌) :
    cutValue E (discsTarget E A) hC (movingLift α hC) T =
      (((pairLevelsMap ((movingSection A (roundDiscs E : SSet)).app (1 : ℕ))).app (op ⦋2⦌)).app
        (op ⦋0⦌)).app (op ⦋0⦌) (cutValue E A hA ((evalDiscs E A hA).app _
          (symmMonoidalFun.ofNatTrans α)) T) := by
  have e : ∀ {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
      (hC : IsSymmetricMonoidalComplete C) (γ : ncPart E ⟶ C),
      (symmMonoidalFun.evalAt (A := oneDimensional E) (C ⋙ truncation 1 1)
        (op fun _ => ⦋2⦌) T).app _ ((circleLifts.theory E C hC).app _
          ((evalDiscs E C hC).app _ (symmMonoidalFun.ofNatTrans γ))) =
      ((γ.app (1 : ℕ)).app ((appendZeroFunctor 1 1).op.obj (op fun _ => ⦋2⦌))).app _ T :=
    fun {C} hC γ => (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
      (symmMonoidalFun.ofNatTrans γ))
      (evalDiscs_theory_evalAt E C hC (op fun _ => ⦋2⦌) T)).trans
        (coherentNat.evalAt_ofNatTrans _ _ _)
  refine (congrArg ((((discsTarget E A).obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app (op ⦋0⦌))
    ((congrArg ((symmMonoidalFun.evalAt (A := oneDimensional E) ((discsTarget E A) ⋙ truncation 1 1)
      (op fun _ => ⦋2⦌) T).app (op ⦋0⦌)) (movingLift_theory_evalDiscs α hC)).trans
        (e hC (discsTheory α)))).trans ?_
  refine Eq.trans ?_ (congrArg
    ((((pairLevelsMap ((movingSection A (roundDiscs E : SSet)).app (1 : ℕ))).app
      (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
    (congrArg (((A.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app (op ⦋0⦌)) (e hA α)).symm)
  exact (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
    (((α.app (1 : ℕ)).app ((appendZeroFunctor 1 1).op.obj (op fun _ => ⦋2⦌))).app _ T))
    (((movingSection A (roundDiscs E : SSet)).app (1 : ℕ)).naturality (relabelLow ⦋2⦌).op)).symm

/-- A moving fixed point of a theory whose value on the discs is a counit is a counit. -/
theorem isCounitLift_movingLift
    (h : IsCounitLift E A hA ((evalDiscs E A hA).app _ (symmMonoidalFun.ofNatTrans α))) :
    IsCounitLift E (discsTarget E A) hC (movingLift α hC) := by
  intro k T hcut
  obtain ⟨v, q, e, hv, hq, he, hc⟩ := h k T hcut
  let s := (pairLevelsMap ((movingSection A (roundDiscs E : SSet)).app (1 : ℕ))).app (op ⦋1⦌)
  have hv0 := isCutDiscValue_ofNatTrans (E := E) (C := A) hA α k T hcut
  have hvv : v = HoArrow.ofEdge (((A.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
      (((α.app (1 : ℕ)).app cellTop.2).app _ k.1)) := by
    obtain ⟨-, u, hu, hw⟩ := hv
    obtain ⟨-, u', hu', hw'⟩ := hv0
    obtain rfl := isComposite_left_unique (isSegalSpace_pairLevels_obj (hA.2 (1 : ℕ)) (op ⦋1⦌))
      (pathHoArrow_isIso _ _) hu hu'
    exact isComposite_unique_of_segal (isSegalSpace_pairLevels_obj (hA.2 (1 : ℕ)) (op ⦋1⦌))
      hw hw'
  refine ⟨_, q.map s, e.map s, isCutDiscValue_movingLift α hC k T hcut, hq.map s, ?_, ?_⟩
  · have hm := he.map s
    rw [hvv] at hm
    erw [HoArrow.map_ofEdge] at hm
    convert hm using 2
    exact congrArg HoArrow.ofEdge (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
      (((α.app (1 : ℕ)).app cellTop.2).app _ k.1))
      (((movingSection A (roundDiscs E : SSet)).app (1 : ℕ)).naturality
        (relabelHigh ⦋1⦌).op)).symm
  · rw [cutValue_movingLift hA α hC]
    exact IsCounitArrow.map _ (hA.2 (1 : ℕ)) (hC.2 (1 : ℕ)) hc

end CobordismProgram
