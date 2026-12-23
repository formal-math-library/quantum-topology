import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeClosedInputs
import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeGeneral
import Canon.Lemmas.ClassicalLanglands.SixOperations.GeneralAdjunctionHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenImmersionAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicPointDetection
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekPullbackTriangulated

/-!
# Base change on holonomic complexes

On bounded complexes with holonomic cohomology `g^! f_* ≅ f'_* g'^!` for every cartesian square
of smooth separated schemes of finite type over an algebraically closed field, given: the
operations preserve these complexes, direct image along a closed immersion is left adjoint to the
extraordinary inverse image with invertible unit, direct images compose, and the extraordinary
inverse image along a projection is left adjoint to the direct image up to an automorphism.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_holBaseChange`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.isIso_holMate`
-/

universe u w

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry

noncomputable section

namespace ClassicalLanglands.ProperComparison.HolonomicPreservation

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)
  (pushComp : ∀ {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z),
    Nonempty (P.holPush f ⋙ P.holPush g ≅ P.holPush (f ≫ g)))
  (closedAdj : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    ∃ adj : P.holPush g ⊣ P.holPull g, IsIso adj.unit)
  (twist : ∀ X Y : SmoothVariety k, Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)) ⥤
    Hol.{w} (pullbackVariety (toPoint X) (toPoint Y)))
  (htwist : ∀ X Y, (twist X Y).IsEquivalence)
  (projectionAdj : ∀ X Y : SmoothVariety k,
    Nonempty (P.holPull (pullbackSnd (toPoint X) (toPoint Y)) ⊣
      twist X Y ⋙ P.holPush (pullbackSnd (toPoint X) (toPoint Y))))
  (twistComm : ∀ (X Y Y' : SmoothVariety k) (h : Y' ⟶ Y)
    (q : pullbackVariety (toPoint X) (toPoint Y') ⟶ pullbackVariety (toPoint X) (toPoint Y)),
    q ≫ pullbackFst _ _ = pullbackFst _ _ → q ≫ pullbackSnd _ _ = pullbackSnd _ _ ≫ h →
      Nonempty (twist X Y ⋙ P.holPull q ≅ P.holPull q ⋙ twist X Y'))

include pushComp closedAdj in
/-- **The mate along a closed immersion is invertible on holonomic complexes**, for any
adjunctions and any isomorphism of the two composite direct images. -/
theorem isIso_holMate {X Y W V : SmoothVariety k} (g' : V ⟶ X) (f' : V ⟶ W) (f : X ⟶ Y)
    (g : W ⟶ Y) [IsClosedImmersion (toSchemeHom g)]
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g))
    (adj' : P.holPush g' ⊣ P.holPull g') (adj : P.holPush g ⊣ P.holPull g)
    (e : P.holPush f' ⋙ P.holPush g ≅ P.holPush g' ⋙ P.holPush f) :
    IsIso (mateEquiv adj' adj (TwoSquare.mk (P.holPush f') (P.holPush g') (P.holPush g)
      (P.holPush f) e.hom)).natTrans :=
  ProperComparison.isIso_mate_of_isClosedImmersion (fun f => P.holPull f) (fun f => P.holPush f)
    pushComp (fun g hg => (closedAdj g hg).choose) (fun g hg => (closedAdj g hg).choose_spec)
    (fun X U => (P.exists_holOpenAdjunction X U).choose)
    (fun X U => (P.exists_holOpenAdjunction X U).choose_spec)
    (fun g hg U hU M => P.isZero_holPull_holPush g
      (fun x => by rw [← SetLike.mem_coe, hU]; exact fun h => h ⟨x, rfl⟩) M)
    (fun g hg U hU M hM => by
      have := (closedAdj g hg).choose_spec
      have := hg
      exact P.essImage_holPush g (closedAdj g hg).choose hU hM)
    g' f' f g h adj' adj e

include pushComp closedAdj htwist projectionAdj twistComm

/-- **Base change on holonomic complexes.** -/
theorem nonempty_holBaseChange {X Y W V : SmoothVariety k} (g' : V ⟶ X) (f' : V ⟶ W) (f : X ⟶ Y)
    (g : W ⟶ Y)
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) :
    Nonempty (P.holPush f ⋙ P.holPull g ≅ P.holPull g' ⋙ P.holPush f') := by
  refine ProperComparison.nonempty_baseChange (fun f => P.holPull f) (fun f => P.holPush f)
    P.nonempty_holPullComp P.nonempty_holPull_id pushComp (fun g hg => (closedAdj g hg).choose)
    (fun g hg => (closedAdj g hg).choose_spec) (fun X U => (P.exists_holOpenAdjunction X U).choose)
    (fun X U => (P.exists_holOpenAdjunction X U).choose_spec)
    (fun g hg U hU M => P.isZero_holPull_holPush g (fun x => ?_) M)
    (fun g hg U hU M hM => ?_) (fun M hM => ?_) twist htwist
    (fun X Y => (projectionAdj X Y).some) twistComm g' f' f g h
  · rw [← SetLike.mem_coe, hU]
    exact fun h => h ⟨x, rfl⟩
  · have := (closedAdj g hg).choose_spec
    have := hg
    exact P.essImage_holPush g (closedAdj g hg).choose hU hM
  · exact IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
      (isZero_of_shriekPullback_at_points M.property fun x =>
        (holonomicComplexes (point (k := k)).obj).ι.map_isZero (hM x))

end ClassicalLanglands.ProperComparison.HolonomicPreservation
