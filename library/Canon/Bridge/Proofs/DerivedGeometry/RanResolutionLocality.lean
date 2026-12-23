import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionLocality
import Canon.DerivedGeometry.Ran
import Canon.Lemmas.DerivedGeometry.RanContractible.Proofs.RestrictionFullyFaithful
import Canon.Lemmas.DerivedGeometry.RanContractible.RanPoints
import Canon.Lemmas.InfinityCat.ElementsPairPullback
import Canon.Lemmas.InfinityCat.LocalAlongExistence

/-!
# The resolutions inside the points in reduced quotients of a functor of sets

For a functor `F` of sets on algebras, the resolutions of the algebras of finite type with an
element of `F` on the reduced components form the restriction to the resolutions of the dg points
of the prestack `A ↦ F((π₀ A)_red)`.  So restriction along them is a homotopy equivalence on the
sections of every left fibration over these dg points, if the index of each slice is cofinal and
the elements over the indices of a reduced algebra form weakly contractible spaces.

## Main results

* `DerivedGeometry.RanContractible.exists_resolutionElements`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

noncomputable section

namespace DerivedGeometry.RanContractible

/-- Lifting the morphisms of a category does not change its nerve. -/
def nerveULiftHomIso (C : Type (u + 1)) [Category.{u} C] :
    (nerve (ULiftHom.{u + 1} C) : SSet.{u + 1}) ≅ nerve C where
  hom :=
    { app := fun d => ↾fun σ =>
        (σ : ComposableArrows (ULiftHom.{u + 1} C) d.unop.len) ⋙ ULiftHom.down
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun d => ↾fun σ => (σ : ComposableArrows C d.unop.len) ⋙ ULiftHom.up
      naturality := fun _ _ _ => rfl }

variable {k : Type u} [Field k] [Algebra ℚ k] (F : CommAlgCat.{u} k ⥤ Type u)

/-- The family of resolutions of the points, through the algebras. -/
theorem familyAlgebras_pointResolution (G : Algebras k ⥤ Type u) :
    familyAlgebras (pointResolution G) (isSemifree_pointResolution G) =
      (nerveULiftHomIso (Points G)).hom ≫ nerveMap (CategoryOfElements.π G) ≫
        resolutionPoints k :=
  rfl

/-- On the resolutions the reduced `π₀` is the functor of reduced components. -/
theorem resolutionPoints_reducedPiZero :
    resolutionPoints k ≫ toAnimated k ≫ animatedAlgebras.reducedPiZero k =
      nerveMap (resolutionReduced k) := by
  rw [animatedAlgebras.reducedPiZero, ← Category.assoc (toAnimated k),
    ← Category.assoc (resolutionPoints k), resolutionPoints_piZero]
  rfl

/-- **The resolutions detect left fibrations over the points in reduced quotients**: a map from
the nerve of the points on resolutions to the dg points, over the resolutions, along which
restriction is a homotopy equivalence on the sections of every left fibration. -/
theorem exists_resolutionElements
    (hcof : ∀ S : (DGAlgebra k) _⦋0⦌, InfinityCat.IsCofinal (ReducedPoints.sliceToIndex S))
    (hM : ∀ (A : CommAlgCat.{u} k) [IsReduced A] (y : (ClassicalPrestack.ofFunctor F).points _⦋0⦌),
      (ClassicalPrestack.ofFunctor F).pointsProjection.app _ y = nerveEquiv.symm A →
        SSet.IsContractible (SSet.Eventual.conePoints
          (ClassicalPrestack.ofFunctor F).pointsProjection
          (InfinityCat.nerveCocone (ReducedPoints.indexForgetCocone A)) y)) :
    ∃ j : nerve (SmallPoints (resolutionReduced k ⋙ F)) ⟶
        Prestack.dgPoints (deRhamOfFunctor.obj F),
      j ≫ Prestack.dgPoints.algebra (deRhamOfFunctor.obj F) =
          familyAlgebras (pointResolution (resolutionReduced k ⋙ F))
            (isSemifree_pointResolution _) ∧
        ∀ {V : SSet.{u + 1}} (p : V ⟶ Prestack.dgPoints (deRhamOfFunctor.obj F)),
          SSet.leftFibrations p →
            InfinityCat.IsHomotopyEquivalence (InfinityCat.mapOver.restrict j p) := by
  let Y := deRhamOfFunctor.obj F
  let P := ClassicalPrestack.ofFunctor F
  let wX : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ DGAlgebra k := Prestack.dgPoints.algebra Y
  let wY : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ P.points :=
    ((Prestack.dgPoints Y).ι ≫ fst _ _) ≫
      (fibreProduct P.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _
  have hW : IsPullback wX wY
      (toAnimated k ≫ animatedAlgebras.reducedPiZero k) P.pointsProjection :=
    ((Prestack.isPullback_dgPoints Y).paste_horiz
      (isPullback_fibreProduct P.pointsProjection (animatedAlgebras.reducedPiZero k))).flip
  let G := resolutionReduced k ⋙ F
  let tT : nerve (SmallPoints G) ⟶ nerve (Algebras k) :=
    (nerveULiftHomIso (Points G)).hom ≫ nerveMap (CategoryOfElements.π G)
  let tY : nerve (SmallPoints G) ⟶ P.points :=
    (nerveULiftHomIso (Points G)).hom ≫
      nerveMap (InfinityCat.elementsBaseMap (resolutionReduced k) F)
  have hE : IsPullback tT tY (nerveMap (resolutionReduced k)) P.pointsProjection :=
    (InfinityCat.isPullback_nerve_elementsBaseMap (resolutionReduced k) F).of_iso
      (nerveULiftHomIso (Points G)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans ((nerveULiftHomIso (Points G)).inv_hom_id_assoc _).symm)
      ((Category.comp_id _).trans ((nerveULiftHomIso (Points G)).inv_hom_id_assoc _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  rw [← resolutionPoints_reducedPiZero] at hE
  let j : nerve (SmallPoints G) ⟶ Prestack.dgPoints Y :=
    hW.lift (tT ≫ resolutionPoints k) tY (by rw [Category.assoc, hE.w])
  have hj₁ : j ≫ wX = tT ≫ resolutionPoints k := hW.lift_fst _ _ _
  have hj₂ : j ≫ wY = tY := hW.lift_snd _ _ _
  have hT : IsPullback tT j (resolutionPoints k) wX :=
    IsPullback.of_bot (by rwa [hj₂]) hj₁.symm hW
  have hP : SSet.leftFibrations P.pointsProjection := P.leftFibrations_pointsProjection
  have hwX : SSet.leftFibrations wX :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hW.flip hP
  have := quasicategory_dgAlgebra k
  have := hwX.innerFibration
  let η : Over.mk j ⟶ Over.mk (𝟙 (Prestack.dgPoints Y : SSet.{u + 1})) :=
    Over.homMk j (Category.comp_id j)
  have : Quasicategory (Over.mk (𝟙 (Prestack.dgPoints Y : SSet.{u + 1}))).left :=
    quasicategory_of_innerFibration wX
  refine ⟨j, hj₁, fun p hp => ?_⟩
  have hloc : SSet.IsLocalAlong η (Over.mk p) := by
    refine SSet.isLocalAlong_of_isContractible_overSlices η (fun w => ?_) hp
    refine SSet.isContractible_overSlice_of_cofinal hP hW hT w
      (q := ReducedPoints.sliceToIndex (wX.app _ w)) (hcof _)
      (InfinityCat.nerveCocone
        (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget (wX.app _ w)))) ?_ ?_ ?_
    · rw [ReducedPoints.sliceToIndex_cocone]
    · exact (InfinityCat.ι₁_nerveCocone _).trans
        (congrArg SSet.const (nerveEquiv.symm_apply_apply _))
    · exact hM _ _ ((ConcreteCategory.congr_hom (NatTrans.congr_app hW.w (op ⦋0⦌)) w).symm.trans
        (nerveEquiv.symm_apply_apply _).symm)
  have h := InfinityCat.IsEquivalence.isWeakEquivalence
    ((SSet.isLocalAlong_iff_isEquivalence_precomp η (Over.mk p)).1 hloc)
  have := SSet.leftFibrations.kanComplex_mapOver hp (𝟙 (Prestack.dgPoints Y : SSet.{u + 1}))
  have := SSet.leftFibrations.kanComplex_mapOver hp j
  exact InfinityCat.isHomotopyEquivalence_of_isWeakEquivalence h

end DerivedGeometry.RanContractible

end
