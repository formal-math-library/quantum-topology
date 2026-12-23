import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionSlice
import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.CofinalOverSlices
import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.OverSliceLocality
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.SSet.FilteredContractible

/-!
# Points in reduced quotients are determined on the resolutions

Let `W` be the left fibration over dg algebras of the points of a left fibration `p` in the
reduced quotient of `π₀`.  The over-slice of a vertex of `W` along the resolutions has the paths
over the reduced algebras of finite type as model, by cofinality of the index.  So left
fibrations are local along the restriction of `W` to the resolutions as soon as these paths are
weakly contractible, which they are for a prestack locally almost of finite type.

## Main results

* `ReducedPoints.isLocalAlong_resolutionPoints`: the general statement.
* `ReducedPoints.isLocalAlong_deRham_resolutionPoints`: the de Rham prestack.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open DerivedGeometry InfinityCat

namespace ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Locality along the resolutions.**  If the slices of the resolutions have cofinal indices and
the paths in `p` over the indices are weakly contractible, left fibrations are local along the
restriction to the resolutions of the points of `p` in reduced quotients. -/
theorem isLocalAlong_resolutionPoints {Z Y' W : SSet.{u + 1}} {p : Y' ⟶ Z}
    (hp : leftFibrations p) (g : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ Z)
    {wX : W ⟶ DGAlgebra k} {wY : W ⟶ Y'}
    (hW : IsPullback wX wY (toAnimated k ≫ animatedAlgebras.reducedPiZero k ≫ g) p)
    (hcof : ∀ S : (DGAlgebra k) _⦋0⦌, InfinityCat.IsCofinal (sliceToIndex S))
    (hM : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : Y' _⦋0⦌),
      p.app _ y = g.app (op ⦋0⦌) (nerveEquiv.symm (sliceTarget S)) →
        IsContractible
          (Eventual.conePoints p (nerveCocone (indexForgetCocone (sliceTarget S)) ≫ g) y))
    {V : Over (DGAlgebra k)} (hV : leftFibrations V.hom) :
    IsLocalAlong (Over.homMk (pullback.fst wX (RanContractible.resolutionPoints k)) :
      Over.mk (pullback.fst wX (RanContractible.resolutionPoints k) ≫ wX) ⟶ Over.mk wX) V := by
  have hwX : leftFibrations wX :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hW.flip hp
  have := quasicategory_dgAlgebra k
  have := hwX.innerFibration
  have : Quasicategory (Over.mk wX).left := quasicategory_of_innerFibration wX
  refine isLocalAlong_of_isContractible_overSlices _ (fun w => ?_) hV
  have hy : p.app _ (wY.app _ w) =
      g.app (op ⦋0⦌) (nerveEquiv.symm (sliceTarget (wX.app _ w))) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hW.w (op ⦋0⦌)) w).symm.trans
      (congrArg (g.app _) (nerveEquiv.symm_apply_apply _).symm)
  refine isContractible_overSlice_of_cofinal hp hW
    (IsPullback.of_hasPullback wX (RanContractible.resolutionPoints k)).flip w
    (hcof (wX.app _ w)) (nerveCocone (indexForgetCocone (sliceTarget (wX.app _ w))) ≫ g) ?_ ?_
    (hM _ _ hy)
  · rw [← Category.assoc, sliceToIndex_cocone]
    simp only [sliceCocone, Category.assoc]
  · refine (ι₁_nerveCocone_assoc _ _).trans ((SSet.const_comp _ _).trans ?_)
    exact congrArg SSet.const (congrArg (g.app (op ⦋0⦌)) (nerveEquiv.symm_apply_apply _))

omit [Algebra ℚ k] in
/-- Paths in a prestack that takes the subalgebras of finite type of a reduced algebra to a colimit
over the indices of this algebra are weakly contractible. -/
theorem isContractible_conePoints_of_start {Y : Prestack k} (A : CommAlgCat.{u} k) [IsReduced A]
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Y.proj
      ((snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A)) SSet.ι₀))
    {y : Y.points _⦋0⦌} (hy : Y.proj.app _ y = discreteAlgebra A) :
    IsContractible (Eventual.conePoints Y.proj (indexCocone A) y) :=
  isContractible_of_finite_eqvGen_homotopy fun _ _ s => by
    obtain ⟨-, m, -, hm⟩ := exists_eqvGen_homotopy_const_index A Y.property hw hy s
    exact ⟨m, hm⟩

omit [Algebra ℚ k] in
/-- Paths in a prestack locally almost of finite type over the indices of a reduced algebra are
weakly contractible. -/
theorem isContractible_conePoints_of_laft {Y : Prestack k}
    (hY : Prestack.PreservesFilteredColimitsOfTruncated 0 Y) (A : CommAlgCat.{u} k)
    [IsReduced A] {y : Y.points _⦋0⦌} (hy : Y.proj.app _ y = discreteAlgebra A) :
    IsContractible (Eventual.conePoints Y.proj (indexCocone A) y) :=
  isContractible_conePoints_of_start A (isWeakEquivalence_subalgebras_of_laft hY A) hy

/-- **The de Rham prestack is determined on the resolutions**, for a prestack that takes the
subalgebras of finite type of every reduced algebra to a colimit. -/
theorem isLocalAlong_deRham_resolutionPoints_of_start {Y : Prestack k}
    (hw : ∀ (A : CommAlgCat.{u} k) [IsReduced A], HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd Y.proj
        ((snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A)) SSet.ι₀))
    (hcof : ∀ S : (DGAlgebra k) _⦋0⦌, InfinityCat.IsCofinal (sliceToIndex S))
    (V : Over (DGAlgebra k)) (hV : leftFibrations V.hom) :
    IsLocalAlong
      (Over.homMk (pullback.fst (Prestack.dgPoints.algebra (Prestack.deRham Y))
          (RanContractible.resolutionPoints k)) :
        Over.mk (pullback.fst (Prestack.dgPoints.algebra (Prestack.deRham Y))
              (RanContractible.resolutionPoints k) ≫
            Prestack.dgPoints.algebra (Prestack.deRham Y)) ⟶
          Over.mk (Prestack.dgPoints.algebra (Prestack.deRham Y))) V :=
  isLocalAlong_resolutionPoints Y.property (animatedAlgebras.ofAlgebraFunctor k)
    ((Prestack.isPullback_dgPoints (Prestack.deRham Y)).paste_horiz
      (isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k))).flip
    hcof (fun S _ hy => isContractible_conePoints_of_start (sliceTarget S) (hw _) hy) hV

/-- **The de Rham prestack is determined on the resolutions.**  For a prestack locally almost of
finite type, left fibrations over dg algebras are local along the restriction of the dg points of
its de Rham prestack to the resolutions, the indices of the slices being cofinal. -/
theorem isLocalAlong_deRham_resolutionPoints {Y : Prestack k}
    (hY : Prestack.PreservesFilteredColimitsOfTruncated 0 Y)
    (hcof : ∀ S : (DGAlgebra k) _⦋0⦌, InfinityCat.IsCofinal (sliceToIndex S))
    (V : Over (DGAlgebra k)) (hV : leftFibrations V.hom) :
    IsLocalAlong
      (Over.homMk (pullback.fst (Prestack.dgPoints.algebra (Prestack.deRham Y))
          (RanContractible.resolutionPoints k)) :
        Over.mk (pullback.fst (Prestack.dgPoints.algebra (Prestack.deRham Y))
              (RanContractible.resolutionPoints k) ≫
            Prestack.dgPoints.algebra (Prestack.deRham Y)) ⟶
          Over.mk (Prestack.dgPoints.algebra (Prestack.deRham Y))) V :=
  isLocalAlong_deRham_resolutionPoints_of_start
    (fun A _ => isWeakEquivalence_subalgebras_of_laft hY A) hcof V hV

end ReducedPoints
