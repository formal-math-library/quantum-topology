import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionLocality
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.SliceCofinal
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.UniversalTransport
import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible

/-!
# De Rham prestacks of powers are classical and locally of finite type

Over a field of characteristic zero, let `F` be a functor of sets on commutative algebras whose
values come from subalgebras of finite type, injectively when the algebra is reduced.  The
prestack of the values of `F` at the reduced quotients of `π₀` is then the left Kan extension of
its restriction to the commutative algebras of finite type.  The powers of a separated scheme
locally of finite type are such functors.

## Main results

* `DerivedGeometry.isUniversalMapTo_restrictedPoints_deRhamOfFunctor`: the general statement.
* `DerivedGeometry.isUniversalMapTo_restrictedPoints_deRhamPowers`: powers of a scheme.
-/

universe u

open CategoryTheory Simplicial Limits AlgebraicGeometry InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- The values of a functor at the reduced quotients of `π₀` form the left Kan extension of their
restriction to the commutative algebras of finite type, if they come from subalgebras of finite
type, injectively for reduced algebras. -/
theorem isUniversalMapTo_restrictedPoints_deRhamOfFunctor (F : CommAlgCat.{u} k ⥤ Type u)
    (hsurj : ∀ (A : CommAlgCat.{u} k) (t : F.obj A), ∃ (S : ReducedPoints.FGSubalgebra A)
      (s : F.obj ((ReducedPoints.diagram A).obj S)), F.map ((ReducedPoints.cocone A).ι.app S) s = t)
    (hinj : ∀ (A : CommAlgCat.{u} k) [IsReduced A] (S : ReducedPoints.FGSubalgebra A),
      Function.Injective (F.map ((ReducedPoints.cocone A).ι.app S))) :
    let i := nerveMap (ObjectProperty.ι fun B : CommAlgCat.{u} k => Algebra.FiniteType k B) ≫
      animatedAlgebras.ofAlgebraFunctor k
    SSet.IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (Prestack.restrictedPoints.point (deRhamOfFunctor.obj F) i)
          (Prestack.restrictedPoints.point_proj (deRhamOfFunctor.obj F) i) :
        Over.mk (Prestack.restrictedPoints.base (deRhamOfFunctor.obj F) i ≫ i) ⟶
          Over.mk (deRhamOfFunctor.obj F).proj) := by
  refine Prestack.isUniversalMapTo_restrictedPoints_of_dgPoints (isEquivalence_toAnimated k) _
    fun _ hV => ?_
  let N := ClassicalPrestack.ofFunctor F
  have hW := ((Prestack.isPullback_dgPoints N.deRham).paste_horiz
    (isPullback_fibreProduct N.pointsProjection (animatedAlgebras.reducedPiZero k))).flip
  exact ReducedPoints.isLocalAlong_resolutionPoints N.leftFibrations_pointsProjection (𝟙 _)
    (by rw [Category.comp_id]; exact hW) ReducedPoints.isCofinal_sliceToIndex
    (fun S y hy ↦ by
      rw [Category.comp_id]
      exact ReducedPoints.isContractible_conePoints_of_descends _ _ (hsurj _) (hinj _) hy) hV

/-- **De Rham prestacks of powers are classical and locally of finite type.**  For a separated
scheme `X` locally of finite type over a field of characteristic zero, each `(X^I)_dR` is the left
Kan extension of its restriction to the commutative algebras of finite type. -/
theorem isUniversalMapTo_restrictedPoints_deRhamPowers (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] (I : Prestack.RanIndex.{u}) :
    let Y := (Prestack.deRhamPowers X).obj I
    let i := nerveMap (ObjectProperty.ι fun B : CommAlgCat.{u} k => Algebra.FiniteType k B) ≫
      animatedAlgebras.ofAlgebraFunctor k
    SSet.IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (Prestack.restrictedPoints.point Y i) (Prestack.restrictedPoints.point_proj Y i) :
        Over.mk (Prestack.restrictedPoints.base Y i ≫ i) ⟶ Over.mk Y.proj) := by
  refine isUniversalMapTo_restrictedPoints_deRhamOfFunctor _ (fun A t => ?_) fun A _ S s s' e =>
    funext fun a => ReducedPoints.injective_algebraPoints_map X A S (congrFun e a)
  choose S s hs using fun a => ReducedPoints.exists_algebraPoints_descends X A (t a)
  obtain ⟨S', hS'⟩ := Finite.exists_le S
  refine ⟨S', fun a => (Prestack.algebraPoints X).map
    ((ReducedPoints.diagram A).map (homOfLE (hS' a))) (s a), funext fun a => ?_⟩
  change (Prestack.algebraPoints X).map ((ReducedPoints.cocone A).ι.app S')
    ((Prestack.algebraPoints X).map ((ReducedPoints.diagram A).map (homOfLE (hS' a))) (s a)) = t a
  rw [← Functor.map_comp_apply, (ReducedPoints.cocone A).w]
  exact hs a

end DerivedGeometry
