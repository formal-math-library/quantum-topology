import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.DerivedGeometry.CorepresentedPoints
import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.InfinityCat.UniversalMapUnique

/-!
# The stack of an affine scheme is the affine prestack

The identity is an initial point of the spectrum of an algebra `R`, so if the affine prestack of
`R` is a derived stack it is the stack of that scheme, the identity going to the identity.

## Main results

* `DerivedGeometry.isInitialSpecPoint`: the identity is the initial point.
* `DerivedGeometry.exists_isEquivalence_spec`: the equivalence.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The identity of `Spec R`, as an element of its points. -/
abbrev specPoint (R : CommAlgCat.{u} k) :
    ((Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op R))).Elements :=
  Functor.elementsMk _ R (𝟙 ((algSpec (CommRingCat.of k)).obj (op R)))

/-- The identity is the initial point of the spectrum of an algebra. -/
def isInitialSpecPoint (R : CommAlgCat.{u} k) : IsInitial (specPoint R) :=
  IsInitial.ofUniqueHom
    (fun x => CategoryOfElements.homMk (specPoint R) x
      (algSpec.fullyFaithful.preimage x.2).unop
      ((Category.comp_id _).trans (algSpec.fullyFaithful.map_preimage x.2)))
    fun x f => CategoryOfElements.ext _ _ _ (Quiver.Hom.op_inj (algSpec.fullyFaithful.map_injective
      (((Category.comp_id _).symm.trans f.2).trans
        (algSpec.fullyFaithful.map_preimage x.2).symm)))

/-- **A universal map from the points of `Spec R` to a derived stack identifies it with the affine
prestack of `R`**, if that is a derived stack. -/
theorem exists_isEquivalence_spec (R : CommAlgCat.{u} k)
    (hS : IsDerivedStack (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌))).obj)
    {W : Prestack k}
    (η : (schemeOrdinaryPoints k).obj ((algSpec (CommRingCat.of k)).obj (op R)) ⟶ W.obj)
    (hη : IsUniversalMapTo IsDerivedStack η) :
    ∃ θ : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app _
        (ComposableArrows.mk₀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)) ⟶ W,
      InfinityCat.IsEquivalence θ.hom.left ∧
        θ.hom.left.app _ (Prestack.Spec.identityPoint _) =
          η.left.app (op ⦋0⦌) (specOrdinaryPoint R) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨ηs, hηs, hu⟩ := ClassicalPrestack.exists_isUniversalMapTo_spec
    (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op R))))
    (a := specPoint R) (isInitialSpecPoint R) IsDerivedStack hS
  let S := Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌))
  let A := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
    (ComposableArrows.mk₀ R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)
  let b : Δ[0] ⟶ W.obj.left := SSet.const (η.left.app (op ⦋0⦌) (specOrdinaryPoint R))
  have hid : SSet.leftAnodyne
      (SSet.const (Prestack.Spec.identityPoint A) : Δ[0] ⟶ S.obj.left) := by
    have h := (InfinityCat.HomInitial.isStronglyInitial_identity A).leftAnodyne
    rw [SSet.yonedaEquiv_symm_zero] at h
    exact h
  have hA : ((schemeOrdinaryPoints k).obj ((algSpec (CommRingCat.of k)).obj (op R))).hom.app
      (op ⦋0⦌) (specOrdinaryPoint R) = A :=
    congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have := hid _ W.property
  have sq : CommSq b (SSet.const (Prestack.Spec.identityPoint A) : Δ[0] ⟶ S.obj.left)
      W.obj.hom S.obj.hom := ⟨by
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine congrArg SSet.const (Eq.trans ?_ (Prestack.Spec.proj_identityPoint A).symm)
    rw [← NatTrans.comp_app_apply, Over.w η]
    exact hA⟩
  let θ : S.obj ⟶ W.obj := Over.homMk sq.lift sq.fac_right
  have hθ : θ.left.app (op ⦋0⦌) (Prestack.Spec.identityPoint A) =
      η.left.app (op ⦋0⦌) (specOrdinaryPoint R) := by
    have h := congrArg (fun g : Δ[0] ⟶ W.obj.left =>
      g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) sq.fac_left
    exact (congrArg _ (InitialVertex.const_app_zero _ _).symm).trans
      (h.trans (InitialVertex.const_app_zero _ _))
  refine ⟨ObjectProperty.homMk θ, ?_, hθ⟩
  obtain ⟨e, he, he'⟩ := hu.exists_isEquivalenceOver hη
  let v : Δ[0] ⟶ ((schemeOrdinaryPoints k).obj ((algSpec (CommRingCat.of k)).obj (op R))).left :=
    SSet.const (specOrdinaryPoint R)
  let i : Over.mk (v ≫ ((schemeOrdinaryPoints k).obj
      ((algSpec (CommRingCat.of k)).obj (op R))).hom) ⟶
      (schemeOrdinaryPoints k).obj ((algSpec (CommRingCat.of k)).obj (op R)) := Over.homMk v rfl
  have hW := W.property
  have hco := hW.isCoCartesianFibration
  have := hW.innerFibration
  have := S.property.innerFibration
  have hagree : AreNaturallyEquivalentOver W.obj.hom (ηs ≫ θ).left η.left := by
    refine (isLocalAlong_of_leftAnodyne i (leftAnodyne_const_of_isInitial (isInitialSpecPoint R))
      hW).areNaturallyEquivalentOver hW (T' := (schemeOrdinaryPoints k).obj _)
        (f := ηs ≫ θ) (f' := η) ?_
    have e₀ : (i ≫ ηs ≫ θ).left = (i ≫ η).left := by
      change v ≫ ηs.left ≫ θ.left = v ≫ η.left
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
      refine congrArg SSet.const (Eq.trans ?_ hθ)
      exact congrArg (θ.left.app (op ⦋0⦌)) hηs
    rw [e₀]
    exact CatTransfer.areNaturallyEquivalentOver_rfl _
  have hθe : AreNaturallyEquivalentOver W.obj.hom θ.left e.left :=
    hu.areNaturallyEquivalentOver hW hη.2.1
      (CatTransfer.areNaturallyEquivalentOver_trans hco hagree
        (CatTransfer.areNaturallyEquivalentOver_symm hco he'))
  have : Quasicategory S.obj.left := quasicategory_of_innerFibration S.obj.hom
  have : Quasicategory W.obj.left := quasicategory_of_innerFibration W.obj.hom
  exact (IsEquivalenceOver.isEquivalence (X := S.obj.left) (Y := W.obj.left)
    he).of_areNaturallyEquivalent hθe.areNaturallyEquivalent.symm

end DerivedGeometry

end
