import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.DerivedGeometry.SpecRestrictedPoints
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration

/-!
# Affine prestacks over ordinary algebras are discrete

Over ordinary algebras the points of the affine prestack of an ordinary algebra `R` are the maps
out of `R`, so their left fibration maps to a discrete one by a trivial fibration.

## Main results

* `DerivedGeometry.exists_trivialFibration_elements_of_isStronglyInitial`
* `DerivedGeometry.exists_trivialFibration_specPoints_elements`
* `DerivedGeometry.exists_trivialFibration_specPoints_discrete`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A left fibration over ordinary algebras with a strongly initial vertex over `R` maps to the
maps out of `R` by a trivial fibration, which sends that vertex to the identity. -/
theorem exists_trivialFibration_elements_of_isStronglyInitial {P : SSet.{u + 1}}
    {π : P ⟶ nerve (CommAlgCat.{u} k)} (hπ : leftFibrations π) (R : CommAlgCat.{u} k)
    {x : P _⦋0⦌} (hx : IsStronglyInitial x) (hxR : π.app (op ⦋0⦌) x = nerveEquiv.symm R) :
    ∃ e : P ⟶ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).points,
      trivialFibrations e ∧
        e ≫ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).pointsProjection = π ∧
        e.app (op ⦋0⦌) x =
          ComposableArrows.mk₀ ((coyoneda.obj (op R)).elementsMk R (𝟙 R)) := by
  let F : CommAlgCat.{u} k ⥤ Type u := coyoneda.obj (op R)
  let D := ClassicalPrestack.ofFunctor F
  have hD : IsDiscreteLeftFibration D.pointsProjection :=
    ReducedPoints.isDiscreteLeftFibration_ofFunctor F
  have hDl := hD.leftFibrations
  -- the identity, initial among the maps out of `R`
  let c : F.Elements := F.elementsMk R (𝟙 R)
  have hc : Limits.IsInitial c := IsInitial.ofUniqueHom
    (fun z => CategoryOfElements.homMk c z z.2 (by exact Category.id_comp z.2))
    fun z g => CategoryOfElements.ext _ _ _ ((Category.id_comp _).symm.trans g.2)
  obtain ⟨e, he, hev⟩ := hDl.exists_map_of_isStronglyInitial π hx
    (ComposableArrows.mk₀ c) ((ComposableArrows.ext₀ rfl :
      D.pointsProjection.app (op ⦋0⦌) (ComposableArrows.mk₀ c) = nerveEquiv.symm R).trans
        hxR.symm)
  have hE := SSet.leftFibrations.isEquivalence_of_isStronglyInitial hπ hDl e he hx
    ((congrArg IsStronglyInitial hev).mpr (nerve_boundary_extension_of_isInitial hc))
  exact ⟨e, hD.rlp_monomorphisms_of_isEquivalence hDl he hπ hE, he, hev⟩

/-- **The points of an affine prestack over ordinary algebras are the maps out of its algebra.** -/
theorem exists_trivialFibration_specPoints_elements (R : CommAlgCat.{u} k) :
    ∃ e : pullback (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ R))).obj.hom (animatedAlgebras.ofAlgebraFunctor k) ⟶
        (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).points,
      trivialFibrations e ∧
        e ≫ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).pointsProjection =
          pullback.snd _ _ := by
  let j := animatedAlgebras.ofAlgebraFunctor k
  let A := j.app (op ⦋0⦌) (ComposableArrows.mk₀ R)
  let Y := Prestack.Spec A
  let sq := isPullback_fibreProduct Y.proj j
  have hbase : leftFibrations (Prestack.restrictedPoints.base Y j) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq Y.property
  -- the identity point, over `R`
  let x : (Prestack.restrictedPoints Y j : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(Prestack.Spec.identityPoint A, ComposableArrows.mk₀ R),
      Prestack.Spec.proj_identityPoint A⟩
  have hx₀ : (Prestack.restrictedPoints.point Y j).app _ x = Prestack.Spec.identityPoint A := rfl
  have hx₁ : (Prestack.restrictedPoints.base Y j).app _ x = ComposableArrows.mk₀ R := rfl
  have hi := isStronglyInitial_specPoint x hx₀
  obtain ⟨e, hrlp, he, -⟩ :=
    exists_trivialFibration_elements_of_isStronglyInitial hbase R hi hx₁
  have : IsIso sq.isoPullback.inv := sq.isoPullback.isIso_inv
  exact ⟨sq.isoPullback.inv ≫ e,
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp.comp_mem _ _
      (fun _ _ _ _ => inferInstance) hrlp,
    (Category.assoc _ _ _).trans
      ((congrArg (sq.isoPullback.inv ≫ ·) he).trans sq.isoPullback_inv_snd)⟩

/-- **The points of an affine prestack over ordinary algebras are discrete.** -/
theorem exists_trivialFibration_specPoints_discrete (R : CommAlgCat.{u} k) :
    ∃ (D : SSet.{u + 1}) (dD : D ⟶ nerve (CommAlgCat.{u} k))
      (e : pullback (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ R))).obj.hom (animatedAlgebras.ofAlgebraFunctor k) ⟶ D),
      IsDiscreteLeftFibration dD ∧ trivialFibrations e ∧ e ≫ dD = pullback.snd _ _ :=
  let ⟨e, he, hed⟩ := exists_trivialFibration_specPoints_elements R
  ⟨_, _, e, ReducedPoints.isDiscreteLeftFibration_ofFunctor _, he, hed⟩

end DerivedGeometry
