import Canon.Lemmas.DerivedGeometry.DGModule.UnitEndomorphisms
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Sheaves on the affine prestack of any animated algebra

Every animated algebra `A` over a ring containing `ℚ` is presented by a semifree dg algebra, whose
modules with their tensor product are the quasi-coherent sheaves on `Spec A`.  The homology of
degree zero of that algebra is `π₀(A)`, so the sheaves determine the monoid of `π₀(A)`.

## Main results

* `DerivedGeometry.exists_trivialFibration_qcohTensor_spec`
* `DerivedGeometry.nonempty_piZero_mulEquiv`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat CommDGAlgCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A map to the nerve of a category takes equivalent vertices to isomorphic objects. -/
def isoOfInvStruct {C : Type*} [Category* C] {X : SSet} (π : X ⟶ nerve C) {x y : X _⦋0⦌}
    {e : Edge x y} (i : e.InvStruct) : nerveEquiv (π.app _ x) ≅ nerveEquiv (π.app _ y) where
  hom := nerve.homEquiv (e.map π)
  inv := nerve.homEquiv (i.map π).inv
  hom_inv_id := (nerve.homEquiv_comp (i.map π).homInvId).trans (nerve.homEquiv_id _)
  inv_hom_id := (nerve.homEquiv_comp (i.map π).invHomId).trans (nerve.homEquiv_id _)

/-- The homology of degree zero of a semifree algebra is `π₀` of its animated algebra. -/
def zeroHomologyIso (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    CommAlgCat.of k (zeroHomology R.1) ≅
      nerveEquiv ((animatedAlgebras.piZero k).app _ ((toAnimated k).app _ (algebraVertex R))) :=
  CommAlgCat.isoMk (zeroHomologyEquiv (m := op ⦋0⦌) (algebraVertex R) 0)

/-- The sheaves on the affine prestack of an animated algebra are the modules over a dg algebra that
presents it. -/
theorem exists_trivialFibration_qcohTensor_spec (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (e : (Prestack.QCohTensor (Prestack.Spec A) : SSet.{u + 1}) ⟶ Mod (algebraVertex R)),
      trivialFibrations e ∧ e ≫ modProj _ = Prestack.qcohProj (Prestack.Spec A) ∧
        Nonempty (CommAlgCat.of k (zeroHomology R.1) ≅
          ((animatedAlgebras.piZero k).app _ A : ComposableArrows (CommAlgCat.{u} k) 0).obj 0) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  let Y := Prestack.Spec A
  have hx : IsStronglyInitial (Prestack.Spec.identityPoint A) :=
    HomInitial.isStronglyInitial_identity A
  -- a dg point over the identity
  obtain ⟨hX, hS, g, h, h'⟩ :=
    Prestack.isEquivalence_dgPoints_fst (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Y
  have hg : IsEquivalence g := ⟨hS, hX, _, h'.symm, h.symm⟩
  have hy := hg.isStronglyInitial_app hx
  generalize g.app (op ⦋0⦌) (Prestack.Spec.identityPoint A) = y at hy
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((Prestack.dgPoints.algebra Y).app _ y)
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩
  -- its algebra is equivalent to `A`
  have hy' : IsStronglyInitial y.1.1 := (Prestack.isEquivalence_dgPoints_fst
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Y).isStronglyInitial_app hy
  obtain ⟨e, ⟨i⟩⟩ := hy'.exists_invStruct hx
  let j := isoOfInvStruct (animatedAlgebras.piZero k) (i.map Y.proj)
  refine ⟨R, ?_⟩
  have hπ : (toAnimated k).app _ (algebraVertex R) = Y.proj.app _ y.1.1 :=
    (congrArg ((toAnimated k).app _) hR).trans y.2.symm
  have hA : Nonempty (CommAlgCat.of k (zeroHomology R.1) ≅
      nerveEquiv ((animatedAlgebras.piZero k).app _ A)) :=
    ⟨zeroHomologyIso R ≪≫ eqToIso (congrArg (fun z => nerveEquiv
      ((animatedAlgebras.piZero k).app (op ⦋0⦌) z)) hπ) ≪≫ j ≪≫ eqToIso (congrArg (fun z =>
        nerveEquiv ((animatedAlgebras.piZero k).app (op ⦋0⦌) z))
          (Prestack.Spec.proj_identityPoint A))⟩
  rw [hR]
  exact ⟨Prestack.evaluation Y y, Prestack.rlp_evaluation_of_isStronglyInitial
    (isCoCartesianFibration_moduleFamilyProj k) Y hy, Prestack.evaluation_proj Y y, hA⟩

/-- If the sheaves on the affine prestack of an animated algebra are the modules over a semifree
algebra, then `π₀` of the first is the homology of degree zero of the second, as a monoid. -/
theorem nonempty_piZero_mulEquiv {A : (animatedAlgebras k) _⦋0⦌}
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {e : (Prestack.QCohTensor (Prestack.Spec A) : SSet.{u + 1}) ⟶ Mod (algebraVertex S)}
    (he : trivialFibrations e) (h : e ≫ modProj _ = Prestack.qcohProj (Prestack.Spec A)) :
    Nonempty (nerveEquiv (C := CommAlgCat.{u} k) ((animatedAlgebras.piZero k).app _ A) ≃*
      zeroHomology S.1) := by
  obtain ⟨R, e', he', h', ⟨i⟩⟩ := exists_trivialFibration_qcohTensor_spec A
  obtain ⟨φ⟩ := nonempty_zeroHomology_mulEquiv he' he h' h
  exact ⟨(CommAlgCat.algEquivOfIso i).symm.toMulEquiv.trans φ⟩

end DerivedGeometry
