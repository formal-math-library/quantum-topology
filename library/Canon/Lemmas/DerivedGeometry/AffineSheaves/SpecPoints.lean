import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# Evaluation on affine prestacks at a dg point over an initial point

When dg algebras model animated algebras, every affine prestack has a dg point lying over an
initial point, and evaluation of sheaves at such a dg point is a symmetric monoidal equivalence
with the modules over its algebra (Gaitsgory and Rozenblyum, *A study in derived algebraic
geometry*, I.3.1.1).

## Main results

* `DerivedGeometry.Prestack.exists_dgPoint_isStronglyInitial`
* `DerivedGeometry.Prestack.spec_evaluation`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hT : IsEquivalence (toAnimated k))

include hT

/-- An affine prestack has a dg point over an initial point. -/
theorem exists_dgPoint_isStronglyInitial (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) :
    ∃ y : (dgPoints (Spec A) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y.1.1 := by
  obtain ⟨-, hX, G, -, H, h₀, h₁, hH⟩ := isEquivalence_dgPoints_fst hT (Spec A)
  have := animatedAlgebras.quasicategory k
  have hid : IsStronglyInitial (Spec.identityPoint A) :=
    HomInitial.isStronglyInitial_identity A
  refine ⟨G.app _ (Spec.identityPoint A), ?_⟩
  obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hH (Spec.identityPoint A))
  have hx := (δ_zero_component H (Spec.identityPoint A)).trans
    (congrArg (fun f : (Spec A).points ⟶ (Spec A).points => f.app _ (Spec.identityPoint A)) h₁)
  have hy := (δ_one_component H (Spec.identityPoint A)).trans
    (congrArg (fun f : (Spec A).points ⟶ (Spec A).points => f.app _ (Spec.identityPoint A)) h₀)
  exact (congrArg IsStronglyInitial hy).mp
    (IsStronglyInitial.of_invStruct ((congrArg IsStronglyInitial hx).mpr hid)
      (Edge.InvStruct.invStructInv I))

/-- Evaluation of sheaves on an affine prestack at a dg point over an initial point is a
symmetric monoidal equivalence with the modules. -/
theorem spec_evaluation [Algebra ℚ k] (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (A : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints (Spec A) : SSet.{u + 1}) _⦋0⦌) (hy : IsStronglyInitial y.1.1) :
    IsSymMonFunctor (qcohProj (Spec A)) (modProj _) (evaluation (Spec A) y) ∧
      IsEquivalence (evaluation (Spec A) y) :=
  have := quasicategory_dgAlgebra k
  ⟨isSymMonFunctor_evaluation hq (Spec A) y,
    isEquivalence_evaluation_of_isStronglyInitial hq.1 (Spec A)
      ((isEquivalence_dgPoints_fst hT (Spec A)).isStronglyInitial_of_app hy)⟩

end DerivedGeometry.Prestack
