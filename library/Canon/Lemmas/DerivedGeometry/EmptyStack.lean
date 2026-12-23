import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.DerivedGeometry.ZeroLocus

/-!
# The empty derived stack

The left fibration of the animated algebras with zero components is a derived stack: a finite
product of zero algebras is zero, and so is an algebra with a faithfully flat map to a zero
algebra.  Over a nonzero algebra it has no point.

## Main results

* `DerivedGeometry.isDerivedStack_zeroLocus`: the zero locus is a derived stack.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A finite product of zero algebras is zero, so the zero locus takes finite products to
products. -/
theorem preservesFiniteProductsOfPoints_zeroLocus :
    PreservesFiniteProductsOfPoints (zeroLocus k) := by
  intro n F hF
  refine isLocalAlong_of_mono _ (leftFibrations_zeroLocus k) fun φ => nonempty_hom_zeroLocus ?_
  have hfactor : ∀ i : ULift.{u + 1} (Fin n), Subsingleton ((animatedAlgebras.piZeroChain
      (F.app (op ⦋0⦌) (nerveEquiv.symm (op (WithTerminal.incl.obj (Discrete.mk i) :
        ProductShape.{u} n))))).obj (0 : Fin 1)) := fun i => by
    have h := subsingleton_piZero_of_hom φ (nerveEquiv.symm (op (Discrete.mk i)))
    exact (congrArg (fun t => Subsingleton ((animatedAlgebras.piZeroChain
      (F.app (op ⦋0⦌) t)).obj (0 : Fin 1))) (ComposableArrows.ext₀ rfl)).mp h
  intro v
  obtain ⟨⟨a⟩, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨⟨i⟩⟩ | _ := a
  · exact hfactor i
  obtain ⟨Z, hZ⟩ := exists_subsingleton_piZero k
  have hstar : ∀ i, Nonempty (Edge ((ι₀ ≫ nerveCocone (productShapeCofan.{u} n) ≫ nerveReverse _ ≫
      opFunctor.map F).app (op ⦋0⦌) (nerveEquiv.symm (Discrete.mk i))) (opObjEquiv.symm Z)) :=
    fun i => by
      obtain ⟨g⟩ := (isStronglyFinal_of_subsingleton_piZero (hfactor i)).nonempty_edge Z
      refine ⟨(InfinityCat.opEdge g).ofEq ?_ rfl⟩
      rw [ι₀_nerveCocone_assoc]
      exact congrArg (fun t => opObjEquiv.symm (F.app (op ⦋0⦌) t)) (ComposableArrows.ext₀ rfl)
  obtain ⟨g⟩ := IsColimitCocone.nonempty_edge_of_discrete hF fun i => (hstar i).some
  obtain ⟨g', -⟩ := exists_opEdge_eq g
  exact subsingleton_piZero_of_edge g' hZ

/-- An algebra with a faithfully flat map to a zero algebra is zero, so the zero locus has étale
descent. -/
theorem hasEtaleDescent_zeroLocus : HasEtaleDescent (zeroLocus k) := by
  intro A B f _ hff X hX
  refine isLocalAlong_of_mono _ (leftFibrations_zeroLocus k) fun φ => nonempty_hom_zeroLocus ?_
  refine hX.forall_vertex
    (P := fun C => Subsingleton ((animatedAlgebras.piZeroChain C).obj (0 : Fin 1)))
    (fun e h => subsingleton_piZero_of_edge e h)
    (subsingleton_piZero_of_isFaithfullyFlat f hff) fun a => ?_
  have h := subsingleton_piZero_of_hom φ (nerveEquiv.symm (AsSmall.up.obj a))
  exact (congrArg (fun t => Subsingleton ((animatedAlgebras.piZeroChain
    (X.app (op ⦋0⦌) t)).obj (0 : Fin 1))) (ComposableArrows.ext₀ rfl)).mp h

/-- The zero locus is a derived stack: the empty one. -/
theorem isDerivedStack_zeroLocus : IsDerivedStack (zeroLocus k) :=
  ⟨leftFibrations_zeroLocus k, preservesFiniteProductsOfPoints_zeroLocus,
    hasEtaleDescent_zeroLocus⟩

end DerivedGeometry

end
