import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration

/-!
# Edges between discrete animated algebras

A map of algebras gives an edge between their discrete animated algebras, which is not degenerate
unless the map is the identity.

## Main definitions and results

* `DerivedGeometry.discreteEdge φ`, with `DerivedGeometry.discreteEdge_ne_id`.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The edge of a map of algebras between their discrete animated algebras. -/
abbrev discreteEdge {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :=
  (nerve.edgeMk φ).map (animatedAlgebras.ofAlgebraFunctor k)

/-- It is degenerate only for the identity. -/
theorem discreteEdge_ne_id {R : CommAlgCat.{u} k} {φ : R ⟶ R} (h : φ ≠ 𝟙 R) :
    (discreteEdge φ).edge ≠ (SSet.Edge.id ((animatedAlgebras.ofAlgebraFunctor k).app _
      (nerveEquiv.symm R))).edge := fun he => by
  have h' : (nerveMap (discretePiZero k)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      (nerveMap (discretePiZero k)).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 R)) := by
    rw [← ofAlgebraFunctor_piZero_eq]
    refine congrArg (fun z => (animatedAlgebras.piZero k).app (op ⦋1⦌) z) (he.trans ?_)
    refine (congrArg SSet.Edge.edge ((congrArg (SSet.Edge.map · _) (nerve.edgeMk_id R)).trans
      (SSet.Edge.map_id _ _))).symm
  refine h ?_
  have : (discretePiZero k).Faithful := Functor.Faithful.of_iso (discretePiZeroIso k).symm
  refine (discretePiZero k).map_injective (InfinityCat.mk₁_injective ?_)
  refine Eq.trans ?_ (h'.trans ?_)
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end DerivedGeometry

end
