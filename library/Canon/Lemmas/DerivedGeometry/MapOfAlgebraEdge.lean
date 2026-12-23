import Canon.DerivedGeometry.ClosedSupport
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Maps of spectra from maps of algebras

Every map `e : A → B` of animated algebras is that of a map of spectra `Spec B ⟶ Spec A`, as the
identity point of `Spec B` is initial and `Spec A` is a left fibration.

## Main results

* `DerivedGeometry.Prestack.exists_isMapOfAlgebraEdge`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {A B : (animatedAlgebras k) _⦋0⦌}

/-- The point of an edge lies over its target. -/
theorem Spec.proj_edgePoint_eq (e : SSet.Edge A B) :
    (Spec A).proj.app _ (Spec.edgePoint e) = B :=
  SSet.yonedaEquiv_const B

/-- Every map of animated algebras gives a map of spectra in the other direction. -/
theorem exists_isMapOfAlgebraEdge (e : SSet.Edge A B) :
    ∃ f : Spec B ⟶ Spec A, IsMapOfAlgebraEdge e f := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨f, hf, hfb⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial (Spec A).property
    (Spec B).proj (InfinityCat.HomInitial.isStronglyInitial_identity B) (Spec.edgePoint e)
    ((Spec.proj_edgePoint_eq e).trans (Spec.proj_identityPoint B).symm)
  exact ⟨ObjectProperty.homMk (Over.homMk f hf), hfb⟩

end DerivedGeometry.Prestack
