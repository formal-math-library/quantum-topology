import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AtlasFields
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Joint surjectivity on geometric points

In a left fibration over animated algebras a family of points is jointly surjective as soon as
every point over an algebraically closed field receives an edge from one of its members: a prime
gives a point over its residue field, which is pushed to an algebraic closure.

## Main results

* `DerivedGeometry.isJointlySurjective_of_isAlgClosed`: joint surjectivity on geometric points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {P : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k}

/-- **Joint surjectivity on geometric points.**  A family is jointly surjective when every point
over an algebraically closed field receives an edge from one of its members. -/
theorem isJointlySurjective_of_isAlgClosed (hp : leftFibrations p) {ι : Type (u + 1)}
    {a : ι → P _⦋0⦌}
    (h : ∀ (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] (z : P _⦋0⦌),
      p.app _ z = discreteVertex (CommAlgCat.of k K) → ∃ i, Nonempty (Edge (a i) z)) :
    IsJointlySurjective (animatedAlgebras.piZero k) p a := by
  refine isJointlySurjective_of_fields hp fun z hz ↦ ?_
  let := hz.toField
  let K := AlgebraicClosure z.R
  obtain ⟨w, hw, e, -⟩ := exists_edge_discretePoint hp z.pt
    (z.ringIso.hom ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k z.R K))
  obtain ⟨i, hi⟩ := h K w hw
  exact ⟨⟨w, CommAlgCat.of k K, hw⟩, Field.toIsField K, ⟨e⟩, i, hi⟩

end DerivedGeometry
