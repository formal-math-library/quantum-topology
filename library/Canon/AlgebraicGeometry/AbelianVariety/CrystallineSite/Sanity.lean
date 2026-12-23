import Canon.Lemmas.ComplementaryLemmas.Crystalline.AffineLine
import Canon.Lemmas.ComplementaryLemmas.Crystalline.Comparison
import Canon.Lemmas.ComplementaryLemmas.Crystalline.MultiplicativeGroup
import Canon.Lemmas.ComplementaryLemmas.Crystalline.Point

section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Polynomial LaurentPolynomial

namespace ComplementaryLemmas.Crystalline

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

/-- The first crystalline cohomology of a point is zero. That of the affine line, which is not
proper, is not zero. -/
theorem subsingleton_point_and_nontrivial_affineLine :
    Subsingleton (CohomologyOne p (Over.mk (𝟙 (Spec (.of k))))) ∧
      Nontrivial (CohomologyOne p (affine k k[X])) :=
  ⟨subsingleton_cohomologyOne_point p k, nontrivial_cohomologyOne_affineLine p k⟩

/-- The first crystalline cohomology of the multiplicative group `Spec k[t, 1/t]` contains a class
that is not zero, that of `dt / t`, which the Frobenius multiplies by `p`. -/
theorem exists_frobeniusOne_eq_smul :
    ∃ c : CohomologyOne p (affine k k[T;T⁻¹]), c ≠ 0 ∧ frobeniusOne p _ c = p • c :=
  ⟨coordinateClass p k, coordinateClass_ne_zero p k, frobeniusOne_coordinateClass p k⟩

variable {k} in
/-- A scheme has at most one comparison map from crystalline to de Rham cohomology. -/
theorem subsingleton_isComparison (X : Over (Spec (.of k))) :
    Subsingleton {r : CohomologyOne p X → _ // IsComparison p r} :=
  ⟨fun r r' => Subtype.ext (r.2.eq r'.2)⟩

end ComplementaryLemmas.Crystalline

end
