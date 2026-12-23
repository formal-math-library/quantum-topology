import Canon.AlgebraicGeometry.Variety.AffineAlgebraicSet
import Mathlib.RingTheory.Jacobson.Ring

universe u v

namespace MaximalSpectrum

/-- The character `χ_m : A → k` of a closed point `m ∈ Specm A`: the quotient map `A → A ⧸ m`
followed by the inverse of the bijection `k → A ⧸ m` (Zariski's lemma; `k` is algebraically
closed and `A` of finite type). Its kernel is `m`, and it is the only `k`-algebra homomorphism
`A → k` with that kernel.
In the source this is the character attached to the maximal ideal of a closed point of `X`.
Here `A` is the source's `O[X]`, `m_x` is `m.asIdeal`, and the source's `m_x ⊂ ℂ[X]` is read
as `O[X]`. The field `ℂ` is widened to any algebraically closed `k`, and a reduced finitely
generated algebra to any finite-type commutative `k`-algebra; `k` and `A` may lie in any
universes, so that `A` may be the coordinate ring `CoordinateRing k X : Type (max u v)` of an
embedded set.
See more: korinman-stated-skein-survey, Notations 4.3 (p. 22).
Catalogue: qt-not-regular-functions-o-x-and-the-closed-point-maximal-ideal-cha. -/
noncomputable def character (k : Type u) {A : Type v} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : MaximalSpectrum A) : A →ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m.asIdeal)) (by
    have := m.isMaximal
    let := Ideal.Quotient.field m.asIdeal
    have : Module.Finite k (A ⧸ m.asIdeal) := finite_of_finite_type_of_isJacobsonRing k _
    have : Algebra.IsIntegral k (A ⧸ m.asIdeal) := Algebra.IsIntegral.of_finite k _
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral)).symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ k m.asIdeal)

end MaximalSpectrum
