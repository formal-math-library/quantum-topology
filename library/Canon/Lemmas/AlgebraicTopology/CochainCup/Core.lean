import Canon.Lemmas.AlgebraicTopology.CochainCup.Basic

/-!
# Lemmas on cochains of a simplicial set and on singular cochains

For cochains on any simplicial set: the alternating sum of the pull-backs along the faces squares
to zero, and the cup product of cochains satisfies the Leibniz rule.  For the singular cochains of
a space: the coboundary squares to zero, the cup product of two cocycles is a cocycle, and it is a
coboundary as soon as one of the two factors is a coboundary.  These are the facts that make the
cup product descend to singular cohomology.
-/

universe u v v' v'' w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

section Singular

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- In positive degree the singular coboundaries are the coboundaries of the cochains one degree
lower. -/
theorem mem_singularCoboundaries_succ {n : ℕ}
    {φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ → A} :
    φ ∈ singularCoboundariesB R X A (n + 1) ↔ ∃ χ, singularCoboundary R X A n χ = φ :=
  Iff.rfl

end Singular

end AlgebraicTopology
