/-
The exponentiated Chern–Simons action of a three-manifold is a unit vector of the boundary line.
-/
import Canon.ChernSimons.Classical.Action
import Canon.Manifold.OrientedBoundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The exponentiated Chern–Simons action: statements
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- Let `λ` be a class in the fourth integral cohomology of the classifying space `BG`, the base of
a universal bundle `ξ : EG → BG`. Universal data of the level `λ` exist: a universal connection
whose base maps to `BG` by a classifying map, and a cochain refinement of the image of `λ`. For
any of them the numbers `exp (2πi h(F̄_* x))` of a connection on a compact oriented three-manifold
form one unit vector of the line of the boundary; for a closed manifold it is the number
`exp (2πi CS)` of a value in `ℝ/ℤ` that does not depend on the choices.

Catalogue: qt-thm-w-exponentiated-chernsimons-action-of-a-3-manifold
First proved or stated (we believe): Ramadas–Singer–Weitsman (1989), Some comments on Chern–Simons gauge theory [SU(2) gauge cocycle]; Freed (1995), Classical Chern–Simons theory, Part 1 [connected simply connected groups]; Gomi (2001), The formulation of the Chern–Simons action for general compact Lie groups using Deligne cohomology [compact groups, over maps to BG]. -/
theorem chernSimons_exponentiatedAction (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) :
    Nonempty (UniversalData I G ξ lam) ∧ ∀ (D : UniversalData I G ξ lam)
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (o : Manifold.Orientation (𝓡∂ 3) X)
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    (oY : Manifold.Orientation (𝓡 2) Y)
    (j : Y → X) (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j) (hbd : oY.IsBoundary j o)
    {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    (IP : ModelWithCorners ℝ EP HP) (P : PrincipalBundle.{0} G X) [ChartedSpace HP P.E]
    [IsManifold IP ∞ P.E] (hP : P.IsSmooth (𝓡∂ 3) I IP)
    (A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
    (hA : P.IsConnection I IP hP A)
    {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    (IQ : ModelWithCorners ℝ EQ HQ) (Q : PrincipalBundle.{0} G Y) [ChartedSpace HQ Q.E]
    [IsManifold IQ ∞ Q.E] (hQ : Q.IsSmooth (𝓡 2) I IQ)
    (A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G)
    (hA' : Q.IsConnection I IQ hQ A')
    (ψ : Q.E → P.E) (hψ : ψ ∈ PrincipalBundle.connectionMaps A A')
    (hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)),
    (PrincipalBundle.connectionMaps D.connection A).Nonempty ∧
    (∃! s : D.line oY A', D.IsExponentiatedAction o hj ψ A hbd hψ hψj s) ∧
    (∀ s : D.line oY A', D.IsExponentiatedAction o hj ψ A hbd hψ hψj s →
      ∀ F' y', ‖s.1 F' y'‖ = 1) ∧
    (IsEmpty Y → ∃ CS : AddCircle (1 : ℝ), D.IsClosedActionValue o A CS ∧
      ∀ s : D.line oY A', D.IsExponentiatedAction o hj ψ A hbd hψ hψj s →
        ∀ F' y', s.1 F' y' = (AddCircle.toCircle CS : ℂ)) :=
  sorry

end ChernSimons
