/-
The series of configuration space integrals in the algebra of trivalent graphs.
-/
import Canon.Jacobi.ConfigurationIntegral
import Canon.Jacobi.KnotIntegral
import Canon.Jacobi.Truncation

/-!
# The series of configuration space integrals

The sum `Σ_Γ I(Γ)/|Aut Γ| [Γ]` over the isomorphism classes of trivalent graphs with `2d`
vertices and no loop is also the sum over all graphs on the vertices `Fin (2d)` with named slots,
each divided by the number `(2d)! 6^(2d)` of namings: the namings of `Γ` are permuted
transitively by the permutations of vertices and of slots at each vertex, with stabiliser
`Aut Γ`, and the product `I(Γ)[Γ]` does not depend on the naming.

## Main definitions

* `Jacobi.Diagram.HasNoLoop`: no edge joins a vertex to itself.
* `Jacobi.Diagram.namingCount d`: the number of namings of `2d` vertices and of the slots at
  each.
* `Jacobi.Space.IsConfigurationSeries o η Z`: `Z` is the series `Σ_Γ I(Γ; η)/|Aut Γ| [Γ]`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Jacobi

/-- The uni-trivalent graph has **no loop**: no edge joins a vertex to itself, that is, it is
`Jacobi.Diagram.IsLoopFree`.  Edges may be multiple; legs are vertices of their own.

See more: standard textbooks -/
def Diagram.HasNoLoop {V L : Type*} (D : Diagram V L) : Prop :=
  D.IsLoopFree

/-- The number `(2d)! 6^(2d)` of the bijections of `2d` named vertices, each with a bijection of
its three slots with `Fin 3`. -/
def Diagram.namingCount (d : ℕ) : ℕ :=
  (2 * d).factorial * 6 ^ (2 * d)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The series `Z` of trivalent graphs is `Σ_Γ I(Γ; η)/|Aut Γ| [Γ]`, the sum over the isomorphism
classes of trivalent graphs without loops, connected or not, the empty graph included, of their
configuration space integrals for the form `η`: in each degree `d` every graph without loops on
`2d` vertices has an integral, and the term of degree `d` of `Z` is the sum over these graphs
with named vertices and slots of integral times class, divided by the number `(2d)! 6^(2d)` of
namings.

See more: ohtsuki-problems-invariants p.60
Convention: η is a propagator for some point at infinity and framing, as each integral asks, read only at distinct points: a form on C₂(M) is given by its restriction to the interior, any values on the diagonal. Automorphisms ignore vertex orientations: the theta graph has twelve. -/
def Space.IsConfigurationSeries [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (Z : Space.Completed ℝ) : Prop :=
  ∀ d : ℕ, ∃ I : Diagram (Fin (2 * d)) Empty → ℝ,
    (∀ D : Diagram (Fin (2 * d)) Empty, D.HasNoLoop → D.IsConfigurationIntegral o η (I D)) ∧
    GradedCompletion.component (Space.degreePart ℝ) d Z =
      (Diagram.namingCount d : ℝ)⁻¹ •
        ∑ᶠ D ∈ {D : Diagram (Fin (2 * d)) Empty | D.HasNoLoop}, I D • Space.of ℝ (2 * d) D

end Jacobi
