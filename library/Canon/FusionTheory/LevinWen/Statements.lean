import Canon.FusionTheory.LevinWen.HilbertSpace
import Canon.CombinatorialMap.Disc
import Canon.Quantum.GroundSpace
import Canon.Quantum.SiteOperator
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The ground states of the Levin–Wen model form an error-correcting code: statement
-/

namespace FusionTheory

universe u

/-- Conjecture 4.3 of Rowell and Wang. Let `T` be a fusion theory (a unitary fusion category in
coordinates) and `Γ` a trivalent cell decomposition of a closed oriented surface, given as a
combinatorial map with a branching `b`. Let `P` be the orthogonal projection onto the ground
space of the Levin–Wen Hamiltonian of `T` on `Γ`, in the Hilbert space with one tensor factor
for each edge and each vertex of `Γ`. Let `A` be a set of edges and vertices such that the closed
faces of `Γ` that meet `A` (the faces with a corner at a vertex of `A` or at an end point of an
edge of `A`) lie in a disc. Then every operator `O` with support in `A`, that is, every operator
that acts only on the tensor factors in `A`, satisfies `P O P = c P` for some scalar `c`.

Catalogue: qt-prop-ground-states-of-the-levin-wen-model-form-error-correcting-c
Convention: the Hamiltonian is written with respect to an orientation of the edges, here a branching b (no vertex is a source or a sink); every trivalent map has one, and the claim is made for each. An edge has its end points: a closed face meets A when it contains a vertex of A or an end point of an edge of A.
First proved or stated (we believe): Rowell, Wang (2018), Mathematics of topological quantum computing [conjecture]; Qiu, Wang (2020), Ground subspaces of topological phases of matter as error correcting codes [proof for a reformulated model]. -/
theorem levinWen_groundSpace_errorCorrecting {M D : Type u} [Fintype M] [DecidableEq M]
    (T : FusionTheory M) {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    (Γ : CombinatorialMapB D V E F) (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir})
    (A : Set (E ⊕ V))
    (hA : Γ.LiesInDisc
      {p | ∃ d d', Γ.face d = p ∧ Γ.vert d' = Γ.vert d ∧
        (Sum.inl (Γ.edge d') ∈ A ∨ Sum.inr (Γ.vert d) ∈ A)})
    (O : T.LevinWenSpace Γ →L[ℂ] T.LevinWenSpace Γ)
    (hO : Quantum.support O ⊆ A) :
    ∃ c : ℂ, (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection ∘L O ∘L
        (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection =
      c • (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection :=
  sorry

end FusionTheory
