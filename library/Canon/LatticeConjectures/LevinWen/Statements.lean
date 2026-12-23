/-
Error correction by the ground states of the Levin–Wen model of a pointed category: statement.
-/
import Canon.FusionTheory.LevinWen.HilbertSpace
import Canon.CombinatorialMap.Disc
import Canon.LatticeConjectures.Pointed
import Canon.Quantum.GroundSpace
import Canon.Quantum.SiteOperator
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The Levin–Wen model of a pointed category corrects local errors: statement

* `LatticeConjectures.levinWen_groundSpace_errorCorrecting_of_isPointed`: the conjecture on the
  Levin–Wen model for pointed input.
-/

namespace LatticeConjectures

universe u

/-- **Pointed Levin–Wen ground states correct local errors.** Let `T` be a pointed fusion theory
(a unitary fusion category in coordinates, all simple objects invertible) and `Γ` a trivalent cell
decomposition of a closed oriented surface, given as a combinatorial map with a branching `b`.
Let `P` be the orthogonal projection onto the ground space of the Levin–Wen Hamiltonian of `T` on
`Γ`, in the Hilbert space with one tensor factor for each edge and each vertex. Let `A` be a set
of edges and vertices such that the closed faces that meet `A` lie in a disc. Then every operator
`O` that acts only on the tensor factors in `A` satisfies `P O P = c P` for some scalar `c`.

Catalogue: qt-thm-w-step-levin-wen-codes-for-pointed-input
Convention: the Hamiltonian is written with respect to an orientation of the edges, here a branching b (no vertex is a source or a sink); every trivalent map has one, and the claim is made for each. An edge has its end points: a closed face meets A when it contains a vertex of A or an end point of an edge of A. -/
theorem levinWen_groundSpace_errorCorrecting_of_isPointed {M D : Type u} [Fintype M]
    [DecidableEq M] (T : FusionTheory M) (hT : IsPointed T) {V E F : Type*} [Fintype D]
    [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F]
    [DecidableEq F] (Γ : CombinatorialMapB D V E F) (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) (A : Set (E ⊕ V))
    (hA : Γ.LiesInDisc
      {p | ∃ d d', Γ.face d = p ∧ Γ.vert d' = Γ.vert d ∧
        (Sum.inl (Γ.edge d') ∈ A ∨ Sum.inr (Γ.vert d) ∈ A)})
    (O : T.LevinWenSpace Γ →L[ℂ] T.LevinWenSpace Γ)
    (hO : Quantum.support O ⊆ A) :
    ∃ c : ℂ, (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection ∘L O ∘L
        (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection =
      c • (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection :=
  sorry

end LatticeConjectures
