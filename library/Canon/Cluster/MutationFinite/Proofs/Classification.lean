import Canon.Cluster.MutationFinite.Statements
import Canon.Lemmas.Cluster.MutationFinite.BlockSurface
import Canon.Lemmas.Cluster.MutationFinite.ExceptionalExtension
import Canon.Lemmas.Cluster.MutationFinite.ExceptionalOrientation
import Canon.Lemmas.Cluster.MutationFinite.Extension.Decomposable

/-!
# The classification of mutation-finite quivers: proof

A connected matrix of finite class has all entries of its class bounded by two.  Unless its class
contains `E₆` or `X₆` it then has a block decomposition and is the matrix of a triangulated
surface; otherwise it is mutation-equivalent to an exceptional quiver.  The orientations of one
exceptional type are mutation-equivalent to its representative.
-/

namespace Cluster

/-- The classification of connected mutation-finite quivers with at least three vertices.

Route: Theorem 2.6 of Felikson, Shapiro and Tumarkin is `Cluster.IsMutationFinite.boundedTwo`;
Corollary 5.13, with Theorems 5.2 and 5.11 beneath it, is
`Cluster.Quiv.decomposable_of_boundedTwo`; Theorem 6.1, with Lemmas 6.2 and 6.4 and Corollary 6.3,
is `Cluster.Quiv.exists_isExceptionalQuiver_of_contains`; that connected block-decomposable
quivers come from triangulated surfaces (Fomin, Shapiro and Thurston, Theorem 13.3) is
`Cluster.Quiv.Decomposable.isSurfaceMatrix`; that the orientations of one exceptional type are
mutation-equivalent is `Cluster.Quiv.sameExchangeType_of_isExceptionalQuiver`.

Departures: Corollary 5.13 is reached by an induction on the number of vertices whose cases are
checked by the kernel, without the bound of Theorem 5.2 on minimal non-decomposable quivers; the
extensions of the exceptional quivers by one vertex are checked by the kernel in place of the
computer programs of the paper. The list of the classes with three vertices (Derksen and Owen,
Theorem 7), from which those programs start, is not needed; nor is that `E₆` and `X₆` are not
block-decomposable (their Propositions 4 and 6), since the two cases need not exclude each other. -/
theorem isSurfaceMatrix_or_exists_isExceptionalQuiver_proved {V : Type*} [Fintype V]
    [DecidableEq V] (Q : Matrix V V ℤ) (hQ : Q.transpose = -Q) (hc : IsConnectedQuiver Q)
    (h3 : 3 ≤ Fintype.card V) (hf : IsMutationFinite Q) :
    (IsSurfaceMatrix Q ∨ ∃ (t : ExceptionalType) (Q' : Matrix V V ℤ),
      IsExceptionalQuiver t Q' ∧ SameExchangeType Q Q') ∧
    ∀ (n : ℕ) (t : ExceptionalType) (B B' : Matrix (Fin n) (Fin n) ℤ),
      IsExceptionalQuiver t B → IsExceptionalQuiver t B' → SameExchangeType B B' := by
  refine ⟨?_, fun _ _ _ _ hB hB' => Quiv.sameExchangeType_of_isExceptionalQuiver hB hB'⟩
  have hs : Quiv.Skew Q := fun i j => congrFun (congrFun hQ i) j
  have hb : Quiv.BoundedTwo Q := hf.boundedTwo hs hc h3
  by_cases h : Quiv.Contains Q (Quiv.rep .E₆) ∨ Quiv.Contains Q (Quiv.rep .X₆)
  · right
    rcases h with h | h <;> exact Quiv.exists_isExceptionalQuiver_of_contains hs hc hb _ h
  · rw [not_or] at h
    exact Or.inl ((Quiv.decomposable_of_boundedTwo hs hb h.1 h.2).isSurfaceMatrix hc h3)

end Cluster
