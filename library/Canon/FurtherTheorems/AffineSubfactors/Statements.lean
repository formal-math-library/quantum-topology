/-
The number of subfactors of index four with a given principal graph: statement.
-/
import Canon.PlanarAlgebra.Shaded.PrincipalGraph
import Canon.PrincipalGraph.Dynkin
import Canon.Subfactor.Conjugacy
import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.HyperfiniteSubfactor

/-!
# Subfactors of index four: how many have each extended Dynkin diagram

* `FurtherTheorems.AffineSubfactors.exists_realizations_index_four`: the number of hyperfinite
  subfactors of index four, and of subfactor planar algebras with loop parameter two, for each
  extended or infinite Dynkin diagram.
-/

open PointedGraph ShadedPlanar Subfactor

universe u v w

namespace FurtherTheorems.AffineSubfactors

/-- **Realisations of the extended Dynkin diagrams in index four.**  Let `Γ` and `c` be a pointed
graph and a number of the following table.

* The cycle with `2 n + 1` vertices, `n ≥ 1`: `c = 0`.
* The cycle with `2 n` vertices, `n ≥ 1`, for `n = 1` the double edge: `c = n`.
* The extended diagram of type `D` with `n + 1` vertices, `n ≥ 4`, pointed at an end: `c = n - 2`.
* The extended diagrams `E₆`, `E₇`, `E₈` pointed at the end of a longest arm, the one-sided
  infinite path pointed at its end, and the infinite diagram of type `D` pointed at one of its two
  short arms: `c = 1`.

Then exactly `c` subfactors of index `4` of a hyperfinite factor of type II₁ have the principal
graph `Γ`, up to conjugacy: in every such factor `R` there are `c` of them, no two conjugate, to
one of which every other is conjugate.  Likewise there are exactly `c` subfactor planar algebras
with loop parameter `2`, that is index `4`, and principal graph `Γ`, up to isomorphism of planar
star-algebras.  The distinguished vertex has no other place: if the principal graph of a subfactor
or of a planar algebra of index `4` is `Γ` once the distinguished vertices are forgotten, it is
`Γ` as a pointed graph.

Catalogue: qt-thm-w-part-ade-subfactors-index-below-4-1

See more: jones-morrison-snyder-index-5 p.19 -/
theorem exists_realizations_index_four {V : Type} (Γ : PointedGraph V) (c : ℕ)
    (h : (∃ n, 1 ≤ n ∧ Γ.Isomorphic (affineDynkinA (2 * n)) ∧ c = 0) ∨
      (∃ n, 1 ≤ n ∧ Γ.Isomorphic (affineDynkinA (2 * n - 1)) ∧ c = n) ∨
      (∃ n, 4 ≤ n ∧ Γ.Isomorphic (affineDynkinD n) ∧ c = n - 2) ∨
      ((Γ.Isomorphic affineDynkinE6 ∨ Γ.Isomorphic affineDynkinE7 ∨ Γ.Isomorphic affineDynkinE8 ∨
        Γ.Isomorphic dynkinAInfty ∨ Γ.Isomorphic dynkinDInfty) ∧ c = 1)) :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (R : VonNeumannAlgebra H), R.IsIIOneFactor → R.IsHyperfiniteB →
      ∃ N : Fin c → VonNeumannAlgebra H,
        (∀ i, VonNeumannAlgebra.jonesIndex (N i) R = 4 ∧
          VonNeumannAlgebra.IsPrincipalGraph (N i) R Γ) ∧
        (∀ i j, AreConjugate (N i) R (N j) R → i = j) ∧
        ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
          (P Q : VonNeumannAlgebra K) (W : Type w) (Δ : PointedGraph W),
          IsFiniteIndexHyperfiniteSubfactor P Q → VonNeumannAlgebra.jonesIndex P Q = 4 →
          VonNeumannAlgebra.IsPrincipalGraph P Q Δ → Δ.UnderlyingIsomorphic Γ →
            Δ.Isomorphic Γ ∧ ∃ i, AreConjugate P Q (N i) R) ∧
    ∃ (P : Fin c → Colour → Type) (_ : ∀ i k, AddCommGroup (P i k)) (_ : ∀ i k, Module ℂ (P i k))
      (O : ∀ i, Operations (P i)) (hO : ∀ i, IsSubfactor (O i) 2),
      (∀ i, PointedGraph.Isomorphic ⟨(Operations.principalGraph (hO i)).1.adj,
        (Operations.principalGraph (hO i)).1.adj_comm, (Operations.principalGraph (hO i)).2⟩ Γ) ∧
      (∀ i j, (∃ F, IsStarHom (O i) (O j) F ∧ ∀ k, Function.Bijective (F k)) → i = j) ∧
      ∀ (Q : Colour → Type v) [∀ k, AddCommGroup (Q k)] [∀ k, Module ℂ (Q k)]
        (O' : Operations Q) (h' : IsSubfactor O' 2),
        PointedGraph.UnderlyingIsomorphic ⟨(Operations.principalGraph h').1.adj,
          (Operations.principalGraph h').1.adj_comm, (Operations.principalGraph h').2⟩ Γ →
        PointedGraph.Isomorphic ⟨(Operations.principalGraph h').1.adj,
          (Operations.principalGraph h').1.adj_comm, (Operations.principalGraph h').2⟩ Γ ∧
          ∃ i F, IsStarHom O' (O i) F ∧ ∀ k, Function.Bijective (F k) :=
  sorry

end FurtherTheorems.AffineSubfactors
