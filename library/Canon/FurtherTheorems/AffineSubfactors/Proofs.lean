/-
The number of subfactors of index four with a given principal graph: proof.
-/
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.FactorClause
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.PlanarClause
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Table
import Canon.FurtherTheorems.AffineSubfactors.Statements

/-!
# Subfactors of index four: how many have each extended Dynkin diagram, proved

* `FurtherTheorems.AffineSubfactors.exists_realizations_index_four_proved`
-/

open PointedGraph ShadedPlanar Subfactor

universe u v w

namespace FurtherTheorems.AffineSubfactors

open IndexFour

/-- **Realisations of the extended Dynkin diagrams in index four**, proved.

Route: as in the source, the distinguished vertex has one place up to symmetry
(`IndexFour.isomorphic_of_underlyingIsomorphic`), so the realisations are counted for each diagram,
here as standard invariants (`IndexFour.IsTabulated.hasInvariants`). A cycle belongs to the
subfactor of an automorphism and a diagram of type `D` to that of two involutions; the root of unity
that is the source's class in the third cohomology of a group decides the standard invariant
(`IndexFour.hasInvariants_affineDynkinA`, `IndexFour.hasInvariants_affineDynkinD`). The exceptional
and the infinite diagrams have one standard invariant each (`IndexFour.hasInvariants_affineDynkinE`,
`IndexFour.hasInvariants_dynkinInfty`), and a cycle of odd length has none, as it is not bipartite
(`IndexFour.hasInvariants_affineDynkinA_two_mul`). Popa's theorem that a strongly amenable subfactor
of the hyperfinite factor is determined by its standard invariant
(`IndexFour.IsTabulated.areConjugate`) counts the subfactors
(`IndexFour.HasInvariants.exists_subfactors`), and the correspondence of subfactors and planar
algebras counts the planar algebras (`IndexFour.HasInvariants.exists_operations`). Departures: the
subfactors are not given by subgroups of `SU(2)`; those of the exceptional and the infinite diagrams
come from commuting squares, and their uniqueness from the dimensions of the relative commutants. -/
theorem exists_realizations_index_four_proved {V : Type} (Γ : PointedGraph V) (c : ℕ)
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
  have h : IsTabulated Γ c := h
  ⟨fun _ _ _ _ R hR hyp => h.hasInvariants.exists_subfactors
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hQ hM hidx hΓ hinv => h.areConjugate hQ hM hidx hΓ hinv) R hR hyp,
    h.hasInvariants.exists_operations⟩

end FurtherTheorems.AffineSubfactors
