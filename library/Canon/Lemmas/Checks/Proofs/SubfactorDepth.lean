/-
Finite depth of a subfactor and of its standard invariant.
-/
import Canon.Subfactor.SmallIndex.Proofs.Foundations.GraphTransport

/-!
# Finite depth of a subfactor, read on its standard invariant

Jones, Morrison and Snyder define the principal graph of a subfactor `N ⊆ M` by irreducible
bimodules and say that the subfactor has finite depth when this graph is finite.  The standard
invariant of the subfactor is a λ-lattice, and `LambdaLattice.HasFiniteDepth` asks for finitely many
classes of minimal projections.  This file proves that the two conditions agree.

## Main statements

* `ChecksSubfactorDepth.hasFiniteDepth_iff_finite`: a λ-lattice that is the standard invariant of
  a subfactor has finite depth when the principal graph of the subfactor has finitely many
  vertices.
* `ChecksSubfactorDepth.hasFiniteDepth_iff_isFiniteDepth`: the same as an equivalence with
  `Subfactor.IsFiniteDepth`.
-/

universe v

namespace ChecksSubfactorDepth

open Subfactor SmallIndexSubfactors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- A λ-lattice that is the standard invariant of `N ⊆ M` has finite depth exactly when the
principal graph of `N ⊆ M`, the graph of irreducible bimodules, has finitely many vertices. -/
theorem hasFiniteDepth_iff_finite (h : IsStandardInvariant N M L.toCommutingSquareLattice)
    {V : Type v} {Γ : PointedGraph V} (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ) :
    L.HasFiniteDepth ↔ Finite V := by
  obtain ⟨e, -, -⟩ := (isPrincipalGraph_iff_lattice h).1 hΓ
  exact e.symm.finite_iff

/-- A λ-lattice that is the standard invariant of `N ⊆ M` has finite depth exactly when the
subalgebra `N` of `M` has finite depth. -/
theorem hasFiniteDepth_iff_isFiniteDepth
    (h : IsStandardInvariant N M L.toCommutingSquareLattice) :
    L.HasFiniteDepth ↔ IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) := by
  obtain ⟨hN, hM, hNM, hidx⟩ := isIIOneFactor_of_standardInvariant h
  constructor
  · intro hL
    have : Finite L.PrincipalVertex := hL
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin L.PrincipalVertex
    let Γ : PointedGraph (Fin n) :=
      { adj := fun i j => L.principalGraph.adj (e.symm i) (e.symm j)
        adj_comm := fun i j => L.principalGraph.adj_comm _ _
        base := e L.principalGraph.base }
    have hΓ : Γ.Isomorphic L.principalGraph := ⟨e.symm, e.symm_apply_apply _, fun _ _ => rfl⟩
    exact ⟨Fin n, inferInstance, Γ, ((isPrincipalGraph_iff_lattice h).2 hΓ).2.2.2.2⟩
  · rintro ⟨V, hV, Γ, hΓ⟩
    exact (hasFiniteDepth_iff_finite h ⟨hN, hM, hNM, hidx, hΓ⟩).2 hV

end ChecksSubfactorDepth
