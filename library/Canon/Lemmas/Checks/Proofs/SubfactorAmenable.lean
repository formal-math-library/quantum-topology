/-
Amenability of a subfactor and of its standard invariant.
-/
import Canon.Lemmas.Subfactor.ADE.ArmCount
import Canon.Subfactor.Amenable
import Canon.Subfactor.SmallIndex.Proofs.Foundations.GraphTransport

/-!
# Amenability of a subfactor, read on its standard invariant

A subfactor `N ⊆ M` is amenable when the squared norm of its principal graph is its index, and a
λ-lattice is amenable when the squared norm of its principal graph is the square of its modulus.
This file proves that the two notions agree when the λ-lattice is the standard invariant of the
subfactor.

## Main statement

* `ChecksSubfactorDepth.isAmenable_iff`: a λ-lattice that is the standard invariant of `N ⊆ M` is
  amenable exactly when the subfactor `N ⊆ M` is amenable.
-/

namespace ChecksSubfactorDepth

open Subfactor SmallIndexSubfactors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- A λ-lattice that is the standard invariant of `N ⊆ M` is amenable exactly when the subfactor
`N ⊆ M` is amenable. -/
theorem isAmenable_iff (h : IsStandardInvariant N M L.toCommutingSquareLattice) :
    L.IsAmenable ↔ Subfactor.IsAmenable N M := by
  obtain ⟨hN, hM, hNM, hidx⟩ := isIIOneFactor_of_standardInvariant h
  have hd : VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (L.modulus ^ 2) :=
    jonesIndex_eq_modulus_sq h
  have hn {V : Type _} {Γ : PointedGraph V} (hΓ : VonNeumannAlgebra.IsPrincipalGraph N M Γ) :
      Γ.graphNorm = L.principalGraph.graphNorm := by
    obtain ⟨e, -, he⟩ := (isPrincipalGraph_iff_lattice h).1 hΓ
    exact graphNorm_eq_of_underlyingIsomorphic ⟨e, he⟩
  constructor
  · intro hL
    have hext : IsExtremal N M := (isExtremal_iff h).2 ⟨L.tr, L.isTrace_toCommutingSquareLattice⟩
    obtain ⟨𝔄₀, i₁, i₂, i₃, i₄, L₀, -, h₀, -⟩ := exists_lambdaLattice_of_isExtremal hext
    have hΓ := (isPrincipalGraph_iff_lattice h₀).2 ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
    exact ⟨hN, hM, hNM, hidx, L₀.PrincipalVertex, L₀.principalGraph, hΓ.2.2.2.2,
      by rw [hn hΓ, hd]; exact hL⟩
  · rintro ⟨-, -, -, -, V, Γ, hΓ, hnorm⟩
    rw [hn ⟨hN, hM, hNM, hidx, hΓ⟩, hd] at hnorm
    exact hnorm

end ChecksSubfactorDepth
