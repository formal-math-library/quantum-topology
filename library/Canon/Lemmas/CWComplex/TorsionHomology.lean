/-
The Reidemeister torsion of a finite CW complex from the homology of a covering.
-/
import Canon.Lemmas.CWComplex.TorsionComp
import Canon.Lemmas.Torsion.ModelComplex

/-!
# The Reidemeister torsion from the homology of a covering

Let `p : E → X` be a regular covering, with group `G`, of a finite CW complex, and let the ring
homomorphism from `ℤ[G]` to a field `F` factor as `ι ∘ ψ` through a domain `Λ`.  Suppose that
the homology of the complex `D = Λ ⊗_ψ C_*(E)` of free `Λ`-modules is `Λ / (a)` in degree `0`,
the cokernel of a square matrix `P` in degree `1`, and zero in the degrees at least `2`, with
`ι a ≠ 0` and `ι (det P) ≠ 0`.  Then the complex `F ⊗_{ι ∘ ψ} C_*(E)` is acyclic and every
Reidemeister torsion of `X` with respect to `ι ∘ ψ` is `ι (det P) / ι a` up to the image of a
unit of `Λ`: `Topology.CWComplex.IsReidemeisterTorsion.exists_unit_eq_det_div_of_homology`.

This is the case of Turaev's formula for the torsion as the alternating product of the orders
of the homology modules that computes the torsion of a knot exterior: there `Λ = ℤ[t, t⁻¹]`,
`a = t - 1`, and `det P` is the Alexander polynomial.
-/

open CategoryTheory Set

namespace Topology.CWComplex

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] [Finite (univ : Set X)] {p : E → X} {G : Type} [Group G]
  [MulAction G E] {Λ : Type} [CommRing Λ] [IsDomain Λ] {F : Type} [Field F]

/-- **The Reidemeister torsion from the homology over an intermediate domain.**  Let `τ` be a
Reidemeister torsion of the finite CW complex `X` with respect to `ι ∘ ψ : ℤ[G] → Λ → F`, where
`Λ` is a domain and `F` a field.  If the homology of `Λ ⊗_ψ C_*(E)` is `Λ / (a)` in degree `0`,
the cokernel of a square matrix `P` over `Λ` in degree `1` and zero in the degrees at least
`2`, and if `ι a ≠ 0` and `ι (det P) ≠ 0`, then the complex `F ⊗_{ι ∘ ψ} C_*(E)` is acyclic and
`τ = ι u * ι (det P) / ι a` for a unit `u` of `Λ`. -/
theorem IsReidemeisterTorsion.exists_unit_eq_det_div_of_homology
    {hp : IsQuotientCoveringMap p G} {ψ : MonoidAlgebra ℤ G →+* Λ} {ι : Λ →+* F} {τ : F}
    (h : IsReidemeisterTorsion hp (ι.comp ψ) τ) (a : Λ) (ha : ι a ≠ 0) {n : ℕ}
    (P : Matrix (Fin n) (Fin n) Λ) (hP : ι P.det ≠ 0)
    (h0 : Nonempty ((ExtendScalars.complex ψ (coveringCellularChainComplex hp)).homology 0
      ≃ₗ[Λ] Λ ⧸ Ideal.span {a}))
    (h1 : Nonempty ((ExtendScalars.complex ψ (coveringCellularChainComplex hp)).homology 1
      ≃ₗ[Λ] (Fin n → Λ) ⧸ LinearMap.range P.mulVecLin))
    (h2 : ∀ i, 2 ≤ i →
      Subsingleton ((ExtendScalars.complex ψ (coveringCellularChainComplex hp)).homology i)) :
    (twistedCellularChainComplex hp (ι.comp ψ)).Acyclic ∧
      ∃ u : Λˣ, τ = ι u * ι P.det / ι a := by
  have := hp.toContinuousConstSMul
  obtain ⟨k, d, m, hm, rfl⟩ := h.exists_basis_of_comp
  obtain ⟨hac, u, hu⟩ := Torsion.exists_unit_acyclicTorsion_extendScalars_eq_det_div ι _ d m hm
    a ha P hP h0 h1 h2
  exact ⟨(twistedCellularChainComplex_comp_acyclic_iff hp ψ ι).2 hac, u, hu⟩

end Topology.CWComplex
