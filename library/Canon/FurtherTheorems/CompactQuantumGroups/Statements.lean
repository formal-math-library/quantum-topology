import Canon.QuantumGroup.Woronowicz
import Canon.QuantumGroup.Woronowicz.Corepresentation
import Canon.StandardForms.CompactQuantumGroup
import Canon.StandardForms.CompactQuantumGroup.Compression
import Canon.StandardForms.CompactQuantumGroup.Corepresentation
import Canon.StandardForms.CompactQuantumGroup.Slice
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Woronowicz's theorems for every compact quantum group

The Haar state, the finite dimension of irreducible corepresentations with the decomposition into
them, and the Hopf `*`-algebra of coefficients, for a unital C*-algebra with a coassociative
comultiplication that has the two cancellation properties.  No fundamental matrix is given and the
algebra need not be separable.

## Main statements

* `FurtherTheorems.CompactQuantumGroups.existsUnique_haarState`
* `FurtherTheorems.CompactQuantumGroups.irreducible_finiteDimensional_and_decomposition`
* `FurtherTheorems.CompactQuantumGroups.coefficients_hopfStarSubalgebra`
-/

noncomputable section

open MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

universe u

namespace FurtherTheorems.CompactQuantumGroups

/-- **The Haar state.** On a compact quantum group `(A, Δ)`, whose algebra is not zero, every state
can be applied to either leg of `A ⊗ A`, and there is exactly one state `h` for which
`(id ⊗ h) (Δ a)` and `(h ⊗ id) (Δ a)` are both `h a • 1`, for every `a`.

Catalogue: qt-thm-w-part-woronowicz-compact-quantum-groups-1
See more: bdv-ergodic-coactions-with p.5 -/
theorem existsUnique_haarState {A : Type u} [CStarAlgebra A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hΔ : IsCompactQuantumGroup Δ) :
    (∀ φ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState φ →
      ∃ L R : CStarMinTensor A A →L[ℂ] A, IsSlicePair φ L R) ∧
    ∃! h : A →ₗ[ℂ] ℂ, IsHaarState Δ h :=
  sorry

/-- **Decomposition of unitary corepresentations.** Let `(A, Δ)` be a compact quantum group, the
zero algebra being allowed, and `v` a unitary corepresentation of it on a Hilbert space `H`.  If `v`
is irreducible, then `H` has finite dimension.  In every case `v` is an orthogonal direct sum of
irreducible unitary corepresentations: `H` has nonzero finite-dimensional pairwise orthogonal
subspaces with dense span, whose orthogonal projections intertwine `v` with itself, and the
compression of `v` to each of them is an irreducible unitary corepresentation.

Catalogue: qt-thm-w-part-woronowicz-compact-quantum-groups-2
See more: bdv-ergodic-coactions-with p.6
Convention: A and H lie in one universe, as both may be lifted into a common one. -/
theorem irreducible_finiteDimensional_and_decomposition {A : Type u} [CStarAlgebra A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hΔ : Subsingleton A ∨ IsCompactQuantumGroup Δ)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : 𝓜(ℂ, compactTensor H A)) (hv : IsUnitaryCorepresentation Δ v) :
    (IsIrreducibleCorepresentation v → FiniteDimensional ℂ H) ∧
    ∃ (ι : Type u) (K : ι → Submodule ℂ H),
      Pairwise (fun i j => K i ⟂ K j) ∧ (⨆ i, K i).topologicalClosure = ⊤ ∧
      ∀ i, K i ≠ ⊥ ∧ ∃ _ : FiniteDimensional ℂ (K i),
        IsIntertwiner v v (K i).starProjection ∧
        ∃ w : 𝓜(ℂ, compactTensor (K i) A), IsCompression v (K i) w ∧
          IsUnitaryCorepresentation Δ w ∧ IsIrreducibleCorepresentation w :=
  sorry

/-- **The Hopf `*`-algebra of coefficients.** The linear span of the coefficients of the irreducible
unitary corepresentations of a compact quantum group `(A, Δ)`, whose algebra is not zero, is a
norm-dense unital `*`-subalgebra of `A`, and `Δ` restricts to a comultiplication that makes it a
Hopf `*`-algebra.  On this subalgebra the Haar state is faithful.

Catalogue: qt-thm-w-part-woronowicz-compact-quantum-groups-3
See more: bdv-ergodic-coactions-with p.6 -/
theorem coefficients_hopfStarSubalgebra {A : Type u} [CStarAlgebra A]
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hΔ : IsCompactQuantumGroup Δ) :
    ∃ S : StarSubalgebra ℂ A, (S : Set A) = matrixCoefficients Δ ∧ Dense (S : Set A) ∧
      IsHopfStarSubalgebra Δ S ∧
      ∀ h : A →ₗ[ℂ] ℂ, IsHaarState Δ h → ∀ a ∈ S, h (a * star a) = 0 → a = 0 :=
  sorry

end FurtherTheorems.CompactQuantumGroups

end
