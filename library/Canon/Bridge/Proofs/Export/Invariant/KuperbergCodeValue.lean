/-
Kuperberg's invariant read from one code.
-/
import Canon.Bridge.Proofs.Kuperberg.CodedValue

/-!
# Kuperberg's invariant read from one code

By the uniqueness of the invariant in the other part of the library, one Heegaard code of a manifold determines
the values of all manifolds that are orientation-preservingly diffeomorphic to it.

## Main results

* `Kuperberg.isValue_iff_eq_of_code`.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

namespace Kuperberg

variable {k : Type*} [Field k] {A : Type*} [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
/-- The one value of every manifold which is diffeomorphic, preserving orientation, to a manifold
with a code is the scalar of the code for any normalised pair of left integrals and any basis. -/
theorem isValue_iff_eq_of_code (hS : Hopf.IsInvolutory k A) (hd : (finrank k A : k) ≠ 0)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {g n : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    {lower upper : Fin g → List (Fin n)} {ε : Fin n → ℤˣ}
    (hcode : Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε) {Λ : A} {μ : A →ₗ[k] k}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1)
    {ι : Type*} [Fintype ι] (b : Basis ι k A)
    {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] {o' : Manifold.Orientation (𝓡 3) M'}
    (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (hφ : o.Preserves o' φ) (z : k) :
    IsValue k A o' z ↔ z = IsValue.codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε := by
  have : Canon.IsInvolutoryHopf k A := ⟨hS⟩
  have : NeZero (finrank k A : k) := ⟨hd⟩
  classical
  obtain ⟨Λ₀, μ₀, hK, hV⟩ := exists_isValue_iff_eq hS o hcode
  have hb : IsValue.codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε =
      IsValue.codeValue (Module.finBasis k A) Λ μ (List.ofFn lower) (List.ofFn upper) ε :=
    codeValue_eq_of_basis b (Module.finBasis k A) Λ μ _ _ ε hcode.count_lower hcode.count_upper
  have hz : IsValue k A o (IsValue.codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε) := by
    rw [hb]
    exact ⟨hS, hd, finrank_euclideanSpace_fin, inferInstance, inferInstance, Λ, μ, hΛ, hμ, h1, _,
      Module.finBasis k A, g, H₁, H₂, α, β, n, lower, upper, ε, hcode, rfl⟩
  refine ⟨fun h => ?_, fun h => h ▸ hz.map_diffeomorph φ hφ finrank_euclideanSpace_fin⟩
  rw [(hV _).1 hz]
  exact (hV _).1 (h.map_diffeomorph φ.symm (hφ.diffeomorph_symm) finrank_euclideanSpace_fin)
end Kuperberg

end
