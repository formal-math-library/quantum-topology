/-
The value of Kuperberg's invariant of a manifold with a Heegaard code.
-/
import Canon.Bridge.Proofs.Kuperberg.CodeValue
import Canon.Bridge.Proofs.Kuperberg.Realisation
import Canon.Lemmas.Kuperberg.Duality
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.HeegaardCodeDiffeomorph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Uniqueness

/-!
# The value of Kuperberg's invariant of a manifold with a code

Over the other part of the library a Kuperberg invariant of a closed connected oriented manifold is unique, and
a Heegaard code gives one.  So a manifold with a code has one value.

## Main results

* `Kuperberg.IsValue.map_diffeomorph`: values are carried by oriented diffeomorphisms;
* `Kuperberg.exists_isValue_iff_eq`: the value of a manifold with a code.
-/

noncomputable section

open Module Set Manifold
open scoped Manifold ContDiff

universe u v

namespace Kuperberg

section Transport

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [T2Space M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] [BoundarylessManifold I' M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- An orientation-preserving diffeomorphism carries values of Kuperberg's invariant to values. -/
theorem IsValue.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hd : finrank ℝ E' = 3) {z : k} (h : IsValue k A o z) : IsValue k A o' z := by
  obtain ⟨hS, hA, -, hc, -, Λ, μ, hΛ, hμ, h1, n, b, g, H₁, H₂, α, β, c, lower, upper, ε, hcode,
    hz⟩ := h
  exact ⟨hS, hA, hd, φ.toHomeomorph.compactSpace, inferInstance, Λ, μ, hΛ, hμ, h1, n, b, g, _, _,
    _, _, c, lower, upper, ε, hcode.map_diffeomorph φ hφ, hz⟩

end Transport

section Value

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A manifold with a code has exactly one value, and this is its only Kuperberg invariant in the
sense of the other part of the library. -/
theorem exists_isValue_iff_eq (hS : Hopf.IsInvolutory k H) [Canon.IsInvolutoryHopf k H]
    [NeZero (finrank k H : k)] {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) {g n : ℕ} {H₁ H₂ : Set N} {α β : Fin g → Circle → N}
    {lower upper : Fin g → List (Fin n)} {ε : Fin n → ℤˣ}
    (hcode : Manifold3.IsHeegaardCode o H₁ H₂ α β lower upper ε) :
    ∃ (Λ : H) (μ : H →ₗ[k] k),
      let K := IsValue.codeValue (Module.finBasis k H) Λ μ (List.ofFn lower) (List.ofFn upper) ε
      Canon.IsKuperbergInvariant k H { carrier := N, orientation := o.toOther } K ∧
        ∀ z, IsValue k H o z ↔ z = K := by
  have hd : (finrank k H : k) ≠ 0 := NeZero.ne _
  let t := Canon.InvolutoryHopf.characterIntegral k H
  let m := (finrank k H : k)⁻¹ • Canon.regularTrace k H
  have hΛ : Hopf.IsLeftIntegral k t := fun x => Canon.InvolutoryHopf.mul_characterIntegral x
  have hμ : Hopf.IsLeftIntegralOn k m := isLeftIntegralOn_regularTrace.smul _
  have h1 : m t = 1 := by
    simp only [m, t, LinearMap.smul_apply, smul_eq_mul,
      Canon.Kuperberg.regularTrace_characterIntegral]
    exact inv_mul_cancel₀ hd
  refine ⟨t, m, ?_⟩
  let T : Canon.ClosedOrientedManifold 3 := { carrier := N, orientation := o.toOther }
  have hT : ConnectedSpace T.carrier := ‹ConnectedSpace N›
  have hinv := hcode.isKuperbergInvariant (k := k) (H := H) T
  rw [← codeValue_eq_of_normalised (Module.finBasis k H) hΛ hμ h1 lower upper ε] at hinv
  refine ⟨hinv, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨-, -, -, -, -, Λ, μ, hΛ', hμ', h1', r, b, g', U, V, a, a', c, lo, up, e, hc, rfl⟩
    have h' := hc.isKuperbergInvariant (k := k) (H := H) T
    rw [← codeValue_eq_of_normalised (Module.finBasis k H) hΛ' hμ' h1' lo up e] at h'
    rw [codeValue_eq_of_basis b (Module.finBasis k H) Λ μ _ _ e hc.count_lower hc.count_upper]
    exact h'.unique hinv
  · rintro rfl
    exact ⟨hS, hd, finrank_euclideanSpace_fin, inferInstance, inferInstance, t, m, hΛ, hμ, h1, _,
      Module.finBasis k H, g, H₁, H₂, α, β, n, lower, upper, ε, hcode, rfl⟩

end Value

end Kuperberg

end
