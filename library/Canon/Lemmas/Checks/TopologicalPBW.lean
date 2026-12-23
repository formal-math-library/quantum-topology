/-
The elements e_h(n) of the h-adic quantized enveloping algebra are a topological basis.
-/
import Canon.Lemmas.Checks.QuantumGroup.SqrtBasis

/-!
# The topological basis of `U_h(𝔤)`

Habiro and Lê fix a reduced word of the longest element of the Weyl group and form the elements
`e_h(n) = F^(n₁) K_(n₁) H^(n₂) E^(n₃)`.  These elements are a topological basis of `U_h(𝔤)`; this is
`Checks.SqrtBasis.isTopologicalBasis_pbwElement`, here with the indices in the order of the library.

## Main result

* `isTopologicalBasis_pbwElement`: the statement for every parameter that is not divisible by `h`.
-/

open PowerSeries QuantumGroup

namespace Checks

/-- **The topological basis `e_h(n)`.** -/
theorem isTopologicalBasis_pbwElement {I : Type*} [DecidableEq I] (k : Type*) [Field k]
    [Algebra ℚ k] (C : CartanDatum I) {t : k⟦X⟧} (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) : Hadic.IsTopologicalBasis k (UhB.pbwElement k C t w) := by
  have h := SqrtBasis.isTopologicalBasis_pbwElement k t C hw fun h0 => ht (by rw [h0, map_zero])
  let σ : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) ≃
      (Fin w.length → ℕ) × (Fin w.length → ℕ) × (I →₀ ℕ) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)
  refine ⟨h.isAdicComplete, fun x => ?_⟩
  obtain ⟨a, ⟨ha, hs⟩, hu⟩ := h.existsUnique_coord x
  refine ⟨a ∘ σ, ⟨ha.comp_injective k σ.injective, hs.comp_equiv k σ⟩, fun b hb => ?_⟩
  rw [← hu (b ∘ σ.symm) ⟨hb.1.comp_injective k σ.symm.injective, hb.2.comp_equiv k σ.symm⟩]
  funext i
  simp

end Checks
