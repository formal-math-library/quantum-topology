import Canon.AltlandZirnbauer.Crystalline
import Canon.Lemmas.BandInsulator.LatticeTorus

/-!
# The Real Brillouin torus in coordinates

The Brillouin torus of a lattice symmetry with the inversion of characters is the torus of momenta
`ℝ^d/ℤ^d` with `k ↦ -k`, the momentum space of a band insulator.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.exists_realTorus_homeomorph`: this identification.
-/

namespace AltlandZirnbauer.LatticeSymmetry

variable {d : ℕ} (σ : LatticeSymmetry d)

/-- `AltlandZirnbauer.LatticeSymmetry.realTorus` is the torus `ℝ^d/ℤ^d` of momenta with the
reversal `k ↦ -k`: the momentum `k` is the character with the value `e^{2πi k_j}` at the `j`-th
vector of the basis of translations. -/
theorem exists_realTorus_homeomorph :
    ∃ f : (Fin d → AddCircle (1 : ℝ)) ≃ₜ σ.Torus,
      (∀ k, σ.realTorus.conj (f k) = f (-k)) ∧
      ∀ k j, f k (σ.basis (Multiplicative.ofAdd (Pi.single j 1))) = AddCircle.toCircle (k j) := by
  refine ⟨σ.torusEquiv, fun k => ?_, σ.ofPoint_basisVector⟩
  refine DFunLike.ext (F := σ.Torus) _ _ fun n => ?_
  change (σ.ofPoint k n)⁻¹ = σ.ofPoint (-k) n
  simp [ofPoint_apply, AddCircle.toCircle_neg]

end AltlandZirnbauer.LatticeSymmetry
