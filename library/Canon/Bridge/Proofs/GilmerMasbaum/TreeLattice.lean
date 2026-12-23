/-
The lattice of the standard handlebody has a basis of graph-like vectors of trees.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Juxtaposition
import Canon.Bridge.Proofs.GilmerMasbaum.TopLemma
import Canon.Bridge.Proofs.GilmerMasbaum.TreeGraphBasis
import Canon.Bridge.Proofs.GilmerMasbaum.UpperInduction

/-!
# Trees span the lattice

Over `O_p` the rescaled graph-like vectors of the
coloured trees of any bracketing with `g` leaves are a basis over `ℂ` of the state space of the
standard handlebody whose span over `O_p` is the lattice of links coloured by powers of `v`.

## Main results

* `Canon.BHMVPlanar.exists_treeBasis_vLattice`.
-/

noncomputable section

open Module CategoryTheory
open Canon.PlanarMatching (petalSize)
open WRT (integralRing)
open scoped Manifold

namespace Canon.BHMVPlanar

variable {m : ℕ} [Fact (2 * m + 1).Prime] {A : ℂˣ} {δ : ℂ}

/-- **Trees of any bracketing give a basis of the lattice.** -/
theorem exists_treeBasis_vLattice (hm : 1 ≤ m)
    (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)
    {g : ℕ} (τ : Bracketing) (hτ : τ.size = g) :
    ∃ f : Basis (TreeColouring τ m g) ℂ (bhmvStateSpace ℂ A [g]),
      (∀ y, f y = ((1 - (A : ℂ) ^ 2) ^ y.exponent)⁻¹ • treeGraphVector A hδ0 y) ∧
      Submodule.span (integralRing (2 * m + 1) A) (Set.range f) =
        vLattice (integralRing (2 * m + 1) A) A g := by
  have hAO := WRT.coe_mem_integralRing (show 2 * m + 1 ≠ 2 by omega) hord
  have hA'O := inv_mem_of_isPrimitiveRoot hord hAO
  have hδO : δ ∈ integralRing (2 * m + 1) A :=
    hδ ▸ neg_mem (add_mem (pow_mem hAO 2) (pow_mem hA'O 2))
  obtain ⟨δ', rfl⟩ : ∃ δ' : integralRing (2 * m + 1) A, (δ' : ℂ) = δ := ⟨⟨δ, hδO⟩, rfl⟩
  obtain ⟨b, hb, hspan⟩ := exists_graphBasis_of_petalVectors hm hord hδ hδ0
    (fun g hg => exists_juxtapose (integralRing (2 * m + 1) A) A (δ' : ℂ) hg hg)
    (fun g x => exists_mem_vLattice_sub_graphVector hord hAO hδ hδ0 x) g
  obtain ⟨f, hf, hfspan⟩ := exists_treeGraphBasis hm hord hδ hδ0 hδO
    (fun d hd => qInt_mem_of_mem hm hord hAO hd) hτ b hb
  exact ⟨f, hf, hfspan.trans hspan⟩

end Canon.BHMVPlanar

end
