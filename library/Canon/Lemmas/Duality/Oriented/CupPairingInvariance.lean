/-
Invariance of the cup pairing of an oriented manifold under orientation preserving
homeomorphisms.
-/
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.Oriented.CupPairing
import Canon.Lemmas.Duality.OrientationPush

/-!
# Invariance of the cup pairing under orientation preserving homeomorphisms

Let `M` and `M'` be Hausdorff manifolds of dimension `n` with orientations `O` and `O'` on chains
and let `f : M ≃ₜ M'` be a homeomorphism whose inverse carries `O'` to `O`
(`AlgebraicTopology.MapsOrientation`); for instance a deck transformation of a covering of an
oriented manifold, for the orientation pulled back to the covering space.  Then the inverse of
`f` carries fundamental chains to fundamental chains, and the cup pairing of the pull-backs along
`f` is the cup pairing.

## Main results

* `AlgebraicTopology.Oriented.cupPairing_singularCochainMap`: the invariance of the cup pairing.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

namespace Oriented

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] {n : ℕ}
  {O : singularChain M n → M → Prop} {O' : singularChain M' n → M' → Prop}

/-- **The cup pairing is invariant under orientation preserving homeomorphisms.**  Let
`f : M ≃ₜ M'` be a homeomorphism of Hausdorff manifolds with orientations `O` and `O'` whose
inverse carries `O'` to `O`.  For an open subset `W` of `M'`, a cocycle `ψ` on `W` and a cocycle
`φ` with compact support in `W` of complementary degrees, the cup pairing on `f ⁻¹' W` of the
pull-backs of `ψ` and `φ` is the cup pairing of `ψ` and `φ` on `W`. -/
theorem cupPairing_singularCochainMap [T2Space M] [T2Space M'] (hO : IsOrientation O)
    (hO' : IsOrientation O') (f : M ≃ₜ M') (hf : MapsOrientation (f.symm : C(M', M)) O' O)
    {W : Set M'} (hW : IsOpen W) {j q : ℕ} (hjq : j + q = n) {ψ : singularCochain M' ℚ j}
    (hψ : ψ ∈ cocyclesOn W j) {φ : singularCochain M' ℚ q}
    (hφ : φ ∈ compactSupportCocycles W q) :
    cupPairing O (f ⁻¹' W) (singularCochainMap ℚ ℚ j (f : C(M, M')) ψ)
        (singularCochainMap ℚ ℚ q (f : C(M, M')) φ) = cupPairing O' W ψ φ := by
  obtain ⟨K, z, hK, hKW, hφK, hz, hzK⟩ :=
    exists_isOrientedFundamentalChain_of_mem_compactSupportCochains hO' hW hφ.1
  have hδ := (mem_compactSupportCocycles.1 hφ).2
  -- the fundamental chain of `K` pulled back by `f`
  have hzK' : IsOrientedFundamentalChain O (f ⁻¹' K)
      (singularChainPush n (f.symm : C(M', M)) z) := by
    have h := hzK.singularChainPush (f := (f.symm : C(M', M))) f.symm.injective hf
    rwa [show ((f.symm : C(M', M)) : M' → M) '' K = f ⁻¹' K from congrFun f.image_symm K] at h
  have hz' : singularChainPush n (f.symm : C(M', M)) z ∈ singularChainsIn M (f ⁻¹' W) n :=
    singularChainPush_mem_singularChainsIn n _ (fun y hy => by
      show f (f.symm y) ∈ W
      rwa [f.apply_symm_apply]) hz
  have hcomp : (f : C(M, M')).comp (f.symm : C(M', M)) = ContinuousMap.id M' :=
    ContinuousMap.ext fun y => f.apply_symm_apply y
  rw [cupPairing_eq hO (hW.preimage f.continuous) hjq
      (singularCochainMap_mem_cocyclesOn (f : C(M, M')) hψ)
      (by rw [← singularCochainMap_singularCoboundary, hδ, map_zero]) (f.isCompact_preimage.2 hK)
      (Set.preimage_mono hKW) (IsVanishingOn.singularCochainMap ℚ (f : C(M, M')) hφK) hz' hzK',
    cupPairing_eq hO' hW hjq hψ hδ hK hKW hφK hz hzK, ← singularCochainMap_cochainCupAux,
    ← linearCombination_singularCochainMap_eq (R := ℚ), ← LinearMap.comp_apply,
    ← singularCochainMap_comp, hcomp, singularCochainMap_id, LinearMap.id_apply]

end Oriented

end AlgebraicTopology
