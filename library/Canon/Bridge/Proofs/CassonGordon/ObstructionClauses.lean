/-
The signature invariant of a character exists and is unique.
-/
import Canon.Bridge.Proofs.CassonGordon.BoundingPair
import Canon.Bridge.Proofs.CassonGordon.ZeroSurgeryExists
import Canon.Lemmas.CassonGordon.Obstruction.SignatureExists
import Canon.Lemmas.CassonGordon.Uniqueness.Main

/-!
# The signature invariants of a cyclic branched cover are well defined

The zero surgery along the lift of the knot exists, some multiple of it bounds with any character
of prime power order, and two bounding pairs give the same signature defect.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.existsUnique_isCassonGordonSignature`.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology

namespace Knot.IsSmoothCyclicBranchedCover

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **Exactly one signature invariant.**  At each unit complex number, a character of prime power
order of a cyclic branched cover of prime power degree has exactly one signature invariant. -/
theorem existsUnique_isCassonGordonSignature (h : IsSmoothCyclicBranchedCover n K o p)
    (hn : IsPrimePow n) (hm : IsPrimePow m)
    (χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m)
    (ζ₀ : Circle) : ∃! σ : ℚ, IsCassonGordonSignature K o p χ ζ₀ σ := by
  obtain ⟨N, _, _, _, oN, f, μ, hN⟩ := h.exists_isLiftMeridian
  obtain ⟨W, _, _, _, oW, z, a, hW⟩ := h.exists_boundingPair hm.pos χ hN
  obtain ⟨σ, hσ⟩ := hW.exists_isCassonGordonSignature hn hm h ζ₀
  exact ⟨σ, hσ, fun σ' hσ' => hσ'.unique hn h hσ⟩

end Knot.IsSmoothCyclicBranchedCover
