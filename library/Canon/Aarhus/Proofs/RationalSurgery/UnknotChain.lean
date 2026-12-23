/-
Framed unknots close like chains of one component.
-/
import Canon.Aarhus.Proofs.RationalSurgery.ChainOmega
import Canon.Aarhus.Proofs.RationalSurgery.Chains

/-!
# Framed unknots close like chains of one component
-/

open scoped Manifold

namespace Aarhus

open Jacobi Kontsevich

/-- The framed unknots close like chains of one component. -/
theorem closesLikeChain_unknot (H : ChordDiagram.Space.Completed ℂ 2)
    (hclose : ∀ {l : ℕ} (a : Fin (l + 1) → ℤ)
      (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (l + 1)),
      framedLinkIntegral L = chainSeries H a (finalFramedIntegral hump 0) → ClosesLikeChain a L)
    (ε : ℤ) : ClosesLikeChain (fun _ : Fin 1 => ε) (LMO.omega.unknot ε) := by
  refine hclose _ _ ?_
  rw [chainSeries, show finalFramedIntegral hump 0 = framedLinkIntegral ⟨hump, fun _ => 0⟩ from
      (framedLinkIntegral_eq_finalFramedIntegral ⟨hump, fun _ => 0⟩
        (Knot.Link.IsotopicB.refl _) Invariance.isMorse_hump).symm,
    LMO.omega.unknot, framedLinkIntegral_fin_one]

end Aarhus
