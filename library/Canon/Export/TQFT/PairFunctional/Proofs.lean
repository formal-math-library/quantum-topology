/-
Proof: the invariants of links in a closed 3-manifold factor through the skein module.
-/
import Canon.Bridge.Proofs.Export.TQFT.PairFunctional
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Export.TQFT.PairFunctional.Statements
import Canon.Lemmas.Export.Skein.ColouredLink

/-!
# The functional of the invariants of links
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- One functional on the skein module of a closed connected oriented 3-manifold gives the
invariants of all its framed links and vanishes on links with a component coloured `S_{r-1}`.

Route: `Export.exists_pairFunctional_bridge`, which gives
(existence and uniqueness of the pair value, linearity in the skein relations, vanishing of the
colour `S_{r-1}`) for the skein module through `Export.skeinModuleEquiv_threadEach`;
a coloured link is the threading of its bands (`Export.colouredLink_eq_threadFamily`). -/
theorem exists_pairFunctional_proved (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (p : ℕ) (hp : 3 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ Φ : Skein.SkeinModule M.orientation ℂ A →ₗ[ℂ] ℂ,
      (∀ (K : Skein.FramedLink (𝓡 3) M.carrier) (v : ℂ),
        WRT.IsPairValue p A M.carrier M.orientation K v →
          v = Φ (Skein.SkeinModule.mk M.orientation ℂ A K)) ∧
      ∀ (n : ℕ) (L : Skein.FramedLink (𝓡 3) M.carrier) (b : Fin n → ℝ × ℝ → M.carrier)
        (R : Fin n → Polynomial ℂ),
        IsBandParametrisation L b →
        (∃ j, R j = Polynomial.Chebyshev.S ℂ ((orderOf (A ^ 4) : ℤ) - 1)) →
          Φ (colouredLink M.orientation A R b) = 0 := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  have key := exists_pairFunctional_bridge M.toOther hp hA
  rw [show Manifold.Orientation.ofOther M.toOther.orientation = M.orientation from
    Manifold.Orientation.ofOther_toOther _] at key
  obtain ⟨Φ, hv, h0⟩ := key
  refine ⟨Φ, hv, fun n _ b R hL ⟨j, hj⟩ => ?_⟩
  rw [colouredLink_eq_threadFamily _ A R hL.1]
  exact h0 n b hL.1 R j hj

end Export

end
