/-
The invariants of Reshetikhin and Turaev of a 3-manifold with a framed link in it.
-/
import Canon.Bridge.Proofs.Export.TQFT.PairFunctional

/-!
# The invariants of pairs

The values `WRT.IsPairValue` of a closed oriented 3-manifold `M` with a framed link in it are read
off a surgery diagram.  Definition 2.1 and Remark 2.2 of detcherry-kalfagianni-yang-tv-volume speak
of one number `⟨M, L₀⟩` and extend it linearly to the Kauffman bracket skein module of `M`.

## Main result

* `Checks.SurgeryInvariant.exists_isPairValue_iff`: the values are those of one linear functional
  on the skein module of `M`.
-/

open scoped Manifold

namespace Checks.SurgeryInvariant

/-- **The invariant of pairs** (detcherry-kalfagianni-yang-tv-volume p. 7, Definition 2.1 and
Remark 2.2).  At a root of unity `A` of order `2p`, `p ≥ 3`, a closed connected oriented 3-manifold
with a framed link in it has exactly one value, and the values are those of a linear functional on
the Kauffman bracket skein module of the manifold at `A`. -/
theorem exists_isPairValue_iff {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ Φ : Skein.SkeinModule M.orientation ℂ A →ₗ[ℂ] ℂ,
      ∀ (Λ : Skein.FramedLink (𝓡 3) M.carrier) (z : ℂ),
        WRT.IsPairValue p A M.carrier M.orientation Λ z ↔
          z = Φ (Skein.SkeinModule.mk M.orientation ℂ A Λ) := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  obtain ⟨Φ, hΦ, -⟩ := Export.exists_pairFunctional_bridge M.toOther hp hA
  refine ⟨Φ, fun Λ z => ⟨hΦ Λ z, fun h => ?_⟩⟩
  obtain ⟨y, hy⟩ := WRT.exists_isPairValue M.toOther p A Λ
  exact h ▸ hΦ Λ y hy ▸ hy

end Checks.SurgeryInvariant
