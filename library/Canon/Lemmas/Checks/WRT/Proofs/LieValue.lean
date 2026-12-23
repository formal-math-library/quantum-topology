/-
The quantum invariant of a simple Lie algebra is an invariant of closed oriented 3-manifolds.
-/
import Canon.Bridge.Proofs.Kirby.SurgeryExistence
import Canon.Lemmas.Checks.WRT.Proofs.StrongKirbyInvariant
import Canon.Lemmas.QuantumInvariant.ColourModule

/-!
# One value for every manifold

At a strong Kirby level `ζ` the surgery formula gives every closed connected oriented 3-manifold
exactly one number `z` with `WRT.Lie.IsValue`, whatever framed link, braid word and modules it is
computed from.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant WRT.Lie

namespace Checks.LieValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂ}

/-- At a strong Kirby level every closed connected oriented 3-manifold has exactly one value. -/
theorem existsUnique_isValue (h : IsStrongKirbyLevel C ζ) (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] : ∃! z, IsValue C ζ M.carrier M.orientation z := by
  obtain ⟨N, ρ, col, w₀, hρ, hΩ⟩ := h
  obtain ⟨m, L, hL⟩ := Aarhus.exists_isSurgery M
  obtain ⟨n, w, e, hw⟩ := L.toSphere.exists_isFramedClosure
  refine ⟨IsValue.surgeryValue C ζ ρ col (braiding C ratParam ρ ρ w₀) w,
    ⟨⟨N, ρ, col, w₀, hρ, hΩ⟩, N, ρ, col, w₀, n, w, hρ, ⟨m, _, e, hw, hL⟩, rfl⟩, ?_⟩
  rintro z ⟨-, N', ρ', col', w₀', n', w', hρ', ⟨m', L', e', hw', hL'⟩, rfl⟩
  rw [hρ'.surgeryValue_eq hρ]
  have hs : Function.support (IsStrongKirbyLevel.kirbyColor C ζ ρ col) ⊆ Set.range col :=
    fun μ hμ => hρ.2.2 (by_contra fun hb => hμ (if_neg hb))
  let Φ := Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞
  have hΦ := Manifold.ModelChange.preserves_equiv (Manifold.contMDiffOn_expChart 3 1)
    (Manifold.contMDiffOn_expChart_symm 3 1) M.orientation
  have : ConnectedSpace (Manifold.OverHalfSpace 3 M.carrier) := ‹ConnectedSpace M.carrier›
  have : T2Space (Manifold.OverHalfSpace 3 M.carrier) := inferInstanceAs (T2Space M.carrier)
  have : CompactSpace (Manifold.OverHalfSpace 3 M.carrier) :=
    inferInstanceAs (CompactSpace M.carrier)
  have : SecondCountableTopology (Manifold.OverHalfSpace 3 M.carrier) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  exact StrongKirby.kirbyQuotient_eq_of_isSurgery hΩ hρ.1 hρ.2.1 hs hw' hw
    (M := Manifold.OverHalfSpace 3 M.carrier) (hL'.of_diffeomorphic ⟨Φ, hΦ⟩)
    (hL.of_diffeomorphic ⟨Φ, hΦ⟩)

end Checks.LieValue
