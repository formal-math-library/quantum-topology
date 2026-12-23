/-
The invariant of a simple Lie algebra on surgeries along closed braids, in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumLie.ClosureValue
import Canon.Lemmas.QuantumInvariant.StrongKirbyLevel
import Canon.Other.Proofs.QuantumInvariant.WRT.SimpleLie

/-!
# Surgery values of a simple Lie algebra in the two parts of the library

The value of the surgery formula of this library at a level in `Z'_g` is the invariant of the
other part of the library, for every bundled copy of the manifold.

## Main statements

* `WRT.Lie.IsValue.isLieWRTInvariant`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace WRT.Lie

open QuantumGroup QuantumInvariant.IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- A value of this library at a level in `Z'_g` is the invariant of a copy of the manifold in
the other part of the library. -/
theorem IsValue.isLieWRTInvariant {ζ : ℂˣ} (hζ : C.toOther.IsWRTRoot ζ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} (h : IsValue C (ζ : ℂ) M o z)
    {T : Canon.ClosedOrientedManifold 3} {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ T.carrier}
    (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ) :
    T.IsLieWRTInvariant C.toOther ζ z := by
  obtain ⟨hl, N, ρ, col, w₀, n, w, hρ, hs, rfl⟩ := h
  obtain ⟨hC, -, -, hlev⟩ := isStrongKirbyLevel_iff.1 hl
  obtain ⟨htrue, hfalse, -⟩ := hlev N ρ col w₀ hρ
  obtain ⟨F, hT, hF⟩ :=
    exists_isKirbyColourValue_surgeryValue hρ hC.2.2 htrue hfalse hs ⟨Φ, hΦ⟩
  exact ⟨hζ, hζ.2.1.2, F, hT, hF⟩

end WRT.Lie

end
