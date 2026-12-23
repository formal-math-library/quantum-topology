/-
The dual cocycle of a loop of the surface, in the form used by the assembly of the branched cover.
-/
import Canon.Bridge.Proofs.GordonLitherland.BranchedCoverForm
import Canon.Lemmas.GordonLitherland.Branched.PushedCochain

/-!
# The pushed cochain of a loop of the surface

## Main results

* `Knot.GordonLitherland.exists_relativeCocycle_curveOf`: a smooth loop of the surface off its
  edge has a relative cocycle whose value on discs of the sheet `1` is the linking number.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology

noncomputable section

namespace Knot.GordonLitherland

variable {M : Type} [TopologicalSpace M] {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3}
  {f : E3 → ℝ} {π : M → E4}

/-- **The cocycle of a loop**, on the discs of the sheet `1`. -/
theorem exists_relativeCocycle_curveOf [T2Space M] [CompactSpace M]
    (D : BranchFrame F L.carrier f π) (b : C(Circle, F)) (hb : ContDiff ℝ ∞ (curveOf b))
    (hbC : ∀ z, (b z : E3) ∉ L.carrier) :
    ∃ r < (1 : ℝ), ∃ α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2,
      ∀ x : C(ℝ, E3), ContDiff ℝ ∞ x → Function.Periodic x (2 * Real.pi) → (∀ t, x t ∉ F) →
        ∀ c, IsDisc F f x c →
          Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 1) c) =
            curveLinkingNumber (curveOf b) x := by
  have hper : Function.Periodic (curveOf b) (2 * Real.pi) := fun t => by
    simp [curveOf, Circle.exp_add, Circle.exp_two_pi]
  obtain ⟨r, hr, α, hα, h⟩ := D.exists_relativeCocycle_linkingNumber
    (b := curveOf b) ⟨hb, hper, fun t => ⟨(b _).2, hbC _⟩⟩
  exact ⟨r, hr.2, α, hα, fun x hx hp hF c hc => h x (hx.of_le (by norm_num)) hp hF c hc⟩

end Knot.GordonLitherland
