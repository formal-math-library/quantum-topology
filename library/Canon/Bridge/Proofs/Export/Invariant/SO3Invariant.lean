/-
The SO(3) surgery value at every primitive root in the two parts of the library.
-/
import Canon.Bridge.Proofs.Export.Invariant.SO3Colours

/-!
# The SO(3) value of a surgery diagram at every primitive `2r`-th root

For a surgery diagram `(P, f)` of an oriented manifold the number
`η' ^ (1 + n) (η' c₊) ^ (-σ) J`, with `J` and `c₊` the brackets for the colours below
`(r - 1) / 2`, is the value `⟨·⟩'_r` of the other development at the same root.

## Main results

* `Export.SO3Colours.so3Value_isSO3RTInvariant`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Canon Canon.LinkDiagram

namespace Export.SO3Colours

variable {r : ℕ} {a : ℂˣ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}

/-- The number of a surgery diagram of a manifold is a value `⟨·⟩'_r` of the other development
on every orientation-preservingly homeomorphic manifold there. -/
theorem so3Value_isSO3RTInvariant (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) {P : Diagram.PD} {o : P.Orientation}
    {f : P.Component → ℤ} (hP : WRT.IsSurgeryDiagram P o f M oM)
    {T : ClosedOrientedManifold 3} (hT : AreOrientedHomeomorphic oM.toOther T.orientation) :
    T.IsSO3RTInvariant r a
      (so3Eta r a ^ (1 + Fintype.card P.Component) *
        (so3Eta r a * WRT.colouredStabilizer a (Finset.range ((r - 1) / 2)) 1) ^
          (-(((WRT.framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).posInertia : ℤ) +
            (((WRT.framedLinkingMatrix P o f).map (Int.cast : ℤ → ℝ)).negInertia : ℤ)) *
        WRT.colouredSum a (Finset.range ((r - 1) / 2)) P o f) := by
  obtain ⟨n, L, hD, hL⟩ := hP
  obtain ⟨F, e, D, hiso, hR, hn, hcard, hsum, -, hp, hq⟩ :=
    exists_colouredSum_eq_evenKirbyBracket hr h3 ha hD
  obtain ⟨N, hN, -⟩ := Kirby.exists_isSurgery_and_isSurgeryPresentation hiso
  refine ⟨⟨h3, hr, ha⟩, F,
    ⟨N, hN, (hL.areOrientedHomeomorphic_of_isSurgeryPresentation hN hiso).symm.trans hT⟩,
    D, hR, ?_⟩
  rw [so3RTValue, hsum, hp, hq, hcard, hn,
    (colouredStabilizer_eq_evenKirbyBracket_curl hr h3 ha).1.1]
  ring_nf

end Export.SO3Colours

end
