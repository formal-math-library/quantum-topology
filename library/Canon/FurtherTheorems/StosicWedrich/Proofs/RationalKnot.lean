/-
Quivers of rational knots with as many vertices as the determinant: proof.
-/
import Canon.Lemmas.FurtherTheorems.KnotsQuivers.Proofs.PlatWord
import Canon.Lemmas.FurtherTheorems.KnotsQuivers.Proofs.TwoBridgeValue
import Canon.Lemmas.FurtherTheorems.KnotsQuivers.RationalPhase
import Canon.FurtherTheorems.StosicWedrich.Statements

/-!
# Quivers of rational knots: proof

## Main results

* `FurtherTheorems.StosicWedrich.exists_quiver_rationalKnot_proved`
-/

noncomputable section

namespace FurtherTheorems.StosicWedrich

open Homfly Homfly.AQField _root_.KnotsQuivers
open scoped Manifold

/-- The rational knot of `p / s` has a quiver with `p` vertices.

Route: as in the paper, the coordinates of a rational tangle stay in one of two forms under the
twists (`IsForm.zpow`, from `IsPhaseFamily.mul_qPochhammer`, the lemma that absorbs a q-Pochhammer
symbol), and the closure of a last crossing is in quiver form (`IsLadderForm.hasClosureForm`).
Departures: the colours are symmetric from the start, so Proposition 4.4 of Tubbenhauer, Vaz and
Wedrich on transposed colours is not used. The knot is a plat (`exists_platSeq_eq`), whose word the
relations of the crossings turn into a continued fraction (`isRationalPair_wordCoord`). The vertices
are not counted along the twists: at `a = 1`, `q = i` they all contribute the same power of `i` to
the first invariant (`IsPhaseFamily.exists_specializedSeries`), whose absolute value there is the
determinant `p` (`exists_specialises_reduced_one`). -/
theorem exists_quiver_rationalKnot_proved {p : ℕ} {s : ℤ}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : Knot.IsTwoBridgeLink p s K.toSphere) :
    (∃ P, IsReducedSymmetricColouredHomfly K P) ∧
      ∀ P, IsReducedSymmetricColouredHomfly K P →
        ∃ f₀ : ℤ, ∀ f : ℤ, ∃ (C : Matrix (Fin p) (Fin p) ℤ) (α β : Fin p → ℤ),
          C.IsSymm ∧ (f₀ ≤ f → ∀ i j, 0 ≤ C i j) ∧
          specializedSeries C
              (fun i => (((-1) ^ (C i i + β i) * a ^ α i * q ^ β i : AQFieldˣ) : AQField)) =
            PowerSeries.mk fun j =>
              P j * ((((-1) ^ j * a ^ j * q ^ (j * (j - 1)) : AQFieldˣ) ^ f : AQFieldˣ) : AQField) /
                qPochhammerSelf ((q : AQField) ^ 2) j := by
  refine ⟨QuiverSeries.SkeinModel.exists_isReducedSymmetricColouredHomfly K, fun P hP => ?_⟩
  obtain ⟨W, e, -, hW⟩ := FurtherTheorems.KnotsQuivers.exists_platSeq_eq
    (FurtherTheorems.KnotsQuivers.isRationalLink_of_isTwoBridgeLink hK) hP
  obtain ⟨y, hy, h1, h2⟩ := FurtherTheorems.KnotsQuivers.exists_specialises_reduced_one hP hK
  obtain ⟨c, hc⟩ := FurtherTheorems.KnotsQuivers.exists_isPhaseFamily hW
    (FurtherTheorems.KnotsQuivers.odd_of_isTwoBridgeLink hK) hy h1 h2
  exact hc.exists_specializedSeries h1 hy

end FurtherTheorems.StosicWedrich
