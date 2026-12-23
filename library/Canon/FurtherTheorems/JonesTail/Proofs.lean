/-
The rate at which the coloured Jones polynomials of an A-adequate link become stable: proof.
-/
import Canon.Lemmas.FurtherTheorems.JonesTail.Proofs.ReducedTail
import Canon.FurtherTheorems.JonesTail.Statements

/-!
# The tail of an `A`-adequate link: proof

* `FurtherTheorems.JonesTail.firstCoeffsAgree_coloredJonesSeries_of_isAAdequate_proved`: the coloured
  Jones polynomials of colours `N` and `N + 1` of an `A`-adequate link have the same first `N`
  coefficients, up to sign.
-/

open scoped Manifold
open HahnSeries

namespace FurtherTheorems.JonesTail

/-- **The coefficients of the coloured Jones polynomials of an `A`-adequate link become stable.**

Route: the unreduced polynomials are read on the decorated bracket, which depends on the link alone
up to a sign and a power of `A`, `LinkPoly.topNormalised_decoratedBracket_eq`, and are divided by
the value on the unknot, `LinkPoly.coloredJonesRatio_eq_div`, in `isNormalForm_coloredJonesSeries`.
Departures from the published proof: instead of expanding twist regions by the fusion formula into a
trivalent graph and pulling circles out of idempotents, the decorated bracket is a state sum over
the vertices of the diagram, `Diagram.PD.multiBracketAt_chebyshevS_eq_vertexSum`, in which a ground
layer changes no coefficient below the rate, `Diagram.PD.exists_tail_vertexTail`; that the tail is
unique comes from the uniqueness of normal forms, `IsNormalForm.unique`. -/
theorem firstCoeffsAgree_coloredJonesSeries_of_isAAdequate_proved {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (hL : L.IsAAdequate) :
    (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ N : ℕ, 1 ≤ N →
      FirstCoeffsAgree N (coloredJonesSeries D o N) (coloredJonesSeries D o (N + 1))) ∧
    (∃! T : PowerSeries ℚ, 0 < PowerSeries.constantCoeff T ∧ IsTail L T) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ i N : ℕ, 1 ≤ i → i ≤ N →
      FirstCoeffsAgree i (coloredJonesSeries D o i) (coloredJonesSeries D o N) := by
  obtain ⟨P, T, hP, hT⟩ := exists_isNormalForm hL
  have hagree : ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ i N : ℕ, 1 ≤ i →
      i ≤ N → FirstCoeffsAgree i (coloredJonesSeries D o i) (coloredJonesSeries D o N) := by
    intro D o hD i N hi hN
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans hN)
    exact ⟨P i, P N, hP D o hD i, hP D o hD N, fun j hj =>
      (hT i j (by omega)).trans (hT N j (by omega)).symm⟩
  obtain ⟨D₁, o₁, h₁, -⟩ := id hL
  have hT0 : 0 < PowerSeries.constantCoeff T := (hP D₁ o₁ h₁ 0).1.trans_eq <| by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hT 0 0 le_rfl
  have hself : ∀ S : PowerSeries ℚ, 0 < PowerSeries.constantCoeff S →
      IsNormalForm (ofPowerSeries ℚ ℚ S) S := fun S hS => ⟨hS, 1, 0, by simp⟩
  refine ⟨fun D o hD N hN => hagree D o hD N (N + 1) hN N.le_succ,
    ⟨T, ⟨hT0, fun D o hD N hN => ?_⟩, fun S hS => ?_⟩, hagree⟩
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
    exact ⟨T, P N, hself T hT0, hP D o hD N, fun j hj => (hT N j (by omega)).symm⟩
  · ext i
    obtain ⟨S', P', hS', hP', h⟩ := hS.2 D₁ o₁ h₁ (i + 1) (by omega)
    rw [(hself S hS.1).unique hS', h i (by omega), hP'.unique (hP D₁ o₁ h₁ i), hT i i le_rfl]

end FurtherTheorems.JonesTail
