/-
The stability of the coloured Jones polynomials of an alternating link: proof.
-/
import Canon.ColoredJones.Tail.Proofs.Armond
import Canon.ColoredJones.Tail.Statements
import Canon.Lemmas.ColoredJones.Tail.BracketTail
import Canon.Lemmas.ColoredJones.Tail.NahmTail
import Canon.Lemmas.ColoredJones.Tail.NugatoryReduction
import Canon.Lemmas.ColoredJones.Tail.ReducedTail
import Canon.Lemmas.ColoredJones.Tail.Stability

/-!
# Stability for alternating links

For an alternating code with a centred turning the coloured vertex sum is a centred state sum,
which is stable of every order.  An alternating code that is not `A`-adequate has the normalised
brackets of one that is.

## Main results

* `ColoredJones.stable_of_isAlternating_proved`
-/

open scoped Manifold LaurentSeries
open Finset ColoredJones.Tail

namespace Diagram

namespace PD

/-- A diagram of a link with at least one component has a crossing or a component without
crossings. -/
theorem IsDiagramOf.pos_numCrossings_or_loops {k : ℕ} [NeZero k]
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    0 < P.numCrossings ∨ 0 < P.loops := by
  obtain ⟨D, ⟨comp, par, hm⟩, -⟩ := hP
  by_contra h
  push Not at h
  have hempty : IsEmpty P.Crossing := ⟨fun c => absurd c.isLt (by omega)⟩
  have hcr : D.crossings = ∅ := by
    rw [← hm.2.2.2.2.1.image_eq, Set.image_eq_empty]
    exact Set.univ_eq_empty_iff.2 hempty
  have hl := hm.2.2.2.2.2.2
  simp only [hcr, Set.mem_empty_iff_false, not_false_eq_true, implies_true] at hl
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_eq_fintype_card,
    Fintype.card_fin] at hl
  have := NeZero.pos k
  omega

end PD

end Diagram

namespace ColoredJones

/-- Proof of `ColoredJones.stable_of_isAlternating`.

Route: as in the published proof, the state sum is centred, `Diagram.PD.exists_centredTurning`
and `Diagram.PD.vertexTail_eq_centredSum`, the quadratic form bounds the loads,
`Diagram.PD.weight_dvd_and_load_le`, and the sum is stable of every order,
`Diagram.PD.isKStable_vertexTail`; uniqueness and the iterated limit are
`ColoredJones.Tail.isStable_limits`.  Departures: the state sum is that of the vertices of the
diagram and not of a downward diagram, `Diagram.PD.multiBracketAt_chebyshevS_eq_vertexSum`;
stability of order `k` comes from truncated expansions closed under summation, in place of the
partition of the bounded states; a reduced diagram is not assumed: crossings that spoil
`A`-adequacy are removed by `Diagram.PD.IsAlternating.exists_isAAdequate_topNormalised_eq`; the
normalisation at the unknot is `Diagram.PD.exists_geom_mul_eq_vertexTail`. -/
theorem stable_of_isAlternating_proved {k : ℕ} [NeZero k]
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (hL : L.IsAlternating) :
    ∃ J₀ J : ℕ → Polynomial ℤ,
      (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ n : ℕ,
        LinkPoly.IsLowestNormalisation
            (LinkPoly.toRatFunc (LinkPoly.coloredJones D o (n + 1))) (J₀ n) ∧
          LinkPoly.IsLowestNormalisation (LinkPoly.coloredJonesRatio D o (n + 1)) (J n)) ∧
      QSeries.IsStable (fun n => ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩)) ∧
      QSeries.IsStable (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) ∧
      (∃! Φ : ℕ → ℤ⸨X⸩,
        QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ) ∧
      (∃ Φ₀ : ℕ → ℤ⸨X⸩, QSeries.IsStableWith (fun n => ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ₀ ∧
        ∀ Φ : ℕ → ℤ⸨X⸩, QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ →
          (1 - PowerSeries.X) * PowerSeries.mk Φ =
            PowerSeries.C (1 - HahnSeries.single 1 1) * PowerSeries.mk Φ₀) ∧
      ∀ Φ : ℕ → ℤ⸨X⸩, QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ →
        ∀ i : ℕ,
          (∀ Ψ : ℕ → ℤ⸨X⸩, QSeries.QTendsto
            (QSeries.stabilityRemainder (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Ψ i) 0 →
              ∀ j ≤ i, Ψ j = Φ j) ∧
          QSeries.QTendsto (fun n => HahnSeries.single (-((i * (n + 1) : ℕ) : ℤ)) 1 *
            (((J n : PowerSeries ℤ) : ℤ⸨X⸩) -
              ∑ j ∈ Finset.range i, Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)) (Φ i) := by
  obtain ⟨P, o, hP, halt⟩ := hL
  obtain ⟨D₁, o₁, ha, hA, hc, hG⟩ :=
    halt.exists_isAAdequate_topNormalised_eq hP.pos_numCrossings_or_loops
  obtain ⟨τ, hτ⟩ := Diagram.PD.exists_centredTurning ha
  choose J hJ0 hJ using Diagram.PD.exists_geom_mul_eq_vertexTail o₁ hτ.1 hA hc
  set J₀ : ℕ → Polynomial ℤ := fun n => (∑ i ∈ range (n + 1), Polynomial.X ^ i) * J n with hJ₀
  have hcoe : ∀ n, (J₀ n : PowerSeries ℤ) =
      (∑ i ∈ range (n + 1), PowerSeries.X ^ i) * (J n : PowerSeries ℤ) := fun n => by
    rw [hJ₀, Polynomial.coe_mul, ← Polynomial.coeToPowerSeries.ringHom_apply
      (φ := ∑ i ∈ range (n + 1), Polynomial.X ^ i), map_sum]
    simp only [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have hlow : ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ n : ℕ,
      LinkPoly.IsLowestNormalisation (LinkPoly.toRatFunc (LinkPoly.coloredJones D o (n + 1)))
        (J₀ n) := fun D o hD n => by
    refine LinkPoly.isLowestNormalisation_of_topNormalised ?_ ?_
    · rw [LinkPoly.topNormalised_coloredJones, LinkPoly.topNormalised_decoratedBracket_eq hD hP, hG,
        Diagram.PD.topNormalised_decoratedBracket hτ.1 hA, hcoe, hJ]
    · rw [Polynomial.mul_coeff_zero, hJ0, mul_one, Polynomial.finsetSum_coeff,
        sum_range_succ', sum_eq_zero fun i _ => by simp]
      simp
  have hst : ∀ i, IsKStable i fun n => ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩) := fun i =>
    IsKStable.congr (Diagram.PD.isKStable_vertexTail ha hτ hA i)
      (Filter.Eventually.of_forall fun n => by rw [hcoe, hJ])
  have hJ₀J : ∀ n : ℕ, (1 - qPow ((n : ℤ) + 1)) * ((J n : PowerSeries ℤ) : ℤ⸨X⸩) =
      (1 - qPow 1) * ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩) := fun n => by
    rw [hcoe, map_mul, ← mul_assoc, map_sum]
    refine congrArg (· * _) ?_
    simp only [map_pow, HahnSeries.ofPowerSeries_X]
    rw [show (HahnSeries.single 1 1 : ℤ⸨X⸩) = qPow 1 from rfl, mul_neg_geom_sum, qPow_pow]
    push_cast
    ring_nf
  obtain ⟨hs₀, ⟨Φ₀, hΦ₀, -⟩, -⟩ := isStable_limits hst
  obtain ⟨hs, hu, hlim⟩ := isStable_limits fun i =>
    (hst i).changeNormalisation (fun n => vanishBelow_ofPowerSeries _) hJ₀J
  exact ⟨J₀, J, fun D o hD n => ⟨hlow D o hD n,
    LinkPoly.isLowestNormalisation_coloredJonesRatio (hJ0 n) (hlow D o hD n)⟩, hs₀, hs, hu,
    ⟨Φ₀, hΦ₀, fun Φ hΦ => one_sub_X_mul_mk_of_changeNormalisation hΦ₀ hΦ hJ₀J⟩, hlim⟩

end ColoredJones
