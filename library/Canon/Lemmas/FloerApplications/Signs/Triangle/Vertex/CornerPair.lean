/-
The pair of pieces at the middle vertex: the disc and the triangle turned back.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerCutSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.TurnedPieces
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness

/-!
# The pair of pieces at the middle vertex

The term of order zero of coefficients on a punctured strip is bounded at the zero section.  So a
nondegenerate piece on the triangle without normalisation can be turned back, and with a piece on
the strip it makes a pair of pieces at the middle vertex.

## Main results

* `FarFloer.Signs.exists_norm_scaledZero_zero_le`: the bound at the zero section.
* `FarFloer.Signs.exists_middle_pair`: the pair.
-/

open MeasureTheory Set Filter Topology Metric
open FloerAnalysis FloerAnalysis.Punctured
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The term of order zero is bounded at the zero section. -/
theorem exists_norm_scaledZero_zero_le {C : Finset ℝ} {U : Set P} {ρ R : ℝ} {a : TR.LeadCoeff d P}
    {b : TR.ZeroCoeff d P} (h : IsPuncturedCoeff C U ρ R a b) {c : P} (hc : c ∈ U) :
    ∃ B, ∀ x ∈ puncturedStrip C, ‖scaledZero C b x (c, 0)‖ ≤ B := by
  have hK : ({c} : Set P) ⊆ U := singleton_subset_iff.2 hc
  have hz : (c, (0 : Fin d → ℂ)) ∈ ({c} : Set P) ×ˢ closedBall (0 : Fin d → ℂ) 0 :=
    ⟨rfl, mem_closedBall_self le_rfl⟩
  obtain ⟨Ba, hBa⟩ := h.bounded_lead _ hK isCompact_singleton 0 h.radius_pos 0
  obtain ⟨Bm, hBm⟩ := h.bounded_main _ hK isCompact_singleton 0 h.radius_pos 0
  choose Bc hBc using fun k : C =>
    h.bounded_corner k k.2 _ hK isCompact_singleton 0 h.radius_pos 0
  obtain ⟨Bs, hBs0, hBs⟩ := exists_norm_assemble_le (d := d) C
  refine ⟨Bs * (|Bm| + (1 + |Ba|) * ∑ k, |Bc k|), fun x hx => ?_⟩
  rw [← assemble_zeroPieces h hx (z := (c, (0 : Fin d → ℂ))) ⟨hc, mem_ball_self h.radius_pos⟩]
  refine ((assemble C x).le_opNorm _).trans (mul_le_mul (hBs x) ?_ (norm_nonneg _) hBs0)
  have hS : 0 ≤ ∑ k, |Bc k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hm := hBm x hx _ hz
  have ha := hBa x hx _ hz
  rw [norm_iteratedFDeriv_zero] at hm ha
  refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_⟩
  · refine hm.trans ((le_abs_self Bm).trans (le_add_of_nonneg_right ?_))
    positivity
  have hk := hBc k x hx _ hz
  rw [norm_iteratedFDeriv_zero] at hk
  have hk' : ‖punctureCut hole k x • cornerZero a b k x (c, 0)‖ ≤ ∑ k, |Bc k| :=
    hk.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |Bc k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))
  refine norm_prod_le_iff.2 ⟨hk'.trans ?_, ?_⟩
  · exact (le_mul_of_one_le_left hS (by linarith [abs_nonneg Ba])).trans
      (le_add_of_nonneg_left (abs_nonneg _))
  show ‖punctureCut hole k x • a x (c, 0) (cornerZero a b k x (c, 0))‖ ≤ _
  rw [← map_smul]
  exact (((a x (c, 0)).le_opNorm _).trans (mul_le_mul (ha.trans (le_abs_self _)) hk'
    (norm_nonneg _) (abs_nonneg _))).trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hS).trans (le_add_of_nonneg_left (abs_nonneg _)))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The pair at the middle vertex.**  A nondegenerate piece on the triangle without normalisation
and one on the strip, of one radius, are the turn of and the first of a pair of nondegenerate
pieces at the middle vertex. -/
theorem exists_middle_pair (hp : 2 < p) (hp' : p ≠ ⊤) {m : ℕ} {ρ R r : ℝ} (hr : r < ρ)
    {U : Set P} {c : P} (hc : c ∈ U) {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}
    (hab : IsPuncturedCoeff {(0 : ℝ)} U ρ R a b)
    (Qt : PuncturedPiece (CR.realSubspace d) isSpaced_zero p (Fin 0 → ℝ))
    (hQt : Qt.IsNondegenerate) (htr : Qt.coeff.radius = r)
    (hta : ∀ q w, Qt.coeff.a q w = a q (c, w))
    (htb : ∀ q w, Qt.coeff.b q w = scaledZero {(0 : ℝ)} b q (c, w))
    (Qd : PuncturedPiece (CR.realSubspace d) isSpaced_empty p (Fin m → ℝ))
    (hQd : Qd.IsNondegenerate) (hdr : Qd.coeff.radius = r) :
    ∃ P' : ∀ k, PuncturedPiece (CR.realSubspace d) (isSpaced_vertexPunctures (!k)) p
        (Fin (bif k then 0 else m) → ℝ),
      P' false = Qd ∧ (∀ k, (P' k).IsNondegenerate) ∧ (∀ k, (P' k).coeff.radius = r) ∧
        turnedBack Qt.sol = (P' true).sol ∧
        ∃ B₀ : ℝ, IsTurnedCoeff (P' true).coeff Qt.coeff ∧
          ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ), ‖Qt.coeff.b q 0‖ ≤ B₀ := by
  obtain ⟨B, hB⟩ := exists_norm_scaledZero_zero_le hab hc
  have hb0 : ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ), ‖Qt.coeff.b q 0‖ ≤ B :=
    (ae_mem_puncturedStrip _).mono fun q hq => by rw [htb]; exact hB q hq
  have hsq : ∀ᵐ q ∂puncturedMeasure ({0} : Finset ℝ),
      ∀ z ∈ closedBall (0 : Fin d → ℂ) Qt.coeff.radius,
        ∀ w, Qt.coeff.a q z (Qt.coeff.a q z w) = -w :=
    (ae_mem_puncturedStrip _).mono fun q hq z hz w => by
      rw [hta]
      exact hab.sq_lead q hq (c, z) ⟨hc, closedBall_subset_ball hr (htr ▸ hz)⟩ w
  obtain ⟨Q, hQ, hsol, hturn, -⟩ := exists_twice_turned_piece hp hp' Qt hQt hb0 hsq
  let P' : ∀ k, PuncturedPiece (CR.realSubspace d) (isSpaced_vertexPunctures (!k)) p
      (Fin (bif k then 0 else m) → ℝ) := fun k =>
    match k with
    | false => Qd
    | true => Q
  refine ⟨P', rfl, fun k => ?_, fun k => ?_, hsol.symm, B, hturn, hb0⟩
  · cases k
    exacts [hQd, hQ]
  · cases k
    exacts [hdr, hturn.radius.symm.trans htr]

end FarFloer.Signs

end
