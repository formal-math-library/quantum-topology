/-
A piece normalised by one evaluation.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedBall
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedRep
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation

/-!
# A piece normalised by one evaluation

Where the linearised equation at the zero of a piece is completed to a bijection by the value of a
form at a point of the strip, that value can be the functional of the piece: it sees only a window
in time around the point.

## Main results

* `FarFloer.Signs.fderiv_equation_sol`: the derivative at the zero.
* `FarFloer.Signs.exists_evalPiece`: the piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (evalForm)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj}

/-- The derivative of the equation at the zero of a piece is that of the piece. -/
theorem fderiv_equation_sol {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {r : ℝ} (P : GLUA.Piece hW)
    (hco : IsFamilyCoefficients P.coeff Φ L r) :
    fderiv ℝ (equation (p := p) Φ L) P.sol = P.coeff.deriv hW.jets P.inBall := by
  obtain ⟨δ, hδ, m, -, M, hball⟩ := P.exists_isControlledBall_sol
  let E : TR.StripSections d p →
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := equation Φ L
  have h : HasFDerivAt E (P.coeff.deriv hW.jets P.inBall) P.sol := by
    refine (hball.hasFDerivAt P.sol (mem_closedBall_self hδ.le)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds P.sol hδ] with η hη
    exact (hco.op_eq_equation (hball.inBall η (ball_subset_closedBall hη))).symm
  exact h.fderiv

/-- **A piece normalised by an evaluation.**  Its one functional is, up to a bijection that keeps
absolute values, the value of the form at the point. -/
theorem exists_evalPiece (hp : 2 < p) (hp' : p ≠ ⊤) (P : GLUA.Piece hW) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ HeegaardFloer.strip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ)
    (hb : Function.Bijective fun w =>
      (P.coeff.deriv hW.jets P.inBall w, ℓ (CR.rep w p₀))) :
    ∃ Q : GLUA.Piece hW, Q.coeff = P.coeff ∧ Q.sol = P.sol ∧
      ∃ e : (Fin Q.rank → ℝ) → ℝ, Function.Bijective e ∧ ∀ w,
        e (Q.functional w) = ℓ (CR.rep w p₀) ∧ ‖Q.functional w‖ ≤ |ℓ (CR.rep w p₀)| := by
  refine ⟨P.withFunctional
    (ContinuousLinearMap.pi fun _ : Fin 1 => evalForm hp hp' (⟨p₀, hp₀⟩ : HeegaardFloer.strip) ℓ)
    (|p₀.2| + 1) (fun ξ hξ => funext fun _ => ?_)
    ((Function.bijective_id.prodMap (Equiv.funUnique (Fin 1) ℝ).symm.bijective).comp hb),
    rfl, rfl, Equiv.funUnique (Fin 1) ℝ, (Equiv.funUnique (Fin 1) ℝ).bijective,
    fun w => ⟨rfl, (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun _ => le_rfl⟩⟩
  have h0 : ‖CR.rep ξ p₀‖ ≤ 0 :=
    GLUB.norm_rep_le_of_ae ξ (O := {q | |q.2| < |p₀.2| + 1})
      (isOpen_lt continuous_snd.abs continuous_const)
      (hξ.mono fun q hq hq' => by rw [hq (le_of_lt hq')]; simp) p₀ hp₀
      (show |p₀.2| < |p₀.2| + 1 by linarith)
  show ℓ (CR.rep ξ p₀) = 0
  rw [norm_le_zero_iff.1 h0, map_zero]

end FarFloer.Signs
