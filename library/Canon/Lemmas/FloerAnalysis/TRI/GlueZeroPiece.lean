/-
A regular zero of the equation on a punctured strip as a piece for gluing.
-/
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TRI.GlueSections
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedQuasilinear

/-!
# Regular zeros as pieces

A zero of the equation on a punctured strip at which the linearisation in the section is
bijective, with values well inside the ball of the coefficients, is a nondegenerate piece without
normalisation.

## Main results

* `FloerAnalysis.Punctured.exists_piece_of_bijective`: the piece.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped ENNReal ContDiff

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {C : Finset ℝ}
  {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set P} {ρ R r : ℝ} {a : TR.LeadCoeff d P}
  {b : TR.ZeroCoeff d P} {c : P}

/-- **A regular zero is a piece.**  Its coefficients are those of the equation at the parameter,
its values are the representatives, and it has no normalisation. -/
theorem exists_piece_of_bijective (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) (hr : 0 < r) (hrρ : r < ρ)
    {ξ : PuncturedSections d hC p} (hξ : ∀ x, 2 * ‖rep ξ x‖ ≤ r)
    (hzero : puncturedMap a b (c, ξ) = 0)
    (hbij : Function.Bijective ((fderiv ℝ (puncturedMap a b) (c, ξ)).comp
      (ContinuousLinearMap.inr ℝ P (PuncturedSections d hC p)))) :
    ∃ Q : PuncturedPiece (CR.realSubspace d) hC p (Fin 0 → ℝ),
      Q.IsNondegenerate ∧ Q.sol = ξ ∧ Q.coeff.radius = r ∧ (∀ x v, Q.coeff.a x v = a x (c, v)) ∧
        (∀ x v, Q.coeff.b x v = scaledZero C b x (c, v)) ∧
        ∀ η, ∀ᵐ x ∂puncturedMeasure C, Q.jets.val η x = rep η x := by
  have : CompleteSpace (PuncturedSections d hC p) :=
    (isClosed_puncturedSpace hC (isClosed_stripBoundarySpace hp hp'
      (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional)).completeSpace_coe
  obtain ⟨J, hJ⟩ := exists_jets (d := d) (hC := hC) hp hp'
  obtain ⟨K, hKr, hKa, hKb, -⟩ := exists_coefficients p hab hc hr hrρ
  have hsol : ∀ᵐ x ∂puncturedMeasure C, ‖J.val ξ x‖ ≤ r / 2 := by
    filter_upwards [hJ ξ] with x hx
    rw [hx.1]
    linarith [hξ x]
  have hin : K.InBall J ξ := by
    filter_upwards [hsol] with x hx
    rw [mem_closedBall_zero_iff, hKr]
    linarith
  have hmem : (c, ξ) ∈ puncturedDomain (d := d) (hC := hC) (p := p) U ρ :=
    ⟨hc, r, hrρ, fun x => by linarith [hξ x, norm_nonneg (rep ξ x)]⟩
  have hd : DifferentiableAt ℝ (puncturedMap a b) (c, ξ) :=
    ((contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hmem)).differentiableAt (by simp)
  have hD : (fderiv ℝ (puncturedMap a b) (c, ξ)).comp
      (ContinuousLinearMap.inr ℝ P (PuncturedSections d hC p)) = K.deriv J hin :=
    (hd.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right c ξ)).unique
      (hasFDerivAt_puncturedMap_slice hJ hKa hKb hin (half_pos hr) (by
        filter_upwards [hsol] with x hx
        rw [hKr]
        linarith))
  rw [hD] at hbij
  set L : PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) × (Fin 0 → ℝ) :=
    (K.deriv J hin).prod 0
  have hinj : L.ker = ⊥ := LinearMap.ker_eq_bot.2 fun u v h => hbij.1 (congrArg Prod.fst h)
  have hsurj : L.range = ⊤ := LinearMap.range_eq_top.2 fun y =>
    (hbij.2 y.1).imp fun u hu => Prod.ext hu (Subsingleton.elim _ _)
  exact ⟨{
    jets := J
    isStoredJets := fun η => by
      filter_upwards [hJ η, rep_ae_eq η] with x ⟨h₁, h₂, h₃⟩ hr'
      exact ⟨h₁.trans hr'.symm, h₂, h₃⟩
    coeff := K
    sol := ξ
    ae_norm_sol_le := by rw [hKr]; exact hsol
    op_sol := (op_eq_puncturedMap hJ hKa hKb hin).trans hzero
    functional := 0
    window := 0
    functional_eq_zero := fun _ _ => rfl },
    ⟨ContinuousLinearEquiv.ofBijective L hinj hsurj, fun η => rfl⟩, rfl, hKr, hKa, hKb,
    fun η => (hJ η).mono fun _ h => h.1⟩

end FloerAnalysis.Punctured
