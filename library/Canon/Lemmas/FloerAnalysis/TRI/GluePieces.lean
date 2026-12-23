/-
The zero near the spliced section of two pieces on punctured strips.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueInverse
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedZero

/-!
# Gluing two pieces

Two joined pieces on punctured strips and coefficients on the glued strip that are near the moved
ones on both sides are given.  The spliced section has a small defect and a linearisation whose
inverse is bounded independently of the neck, so for long necks exactly one increment with small
values solves the glued equation and the normalisations of both pieces, and it is small.  The
coefficients of the glued strip need to agree with those of the pieces only up to a distance that
tends to zero, so that a middle vertex can be turned into an end.

## Main results

* `FloerAnalysis.Punctured.exists_glued_zero`: existence, smallness and uniqueness of the zero.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped Real ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Jets Coefficients)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {R : Submodule ℝ V} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece R (hC k) p (G k))

/-- **Gluing two nondegenerate pieces.**  For a long neck and coefficients near those of both
pieces exactly one increment with values at most `m` makes the spliced section a zero and keeps
both normalisations; its norm tends to zero with the length of the neck and the distance of the
coefficients. -/
theorem exists_glued_zero [∀ k, CompleteSpace (G k)] (hp : p ≠ ∞)
    (hR : IsClosed (chartSpace R p : Set (Lp (V × V × V) p (volume.restrict strip))))
    {R₀ : ℝ} (hP : IsJoinedPieces P R₀) (hreg : ∀ k, (P k).IsNondegenerate) (B : ℝ) :
    ∃ m > 0, ∀ ε > 0, ∃ δ > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
      ∀ J : Jets (puncturedMeasure (gluePunctures C T)) p V (puncturedSpace R (hN.isSpaced hC) p),
      IsStoredJets J → ∀ c : Coefficients (puncturedMeasure (gluePunctures C T)) p V,
      IsGluedCoefficients P c R₀ B δ →
      ∃ η : puncturedSpace R (hN.isSpaced hC) p, ‖η‖ ≤ ε ∧
        (c.op J (gluedSection P hN + η) = 0 ∧ (∀ k, gluedFunctional P hN k η = 0) ∧
          ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖J.val η x‖ ≤ m) ∧
        ∀ ζ, c.op J (gluedSection P hN + ζ) = 0 → (∀ k, gluedFunctional P hN k ζ = 0) →
          (∀ᵐ x ∂puncturedMeasure (gluePunctures C T), ‖J.val ζ x‖ ≤ m) → ζ = η := by
  obtain ⟨S, hS₀, hS⟩ := exists_sup_bound_glued (fun k => (P k).jets)
    (fun k => (P k).isStoredJets)
  obtain ⟨M, δ₀, hδ₀, hinv⟩ := exists_inverse_glued P hp hR hP hreg B S
  obtain ⟨K, hK₀, hdef⟩ := exists_norm_op_gluedSection_le P hp hP (B := B)
  obtain ⟨cA, hcA, hdt⟩ := exists_norm_dt_le p R hC (G := G)
  set r : ℝ := (P false).coeff.radius with hr_def
  have hr : ∀ k, (P k).coeff.radius = r := fun k => by
    cases k
    exacts [rfl, hP.radius_eq]
  have hr₀ : 0 < r := (P false).coeff.radius_pos
  set M' : ℝ := |M| + 1
  set C' : ℝ := |B| + 1
  set L : ℝ := 1 + S
  set A : ℝ := cA * (‖(P false).sol‖ + ‖(P true).sol‖)
  have hA₀ : 0 ≤ A := by positivity
  obtain ⟨m, hm, hmr, hm8⟩ : ∃ m > 0, m ≤ r / 2 ∧ 8 * M' * C' * (1 + L) * (1 + A) * m ≤ 1 := by
    refine ⟨min (r / 2) (1 / (8 * M' * C' * (1 + L) * (1 + A))), lt_min (by positivity)
      (by positivity), min_le_left _ _, ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨m, hm, fun ε hε => ?_⟩
  obtain ⟨t, ht, htm, hte⟩ : ∃ t > 0, 2 * M' * (K * (t + t)) * (1 + L) ≤ m ∧
      2 * M' * (K * (t + t)) ≤ ε := by
    set D : ℝ := 4 * M' * (1 + K) * (1 + L)
    have hD : 0 < D := by positivity
    refine ⟨min m ε / D, div_pos (lt_min hm hε) hD, ?_, ?_⟩ <;>
      refine le_trans ?_ ((mul_div_cancel₀ (min m ε) hD.ne').le.trans
        (by first | exact min_le_left _ _ | exact min_le_right _ _)) <;>
      have h0 : 0 ≤ min m ε / D := (div_pos (lt_min hm hε) hD).le <;>
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ M' by positivity) h0)
        (show (0 : ℝ) ≤ L by positivity), mul_nonneg (show (0 : ℝ) ≤ M' by positivity) h0]
  refine ⟨min δ₀ t, lt_min hδ₀ ht, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hinv, hdef t ht] with T hT hinv hdef hN J hJ c hc
  have hval := ae_norm_val_gluedSection_le P hN hr hJ
  have hcr : c.radius = r := (hc.radius_eq false).trans (hr false)
  have hin : c.InBall J (gluedSection P hN) := by
    filter_upwards [hval] with x hx
    rw [mem_closedBall_zero_iff]
    linarith
  have hop : ‖c.op J (gluedSection P hN)‖ ≤ K * (t + t) :=
    (hdef hN J hJ c _ (lt_min hδ₀ ht).le hc hin).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_right _ _)) hK₀)
  -- the same jets with the uniform constant
  set J' : Jets (puncturedMeasure (gluePunctures C T)) p V
      (puncturedSpace R (hN.isSpaced hC) p) :=
    { J with supConst := S, supConst_nonneg := hS₀, ae_norm_val_le := hS T hT hN J hJ }
  obtain ⟨E, hE, hEn⟩ := hinv hN J' hJ le_rfl c _ (min_le_left _ _) hc hin
  have := (isClosed_puncturedSpace (hN.isSpaced hC) hR).completeSpace_coe
  obtain ⟨η, hη, ⟨hz, hl, hv⟩, huniq⟩ := GLUA.exists_zero_near J' c
    (ContinuousLinearMap.pi (gluedFunctional P hN)) (r₀ := r / 2) (C := C') (A := A) (L := L) hm hmr
    (hc.bound_le.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)))
    (hval.mono fun x hx => by rw [hcr]; linarith) (hdt P T hT hN J hJ).1
    ⟨hJ.norm_le.2.2.trans (le_add_of_nonneg_right hS₀),
      hJ.norm_le.1.trans (le_add_of_nonneg_right hS₀), le_add_of_nonneg_left zero_le_one⟩
    hin E hE (hEn.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) hm8
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop (by positivity))
      (by positivity)).trans htm)
  refine ⟨η, hη.trans ((mul_le_mul_of_nonneg_left hop (by positivity)).trans hte),
    ⟨hz, fun k => congrFun hl k, hv⟩, fun ζ h₁ h₂ h₃ => huniq ζ h₁ (funext h₂) h₃⟩

end FloerAnalysis.Punctured
