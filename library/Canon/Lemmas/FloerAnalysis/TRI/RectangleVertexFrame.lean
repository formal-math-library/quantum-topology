/-
Glued sections read in the frame of the rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueInverse
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandEquation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexGlue
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexFrame.Basic

/-!
# The frame of the rectangle on a glued strip

A translation carries the strip without the punctures `C` to that without their translates and
changes neither the measure nor the scales, so it moves sections and values of the equation
unchanged.  When one of two glued pieces brings no punctures, this identifies the glued strip with
the strip of the other piece, the frame in which the chart families of a rectangle and a disc are
glued.  There the glued equation is that of the rectangles of nearby heights (Ozsváth and Szabó,
proof of Theorem 8.16).

## Main definitions

* `FloerAnalysis.Punctured.frameSections`: glued sections in the frame of the piece with punctures.
* `FloerAnalysis.Punctured.HasGluedBandZeros`: the glued zeros of the band equation.

## Main results

* `FloerAnalysis.Punctured.rep_shiftSections_translate`: the values of a translated section.
* `FloerAnalysis.Punctured.rep_frameSections_gluedSection`: the values of the spliced section.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped Manifold ContDiff Real ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {C C' : Finset ℝ} {τ : ℝ}

/-! ### Translations -/

section Moved

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [CompleteSpace V]

end Moved

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C} {hC' : IsSpaced C'}

/-! ### The frame -/

variable {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {j : Bool} {T : ℝ}

variable {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k))

/-- The values of the spliced section in the frame of the piece `j`: its own zero and that of the
other piece moved out by twice the length of the neck. -/
theorem rep_frameSections_gluedSection (hC₀ : C (!j) = ∅) (hN : IsLongNeck C T) :
    EqOn (rep (frameSections hC hC₀ hN (gluedSection P hN)))
      (fun q => spliceCut T j (q.2 + glueShift T j) • rep (P j).sol q +
        spliceCut T (!j) (q.2 + glueShift T j) • rep (P !j).sol (discMove j T q))
      (puncturedStrip (C j)) := by
  intro q hq
  have hq' : q + (0, glueShift T j) ∈ puncturedStrip (gluePunctures C T) := by
    rw [← moveTime_frame]
    exact (moveTime_mem_puncturedStrip_iff
      (image_translate_symm (gluePunctures_eq_image hC₀)) q).2 hq
  have hk : ∀ k, rep (shiftSections (hC' := hN.isSpaced hC) (hN.isShiftCut_splice k) (P k).sol)
      (q + (0, glueShift T j)) = spliceCut T k (q.2 + glueShift T j) •
        rep (P k).sol (q + (0, glueShift T j - glueShift T k)) := fun k => by
    have hs : ∀ x ∈ puncturedStrip (gluePunctures C T), moveTime (glueShift T k) x ∈ strip :=
      fun x hx => ⟨by simpa [moveTime] using hx.1.1, mem_univ _⟩
    have hsub : ∀ x ∈ puncturedStrip (gluePunctures C T),
        moveTime (glueShift T k) x ∈ puncturedStrip (C k) := fun x hx =>
      ⟨hs x hx, fun c hc => by
        rw [← add_sub_cancel_right c (glueShift T k), cornerSize_moveTime]
        exact hx.2 _ (mem_gluePunctures_of_mem (k := k) (by simpa using hc))⟩
    refine ((eqOn_puncturedStrip_of_ae (f := rep (shiftSections (hN.isShiftCut_splice k)
        (P k).sol)) (g := fun x => spliceCut T k x.2 • rep (P k).sol (moveTime (glueShift T k) x))
      (rep_shiftSections_ae _ _) (continuousOn_rep _) ?_) hq').trans ?_
    · exact ((isCutoff_spliceCut T k).contDiff.continuous.comp continuous_snd).continuousOn.smul
        ((continuousOn_rep _).comp (by unfold moveTime; fun_prop) hsub)
    · have e : q + (0, glueShift T j - glueShift T k) =
          (q.1, q.2 + glueShift T j - glueShift T k) := by ext <;> simp [add_sub_assoc]
      rw [e]
      simp [moveTime]
  rw [rep_frameSections, gluedSection, map_sum, Finset.sum_apply, sum_bool_eq _ j, hk, hk,
    sub_self, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero]
  simp only [discMove]
  congr 3
  cases j <;> simp [glueShift, GLUA.pieceShift]

/-- On a band short against the neck the spliced section is the zero of the piece `j`. -/
theorem ae_frameSections_gluedSection_eq_sol (hC₀ : C (!j) = ∅) (hN : IsLongNeck C T) {Rb : ℝ}
    (hRb : Rb < T - 2) :
    ∀ᵐ x ∂puncturedMeasure (C j), |x.2| ≤ Rb →
      (frameSections hC hC₀ hN (gluedSection P hN) : Lp (TR.Jet d) p (puncturedMeasure (C j))) x =
        ((P j).sol : Lp (TR.Jet d) p (puncturedMeasure (C j))) x := by
  have h := gluePunctures_eq_image (T := T) hC₀
  have hsum := Lp.coeFn_add
    (shiftJets (hN.isShiftCut_splice j) ((P j).sol : Lp (TR.Jet d) p (puncturedMeasure (C j))))
    (shiftJets (hN.isShiftCut_splice !j)
      ((P !j).sol : Lp (TR.Jet d) p (puncturedMeasure (C !j))))
  have hcoe : (gluedSection P hN : Lp (TR.Jet d) p (puncturedMeasure (gluePunctures C T))) =
      shiftJets (hN.isShiftCut_splice j) ((P j).sol : Lp (TR.Jet d) p (puncturedMeasure (C j))) +
        shiftJets (hN.isShiftCut_splice !j)
          ((P !j).sol : Lp (TR.Jet d) p (puncturedMeasure (C !j))) := by
    rw [gluedSection, sum_bool_eq _ j, Submodule.coe_add, coe_shiftSections, coe_shiftSections]
  rw [frameSections, coe_shiftSections, hcoe]
  filter_upwards [coeFn_shiftJets_translate (image_translate_symm h)
      (shiftJets (hN.isShiftCut_splice j) ((P j).sol : Lp (TR.Jet d) p (puncturedMeasure (C j))) +
        shiftJets (hN.isShiftCut_splice !j)
          ((P !j).sol : Lp (TR.Jet d) p (puncturedMeasure (C !j)))),
    ae_moveTime hsum (C j) (-glueShift T j),
    ae_moveTime (coeFn_shiftJets (hN.isShiftCut_splice j)
      ((P j).sol : Lp (TR.Jet d) p (puncturedMeasure (C j)))) (C j) (-glueShift T j),
    ae_moveTime (coeFn_shiftJets (hN.isShiftCut_splice !j)
      ((P !j).sol : Lp (TR.Jet d) p (puncturedMeasure (C !j)))) (C j) (-glueShift T j)]
    with x e₁ e₂ e₃ e₄ hx
  rw [e₁, e₂, Pi.add_apply, e₃, e₄]
  set y := moveTime (-glueShift T j) x with hy
  have hy₂ : y.2 = x.2 + glueShift T j := by simp [hy, moveTime]
  have hcuts : (spliceCut T j y.2 = 1 ∧ deriv (spliceCut T j) y.2 = 0) ∧
      spliceCut T (!j) y.2 = 0 ∧ deriv (spliceCut T !j) y.2 = 0 := by
    have := abs_le.1 hx
    obtain ⟨hl, hr⟩ := spliceCut_eq T (t := y.2)
    cases j
    · exact hl (by rw [hy₂]; simp [glueShift]; linarith)
    · exact hr (by rw [hy₂]; simp [glueShift]; linarith)
  obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := hcuts
  have hratio : (scale (gluePunctures C T) y : ℂ) * unscale (C j) (moveTime (glueShift T j) y) =
      1 := by
    exact_mod_cast scaleRatio_translate h y
  have hback : moveTime (glueShift T j) y = x := by rw [hy, moveTime_moveTime_neg]
  rw [hback] at hratio ⊢
  simp [shiftField, a₁, a₂, b₁, b₂, hback, hratio, jetPull_one]

/-! ### Glued zeros -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- At every long neck exactly one height near `h + c₀` and one increment with small values solve
the band equation of the glued chart family with both normalisations zero, and they tend to
`h + c₀` and zero with the length of the neck. -/
def HasGluedBandZeros (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k))
    (hC₀ : C (!j) = ∅) (h : ℝ) (Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q)
    (c₀ : ℝ) : Prop :=
  ∃ m > 0, ∀ ε > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck C T,
    ∃ (t : ℝ) (η : PuncturedSections d (hN.isSpaced hC) p), |t - c₀| ≤ ε ∧ ‖η‖ ≤ ε ∧
      rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, t), frameSections hC hC₀ hN (gluedSection P hN + η)) = 0 ∧
      (∀ k, gluedFunctional P hN k η = 0) ∧
      ∀ t' ζ, |t' - c₀| ≤ m →
        rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          ((0, t'), frameSections hC hC₀ hN (gluedSection P hN + ζ)) = 0 →
        (∀ k, gluedFunctional P hN k ζ = 0) → (∀ q, ‖rep ζ q‖ ≤ m) → t' = t ∧ ζ = η

end FloerAnalysis.Punctured
