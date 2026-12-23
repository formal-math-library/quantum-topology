/-
The normal forms realised in sections of class `W^{1,4}`.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.ModelRealised

/-!
# Normal forms in `W^{1,4}`

One exponent above two is fixed.  In sections of class `W^{1,4}` with real values on the edges the
normal forms are realised by Fredholm operators, continuously in the potential, and the value at a
point is a functional that depends continuously on the point in norm.

## Main definitions

* `FloerAnalysis.Orientation.StripW`, `FloerAnalysis.Orientation.StripE`: the Banach spaces.
* `FloerAnalysis.Orientation.realisation`: the realisation of decaying sections in them.
* `FloerAnalysis.Orientation.modelMap`: the operator of a potential.
* `FloerAnalysis.Orientation.evaluation`: the value at a point.

## Main results

* `FloerAnalysis.Orientation.stripModel`: the normal forms are realised.
* `FloerAnalysis.Orientation.continuousOn_evaluation`: evaluations are continuous in norm.
-/

open Set MeasureTheory HeegaardFloer
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.Orientation

instance instFactOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The exponent four exceeds two. -/
theorem two_lt_four : (2 : ℝ≥0∞) < 4 := by norm_num

/-- The exponent four is finite. -/
theorem four_ne_top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num

/-- The sections of class `W^{1,4}` with real values on the edges. -/
abbrev StripW (d : ℕ) : Type := ↥(TR.StripSections d 4)

/-- The right-hand sides of class `L⁴`. -/
abbrev StripE (d : ℕ) : Type := ↥(Lp (Fin d → ℂ) 4 stripVolume)

/-- The zero form is admitted. -/
theorem zero_mem_stripForms {d : ℕ} : (fun _ => (0 : ℝ)) ∈ stripForms d :=
  ⟨(0, 0), 0, ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, rfl⟩

variable (d : ℕ)

/-- The sections of class `W^{1,4}` are complete. -/
instance instCompleteStripW : CompleteSpace (StripW d) :=
  completeSpace_stripBoundarySpace (V := Fin d → ℂ) two_lt_four four_ne_top
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)

/-- The decaying sections realised in `W^{1,4}` and `L⁴`. -/
def realisation : Realisation (sectionSubmodule d) (targetSubmodule d) (stripForms d) (StripW d)
    (StripE d) :=
  stripRealisation two_lt_four four_ne_top

/-- The operator of a potential between these spaces. -/
def modelMap (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : StripW d →L[ℝ] StripE d :=
  TR.linOperator (fun _ => Gauge.mulI d) S

/-- The normal forms are realised by Fredholm operators, continuously in the potential. -/
theorem stripModel : ModelRealisation (realisation d) (modelMap d) :=
  modelRealisation two_lt_four four_ne_top

open Classical in
/-- The value at a point of the strip, zero off it. -/
def evaluation (q : ℝ × ℝ) : StripW d →L[ℝ] (Fin d → ℂ) :=
  if h : q ∈ strip then evalAt two_lt_four four_ne_top ⟨q, h⟩ else 0

/-- On a decaying section the evaluation gives its value. -/
theorem evaluation_emb {q : ℝ × ℝ} (hq : q ∈ strip) (u : sectionSubmodule d) :
    evaluation d q ((realisation d).emb u) = (u : ℝ × ℝ → Fin d → ℂ) q := by
  rw [evaluation, dif_pos hq]
  exact evalAt_sectionEmb two_lt_four four_ne_top ⟨q, hq⟩ u

/-- The evaluations depend continuously on the point, in norm. -/
theorem continuousOn_evaluation : ContinuousOn (evaluation d) strip := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_evalAt two_lt_four four_ne_top).congr fun q => ?_
  rw [domRestrict_apply, evaluation, dif_pos q.2]

end FloerAnalysis.Orientation
