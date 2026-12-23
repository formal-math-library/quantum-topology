/-
The patching at the middle corner for every lead field and every length.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerMoves
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceInverse
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.OperatorMap

/-!
# The patching at the middle corner of a lead field

For a lead field that is bounded, continuous inside the strip and a square root of minus one there,
and a neck of length at least ten, it is the patching of that field and length; the bound of the
field does not matter.  Otherwise it is that of the field `i` and the length ten.

## Main definitions

* `FarFloer.Signs.cornerPatching`: the patching.

## Main results

* `FarFloer.Signs.cornerPatching_eq`: for long necks it is that of the field.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured
open scoped ENNReal NNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a a' : ℝ}

/-- The maps of right-hand sides at the corner do not depend on the bound. -/
theorem cornerValue_congr (hA : IsBoundedLead A a) (hA' : IsBoundedLead A a') :
    (cornerExtensionValue hA : Lp (Fin d → ℂ) p _ →L[ℝ] _) = cornerExtensionValue hA' ∧
      (cornerRestrictionValue hA : Lp (Fin d → ℂ) p _ →L[ℝ] _) = cornerRestrictionValue hA' :=
  ⟨ContinuousLinearMap.ext fun f => Lp.ext
      ((coeFn_cornerExtensionValue hA f).trans (coeFn_cornerExtensionValue hA' f).symm),
    ContinuousLinearMap.ext fun g => Lp.ext
      ((coeFn_cornerRestrictionValue hA g).trans (coeFn_cornerRestrictionValue hA' g).symm)⟩

/-- Nor does the patching. -/
theorem cornerPatchingOn_congr (hA : IsBoundedLead A a) (hA' : IsBoundedLead A a')
    (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w) {T : ℝ} (hT : 10 ≤ T) :
    cornerPatchingOn (p := p) hA hsq hT = cornerPatchingOn hA' hsq hT := by
  obtain ⟨e₁, e₂⟩ := cornerValue_congr (p := p) hA hA'
  unfold cornerPatchingOn
  congr 1

/-- The field `i` is a bounded lead and squares to minus one. -/
theorem isBoundedLead_mulI (d : ℕ) :
    IsBoundedLead (fun _ => Gauge.mulI d) 1 ∧
      ∀ x ∈ interior strip, ∀ w, (fun _ : ℝ × ℝ => Gauge.mulI d) x (Gauge.mulI d w) = -w :=
  ⟨⟨continuousOn_const, fun _ _ => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [norm_mulI, one_mul]⟩, fun _ _ w => by
    show Gauge.mulI d (Gauge.mulI d w) = -w
    rw [Gauge.mulI_apply, Gauge.mulI_apply, smul_smul, Complex.I_mul_I, neg_one_smul]⟩

open Classical in
/-- **The patching at the middle corner** of the lead field `A` and the length `T`, strip first. -/
def cornerPatching (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) :
    Patching (StripW d) (TriangleW d) (TriangleW d) (StripE d) (TriangleE d) (TriangleE d) :=
  if h : 10 ≤ T ∧ (∃ a, IsBoundedLead A a) ∧ ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w then
    cornerPatchingOn h.2.1.choose_spec h.2.2 h.1
  else cornerPatchingOn (isBoundedLead_mulI d).1 (isBoundedLead_mulI d).2 (le_refl (10 : ℝ))

/-- For long necks it is that of the field. -/
theorem cornerPatching_eq (hA : IsBoundedLead A a)
    (hsq : ∀ x ∈ interior strip, ∀ w, A x (A x w) = -w) {T : ℝ} (hT : 10 ≤ T) :
    cornerPatching A T = cornerPatchingOn hA hsq hT := by
  rw [cornerPatching, dif_pos ⟨hT, ⟨a, hA⟩, hsq⟩]
  exact cornerPatchingOn_congr _ hA hsq hT

end FarFloer.Signs
