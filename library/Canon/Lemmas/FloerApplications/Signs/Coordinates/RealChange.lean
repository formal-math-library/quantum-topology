/-
Changes of frame that are real on the edges of the strip and the signs of the normal forms.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GaugeSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate

/-!
# Real changes of frame

A field of complex linear maps of the strip that keeps the real vectors on the edges carries
normal forms to normal forms, whose ends may have other angles.  So it pulls orientations back, and
two orientations differ through it by one sign.

## Main definitions

* `FarFloer.Signs.IsRealChange`: such fields, with limits at the ends.
* `FarFloer.Signs.HasChangeSign`: the sign by which two orientations differ through a field.

## Main results

* `FarFloer.Signs.IsRealChange.exists_hasChangeSign`: there is one.
* `FarFloer.Signs.IsRealChange.hasChangeSign_of_eq`: one framing determines it.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b a' b' : Fin d → ℝ}
  {E S S' S₀ S₀' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {l r : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A field of invertible complex linear maps of the strip, with the limits `l` and `r` at the left
and the right end, that keeps the real vectors on the edges. -/
structure IsRealChange (E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (l r : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ E strip
  isUnit : ∀ p ∈ strip, IsUnit (E p)
  commute : ∀ p ∈ strip, Commute (E p) (Gauge.mulI d)
  mem_realVectors : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ realVectors d, E p v ∈ realVectors d
  left : EndLimit E l (-1)
  right : EndLimit E r 1
  isUnit_left : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)
  isUnit_right : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (r s)

/-- Read through the field `E`, the signs `sgn'` are `η` times the signs `sgn`. -/
def HasChangeSign (a b a' b' : Fin d → ℝ) (E : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ) (η : ℤ) : Prop :=
  ∀ (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : StripBorder d), IsPotential a b S →
    IsPotential a' b' S' → Intertwines S' S E → IsModelFraming f S →
      sgn' S' (changeBorder E (fun p => Ring.inverse (E p)) f) = η * sgn S f

namespace IsRealChange

variable (hE : IsRealChange E l r)
include hE

/-- The inverse is smooth. -/
theorem contDiffOn_inverse : ContDiffOn ℝ ∞ (fun p => Ring.inverse (E p)) strip :=
  FloerAnalysis.Orientation.contDiffOn_inverse hE.contDiffOn hE.isUnit

/-- The change has bounded derivatives. -/
theorem hasBoundedDeriv : HasBoundedDeriv E strip :=
  hasBoundedDeriv_of_endLimits hE.contDiffOn hE.right hE.left

/-- The inverse has bounded derivatives. -/
theorem hasBoundedDeriv_inverse : HasBoundedDeriv (fun p => Ring.inverse (E p)) strip :=
  hasBoundedDeriv_of_endLimits hE.contDiffOn_inverse (hE.right.inverse hE.isUnit_right)
    (hE.left.inverse hE.isUnit_left)

/-- The change of sections. -/
def change : SectionChange (sectionSubmodule d) (targetSubmodule d) (stripForms d)
    (sectionSubmodule d) (targetSubmodule d) (stripForms d) :=
  fieldChange hE.hasBoundedDeriv hE.hasBoundedDeriv_inverse
    (fun p hp v => ⟨DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hE.isUnit p hp)) v,
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hE.isUnit p hp)) v⟩)
    fun p hp he v hv => ⟨hE.mem_realVectors p hp he v hv,
      inverse_mem_realVectors (hE.isUnit p hp) (hE.mem_realVectors p hp he) hv⟩

/-- The changed normal form. -/
theorem modelOperator_eq (hi : Intertwines S' S E) {u : ℝ × ℝ → Fin d → ℂ}
    (hu : u ∈ stripSections d) :
    modelOperator S' u = hE.change.out (modelOperator S (hE.change.back u)) := by
  show _ = fieldMul (fun p => Ring.inverse (E p)) (modelOperator S (fieldMul E u))
  rw [hi.operator_comp (hu.1.2.1.differentiableOn (by simp))]
  funext p
  by_cases hp : p ∈ strip
  · exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hE.isUnit p hp)) _).symm
  · simp [modelOperator, fieldOperator_of_notMem _ _ _ hp]

/-- A change that makes a potential of one potential makes potentials of all, continuously. -/
theorem exists_potentials (h₀ : IsPotential a b S₀) (h₀' : IsPotential a' b' S₀')
    (hi : Intertwines S₀' S₀ E) :
    ∃ Φ : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      (∀ S, IsPotential a b S → IsPotential a' b' (Φ S) ∧ Intertwines (Φ S) S E) ∧
      ∀ S : ℝ → _, IsSupContinuous S (Icc 0 1) →
        IsSupContinuous (fun τ => Φ (S τ)) (Icc 0 1) := by
  set H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => Ring.inverse (E p)
  refine ⟨fun S p => S₀' p + H p * (S p - S₀ p) * E p, fun S hS => ⟨isPotential_of_endLimits
    (h₀'.contDiffOn.add ((hE.contDiffOn_inverse.mul (hS.contDiffOn.sub h₀.contDiffOn)).mul
      hE.contDiffOn)) ?_ ?_, hE.contDiffOn, hE.commute, fun p hp => ?_⟩, fun S hS => ?_⟩
  · refine (h₀'.endLimit_left.add (((hE.left.inverse hE.isUnit_left).mul
      (hS.endLimit_left.sub h₀.endLimit_left)).mul hE.left)).congr_limit fun s _ => ?_
    simp
  · refine (h₀'.endLimit_right.add (((hE.right.inverse hE.isUnit_right).mul
      (hS.endLimit_right.sub h₀.endLimit_right)).mul hE.right)).congr_limit fun s _ => ?_
    simp
  · rw [mul_add, ← hi.eq p hp, mul_assoc, ← mul_assoc (E p),
      Ring.mul_inverse_cancel _ (hE.isUnit p hp), one_mul, sub_mul]
    abel
  · obtain ⟨C, hC⟩ := hE.hasBoundedDeriv.2 0
    obtain ⟨C', hC'⟩ := hE.hasBoundedDeriv_inverse.2 0
    intro τ₀ hτ₀ ε hε
    filter_upwards [hS τ₀ hτ₀ (ε / ((|C'| + 1) * (|C| + 1))) (by positivity)] with τ hτ p hp
    have h1 := hC p hp
    have h2 := hC' p hp
    rw [norm_iteratedFDerivWithin_zero] at h1 h2
    calc ‖S₀' p + H p * (S τ p - S₀ p) * E p - (S₀' p + H p * (S τ₀ p - S₀ p) * E p)‖
        = ‖H p * (S τ p - S τ₀ p) * E p‖ := by
          rw [add_sub_add_left_eq_sub, ← sub_mul, ← mul_sub, sub_sub_sub_cancel_right]
      _ ≤ ‖H p‖ * ‖S τ p - S τ₀ p‖ * ‖E p‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (|C'| + 1) * (ε / ((|C'| + 1) * (|C| + 1))) * (|C| + 1) := by
        gcongr
        · exact h2.trans ((le_abs_self _).trans (by linarith))
        · exact hτ p hp
        · exact h1.trans ((le_abs_self _).trans (by linarith))
      _ = ε := by field_simp

variable (ha : IsGeneric a) (hb : IsGeneric b) (h₀ : IsPotential a b S₀)

include ha hb h₀ in
/-- The changed border frames the changed normal form. -/
theorem isModelFraming (hi : Intertwines S₀' S₀ E) {f : StripBorder d}
    (hf : IsModelFraming f S₀) :
    IsModelFraming (changeBorder E (fun p => Ring.inverse (E p)) f) S₀' :=
  hE.change.isFraming ⟨((stripModel d).realises a b _ ha hb h₀).isLinearMap,
    fun u hu => ((stripModel d).realises a b _ ha hb h₀).mapsTo ⟨u, hu⟩,
    fun _ hu => hE.modelOperator_eq hi hu⟩ hf

variable {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  (ha' : IsGeneric a') (hb' : IsGeneric b') (h₀' : IsPotential a' b' S₀')
  (hi : Intertwines S₀' S₀ E) (hs : IsModelSign a b sgn) (hs' : IsModelSign a' b' sgn')

include ha hb ha' hb' h₀ h₀' hi hs hs' in
/-- **Two orientations differ through a change by one sign.** -/
theorem exists_hasChangeSign :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ HasChangeSign a b a' b' E sgn sgn' η := by
  obtain ⟨Φ, hΦ, hΦc⟩ := hE.exists_potentials h₀ h₀' hi
  obtain ⟨η, hη, h⟩ := hs.exists_eq_mul (stripModel d) ha hb (hs'.pullback (stripModel d) ha hb
    hE.change Φ (fun S hS => (hΦ S hS).1) hΦc fun S hS u hu => hE.modelOperator_eq (hΦ S hS).2 hu)
  refine ⟨η, hη, fun S S' f hS hS' hi' hf => ?_⟩
  rw [← h S f hS hf]
  refine hs'.congr ha' hb' (hΦ S hS).1 (fun p hp => ?_)
    (hE.isModelFraming ha hb hS (hΦ S hS).2 hf)
  have e := (hi'.eq p hp).symm.trans ((hΦ S hS).2.eq p hp)
  calc S' p = Ring.inverse (E p) * (E p * S' p) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ (hE.isUnit p hp), one_mul]
    _ = Φ S p := by rw [e, ← mul_assoc, Ring.inverse_mul_cancel _ (hE.isUnit p hp), one_mul]

include ha hb ha' hb' h₀ h₀' hi hs hs' in
/-- One framing determines the sign. -/
theorem hasChangeSign_of_eq {f : StripBorder d} (hf : IsModelFraming f S₀) {η : ℤ}
    (he : sgn' S₀' (changeBorder E (fun p => Ring.inverse (E p)) f) = η * sgn S₀ f) :
    HasChangeSign a b a' b' E sgn sgn' η := by
  obtain ⟨θ, -, h⟩ := hE.exists_hasChangeSign ha hb h₀ ha' hb' h₀' hi hs hs'
  have e := (h S₀ S₀' f h₀ h₀' hi hf).symm.trans he
  rcases hs.eq_one_or _ _ h₀ hf with e1 | e1 <;> simp only [e1, mul_one, mul_neg, neg_inj] at e <;>
    exact e ▸ h

end IsRealChange

end FarFloer.Signs

end
