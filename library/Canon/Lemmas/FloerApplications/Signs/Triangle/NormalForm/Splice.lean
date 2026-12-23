/-
The spaces of the triangle patched from the triangle and a strip at one of the two outer ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Patch
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceCuts
import Canon.Lemmas.FloerAnalysis.TRI.DiscPiece
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest

/-!
# The patching at an outer end of the triangle

The strip without the origin is patched from itself and a strip moved to the time `2 σ T`, by the
cut-offs of the time `σ t`.  For operators whose fields agree where the pieces are seen the
patching commutes with the operators up to a multiple of `1 / T`.

## Main definitions

* `FarFloer.Signs.latePatching`, `FarFloer.Signs.timePatching`: the patchings.

## Main results

* `FarFloer.Signs.exists_isPatched_latePatching`,
  `FarFloer.Signs.exists_isPatched_timePatching_lead`: they are fine for wide windows.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured
open scoped ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ : ℤˣ} {U T : ℝ}

/-- Near the origin the cut-offs of a long neck are constant. -/
theorem side_eq_near (hU : T ≤ U) (hT : 4 ≤ T) {t : ℝ} (ht : |t| ≤ 1) :
    sideCut σ U T false t = 1 ∧ sideCut σ U T true t = 0 ∧ sidePart σ U T false t = 1 ∧
      sidePart σ U T true t = 0 :=
  side_of_lt hT (lt_of_le_of_lt ((le_abs_self _).trans_eq (by rw [abs_mul, abs_coe_units, one_mul]))
    (show |t| < 2 * U - 3 * T / 2 by linarith))

/-- The insertion of the triangle. -/
theorem isShiftCut_sideCut_triangle (hU : T ≤ U) (hT : 4 ≤ T) :
    IsShiftCut ({0} : Finset ℝ) {0} (sideCut σ U T false) 0 :=
  isShiftCut_zero (isCutoff_side (isCutoff_insCut T false) σ _) fun _ ht =>
    (side_eq_near hU hT ht).1.trans (side_eq_near hU hT (by simp)).1.symm

/-- The restriction to the triangle. -/
theorem isShiftCut_sidePart_triangle (hU : T ≤ U) (hT : 4 ≤ T) :
    IsShiftCut ({0} : Finset ℝ) {0} (sidePart σ U T false) 0 :=
  isShiftCut_zero (isCutoff_side (isCutoff_partCut T false) σ _) fun _ ht =>
    (side_eq_near hU hT ht).2.2.1.trans (side_eq_near hU hT (by simp)).2.2.1.symm

/-- The insertion of the strip. -/
theorem isShiftCut_sideCut_strip (hU : T ≤ U) (hT : 4 ≤ T) :
    IsShiftCut (∅ : Finset ℝ) {0} (sideCut σ U T true) (sideShift σ U) :=
  isShiftCut_empty (isCutoff_side (isCutoff_insCut T true) σ _) _ fun _ ht =>
    (side_eq_near hU hT ht).2.1

/-- The restriction to the strip. -/
theorem isShiftCut_sidePart_strip (hU : T ≤ U) (hT : 4 ≤ T) :
    IsShiftCut ({0} : Finset ℝ) ∅ (fun t => sidePart σ U T true (t + sideShift σ U))
      (-sideShift σ U) :=
  (isShiftCut_empty (isCutoff_side (isCutoff_partCut T true) σ _) _
    fun _ ht => (side_eq_near hU hT ht).2.2.2).symm

/-- The cut-offs of the partition on the strip without the origin. -/
theorem isShiftCut_sidePart_self (hU : T ≤ U) (hT : 4 ≤ T) (k : Bool) :
    IsShiftCut ({0} : Finset ℝ) {0} (sidePart σ U T k) 0 :=
  isShiftCut_zero (isCutoff_side (isCutoff_partCut T k) σ _) fun t ht => by
    cases k
    · exact (side_eq_near hU hT ht).2.2.1.trans (side_eq_near hU hT (by simp)).2.2.1.symm
    · exact (side_eq_near hU hT ht).2.2.2.trans (side_eq_near hU hT (by simp)).2.2.2.symm

/-- The whole cut-off. -/
theorem isShiftCut_one : IsShiftCut ({0} : Finset ℝ) {0} (fun _ : ℝ => 1) 0 :=
  isShiftCut_zero ⟨contDiff_const, fun _ => (abs_one).le, 0, fun t => by simp⟩ fun _ _ => rfl

/-- Restricting to both pieces and inserting gives back every section. -/
theorem side_sum_jets (hU : T ≤ U) (hT : 4 ≤ T)
    (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure ({0} : Finset ℝ))) :
    shiftJets (isShiftCut_sideCut_triangle (σ := σ) hU hT)
        (shiftJets (isShiftCut_sidePart_triangle (σ := σ) hU hT) ξ) +
      shiftJets (isShiftCut_sideCut_strip (σ := σ) hU hT)
        (shiftJets (isShiftCut_sidePart_strip (σ := σ) hU hT) ξ) = ξ := by
  have hone : (fun t => sidePart σ U T false t + sidePart σ U T true t) = fun _ => 1 :=
    funext fun t => by rw [add_comm]; exact partCut_add T _
  have e₀ : (fun t => sideCut σ U T false t * sidePart σ U T false (t - 0)) =
      sidePart σ U T false :=
    funext fun t => by rw [sub_zero]; exact congrFun (sideCut_mul_sidePart σ U T false) t
  have e₁ : (fun t => sideCut σ U T true t * sidePart σ U T true
      (t - sideShift σ U + sideShift σ U)) =
      sidePart σ U T true :=
    funext fun t => by rw [sub_add_cancel]; exact congrFun (sideCut_mul_sidePart σ U T true) t
  have h₀ : IsShiftCut ({0} : Finset ℝ) {0}
      (fun t => sideCut σ U T false t * sidePart σ U T false (t - 0)) (0 + 0) := by
    rw [e₀, add_zero]; exact isShiftCut_sidePart_self hU hT false
  have h₁ : IsShiftCut ({0} : Finset ℝ) {0}
      (fun t => sideCut σ U T true t * sidePart σ U T true (t - sideShift σ U + sideShift σ U))
      (-sideShift σ U + sideShift σ U) := by
    rw [e₁, neg_add_cancel]; exact isShiftCut_sidePart_self hU hT true
  rw [shiftJets_shiftJets (isShiftCut_sidePart_triangle hU hT)
      (isShiftCut_sideCut_triangle hU hT) h₀,
    shiftJets_shiftJets (isShiftCut_sidePart_strip hU hT) (isShiftCut_sideCut_strip hU hT) h₁]
  calc _ = shiftJets (isShiftCut_sidePart_self (σ := σ) hU hT false) ξ +
        shiftJets (isShiftCut_sidePart_self (σ := σ) hU hT true) ξ := by
          congr! 3
          · exact add_zero _
          · exact neg_add_cancel _
    _ = shiftJets isShiftCut_one ξ := by
          rw [shiftJets_add _ _ (hone.symm ▸ isShiftCut_one)]
          congr! 2
    _ = ξ := shiftJets_one isShiftCut_one ξ

/-- The same for right-hand sides. -/
theorem side_sum_value (hU : T ≤ U) (hT : 4 ≤ T)
    (f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) :
    shiftValue (isShiftCut_sideCut_triangle (σ := σ) hU hT)
        (shiftValue (isShiftCut_sidePart_triangle (σ := σ) hU hT) f) +
      shiftValue (isShiftCut_sideCut_strip (σ := σ) hU hT)
        (shiftValue (isShiftCut_sidePart_strip (σ := σ) hU hT) f) = f := by
  have hone : (fun t => sidePart σ U T false t + sidePart σ U T true t) = fun _ => 1 :=
    funext fun t => by rw [add_comm]; exact partCut_add T _
  have e₀ : (fun t => sideCut σ U T false t * sidePart σ U T false (t - 0)) =
      sidePart σ U T false :=
    funext fun t => by rw [sub_zero]; exact congrFun (sideCut_mul_sidePart σ U T false) t
  have e₁ : (fun t => sideCut σ U T true t * sidePart σ U T true
      (t - sideShift σ U + sideShift σ U)) =
      sidePart σ U T true :=
    funext fun t => by rw [sub_add_cancel]; exact congrFun (sideCut_mul_sidePart σ U T true) t
  have h₀ : IsShiftCut ({0} : Finset ℝ) {0}
      (fun t => sideCut σ U T false t * sidePart σ U T false (t - 0)) (0 + 0) := by
    rw [e₀, add_zero]; exact isShiftCut_sidePart_self hU hT false
  have h₁ : IsShiftCut ({0} : Finset ℝ) {0}
      (fun t => sideCut σ U T true t * sidePart σ U T true (t - sideShift σ U + sideShift σ U))
      (-sideShift σ U + sideShift σ U) := by
    rw [e₁, neg_add_cancel]; exact isShiftCut_sidePart_self hU hT true
  rw [shiftValue_shiftValue (isShiftCut_sidePart_triangle hU hT)
      (isShiftCut_sideCut_triangle hU hT) h₀,
    shiftValue_shiftValue (isShiftCut_sidePart_strip hU hT) (isShiftCut_sideCut_strip hU hT) h₁]
  calc _ = shiftValue (isShiftCut_sidePart_self (σ := σ) hU hT false) f +
        shiftValue (isShiftCut_sidePart_self (σ := σ) hU hT true) f := by
          congr! 3
          · exact add_zero _
          · exact neg_add_cancel _
    _ = shiftValue isShiftCut_one f := by
          rw [shiftValue_add _ _ (hone.symm ▸ isShiftCut_one)]
          congr! 2
    _ = f := shiftValue_one isShiftCut_one f

/-- The bound of a moved section of the normal forms. -/
theorem norm_shiftSections_le {C C' : Finset ℝ} {hC : IsSpaced C} {hC' : IsSpaced C'}
    {χ : ℝ → ℝ} {τ : ℝ} (h : IsShiftCut C C' χ τ) {K : ℝ} (hK : ∀ t, |deriv χ t| ≤ K) :
    ‖(shiftSections h : PuncturedSections d hC p →L[ℝ] PuncturedSections d hC' p)‖ ≤
      (1 + 2 * √(1 + 9 * C.card) + K) * (1 + 9 * C'.card) := by
  have hb := norm_shiftJets_le (V := Fin d → ℂ) (p := p) h hK
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hb) fun ξ => ?_
  rw [Submodule.coe_norm, coe_shiftSections]
  exact ContinuousLinearMap.le_of_opNorm_le _ hb _

/-- The bound of a moved right-hand side of the normal forms. -/
theorem norm_shiftTargets_le {C C' : Finset ℝ} {χ : ℝ → ℝ} {τ : ℝ} (h : IsShiftCut C C' χ τ) :
    ‖(shiftValue h : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] _)‖ ≤
      √(1 + 9 * C.card) * (1 + 9 * C'.card) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  refine ((shiftValue h).le_opNorm f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  exact norm_shiftValue_le h

variable (d p σ) in
/-- The strip without the origin patched from itself and a strip moved to the time `2 σ U`, by a
window of scale `T` that ends at `σ t = 2 U - T / 2`. -/
def latePatching (hU : T ≤ U) (hT : 4 ≤ T) :
    Patching (PuncturedSections d isSpaced_zero p) (PuncturedSections d isSpaced_empty p)
      (PuncturedSections d isSpaced_zero p)
      (Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)))
      (Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ)))
      (Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) where
  cutW := shiftSections (isShiftCut_sideCut_triangle (σ := σ) hU hT)
  cutW' := shiftSections (isShiftCut_sideCut_strip (σ := σ) hU hT)
  resW := shiftSections (isShiftCut_sidePart_triangle (σ := σ) hU hT)
  resW' := shiftSections (isShiftCut_sidePart_strip (σ := σ) hU hT)
  cutE := shiftValue (isShiftCut_sideCut_triangle (σ := σ) hU hT)
  cutE' := shiftValue (isShiftCut_sideCut_strip (σ := σ) hU hT)
  resE := shiftValue (isShiftCut_sidePart_triangle (σ := σ) hU hT)
  resE' := shiftValue (isShiftCut_sidePart_strip (σ := σ) hU hT)
  sum_W _ := Subtype.ext (side_sum_jets hU hT _)
  sum_E f := side_sum_value hU hT f

variable (d p) in
/-- **The patching is fine.**  There are a bound and a constant such that for all long necks and
operators with lead fields bounded by `a` whose fields agree where the pieces are seen the patching
commutes with them up to the constant over the length. -/
theorem exists_isPatched_latePatching {a : ℝ} (ha : 0 ≤ a) :
    ∃ c K : ℝ, 1 ≤ c ∧ 0 ≤ K ∧ ∀ (σ : ℤˣ) (U T : ℝ) (hU : T ≤ U) (hT : 4 ≤ T)
      (A A₁ A₂ B B₁ B₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (L L₁ : PuncturedSections d isSpaced_zero p →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)))
      (L₂ : PuncturedSections d isSpaced_empty p →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))),
      IsLeadMap A B L → IsLeadMap A₁ B₁ L₁ → IsLeadMap A₂ B₂ L₂ →
      (∀ x ∈ interior strip, ∀ v, ‖A x v‖ ≤ a * ‖v‖ ∧ ‖A₁ x v‖ ≤ a * ‖v‖ ∧ ‖A₂ x v‖ ≤ a * ‖v‖) →
      (∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 2 * U - T / 2 → A x = A₁ x) →
      (∀ x ∈ interior strip, 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
        A x = A₂ (moveTime (sideShift σ U) x)) →
      (∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 2 * U - T / 2 → B x = B₁ x) →
      (∀ x ∈ interior strip, 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
        B x = B₂ (moveTime (sideShift σ U) x)) →
        (latePatching d p σ hU hT).IsPatched L L₁ L₂ c (K / T) := by
  obtain ⟨K, hK0, hK⟩ := exists_slope_sideCut
  refine ⟨(1 + 2 * √10 + K) * 10, a * (K * 10), ?_, by positivity,
    fun σ U T hU hT A A₁ A₂ B B₁ B₂ L L₁ L₂ hL hL₁ hL₂ hA g₁ g₂ h₁ h₂ => ?_⟩
  · nlinarith [Real.sqrt_nonneg 10]
  have hT0 : 0 < T := by linarith
  have hsl : ∀ k t, |deriv (sideCut σ U T k) t| ≤ K / T ∧ |deriv (sidePart σ U T k) t| ≤ K / T :=
    fun k t => by
      have := hK σ U T k t
      rwa [abs_of_pos hT0] at this
  have hs' : ∀ t, |deriv (fun t => sidePart σ U T true (t + sideShift σ U)) t| ≤ K / T :=
      fun t => by
    rw [deriv_comp_add_const]; exact (hsl true _).2
  have hKT : K / T ≤ K := div_le_self hK0 (by linarith)
  have hn : ∀ {C C' : Finset ℝ}, C.card ≤ 1 → C'.card ≤ 1 →
      (1 + 2 * √(1 + 9 * C.card) + K / T) * (1 + 9 * C'.card) ≤ (1 + 2 * √10 + K) * 10 ∧
        √(1 + 9 * C.card) * (1 + 9 * C'.card) ≤ (1 + 2 * √10 + K) * 10 := by
    intro C C' h h'
    have a : (C.card : ℝ) ≤ 1 := by exact_mod_cast h
    have a' : (C'.card : ℝ) ≤ 1 := by exact_mod_cast h'
    have b : √(1 + 9 * (C.card : ℝ)) ≤ √10 := Real.sqrt_le_sqrt (by linarith)
    constructor <;> refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity) <;>
      linarith [Real.sqrt_nonneg 10]
  have hsec : ∀ {C C' : Finset ℝ} {hC : IsSpaced C} {hC' : IsSpaced C'} {χ : ℝ → ℝ} {τ : ℝ}
      (h : IsShiftCut C C' χ τ), C.card ≤ 1 → C'.card ≤ 1 → (∀ t, |deriv χ t| ≤ K / T) →
      ‖(shiftSections h : PuncturedSections d hC p →L[ℝ] PuncturedSections d hC' p)‖ ≤
        (1 + 2 * √10 + K) * 10 := fun h a a' hs => (norm_shiftSections_le h hs).trans (hn a a').1
  have hval : ∀ {C C' : Finset ℝ} {χ : ℝ → ℝ} {τ : ℝ}
      (h : IsShiftCut C C' χ τ), C.card ≤ 1 → C'.card ≤ 1 →
      ‖(shiftValue h : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] _)‖ ≤
        (1 + 2 * √10 + K) * 10 := fun h a a' => (norm_shiftTargets_le h).trans (hn a a').2
  have hcomm : ∀ {C C' : Finset ℝ}, C'.card ≤ 1 → ∀ b : ℝ,
      0 ≤ b → a * (K / T * (1 + 9 * C'.card)) * b ≤ a * (K * 10) / T * b := by
    intro C C' h b hb
    have h' : (C'.card : ℝ) ≤ 1 := by exact_mod_cast h
    rw [mul_div_assoc, mul_div_right_comm K 10 T]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) ha) hb
  have c1 : ({0} : Finset ℝ).card ≤ 1 := by simp
  have c0 : (∅ : Finset ℝ).card ≤ 1 := by simp
  refine ⟨by nlinarith [Real.sqrt_nonneg 10],
    ⟨hsec (isShiftCut_sideCut_triangle hU hT) c1 c1 fun t => (hsl _ t).1,
    hsec (isShiftCut_sideCut_strip hU hT) c0 c1 fun t => (hsl _ t).1⟩,
    ⟨hsec (isShiftCut_sidePart_triangle hU hT) c1 c1 fun t => (hsl _ t).2,
      hsec (isShiftCut_sidePart_strip hU hT) c1 c0 hs'⟩,
    ⟨hval (isShiftCut_sidePart_triangle hU hT) c1 c1, hval (isShiftCut_sidePart_strip hU hT) c1 c0⟩,
    fun x => ?_, fun x => ?_, fun w => ?_, fun w => ?_⟩
  · exact (norm_shift_comm_le _ (fun t => (hsl _ t).1) hL₁ hL ha (fun y hy v => (hA y hy v).1)
      (fun y hy h0 => by rw [g₁ y hy ((side_support hT).1 h0)]; simp [moveTime])
      (fun y hy h0 => by rw [h₁ y hy ((side_support hT).1 h0)]; simp [moveTime]) x).trans
      (hcomm (C := {0}) c1 _ (norm_nonneg _))
  · exact (norm_shift_comm_le _ (fun t => (hsl _ t).1) hL₂ hL ha (fun y hy v => (hA y hy v).1)
      (fun y hy h0 => g₂ y hy ((side_support hT).2.1 h0))
      (fun y hy h0 => h₂ y hy ((side_support hT).2.1 h0)) x).trans
      (hcomm (C := ∅) c1 _ (norm_nonneg _))
  · rw [norm_sub_rev]
    exact (norm_shift_comm_le _ (fun t => (hsl _ t).2) hL hL₁ ha (fun y hy v => (hA y hy v).2.1)
      (fun y hy h0 => by rw [← g₁ y hy ((side_support hT).2.2.1 h0)]; simp [moveTime])
      (fun y hy h0 => by rw [← h₁ y hy ((side_support hT).2.2.1 h0)]; simp [moveTime]) w).trans
      (hcomm (C := {0}) c1 _ (norm_nonneg _))
  · rw [norm_sub_rev]
    have hmove : ∀ y ∈ interior strip, moveTime (-sideShift σ U) y ∈ interior strip := by
      intro y hy
      rw [mem_interior_strip_iff] at hy ⊢
      exact ⟨by simpa [moveTime, complexStrip, Complex.equivRealProdCLM_symm_apply] using hy.1,
        by simpa [moveTime, complexStrip, Complex.equivRealProdCLM_symm_apply] using hy.2⟩
    refine (norm_shift_comm_le _ hs' hL hL₂ ha (fun y hy v => (hA y hy v).2.2)
      (fun y hy h0 => ?_) (fun y hy h0 => ?_) w).trans (hcomm (C := {0}) c0 _ (norm_nonneg _))
    · rw [g₂ _ (hmove y hy) ((side_support hT).2.2.2 (by simpa [moveTime] using h0))]
      simp [moveTime]
    · rw [h₂ _ (hmove y hy) ((side_support hT).2.2.2 (by simpa [moveTime] using h0))]
      simp [moveTime]

variable (d p σ) in
/-- The strip without the origin patched from itself and a strip moved to the time `2 σ T`, by the
cut-offs of scale `T`. -/
abbrev timePatching (hT : 4 ≤ T) :=
  latePatching d p σ (le_refl T) hT

variable (d p) in
/-- The same for the window of scale `T` half way to the strip at the time `2 σ T`. -/
theorem exists_isPatched_timePatching_lead {a : ℝ} (ha : 0 ≤ a) :
    ∃ c K : ℝ, 1 ≤ c ∧ 0 ≤ K ∧ ∀ (σ : ℤˣ) (T : ℝ) (hT : 4 ≤ T)
      (A A₁ A₂ B B₁ B₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (L L₁ : PuncturedSections d isSpaced_zero p →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)))
      (L₂ : PuncturedSections d isSpaced_empty p →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))),
      IsLeadMap A B L → IsLeadMap A₁ B₁ L₁ → IsLeadMap A₂ B₂ L₂ →
      (∀ x ∈ interior strip, ∀ v, ‖A x v‖ ≤ a * ‖v‖ ∧ ‖A₁ x v‖ ≤ a * ‖v‖ ∧ ‖A₂ x v‖ ≤ a * ‖v‖) →
      (∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 3 * T / 2 → A x = A₁ x) →
      (∀ x ∈ interior strip, T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
        A x = A₂ (moveTime (sideShift σ T) x)) →
      (∀ x ∈ interior strip, ((σ : ℤ) : ℝ) * x.2 ≤ 3 * T / 2 → B x = B₁ x) →
      (∀ x ∈ interior strip, T / 2 ≤ ((σ : ℤ) : ℝ) * x.2 →
        B x = B₂ (moveTime (sideShift σ T) x)) →
        (timePatching d p σ hT).IsPatched L L₁ L₂ c (K / T) := by
  obtain ⟨c, K, hc, hK, h⟩ := exists_isPatched_latePatching d p ha
  exact ⟨c, K, hc, hK, fun σ T hT A A₁ A₂ B B₁ B₂ L L₁ L₂ hL hL₁ hL₂ hA g₁ g₂ h₁ h₂ =>
    h σ T T le_rfl hT A A₁ A₂ B B₁ B₂ L L₁ L₂ hL hL₁ hL₂ hA
      (fun x hx h => g₁ x hx (by linarith)) (fun x hx h => g₂ x hx (by linarith))
      (fun x hx h => h₁ x hx (by linarith)) fun x hx h => h₂ x hx (by linarith)⟩

end FarFloer.Signs
