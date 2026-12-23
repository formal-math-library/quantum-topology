/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Quadrilateral
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Lane
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.Witness

/-!
# The orientation of spiders and of the coordinates about strands

A valid flip at a stage has independent diagonals, and their area has, with the sign of the
reordering, the sign opposite to that of the flip.  So a spider keeps the orientation exactly when
its flip is negative, and at a face of the flip the coordinates about the strand have the sign
that this prescribes, the time running forwards at a lower face and backwards at an upper one.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.linearIndependent_diagonals`: independence.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.contDiff_spider`: a spider is smooth.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.det3_spider_neg`: the orientation of a spider.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.det3_laneMap`: that of the coordinates about a strand.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.cross_faceCorners_pos`: their agreement at a face.
-/

open RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip IsStage signedCross)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex position cross)
open scoped ContDiff

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ} {f : Flip (Vertex n) N} {T : Fin N → Ordered (Vertex n)} {c : Fin n → ℂ}

/-- Reordering the corners changes the signed areas by the sign of the permutation. -/
theorem signedCross_comp (σ : Equiv.Perm (Fin 4)) : ∀ (Q : Fin 4 → ℂ) (a : Fin 4),
    signedCross (Q ∘ σ) a = ((Equiv.Perm.sign σ : ℤ) : ℝ) * signedCross Q (σ a) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul σ x y hxy ih =>
    intro Q a
    rw [show Q ∘ ⇑(Equiv.swap x y * σ) = (Q ∘ ⇑(Equiv.swap x y)) ∘ σ from rfl, ih,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Equiv.Perm.mul_apply,
      show signedCross (Q ∘ ⇑(Equiv.swap x y)) (σ a) = -signedCross Q (Equiv.swap x y (σ a)) by
        generalize σ a = b
        fin_cases x <;> fin_cases y <;> first
          | exact absurd rfl hxy
          | (fin_cases b <;>
              simp [signedCross, DualModel.isUpper, Fin.succAbove, Equiv.swap_apply_def, cross] <;>
              ring)]
    simp

/-- Twice the area of a quadrilateral from its diagonals. -/
theorem diagonals_eq (P : Fin 4 → ℂ) :
    (P 1 - P 3).re * (P 2 - P 0).im - (P 1 - P 3).im * (P 2 - P 0).re =
      signedCross P 0 + signedCross P 2 := by
  simp [signedCross, DualModel.isUpper, Fin.succAbove, cross]
  ring

/-- The area of the diagonals, with the sign of the reordering, is against the sign of the flip. -/
theorem diagonals_sign (hf : f.Valid T) (h : IsStage c T) :
    outward f.positive * ((Equiv.Perm.sign f.order : ℤ) : ℝ) *
      (signedCross (flipCorner c f) 0 + signedCross (flipCorner c f) 2) < 0 := by
  have h₀ := Flip.signedCross_lowerFace hf h false
  have h₂ := Flip.signedCross_lowerFace hf h true
  have hsq : ((Equiv.Perm.sign f.order : ℤ) : ℝ) * ((Equiv.Perm.sign f.order : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [show flipCorner c f = (position c ∘ f.vertex) ∘ f.order from rfl, signedCross_comp,
    signedCross_comp, ← mul_add, mul_assoc, ← mul_assoc ((_ : ℤ) : ℝ), hsq, one_mul]
  cases hp : f.positive <;>
    simp [hp, lowerFace, outward_true, outward_false] at h₀ h₂ ⊢ <;> linarith

/-- **The diagonals of a flip are independent.** -/
theorem linearIndependent_diagonals (hf : f.Valid T) (h : IsStage c T) :
    LinearIndependent ℝ ![flipCorner c f 1 - flipCorner c f 3,
      flipCorner c f 2 - flipCorner c f 0] := by
  set P := flipCorner c f
  have hD : (P 1 - P 3).re * (P 2 - P 0).im - (P 1 - P 3).im * (P 2 - P 0).re ≠ 0 := by
    rw [diagonals_eq]
    intro e
    simpa [P, e] using diagonals_sign hf h
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  set u := P 1 - P 3
  set v := P 2 - P 0
  have hre : s * u.re + t * v.re = 0 := by simpa using congrArg Complex.re e
  have him : s * u.im + t * v.im = 0 := by simpa using congrArg Complex.im e
  exact ⟨(mul_eq_zero.1 (show s * (u.re * v.im - u.im * v.re) = 0 by
      linear_combination v.im * hre - v.re * him)).resolve_right hD,
    (mul_eq_zero.1 (show t * (u.re * v.im - u.im * v.re) = 0 by
      linear_combination u.re * him - u.im * hre)).resolve_right hD⟩

theorem contDiff_toSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E → ℂ}
    {t : E → ℝ} (hz : ContDiff ℝ ∞ z) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun x => toSpace (z x) (t x) :=
  (Complex.reCLM.contDiff.comp hz).prodMk ((Complex.imCLM.contDiff.comp hz).prodMk ht)

theorem contDiff_window (P : Fin 4 → ℂ) (F k : ℕ) :
    ContDiff ℝ ∞ fun v => toSpace (place P v) (windowTime F k v) :=
  contDiff_toSpace (contDiff_place P) (by unfold windowTime; fun_prop)

/-- **A spider is smooth.** -/
theorem contDiff_spider (c : Fin n → ℂ) (f : Flip (Vertex n) N) {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hS : ContDiff ℝ ∞ S) (F k : ℕ) : ContDiff ℝ ∞ (spider c f S F k) :=
  (contDiff_window (flipCorner c f) F k).comp (hS.comp (contDiff_slot f.order))

/-- The derivative of the map to a window. -/
theorem fderiv_window (P : Fin 4 → ℂ) (F k : ℕ) (w v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun u => toSpace (place P u) (windowTime F k u)) w v =
      toSpace (∑ a, MoveBall.baryRate a v • P a) (MoveBall.rate * (v.2.2 / 4) / F) := by
  refine (((contDiff_window P F k).differentiable (by simp) w).hasFDerivAt.hasLineDerivAt v).unique
    ?_
  show HasDerivAt (fun t : ℝ => toSpace (place P (w + t • v)) (windowTime F k (w + t • v))) _ 0
  have e : ∀ t : ℝ, toSpace (place P (w + t • v)) (windowTime F k (w + t • v)) =
      toSpace (place P w) (windowTime F k w) + t • toSpace (∑ a, MoveBall.baryRate a v • P a)
        (MoveBall.rate * (v.2.2 / 4) / F) := fun t => by
    rw [place_add_smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [toSpace, windowTime]
    ring
  simp only [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add
    (toSpace (place P w) (windowTime F k w))

/-- The determinant of a spider. -/
theorem det3_spider (c : Fin n → ℂ) (f : Flip (Vertex n) N) {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (F k : ℕ) {w : ℝ × ℝ × ℝ} (hS : DifferentiableAt ℝ S (slot f.order w)) :
    det3 (fderiv ℝ (spider c f S F k) w (1, 0, 0)) (fderiv ℝ (spider c f S F k) w (0, 1, 0))
        (fderiv ℝ (spider c f S F k) w (0, 0, 1)) =
      MoveBall.rate / (16 * F) * (signedCross (flipCorner c f) 0 + signedCross (flipCorner c f) 2) *
        det3 (fderiv ℝ S (slot f.order w) (1, 0, 0)) (fderiv ℝ S (slot f.order w) (0, 1, 0))
          (fderiv ℝ S (slot f.order w) (0, 0, 1)) * ((Equiv.Perm.sign f.order : ℤ) : ℝ) := by
  have hs := (contDiff_slot f.order).differentiable (by simp) w
  rw [show spider c f S F k =
      (fun u => toSpace (place (flipCorner c f) u) (windowTime F k u)) ∘ S ∘ slot f.order from rfl,
    fderiv_comp w ((contDiff_window _ F k).differentiable (by simp) _) (hS.comp w hs),
    fderiv_comp w hS hs]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  rw [det3_map (fderiv ℝ _ (S _)), det3_map (fderiv ℝ S _), det3_slot, fderiv_window,
    fderiv_window, fderiv_window, ← diagonals_eq]
  simp [toSpace, det3, MoveBall.baryRate, DualModel.bary, Fin.sum_univ_four]
  ring

/-- **A spider has the orientation against the sign of its flip.** -/
theorem det3_spider_neg (hf : f.Valid T) (h : IsStage c T) {F : ℕ} (hF : 0 < F) (k : ℕ)
    {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {w : ℝ × ℝ × ℝ} (hS : DifferentiableAt ℝ S (slot f.order w))
    (hpos : 0 < det3 (fderiv ℝ S (slot f.order w) (1, 0, 0))
      (fderiv ℝ S (slot f.order w) (0, 1, 0)) (fderiv ℝ S (slot f.order w) (0, 0, 1))) :
    outward f.positive * det3 (fderiv ℝ (spider c f S F k) w (1, 0, 0))
      (fderiv ℝ (spider c f S F k) w (0, 1, 0)) (fderiv ℝ (spider c f S F k) w (0, 0, 1)) < 0 := by
  have hr : 0 < MoveBall.rate / (16 * F) := by
    have : (0 : ℝ) < F := by exact_mod_cast hF
    rw [MoveBall.rate]
    positivity
  have := mul_neg_of_pos_of_neg (mul_pos hr hpos) (diagonals_sign hf h)
  rw [det3_spider c f F k hS]
  linarith

/-- **The orientation of the coordinates about a strand** is that of the corners. -/
theorem det3_laneMap {c : ℝ → Fin n → ℂ} (t : Fin 3 → Vertex n) {p : ℝ × ℝ × ℝ}
    (hc : DifferentiableAt ℝ c p.2.2) :
    det3 (fderiv ℝ (laneMap c t) p (1, 0, 0)) (fderiv ℝ (laneMap c t) p (0, 1, 0))
        (fderiv ℝ (laneMap c t) p (0, 0, 1)) =
      cross (position (c p.2.2) (t 0)) (position (c p.2.2) (t 1)) (position (c p.2.2) (t 2)) := by
  set q : Fin 3 → ℂ := fun m => position (c p.2.2) (t m)
  have hq : ∀ m, DifferentiableAt ℝ (fun s => position (c s) (t m)) p.2.2 := fun m => by
    cases t m <;> simp only [position] <;> fun_prop
  have hd : DifferentiableAt ℝ (laneMap c t) p := by
    have hz : DifferentiableAt ℝ
        (fun p : ℝ × ℝ × ℝ => ∑ m, TetraSystem.faceWeights p.1 p.2.1 m • position (c p.2.2) (t m))
        p := by
      simp only [Fin.sum_univ_three, TetraSystem.faceWeights, Matrix.cons_val]
      have := fun m => (hq m).comp p (differentiableAt_snd.snd : DifferentiableAt ℝ
        (fun p : ℝ × ℝ × ℝ => p.2.2) p)
      fun_prop
    exact (Complex.reCLM.differentiableAt.comp p hz).prodMk
      ((Complex.imCLM.differentiableAt.comp p hz).prodMk differentiableAt_snd.snd)
  have hu : fderiv ℝ (laneMap c t) p (1, 0, 0) = toSpace (q 0 - q 2) 0 := by
    refine (hd.hasFDerivAt.hasLineDerivAt _).unique ?_
    show HasDerivAt (fun s : ℝ => laneMap c t (p + s • (1, 0, 0))) _ 0
    have e : ∀ s : ℝ, laneMap c t (p + s • (1, 0, 0)) = laneMap c t p + s • toSpace (q 0 - q 2) 0 :=
      fun s => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [laneMap, toSpace, q, Fin.sum_univ_three, TetraSystem.faceWeights] <;> ring
    simp only [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (laneMap c t p)
  have hv : fderiv ℝ (laneMap c t) p (0, 1, 0) = toSpace (q 1 - q 2) 0 := by
    refine (hd.hasFDerivAt.hasLineDerivAt _).unique ?_
    show HasDerivAt (fun s : ℝ => laneMap c t (p + s • (0, 1, 0))) _ 0
    have e : ∀ s : ℝ, laneMap c t (p + s • (0, 1, 0)) = laneMap c t p + s • toSpace (q 1 - q 2) 0 :=
      fun s => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [laneMap, toSpace, q, Fin.sum_univ_three, TetraSystem.faceWeights] <;> ring
    simp only [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (laneMap c t p)
  have hw : (fderiv ℝ (laneMap c t) p (0, 0, 1)).2.2 = 1 := by
    have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hd.hasFDerivAt.hasLineDerivAt ((0 : ℝ), (0 : ℝ), (1 : ℝ)))
    exact h.unique (by simpa [Function.comp_def, laneMap, toSpace] using
      (hasDerivAt_id (0 : ℝ)).const_add p.2.2)
  simp only [hu, hv, toSpace, det3, hw, cross, q, Complex.sub_re, Complex.sub_im]
  ring

/-- **The strands agree with the spider at the faces of a flip.** -/
theorem cross_faceCorners_pos (hf : f.Valid T) (h : IsStage c T) (h' : IsStage c (f.apply T))
    (j : Fin 4) : 0 < sense f j * (outward f.positive * outward (DualModel.isUpper j)) *
      cross (position c (faceCorners f j 0)) (position c (faceCorners f j 1))
        (position c (faceCorners f j 2)) := by
  obtain ⟨a, rfl⟩ := f.order.surjective j
  have h₀ := Flip.signedCross_lowerFace hf h
  have h₁ := Flip.signedCross_upperFace hf h'
  have hu : ∀ x, DualModel.isUpper (f.order.symm (f.order x)) = DualModel.isUpper x := by simp
  simp only [sense, hu, faceCorners]
  fin_cases a <;> [have := h₀ false; have := h₁ false; have := h₀ true; have := h₁ true] <;>
    simp only [lowerFace, upperFace, cond_true, cond_false, signedCross] at this <;>
    cases hp : f.positive <;> cases hw : DualModel.isUpper (f.order _) <;>
    simp_all [DualModel.isUpper, outward_true, outward_false]

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
