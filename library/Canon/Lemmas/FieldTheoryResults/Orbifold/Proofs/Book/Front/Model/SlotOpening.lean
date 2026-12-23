/-
Opening the slits at the slots, and plane maps read in space.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Crossing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.PlaneMaps

/-!
# Opening the slits at the slots

The opening of the slits at the slots `0, …, g - 1` carries the plane off them onto the plane off
the closed discs of radius `1/20`, and the closing is its inverse.  A map of the plane is read in
space with the straight point across and the time upright.

## Main results

* `FieldTheoryResults.Orbifold.openSlots_spec`: the opening.
* `FieldTheoryResults.Orbifold.det_fderiv_plate`: the Jacobian in space.
-/

open Set Function Filter Topology
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook.Model (frame push collapse det_eq)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ}

/-- The plane off the slits at the slots. -/
def offSlits (g : ℕ) : Set ℂ :=
  {z | ∀ k : Fin g, (frame (slots g k) z).im = 0 → 1 / 20 < |(frame (slots g k) z).re|}

/-- The opening of the slits at the slots. -/
def openSlots (g : ℕ) (z : ℂ) : ℂ :=
  push (slots g) (fun _ => true) z

/-- The closing of the discs at the slots. -/
def closeSlots (g : ℕ) (z : ℂ) : ℂ :=
  collapse (slots g) z

/-- A point away from the slots is off the slits. -/
theorem mem_offSlits_of_far {z : ℂ} (hz : ∀ k < g, 1 / 20 < ‖z - (k : ℂ)‖) : z ∈ offSlits g := by
  intro k hk
  have h : 1 / 20 < ‖frame (slots g k) z‖ := by
    rw [DefectTQFT.SurgeryHQFT.OpenBook.Model.norm_frame]
    exact hz k k.isLt
  rw [← Complex.re_add_im (frame (slots g k) z), hk] at h
  simpa using h

/-- The plane off the slits is open. -/
theorem isOpen_offSlits : IsOpen (offSlits g) := by
  have hc : ∀ k : Fin g, Continuous (frame (slots g k)) := fun k =>
    (DefectTQFT.SurgeryHQFT.OpenBook.Model.contDiff_frame _).continuous
  simp only [offSlits, ofPred_forall, imp_iff_not_or, ofPred_or]
  exact isOpen_iInter_of_finite fun k =>
    (isOpen_ne_fun (Complex.continuous_im.comp (hc k)) continuous_const).union
      (isOpen_lt continuous_const (continuous_abs.comp (Complex.continuous_re.comp (hc k))))

/-- **The opening of the slits.** -/
theorem openSlots_spec {z : ℂ} (hz : z ∈ offSlits g) :
    ContDiffAt ℝ ∞ (openSlots g) z ∧ 0 < (fderiv ℝ (openSlots g) z).det ∧
      closeSlots g (openSlots g z) = z ∧ ∀ k < g, 1 / 20 < ‖openSlots g z - (k : ℂ)‖ := by
  have hc := DefectTQFT.SurgeryHQFT.OpenBook.Stages.isCentres_slots (n := g)
  obtain ⟨h1, h2⟩ := DefectTQFT.SurgeryHQFT.OpenBook.Model.contDiffAt_push hc (fun _ => true) hz
  refine ⟨h1, h2, DefectTQFT.SurgeryHQFT.OpenBook.Model.collapse_push hc _ z, fun k hk => ?_⟩
  obtain ⟨h3, h4⟩ := DefectTQFT.SurgeryHQFT.OpenBook.Model.norm_push_sub hc (fun _ => true) z
    ⟨k, hk⟩
  refine lt_of_le_of_ne h3 fun e => ?_
  obtain ⟨h0, h5⟩ := h4.1 e.symm
  exact h5.not_gt (hz ⟨k, hk⟩ h0)

/-- The opening is injective off the slits. -/
theorem injOn_openSlots : InjOn (openSlots g) (offSlits g) := fun z hz w hw h => by
  rw [← (openSlots_spec hz).2.2.1, h, (openSlots_spec hw).2.2.1]

/-- The opening moves points within the discs of radius `1/10` only. -/
theorem openSlots_eq_or (z : ℂ) :
    openSlots g z = z ∨ ∃ k < g, ‖z - (k : ℂ)‖ < 1 / 10 ∧ ‖openSlots g z - (k : ℂ)‖ < 1 / 10 := by
  by_cases h : ∃ k : Fin g, ‖z - slots g k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    exact Or.inr ⟨k, k.isLt, hk, DefectTQFT.SurgeryHQFT.OpenBook.Model.norm_push_sub_lt
      DefectTQFT.SurgeryHQFT.OpenBook.Stages.isCentres_slots _ hk⟩
  · push Not at h
    exact Or.inl (DefectTQFT.SurgeryHQFT.OpenBook.Model.push_of_far _ h)

/-- The closing moves points within the discs of radius `1/10` only. -/
theorem closeSlots_eq_or (z : ℂ) :
    closeSlots g z = z ∨ ∃ k < g, ‖z - (k : ℂ)‖ < 1 / 10 ∧ ‖closeSlots g z - (k : ℂ)‖ < 1 / 10 := by
  by_cases h : ∃ k : Fin g, ‖z - slots g k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    exact Or.inr ⟨k, k.isLt, hk, DefectTQFT.SurgeryHQFT.OpenBook.Model.norm_collapse_sub_lt
      DefectTQFT.SurgeryHQFT.OpenBook.Stages.isCentres_slots hk⟩
  · push Not at h
    exact Or.inl (DefectTQFT.SurgeryHQFT.OpenBook.Model.collapse_of_far h)

/-- Away from the slots the opening and the closing do nothing. -/
theorem openSlots_of_far {z : ℂ} (hz : ∀ k < g, 1 / 10 ≤ ‖z - (k : ℂ)‖) :
    openSlots g z = z ∧ closeSlots g z = z :=
  ⟨DefectTQFT.SurgeryHQFT.OpenBook.Model.push_of_far _ fun k => hz k k.isLt,
    DefectTQFT.SurgeryHQFT.OpenBook.Model.collapse_of_far fun k => hz k k.isLt⟩

/-- **The closing goes off the slits and is undone by the opening.** -/
theorem closeSlots_spec {w : ℂ} (hw : ∀ k < g, 1 / 20 < ‖w - (k : ℂ)‖) :
    closeSlots g w ∈ offSlits g ∧ openSlots g (closeSlots g w) = w := by
  have hc := DefectTQFT.SurgeryHQFT.OpenBook.Stages.isCentres_slots (n := g)
  have hx : ∀ k : Fin g, 1 / 20 < ‖w - slots g k‖ := fun k => hw k k.isLt
  have hoff : closeSlots g w ∈ offSlits g := by
    intro k h0
    by_contra h1
    push Not at h1
    rcases lt_or_ge ‖w - slots g k‖ (1 / 10) with hk | hk
    · unfold closeSlots at h0 h1
      rw [DefectTQFT.SurgeryHQFT.OpenBook.Model.frame_collapse_self hc hk] at h0 h1
      simp only at h0 h1
      have := hx k
      rw [← DefectTQFT.SurgeryHQFT.OpenBook.Model.norm_frame] at this
      have hpos := mul_eq_zero.1 h0
      rw [or_iff_right (DefectTQFT.SurgeryHQFT.OpenBook.Model.holeScale_pos this).ne'] at hpos
      rw [← Complex.re_add_im (frame (slots g k) w), hpos] at this
      simp at this
      linarith
    · have := DefectTQFT.SurgeryHQFT.OpenBook.Model.le_norm_collapse_sub hc hk
      unfold closeSlots at h0 h1
      rw [← DefectTQFT.SurgeryHQFT.OpenBook.Model.norm_frame,
        ← Complex.re_add_im (frame (slots g k) (collapse (slots g) w)), h0] at this
      simp at this
      linarith
  refine ⟨hoff, DefectTQFT.SurgeryHQFT.OpenBook.Model.push_collapse hc _ (fun k => (hx k).le)
    fun k h0 h1 => absurd (hoff k h0) h1.not_gt⟩

/-! ### Plane maps in space -/

/-- A map of the plane read in space: the straight point across, the time upright. -/
def plate (W : ℂ → ℂ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(W ⟨q 0, q 1⟩).re, -(q 2), (W ⟨q 0, q 1⟩).im]

/-- Scaling the time of a plate. -/
theorem scaleNormal_plate (W : ℂ → ℂ) (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    scaleNormal s (plate W q) = plate W !₂[q 0, q 1, s * q 2] := by
  ext i
  fin_cases i <;> simp [scaleNormal, plate]
  ring

/-- A plate is smooth where the plane map is. -/
theorem contDiffAt_plate {W : ℂ → ℂ} {q : EuclideanSpace ℝ (Fin 3)}
    (hW : ContDiffAt ℝ ∞ W ⟨q 0, q 1⟩) : ContDiffAt ℝ ∞ (plate W) q := by
  have hi : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hu : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (⟨p 0, p 1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp ((hi 0).prodMk (hi 1))
  have hc := hW.comp q hu.contDiffAt
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp q hc
  · exact (hi 2).neg.contDiffAt
  · exact Complex.imCLM.contDiff.contDiffAt.comp q hc

/-- **The Jacobian of a plate** is that of the plane map. -/
theorem det_fderiv_plate {W : ℂ → ℂ} {q : EuclideanSpace ℝ (Fin 3)}
    (hW : ContDiffAt ℝ ∞ W ⟨q 0, q 1⟩) :
    (fderiv ℝ (plate W) q).det = (fderiv ℝ W ⟨q 0, q 1⟩).det := by
  set D := fderiv ℝ W ⟨q 0, q 1⟩
  set π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3)))
  have hu : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => W ⟨p 0, p 1⟩) (D.comp π) q :=
    (hW.differentiableAt (by simp)).hasFDerivAt.comp q π.hasFDerivAt
  have hdiff := (contDiffAt_plate hW).differentiableAt (by simp)
  rw [det_space (fderiv ℝ (plate W) q) (e := !![(D 1).re, (D Complex.I).re, 0; 0, 0, -1;
    (D 1).im, (D Complex.I).im, 0]) (fun i j => ?_), Matrix.det_fin_three, det_eq]
  · simp
    ring
  · rw [fderiv_coord_apply hdiff]
    fin_cases i
    · show fderiv ℝ (fun y => plate W y 0) q _ = _
      rw [show fderiv ℝ (fun y => plate W y 0) q = _ from
        (Complex.reCLM.hasFDerivAt.comp q hu).fderiv]
      fin_cases j <;> simp [π, Prod.mk_zero_zero] <;> rfl
    · show fderiv ℝ (fun y => plate W y 1) q _ = _
      rw [show fderiv ℝ (fun y => plate W y 1) q = _ from
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := q)).neg.fderiv]
      fin_cases j <;> simp
    · show fderiv ℝ (fun y => plate W y 2) q _ = _
      rw [show fderiv ℝ (fun y => plate W y 2) q = _ from
        (Complex.imCLM.hasFDerivAt.comp q hu).fderiv]
      fin_cases j <;> simp [π, Prod.mk_zero_zero] <;> rfl

end FieldTheoryResults.Orbifold

end
