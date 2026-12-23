/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.SpiderSign
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFrame

/-!
# A spider on the screen, as three rows

The linear part of a spider on the screen is given by three rows: the depth and the place across
are combinations of the gradients of the barycentric coordinates with the ordinates of the
corners, and the height is such a combination with signs, one over the upper and minus one over
the lower edge.  Their determinant has the sign of the flip.

## Main definitions

* `Cell.vertexForm`: the row with given values at the vertices, up to a constant.
* `Cell.depthForm`, `Cell.acrossForm`, `Cell.heightForm`: the three rows.

## Main results

* `Cell.dot3_depthForm`, `Cell.dot3_acrossForm`, `Cell.dot3_heightForm`: what they read.
* `Cell.outward_mul_det3_forms`: their orientation.
-/

open RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip IsStage signedCross)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex position)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (bary vertex)

/-- The gradients of the barycentric coordinates of the model. -/
def baryGradient : Fin 4 → ℝ × ℝ × ℝ :=
  ![(0, -1 / 2, 1 / 4), (1 / 2, 0, -1 / 4), (0, 1 / 2, 1 / 4), (-1 / 2, 0, -1 / 4)]

theorem dot3_baryGradient (m : Fin 4) (v : ℝ × ℝ × ℝ) :
    dot3 (baryGradient m) v = MoveBall.baryRate m v := by
  fin_cases m <;> simp [baryGradient, dot3, MoveBall.baryRate, bary] <;> ring

/-- The row with the values `a` at the vertices, up to a constant. -/
def vertexForm (a : Fin 4 → ℝ) : ℝ × ℝ × ℝ :=
  ∑ m, a m • baryGradient m

theorem dot3_vertexForm (a : Fin 4 → ℝ) (v : ℝ × ℝ × ℝ) :
    dot3 (vertexForm a) v = ∑ m, a m * MoveBall.baryRate m v := by
  simp only [← dot3_baryGradient, vertexForm, Fin.sum_univ_four, dot3, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A row at a vertex is its value less the mean. -/
theorem dot3_vertexForm_vertex (a : Fin 4 → ℝ) (j : Fin 4) :
    dot3 (vertexForm a) (vertex j) = a j - (∑ m, a m) / 4 := by
  rw [dot3_vertexForm]
  fin_cases j <;> simp [Fin.sum_univ_four, MoveBall.baryRate, bary, vertex] <;> ring

/-- Renaming the vertices changes the determinant of rows by the sign of the permutation. -/
theorem det3_vertexForm_comp (σ : Equiv.Perm (Fin 4)) : ∀ a b c : Fin 4 → ℝ,
    det3 (vertexForm (a ∘ σ)) (vertexForm (b ∘ σ)) (vertexForm (c ∘ σ)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * det3 (vertexForm a) (vertexForm b) (vertexForm c) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul σ x y hxy ih =>
    intro a b c
    have e : ∀ u : Fin 4 → ℝ, u ∘ ⇑(Equiv.swap x y * σ) = (u ∘ ⇑(Equiv.swap x y)) ∘ σ :=
      fun u => rfl
    rw [e, e, e, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    fin_cases x <;> fin_cases y <;> first
      | exact absurd rfl hxy
      | (simp [vertexForm, baryGradient, Fin.sum_univ_four, det3, Equiv.swap_apply_def]; ring)

/-- The depth towards the viewer of the corners `q`. -/
def depthForm (q : Fin 4 → ℂ) : ℝ × ℝ × ℝ :=
  vertexForm fun m => -(q m).im

/-- The place across of the corners `q`, a little from the side. -/
def acrossForm (q : Fin 4 → ℂ) : ℝ × ℝ × ℝ :=
  vertexForm fun m => (q m).re + (q m).im / 20

/-- The heights of the four places round a flip. -/
def placeHeight : Fin 4 → ℝ :=
  ![-1, 1, -1, 1]

/-- The height, the time read backwards, of a flip with the order `σ`. -/
def heightForm (σ : Equiv.Perm (Fin 4)) : ℝ × ℝ × ℝ :=
  vertexForm fun m => placeHeight (σ.symm m)

theorem dot3_depthForm (q : Fin 4 → ℂ) (v : ℝ × ℝ × ℝ) :
    dot3 (depthForm q) v = -(∑ m, MoveBall.baryRate m v • q m).im := by
  simp [depthForm, dot3_vertexForm, Fin.sum_univ_four]
  ring

theorem dot3_acrossForm (q : Fin 4 → ℂ) (v : ℝ × ℝ × ℝ) :
    dot3 (acrossForm q) v = (∑ m, MoveBall.baryRate m v • q m).re +
      (∑ m, MoveBall.baryRate m v • q m).im / 20 := by
  simp [acrossForm, dot3_vertexForm, Fin.sum_univ_four]
  ring

/-- The height row reads the derivative of the reordered height, backwards. -/
theorem dot3_heightForm (σ : Equiv.Perm (Fin 4)) (w v : ℝ × ℝ × ℝ) :
    dot3 (heightForm σ) v = -(fderiv ℝ (slot σ) w v).2.2 := by
  rw [fderiv_slot, heightForm, dot3_vertexForm,
    ← Equiv.sum_comp σ fun m => placeHeight (σ.symm m) * MoveBall.baryRate m v]
  simp [Fin.sum_univ_four, placeHeight, vertex]
  ring

variable {n N : ℕ} {f : Flip (Vertex n) N} {T : Fin N → Ordered (Vertex n)} {c : Fin n → ℂ}

/-- **The screen sees a flip with its sign.** -/
theorem outward_mul_det3_forms (hf : f.Valid T) (h : IsStage c T) :
    0 < outward f.positive * det3 (depthForm (position c ∘ f.vertex))
      (acrossForm (position c ∘ f.vertex)) (heightForm f.order) := by
  set P := flipCorner c f with hP
  have hq : position c ∘ f.vertex = P ∘ f.order.symm := funext fun m => by
    simp [P, flipCorner]
  rw [hq, depthForm, acrossForm, heightForm,
    show (fun m => -((P ∘ f.order.symm) m).im) = (fun a => -(P a).im) ∘ f.order.symm from rfl,
    show (fun m => ((P ∘ f.order.symm) m).re + ((P ∘ f.order.symm) m).im / 20) =
      (fun a => (P a).re + (P a).im / 20) ∘ f.order.symm from rfl,
    show (fun m => placeHeight (f.order.symm m)) = placeHeight ∘ f.order.symm from rfl,
    det3_vertexForm_comp, Equiv.Perm.sign_symm]
  have key : det3 (vertexForm fun a => -(P a).im) (vertexForm fun a => (P a).re + (P a).im / 20)
      (vertexForm placeHeight) = -(signedCross P 0 + signedCross P 2) / 4 := by
    rw [← diagonals_eq]
    simp [vertexForm, baryGradient, Fin.sum_univ_four, det3, placeHeight]
    ring
  rw [key]
  linarith [diagonals_sign hf h]

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
