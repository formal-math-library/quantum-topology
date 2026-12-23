/-
Fibre maps across a sheared sheet.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fibre maps across a sheet

Space is straightened along a sheared sheet by `(x, y, z) ↦ (x - X y, y + z i)`.  In these
coordinates a bore across the sheet is moved by fibre maps: at the height `u` a rotation and a
scaling round a centre, followed by a translation.  They are diffeomorphisms given by formulas.

## Main definitions and results

* `FarFloer.HaydenSundberg.sheetCoord`, `FarFloer.HaydenSundberg.fibreMove`.
* `FarFloer.HaydenSundberg.sheetMove`, `FarFloer.HaydenSundberg.fibreMove_fibreInv`.
-/

open Complex
open scoped ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The coordinates straightening the sheet `x = X y`: height over it and point of the plane. -/
def sheetCoord (X : ℝ → ℝ) : E3 ≃ ℝ × ℂ where
  toFun p := (p 0 - X (p 1), ⟨p 1, p 2⟩)
  invFun p := !₂[p.1 + X p.2.re, p.2.re, p.2.im]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext <;> simp

/-- The coordinates are smooth. -/
theorem contDiff_sheetCoord {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (sheetCoord X) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : E3 => p j := fun j =>
    contDiff_euclidean.1 contDiff_id j
  exact ((hc 0).sub (hX.comp (hc 1))).prodMk
    (equivRealProdCLM.symm.contDiff.comp ((hc 1).prodMk (hc 2)))

/-- So are the coordinates of space from them. -/
theorem contDiff_sheetCoord_symm {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (sheetCoord X).symm := by
  refine contDiff_euclidean.2 fun i => ?_
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := imCLM.contDiff.comp contDiff_snd
  fin_cases i
  exacts [contDiff_fst.add (hX.comp hre), hre, him]

/-- At height `u`: turn by `θ u` and scale by `r u` round `c`, then move by `l u`. -/
def fibreMove (c : ℂ) (l : ℝ → ℂ) (r θ : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, c + l p.1 + (r p.1 : ℂ) * exp ((θ p.1 : ℂ) * I) * (p.2 - c))

/-- The inverse of `fibreMove`. -/
def fibreInv (c : ℂ) (l : ℝ → ℂ) (r θ : ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, c + ((r p.1)⁻¹ : ℝ) * exp (-((θ p.1 : ℂ) * I)) * (p.2 - c - l p.1))

variable {c : ℂ} {l : ℝ → ℂ} {r θ : ℝ → ℝ} {p : ℝ × ℂ}

/-- The height is kept. -/
@[simp] theorem fibreMove_fst : (fibreMove c l r θ p).1 = p.1 := rfl

/-- The two maps are inverse to each other. -/
theorem fibreInv_fibreMove (hr : r p.1 ≠ 0) : fibreInv c l r θ (fibreMove c l r θ p) = p := by
  refine Prod.ext rfl ?_
  have h : (r p.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  simp only [fibreInv, fibreMove, exp_neg, ofReal_inv]
  field_simp
  ring

/-- The two maps are inverse to each other. -/
theorem fibreMove_fibreInv (hr : r p.1 ≠ 0) : fibreMove c l r θ (fibreInv c l r θ p) = p := by
  refine Prod.ext rfl ?_
  have h : (r p.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  simp only [fibreInv, fibreMove, exp_neg, ofReal_inv]
  field_simp
  ring

/-- Where nothing is moved, turned or scaled the map is the identity. -/
theorem fibreMove_eq_self (hl : l p.1 = 0) (hr : r p.1 = 1) (hθ : θ p.1 = 0) :
    fibreMove c l r θ p = p := by
  refine Prod.ext rfl ?_
  simp [fibreMove, hl, hr, hθ]

/-- The fibre map is smooth. -/
theorem contDiff_fibreMove (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (fibreMove c l r θ) := by
  have hof : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p : ℝ × ℂ => (f p.1 : ℂ) :=
    fun hf => ofRealCLM.contDiff.comp (hf.comp contDiff_fst)
  exact contDiff_fst.prodMk ((contDiff_const.add (hl.comp contDiff_fst)).add
    (((hof hr).mul ((hof hθ).mul contDiff_const).cexp).mul (contDiff_snd.sub contDiff_const)))

/-- So is its inverse. -/
theorem contDiff_fibreInv (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ)
    (hr0 : ∀ u, r u ≠ 0) : ContDiff ℝ ∞ (fibreInv c l r θ) := by
  have hof : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p : ℝ × ℂ => (f p.1 : ℂ) :=
    fun hf => ofRealCLM.contDiff.comp (hf.comp contDiff_fst)
  exact contDiff_fst.prodMk (contDiff_const.add
    (((hof (hr.inv hr0)).mul ((hof hθ).mul contDiff_const).neg.cexp).mul
      ((contDiff_snd.sub contDiff_const).sub (hl.comp contDiff_fst))))

/-- The fibre map in the coordinates of space. -/
def sheetMove (X : ℝ → ℝ) (c : ℂ) (l : ℝ → ℂ) (r θ : ℝ → ℝ) (x : E3) : E3 :=
  (sheetCoord X).symm (fibreMove c l r θ (sheetCoord X x))

/-- **The fibre map of space is a diffeomorphism**, the identity where it does nothing. -/
theorem sheetMove_spec {X : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hl : ContDiff ℝ ∞ l)
    (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) (hr0 : ∀ u, r u ≠ 0) :
    ContDiff ℝ ∞ (sheetMove X c l r θ) ∧
      (∀ x : E3, l (sheetCoord X x).1 = 0 → r (sheetCoord X x).1 = 1 →
        θ (sheetCoord X x).1 = 0 → sheetMove X c l r θ x = x) ∧
      ∃ M' : E3 → E3, ContDiff ℝ ∞ M' ∧ (∀ x, M' (sheetMove X c l r θ x) = x) ∧
        ∀ y, sheetMove X c l r θ (M' y) = y := by
  refine ⟨(contDiff_sheetCoord_symm hX).comp ((contDiff_fibreMove hl hr hθ).comp
    (contDiff_sheetCoord hX)), fun x h₁ h₂ h₃ => ?_,
    fun y => (sheetCoord X).symm (fibreInv c l r θ (sheetCoord X y)),
    (contDiff_sheetCoord_symm hX).comp ((contDiff_fibreInv hl hr hθ hr0).comp
      (contDiff_sheetCoord hX)), fun x => ?_, fun y => ?_⟩
  · rw [sheetMove, fibreMove_eq_self h₁ h₂ h₃, Equiv.symm_apply_apply]
  · simp only [sheetMove, Equiv.apply_symm_apply, fibreInv_fibreMove (hr0 _),
      Equiv.symm_apply_apply]
  · simp only [sheetMove, Equiv.apply_symm_apply, fibreMove_fibreInv (hr0 _),
      Equiv.symm_apply_apply]

end FarFloer.HaydenSundberg

end
