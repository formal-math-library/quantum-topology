import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.BandSurface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Framings of bands along their folds

Over a point of height `s` and time `t` at which `G` is positive a band has two points, with
`x = 1 - 2 y` of either sign, and it folds where `G` vanishes. If `k` is not zero and `b` is a
function with `k ∂ₛG + b ∂ₜG` nonzero on the fold, the vector `(k, b)` of the plane, lifted to
the band and multiplied by `x`, and its rotation by a right angle frame the band; they may be
turned by any angle. Far from the folds these are the constant frames of the strands.

A band of a function of time alone is framed also by the vertical vector and a tangent of its
curve; this is the tangential framing.

## Main definitions

* `CobordismLow.foldField`: the two vector fields.
* `CobordismLow.FoldData G`: the number `k`, the function `b` and the angle.
* `CobordismLow.FoldData.framing`: the resulting framing of the band.
* `CobordismLow.tangentialFraming`: the tangential framing of the band of a function of time.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open Canon.Bord2 (IsRegularFunction sheet band lineSurface surfaceBasis normalDet)

/-- The oriented volume in height, time and position, in coordinates. -/
theorem normalDet_surfaceBasis (n : ℝ × ℝ × ℝ) (v : Fin 2 → ℝ × ℝ × ℝ) :
    normalDet surfaceBasis n v =
      n.1 * ((v 0).2.1 * (v 1).2.2 - (v 0).2.2 * (v 1).2.1) -
        n.2.1 * ((v 0).1 * (v 1).2.2 - (v 0).2.2 * (v 1).1) +
          n.2.2 * ((v 0).1 * (v 1).2.1 - (v 0).2.1 * (v 1).1) := by
  have h₀ : ∀ x : ℝ × ℝ × ℝ, surfaceBasis.repr x 0 = x.1 := fun x ↦ by
    rw [Canon.Bord2.lineBasis_repr]; rfl
  have h₁ : ∀ x : ℝ × ℝ × ℝ, surfaceBasis.repr x 1 = x.2.1 := fun x ↦ by
    rw [Canon.Bord2.lineBasis_repr, show (1 : Fin 3) = Fin.succ (0 : Fin 2) from rfl,
      Fin.cons_succ, Canon.Bord2.lineBasis_repr]
    rfl
  have h₂ : ∀ x : ℝ × ℝ × ℝ, surfaceBasis.repr x 2 = x.2.2 := fun x ↦ by
    rw [Canon.Bord2.lineBasis_repr, show (2 : Fin 3) = Fin.succ (Fin.succ (0 : Fin 1)) from rfl,
      Fin.cons_succ, Canon.Bord2.lineBasis_repr, Fin.cons_succ]
    simp [Canon.Bord2.positionBasis]
  rw [normalDet, Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, h₀, h₁, h₂]
  simp only [show (1 : Fin 3) = Fin.succ (0 : Fin 2) from rfl,
    show (2 : Fin 3) = Fin.succ (1 : Fin 2) from rfl, Fin.cons_zero, Fin.cons_succ]
  ring

/-- A pair with nonzero volume next to some vector is independent. -/
theorem linearIndependent_of_normalDet_ne_zero {n : ℝ × ℝ × ℝ} {v : Fin 2 → ℝ × ℝ × ℝ}
    (h : normalDet surfaceBasis n v ≠ 0) : LinearIndependent ℝ v := by
  by_contra hv
  refine h ?_
  have : ¬ LinearIndependent ℝ (Fin.cons n v : Fin 3 → ℝ × ℝ × ℝ) := fun h' ↦
    hv (linearIndependent_finCons.1 h').1
  simp [normalDet, AlternatingMap.map_linearDependent _ _ this]

/-- The differential of the function of a band, in coordinates. -/
theorem fderiv_sheet_apply {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (q v : ℝ × ℝ × ℝ) :
    fderiv ℝ (sheet G) q v = 4 * (2 * q.2.2 - 1) * v.2.2 -
      (v.1 * fderiv ℝ G (q.1, q.2.1) (1, 0) + v.2.1 * fderiv ℝ G (q.1, q.2.1) (0, 1)) := by
  rw [(Canon.Bord2.hasFDerivAt_sheet hG q).fderiv]
  have hv : ((v.1, v.2.1) : ℝ × ℝ) = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2.1 • ((0 : ℝ), (1 : ℝ)) := by
    simp
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [hv, map_add, map_smul, map_smul]
  simp [smul_eq_mul]

/-- The derivative of `G` in the height, at the point below a point of the band. -/
def foldDs (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ G (q.1, q.2.1) (1, 0)

/-- The derivative of `G` in the time, at the point below a point of the band. -/
def foldDt (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ G (q.1, q.2.1) (0, 1)

/-- The vector `(k, β)` of the plane lifted to the band of `G` and multiplied by `x = 1 - 2 y`. -/
def foldVec (G : ℝ × ℝ → ℝ) (k β : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - 2 * q.2.2) * k, (1 - 2 * q.2.2) * β, -(k * foldDs G q + β * foldDt G q) / 4)

/-- The rotation of `foldVec` by a right angle in the band. -/
def foldRot (G : ℝ × ℝ → ℝ) (k β : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((-foldDt G q * (k * foldDs G q + β * foldDt G q) - 4 * (1 - 2 * q.2.2) ^ 2 * β) / 4,
    (4 * (1 - 2 * q.2.2) ^ 2 * k + foldDs G q * (k * foldDs G q + β * foldDt G q)) / 4,
    -(1 - 2 * q.2.2) * (k * foldDt G q - β * foldDs G q) / 4)

/-- The two fields `foldVec` and `foldRot`, turned by the angle `θ`. -/
def foldField (G : ℝ × ℝ → ℝ) (k β θ : ℝ) (q : ℝ × ℝ × ℝ) : Fin 2 → ℝ × ℝ × ℝ :=
  ![Real.cos θ • foldVec G k β q + Real.sin θ • foldRot G k β q,
    -Real.sin θ • foldVec G k β q + Real.cos θ • foldRot G k β q]

/-- The differential of the band kills both fields. -/
theorem fderiv_sheet_foldField {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (k β θ : ℝ) (q : ℝ × ℝ × ℝ)
    (i : Fin 2) : fderiv ℝ (sheet G) q (foldField G k β θ q i) = 0 := by
  fin_cases i <;>
    simp [fderiv_sheet_apply hG, foldField, foldVec, foldRot, foldDs, foldDt] <;> ring

/-- A vector along which the function of a band increases at its zeros. -/
def bandNormal (G : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-foldDs G q, -foldDt G q, -4 * (1 - 2 * q.2.2))

/-- The derivative of the band along `bandNormal` is a sum of squares. -/
theorem fderiv_sheet_bandNormal {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (sheet G) q (bandNormal G q) =
      foldDs G q ^ 2 + foldDt G q ^ 2 + 16 * (1 - 2 * q.2.2) ^ 2 := by
  simp [fderiv_sheet_apply hG, bandNormal, foldDs, foldDt]
  ring

/-- At a zero of a regular band the derivative along `bandNormal` is positive. -/
theorem fderiv_sheet_bandNormal_pos {G : ℝ × ℝ → ℝ} (hG : IsRegularFunction G) {q : ℝ × ℝ × ℝ}
    (hq : sheet G q = 0) : 0 < fderiv ℝ (sheet G) q (bandNormal G q) := by
  rw [fderiv_sheet_bandNormal hG.contDiff]
  by_contra hcon
  have h₁ : foldDs G q = 0 := by
    nlinarith [sq_nonneg (foldDs G q), sq_nonneg (foldDt G q), sq_nonneg (1 - 2 * q.2.2)]
  have h₂ : foldDt G q = 0 := by
    nlinarith [sq_nonneg (foldDs G q), sq_nonneg (foldDt G q), sq_nonneg (1 - 2 * q.2.2)]
  have h₃ : 1 - 2 * q.2.2 = 0 := by
    nlinarith [sq_nonneg (foldDs G q), sq_nonneg (foldDt G q), sq_nonneg (1 - 2 * q.2.2)]
  refine hG.fderiv_ne_zero (q.1, q.2.1) ?_ (ContinuousLinearMap.ext fun v ↦ ?_)
  · simp only [sheet] at hq
    nlinarith
  · have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hv, map_add, map_smul, map_smul]
    simp only [foldDs] at h₁
    simp only [foldDt] at h₂
    simp [h₁, h₂]

/-- The volume of the fields next to `bandNormal` is minus a product of sums of squares. -/
theorem normalDet_foldField (G : ℝ × ℝ → ℝ) (k β θ : ℝ) (q : ℝ × ℝ × ℝ) :
    normalDet surfaceBasis (bandNormal G q) (foldField G k β θ q) =
      -((foldDs G q ^ 2 + foldDt G q ^ 2 + 16 * (1 - 2 * q.2.2) ^ 2) *
        (4 * (1 - 2 * q.2.2) ^ 2 * (k ^ 2 + β ^ 2) +
          (k * foldDs G q + β * foldDt G q) ^ 2)) / 16 := by
  rw [normalDet_surfaceBasis]
  simp [foldField, foldVec, foldRot, bandNormal]
  linear_combination (-((foldDs G q ^ 2 + foldDt G q ^ 2 + 16 * (1 - 2 * q.2.2) ^ 2) *
        (4 * (1 - 2 * q.2.2) ^ 2 * (k ^ 2 + β ^ 2) +
          (k * foldDs G q + β * foldDt G q) ^ 2)) / 16) * Real.sin_sq_add_cos_sq θ

/-- The data of a framing of the band of `G` along its folds: a number `k ≠ 0`, a function `b` of
the plane with `k ∂ₛG + b ∂ₜG` nonzero where `G` vanishes, and an angle on the band. -/
structure FoldData (G : ℝ × ℝ → ℝ) where
  /-- The height component. -/
  k : ℝ
  /-- The time component. -/
  b : ℝ × ℝ → ℝ
  /-- The angle by which the fields are turned. -/
  angle : ℝ × ℝ × ℝ → ℝ
  k_ne_zero : k ≠ 0
  regular : IsRegularFunction G
  contDiff_b : ContDiff ℝ ∞ b
  contDiff_angle : ContDiff ℝ ∞ angle
  fold_ne_zero : ∀ z, G z = 0 → k * fderiv ℝ G z (1, 0) + b z * fderiv ℝ G z (0, 1) ≠ 0

namespace FoldData

variable {G : ℝ × ℝ → ℝ} (D : FoldData G)

/-- The fields of fold data. -/
def field (q : ℝ × ℝ × ℝ) : Fin 2 → ℝ × ℝ × ℝ :=
  foldField G D.k (D.b (q.1, q.2.1)) (D.angle q) q

/-- The fields of fold data are smooth. -/
theorem contDiff_field : ContDiff ℝ ∞ D.field := by
  have hq : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hD : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ G (q.1, q.2.1) v := fun v ↦
    ((D.regular.contDiff.fderiv_right (by simp)).comp hq).clm_apply contDiff_const
  have hs : ContDiff ℝ ∞ (foldDs G) := hD _
  have ht : ContDiff ℝ ∞ (foldDt G) := hD _
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ D.b (q.1, q.2.1) := D.contDiff_b.comp hq
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ ↦ 1 - 2 * q.2.2 := by fun_prop
  have hA : ContDiff ℝ ∞ fun q ↦ foldVec G D.k (D.b (q.1, q.2.1)) q := by
    unfold foldVec; fun_prop
  have hB : ContDiff ℝ ∞ fun q ↦ foldRot G D.k (D.b (q.1, q.2.1)) q := by
    unfold foldRot; fun_prop
  have ha := D.contDiff_angle
  refine contDiff_pi.2 fun i ↦ ?_
  fin_cases i
  · simp only [field, foldField, Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  · simp only [field, foldField, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fun_prop

/-- At the zeros of the band the volume of the fields next to `bandNormal` is negative. -/
theorem normalDet_neg {q : ℝ × ℝ × ℝ} (hq : sheet G q = 0) :
    normalDet surfaceBasis (bandNormal G q) (D.field q) < 0 := by
  rw [field, normalDet_foldField]
  have h₁ : 0 < foldDs G q ^ 2 + foldDt G q ^ 2 + 16 * (1 - 2 * q.2.2) ^ 2 := by
    rw [← fderiv_sheet_bandNormal D.regular.contDiff]
    exact fderiv_sheet_bandNormal_pos D.regular hq
  have h₂ : 0 < 4 * (1 - 2 * q.2.2) ^ 2 * (D.k ^ 2 + D.b (q.1, q.2.1) ^ 2) +
      (D.k * foldDs G q + D.b (q.1, q.2.1) * foldDt G q) ^ 2 := by
    by_cases hx : 1 - 2 * q.2.2 = 0
    · have hG : G (q.1, q.2.1) = 0 := by
        simp only [sheet] at hq
        nlinarith
      have hne : D.k * foldDs G q + D.b (q.1, q.2.1) * foldDt G q ≠ 0 := D.fold_ne_zero _ hG
      positivity
    · have := D.k_ne_zero
      positivity
  nlinarith [mul_pos h₁ h₂]

/-- The framing of the band given by fold data. -/
def framing : BandFraming G where
  field := D.field
  regular := D.regular
  contDiff_field := D.contDiff_field
  fderiv_field q _ i := fderiv_sheet_foldField D.regular.contDiff _ _ _ q i
  linearIndependent_field _ hq := linearIndependent_of_normalDet_ne_zero (D.normalDet_neg hq).ne

/-- A band framed along its folds is oriented as the signed band of sign `-1`. -/
theorem orientation_surface : D.framing.surface.orientation =
    lineSurface (Canon.Bord2.isRegularFunction_sheet D.regular) (-1 : ℤˣ) :=
  D.framing.orientation_surface fun q hq ↦
    ⟨bandNormal G q, fderiv_sheet_bandNormal_pos D.regular hq, D.normalDet_neg hq⟩

end FoldData

/-- The function of height and time which is `g` of the time. -/
abbrev timeFn (g : ℝ → ℝ) : ℝ × ℝ → ℝ := fun z ↦ g z.2

/-- A regular function of time is regular as a function of height and time. -/
theorem isRegularFunction_timeFn {g : ℝ → ℝ} (hg : IsRegularFunction g) :
    IsRegularFunction (timeFn g) :=
  hg.comp_snd

/-- The derivatives of a function of time alone. -/
theorem fderiv_timeFn {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (z : ℝ × ℝ) :
    fderiv ℝ (timeFn g) z (1, 0) = 0 ∧ fderiv ℝ (timeFn g) z (0, 1) = deriv g z.2 := by
  have h : HasFDerivAt (timeFn g) (deriv g z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    ((hg.differentiable (by simp) z.2).hasDerivAt).comp_hasFDerivAt z hasFDerivAt_snd
  simp [h.fderiv]

/-- The vertical vector and a tangent of the curve of the band of `g`. -/
def tangentialField (g : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : Fin 2 → ℝ × ℝ × ℝ :=
  ![(1, 0, 0), (0, 1 - 2 * q.2.2, -deriv g q.2.1 / 4)]

/-- The tangential fields are oriented as the fold fields are. -/
theorem normalDet_tangentialField_neg {g : ℝ → ℝ} (hg : IsRegularFunction g) {q : ℝ × ℝ × ℝ}
    (hq : sheet (timeFn g) q = 0) :
    normalDet surfaceBasis (bandNormal (timeFn g) q) (tangentialField g q) < 0 := by
  have hpos := fderiv_sheet_bandNormal_pos (isRegularFunction_timeFn hg) hq
  obtain ⟨hs, ht⟩ := fderiv_timeFn hg.contDiff (q.1, q.2.1)
  rw [fderiv_sheet_bandNormal hg.comp_snd.contDiff] at hpos
  rw [normalDet_surfaceBasis]
  simp [tangentialField, bandNormal, foldDs, foldDt, hs, ht] at hpos ⊢
  nlinarith

/-- The tangential framing of the band of a regular function of time. -/
def tangentialFraming {g : ℝ → ℝ} (hg : IsRegularFunction g) : BandFraming (timeFn g) where
  field := tangentialField g
  regular := isRegularFunction_timeFn hg
  contDiff_field := by
    have hd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg.contDiff).2
    refine contDiff_pi.2 fun i ↦ ?_
    fin_cases i
    · exact contDiff_const
    · simp only [tangentialField, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop
  fderiv_field q _ i := by
    obtain ⟨hs, ht⟩ := fderiv_timeFn hg.contDiff (q.1, q.2.1)
    rw [fderiv_sheet_apply (isRegularFunction_timeFn hg).contDiff]
    fin_cases i <;> simp [tangentialField, hs, ht]
    ring
  linearIndependent_field _ hq :=
    linearIndependent_of_normalDet_ne_zero (normalDet_tangentialField_neg hg hq).ne

/-- A tangentially framed band is oriented as the signed band of sign `-1`. -/
theorem orientation_tangentialFraming {g : ℝ → ℝ} (hg : IsRegularFunction g) :
    (tangentialFraming hg).surface.orientation = lineSurface
      (Canon.Bord2.isRegularFunction_sheet (isRegularFunction_timeFn hg)) (-1 : ℤˣ) :=
  (tangentialFraming hg).orientation_surface fun q hq ↦
    ⟨bandNormal _ q, fderiv_sheet_bandNormal_pos (isRegularFunction_timeFn hg) hq,
      normalDet_tangentialField_neg hg hq⟩

end CobordismLow
