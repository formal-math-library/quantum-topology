import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Elbows
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.TurningCell
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.MorseProfiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The folded evaluations are isomorphic to the evaluation

Along the elbow of the evaluation the fold framing never points against the tangential one, so
an angle between them stays strictly between minus a quarter and a quarter of a turn and is zero
on the straight parts. The two framed bordisms are therefore isomorphic over the identification of
their oriented bordisms.

## Main results

* `CobordismLow.FramedModel.exists_evFoldIso`: the isomorphism.
-/

open Set Filter Topology CategoryTheory

noncomputable section

namespace CobordismLow

open Canon.Bord2 (sheet elbowFn)

namespace FramedModel

/-- The change of frame from the tangential field to the fold field of a band of `g`, at the time
and position `x`. -/
def foldChange (g : ℝ → ℝ) (k : ℤˣ) (x : ℝ × ℝ) : Fin 2 → Fin 2 → ℝ :=
  let K : ℝ := ((k : ℤ) : ℝ)
  let θ : ℝ := Real.pi * ((1 - K) / 2 + K * x.2)
  let d := deriv g x.1
  let N := (d * d + 4 * (1 - 2 * x.2) ^ 2) / 4
  ![![Real.cos θ * ((1 - 2 * x.2) * K) - Real.sin θ * (d * N),
      Real.cos θ * d + Real.sin θ * ((1 - 2 * x.2) * K)],
    ![-Real.sin θ * ((1 - 2 * x.2) * K) - Real.cos θ * (d * N),
      -Real.sin θ * d + Real.cos θ * ((1 - 2 * x.2) * K)]]

/-- The fold field is the tangential field changed by `foldChange`. -/
theorem recombine_foldChange {g : ℝ → ℝ} (hg : Canon.Bord2.IsRegularFunction g) (k : ℤˣ)
    (q : ℝ × ℝ × ℝ) :
    recombine (foldChange g k q.2) (tangentialField g q) = (foldBand hg k).field q := by
  obtain ⟨h₁, h₂⟩ := fderiv_timeFn hg.contDiff (q.1, q.2.1)
  funext i
  fin_cases i <;>
    simp [recombine, foldChange, tangentialField, foldBand, FoldData.framing, FoldData.field,
      FoldData.standard, foldField, foldVec, foldRot, foldDs, foldDt, h₁, h₂, Fin.sum_univ_two,
      Prod.ext_iff] <;>
    constructor <;> (try constructor) <;> ring

/-- The first entry of the change of frame is positive on the elbow of the evaluation. -/
theorem foldChange_pos (k : ℤˣ) {x : ℝ × ℝ} (hx : (2 * x.2 - 1) ^ 2 = elbowFn x.1) :
    0 < foldChange elbowFn k x 0 0 ∧ 0 < det2 (foldChange elbowFn k x) := by
  obtain ⟨t, y⟩ := x
  simp only at hx
  set d := deriv elbowFn t with hd
  have hd0 : d ≤ 0 := Canon.Bord2.deriv_elbowFn_nonpos t
  have hd1 : 1 - 2 * y = 0 → d < 0 := fun h ↦ hd0.lt_of_ne (Canon.Bord2.deriv_elbowFn_ne_zero
    (by rw [← hx, show 2 * y - 1 = 0 by linarith]; norm_num))
  have hy : 0 ≤ y ∧ y ≤ 1 := by
    have := (Canon.Bord2.elbowFn_mem_Icc t).2
    constructor <;> nlinarith
  have hsin : 0 ≤ Real.sin (Real.pi * y) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hy.1) (mul_le_of_le_one_right Real.pi_pos.le hy.2)
  have hcos : 1 - 2 * y ≠ 0 → 0 < (1 - 2 * y) * Real.cos (Real.pi * y) := fun h ↦ by
    rcases h.lt_or_gt with h | h
    · refine mul_pos_of_neg_of_neg h (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_) <;>
        nlinarith [Real.pi_pos]
    · exact mul_pos h (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],
        by nlinarith [Real.pi_pos]⟩)
  have hN : 0 ≤ (d * d + 4 * (1 - 2 * y) ^ 2) / 4 := by nlinarith [mul_self_nonneg d]
  have hmain : 0 < (1 - 2 * y) * Real.cos (Real.pi * y) -
      Real.sin (Real.pi * y) * (d * ((d * d + 4 * (1 - 2 * y) ^ 2) / 4)) := by
    by_cases h : 1 - 2 * y = 0
    · rw [show Real.pi * y = Real.pi / 2 by rw [show y = 1 / 2 by linarith]; ring,
        Real.sin_pi_div_two, h]
      nlinarith [hd1 h, mul_pos (neg_pos.2 (hd1 h)) (mul_pos_of_neg_of_neg (hd1 h) (hd1 h))]
    · nlinarith [hcos h, mul_nonneg hsin (mul_nonneg (neg_nonneg.2 hd0) hN)]
  have hdet : 0 < det2 (foldChange elbowFn k (t, y)) := by
    have e : det2 (foldChange elbowFn k (t, y)) =
        (1 - 2 * y) ^ 2 + d * (d * ((d * d + 4 * (1 - 2 * y) ^ 2) / 4)) := by
      simp only [det2, foldChange, Matrix.cons_val_zero, Matrix.cons_val_one, ← hd,
        Matrix.cons_val_fin_one]
      rcases Int.units_eq_one_or k with rfl | rfl <;> push_cast <;>
        linear_combination ((1 - 2 * y) ^ 2 + d * (d * ((d * d + 4 * (1 - 2 * y) ^ 2) / 4))) *
          Real.sin_sq_add_cos_sq _
    rw [e]
    by_cases h : 1 - 2 * y = 0
    · nlinarith [mul_pos_of_neg_of_neg (hd1 h) (hd1 h), sq_nonneg (1 - 2 * y),
        mul_pos (mul_pos_of_neg_of_neg (hd1 h) (hd1 h)) (mul_pos_of_neg_of_neg (hd1 h) (hd1 h))]
    · nlinarith [sq_pos_of_ne_zero h, mul_nonneg (mul_self_nonneg d) hN]
  refine ⟨?_, hdet⟩
  rcases Int.units_eq_one_or k with rfl | rfl
  · simp only [foldChange, Matrix.cons_val_zero, Units.val_one, Int.cast_one, ← hd]
    rw [show Real.pi * ((1 - 1) / 2 + 1 * y) = Real.pi * y by ring]
    linarith
  · simp only [foldChange, Matrix.cons_val_zero, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, ← hd]
    rw [show Real.pi * ((1 - -1) / 2 + -1 * y) = Real.pi - Real.pi * y by ring, Real.cos_pi_sub,
      Real.sin_pi_sub]
    linarith

/-- The angle of the change of frame. -/
def foldAngle (k : ℤˣ) (x : ℝ × Ambient) : ℝ :=
  Real.arctan (foldChange elbowFn k (x.1, Canon.firstCoord x.2) 0 1 /
    foldChange elbowFn k (x.1, Canon.firstCoord x.2) 0 0)

/-- The folded evaluation differs from the evaluation by a turning angle. -/
theorem isTurningAngle_evFold (k : ℤˣ) :
    FramedBordism.IsTurningAngle ev (evFold k) (foldAngle k) := by
  have hzero : ∀ q ∈ ev.toSurface.carrier,
      (2 * Canon.firstCoord q.2.2 - 1) ^ 2 = elbowFn q.2.1 := fun q hq ↦ by
    have h := hq.1
    simp only [bandCoords_apply, sheet, timeFn] at h
    linarith
  have hch : ∀ q ∈ ev.toSurface.carrier,
      FramedSurface.changeMatrix ev.toSurface (evFold k).toSurface q =
        foldChange elbowFn k (q.2.1, Canon.firstCoord q.2.2) := fun q hq ↦ by
    refine FramedSurface.changeMatrix_eq hq ?_
    funext i
    change recombine _ ((tangentialFraming isRegularFunction_elbowFn).surface.frame q) i =
      (foldBand isRegularFunction_elbowFn k).surface.frame q i
    rw [BandFraming.frame_surface (foldBand isRegularFunction_elbowFn k) hq,
      ← recombine_foldChange isRegularFunction_elbowFn k (bandCoords q)]
    simp only [recombine, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [BandFraming.frame_surface (tangentialFraming isRegularFunction_elbowFn) hq]
    rfl
  refine ⟨rfl, fun q hq ↦ ?_, ?_, fun q hq ↦ ?_, 1 / 4, 3 / 4, by norm_num, fun x hx h ↦ ?_⟩
  · rw [hch q hq]
    exact (foldChange_pos k (x := (q.2.1, Canon.firstCoord q.2.2)) (hzero q hq)).2
  · have hd : Continuous (deriv elbowFn) :=
      (contDiff_infty_iff_deriv.1 Canon.Bord2.contDiff_elbowFn).2.continuous
    have hc : ∀ j, Continuous fun x : ℝ × Ambient ↦
        foldChange elbowFn k (x.1, Canon.firstCoord x.2) 0 j := fun j ↦ by
      fin_cases j <;> simp only [foldChange, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;> fun_prop
    exact Real.continuous_arctan.comp_continuousOn ((hc 1).continuousOn.div (hc 0).continuousOn
      fun x hx ↦ (foldChange_pos k (x := (x.1, Canon.firstCoord x.2))
        (hzero ((0 : ℝ), x) hx)).1.ne')
  · rw [hch q hq]
    have h0 := (foldChange_pos k (x := (q.2.1, Canon.firstCoord q.2.2)) (hzero q hq)).1
    simp only [foldAngle]
    set a := foldChange elbowFn k (q.2.1, Canon.firstCoord q.2.2) 0 0
    set b := foldChange elbowFn k (q.2.1, Canon.firstCoord q.2.2) 0 1
    have hs : 0 < Real.sqrt (1 + (b / a) ^ 2) := Real.sqrt_pos.2 (by positivity)
    refine ⟨a * Real.sqrt (1 + (b / a) ^ 2), mul_pos h0 hs, ?_, ?_⟩
    · change a = _
      rw [Real.cos_arctan]
      field_simp
    · change b = _
      rw [Real.sin_arctan]
      field_simp
  · have hz := hzero ((0 : ℝ), x) hx
    rcases h with h | h
    · simp only at hz
      have hev : elbowFn =ᶠ[𝓝 x.1] fun _ ↦ (1 : ℝ) :=
        (eventually_lt_nhds h).mono fun s hs ↦ Canon.Bord2.elbowFn_of_le hs.le
      have hd : deriv elbowFn x.1 = 0 := by rw [hev.deriv_eq, deriv_const]
      rw [hev.self_of_nhds] at hz
      have hy : Canon.firstCoord x.2 = 0 ∨ Canon.firstCoord x.2 = 1 := by
        rcases mul_eq_zero.1 (show Canon.firstCoord x.2 * (Canon.firstCoord x.2 - 1) = 0 by
          linear_combination hz / 4) with e | e
        exacts [Or.inl e, Or.inr (sub_eq_zero.1 e)]
      rcases Int.units_eq_one_or k with rfl | rfl <;> rcases hy with e | e <;>
        norm_num [foldAngle, foldChange, hd, e]
    · exfalso
      simp only at hz
      rw [Canon.Bord2.elbowFn_of_ge h.le] at hz
      nlinarith [sq_nonneg (2 * Canon.firstCoord x.2 - 1)]

/-- The evaluation is isomorphic to the folded one over the identification of the oriented
bordisms. -/
theorem exists_evFoldIso (k : ℤˣ) : ∃ e : ev ≅ evFold k, FramedTwoCell.oriented e.hom =
    eqToHom ((isTurningAngle_evFold k).oriented_eq rfl) :=
  (isTurningAngle_evFold k).exists_iso rfl reachesEnds_ev

end FramedModel

end CobordismLow
