import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Changes of time between two sequences of knots

For two strictly increasing sequences of as many knots there is a smooth function with positive
derivative taking each knot of the first to the one of the second.  It depends continuously on
the knots and is the identity when the sequences are equal.

## Main definitions

* `CobordismProgram.Walls.Planar.knotMap b a`: the function taking `b e` to `a e`.

## Main results

* `CobordismProgram.Walls.Planar.knotMap_knot`, `knotMap_self`, `deriv_knotMap_pos`.
* `CobordismProgram.Walls.Planar.isSmoothAlongFibres_knotMap`: smoothness in families.
-/

open Set Canon.Bordism Real
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {n : ℕ}

/-- A slope not above one nor above any ratio of corresponding gaps. -/
def knotRate (b a : Fin (n + 1) → ℝ) : ℝ :=
  ∏ e : Fin n, min 1 ((a e.succ - a e.castSucc) / (b e.succ - b e.castSucc))

/-- The excess of a gap over the one of the first sequence at that slope. -/
def knotExcess (b a : Fin (n + 1) → ℝ) (e : Fin n) : ℝ :=
  a e.succ - a e.castSucc - knotRate b a * (b e.succ - b e.castSucc)

/-- **The change of time taking the knots `b` to the knots `a`.** -/
def knotMap (b a : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  a 0 + knotRate b a * (t - b 0) + ∑ e : Fin n,
    knotExcess b a e * smoothTransition ((t - b e.castSucc) / (b e.succ - b e.castSucc))

variable {b a : Fin (n + 1) → ℝ}

/-- The ratio of two gaps is positive. -/
theorem gapRatio_pos (hb : StrictMono b) (ha : StrictMono a) (e : Fin n) :
    0 < (a e.succ - a e.castSucc) / (b e.succ - b e.castSucc) :=
  div_pos (sub_pos.2 (ha Fin.castSucc_lt_succ)) (sub_pos.2 (hb Fin.castSucc_lt_succ))

/-- The slope is positive. -/
theorem knotRate_pos (hb : StrictMono b) (ha : StrictMono a) : 0 < knotRate b a :=
  Finset.prod_pos fun e _ ↦ lt_min one_pos (gapRatio_pos hb ha e)

/-- No excess is negative. -/
theorem knotExcess_nonneg (hb : StrictMono b) (ha : StrictMono a) (e : Fin n) :
    0 ≤ knotExcess b a e := by
  refine sub_nonneg.2 ((le_div_iff₀ (sub_pos.2 (hb Fin.castSucc_lt_succ))).1 ?_)
  have h := fun e' ↦ le_min zero_le_one (gapRatio_pos hb ha e').le
  rw [knotRate, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
  exact (mul_le_of_le_one_right (h e) (Finset.prod_le_one (fun e' _ ↦ h e') fun _ _ ↦
    min_le_left _ _)).trans (min_le_right _ _)

/-- The differences of a sequence up to a place add up to its increase. -/
theorem sum_ite_castSucc_lt : ∀ {n : ℕ} (g : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
    (∑ e : Fin n, if e.castSucc < i then g e.succ - g e.castSucc else 0) = g i - g 0
  | 0, g, i => by simp [Fin.fin_one_eq_zero i]
  | n + 1, g, i => by
    induction i using Fin.cases with
    | zero => simp
    | succ j =>
      have h := sum_ite_castSucc_lt (g ∘ Fin.succ) j
      simp only [Function.comp_apply] at h
      rw [Fin.sum_univ_succ, Fin.castSucc_zero, if_pos (Fin.succ_pos j)]
      simp only [← Fin.succ_castSucc, Fin.succ_lt_succ_iff, h]
      exact (add_comm _ _).trans (sub_add_sub_cancel _ _ _)

/-- **The change of time takes each knot to its target.** -/
theorem knotMap_knot (hb : StrictMono b) (i : Fin (n + 1)) : knotMap b a (b i) = a i := by
  have hterm : ∀ e : Fin n, knotExcess b a e *
      smoothTransition ((b i - b e.castSucc) / (b e.succ - b e.castSucc)) =
      if e.castSucc < i then (fun j ↦ a j - knotRate b a * b j) e.succ -
        (fun j ↦ a j - knotRate b a * b j) e.castSucc else 0 := fun e ↦ by
    have hd : 0 < b e.succ - b e.castSucc := sub_pos.2 (hb Fin.castSucc_lt_succ)
    split_ifs with h
    · rw [smoothTransition.one_of_one_le ((one_le_div hd).2 (sub_le_sub_right
        (hb.monotone (Fin.castSucc_lt_iff_succ_le.1 h)) _)), knotExcess]
      ring
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (hb.monotone (not_lt.1 h))) hd.le), mul_zero]
  rw [knotMap, Finset.sum_congr rfl fun e _ ↦ hterm e,
    sum_ite_castSucc_lt (fun j ↦ a j - knotRate b a * b j) i]
  ring

/-- **Between equal knots the change of time is the identity.** -/
theorem knotMap_self (ha : StrictMono a) (t : ℝ) : knotMap a a t = t := by
  have h : knotRate a a = 1 := Finset.prod_eq_one fun e _ ↦ by
    rw [div_self (sub_pos.2 (ha Fin.castSucc_lt_succ)).ne', min_self]
  simp [knotMap, knotExcess, h]

/-- **The change of time has positive derivative.** -/
theorem deriv_knotMap_pos (hb : StrictMono b) (ha : StrictMono a) (t : ℝ) :
    0 < deriv (knotMap b a) t := by
  let g : ℝ → ℝ := fun t ↦ ∑ e : Fin n,
    knotExcess b a e * smoothTransition ((t - b e.castSucc) / (b e.succ - b e.castSucc))
  have hg : Monotone g := fun x y hxy ↦ Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (smoothTransition.monotone <| div_le_div_of_nonneg_right
      (sub_le_sub_right hxy _) (sub_pos.2 (hb Fin.castSucc_lt_succ)).le) (knotExcess_nonneg hb ha e)
  have hd : Differentiable ℝ g :=
    (ContDiff.sum fun _ _ ↦ contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)) : ContDiff ℝ ∞ g).differentiable (by simp)
  have h : HasDerivAt (knotMap b a) (knotRate b a * 1 + deriv g t) t :=
    ((((hasDerivAt_id t).sub_const (b 0)).const_mul (knotRate b a)).const_add (a 0)).add
      (hd t).hasDerivAt
  rw [h.deriv, mul_one]
  exact add_pos_of_pos_of_nonneg (knotRate_pos hb ha) hg.deriv_nonneg

/-- **With knots continuous in a parameter the change of time is smooth along fibres.** -/
theorem isSmoothAlongFibres_knotMap {P : Type*} [TopologicalSpace P]
    {b a : P → Fin (n + 1) → ℝ} (hb : Continuous b) (ha : Continuous a)
    (hmono : ∀ s, StrictMono (b s)) :
    IsSmoothAlongFibres (fun q : ℝ × P ↦ knotMap (b q.2) (a q.2) q.1) univ := by
  have hgap : ∀ e : Fin n, Continuous fun s ↦ b s e.succ - b s e.castSucc := by fun_prop
  have hne : ∀ (e : Fin n) s, b s e.succ - b s e.castSucc ≠ 0 := fun e s ↦
    (sub_pos.2 (hmono s Fin.castSucc_lt_succ)).ne'
  have hrate : Continuous fun s ↦ knotRate (b s) (a s) :=
    continuous_finsetProd _ fun e _ ↦ continuous_const.min
      (((continuous_apply e.succ).comp ha).sub ((continuous_apply e.castSucc).comp ha) |>.div
        (hgap e) (hne e))
  let φ : P → ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n + 1) → ℝ) := fun s ↦
    (knotRate (b s) (a s), a s 0, knotExcess (b s) (a s),
      fun e ↦ (b s e.succ - b s e.castSucc)⁻¹, b s)
  have hφ : Continuous φ := by
    refine hrate.prodMk (((continuous_apply 0).comp ha).prodMk ((continuous_pi fun e ↦ ?_).prodMk
      ((continuous_pi fun e ↦ (hgap e).inv₀ (hne e)).prodMk hb)))
    exact (((continuous_apply e.succ).comp ha).sub ((continuous_apply e.castSucc).comp ha)).sub
      (hrate.mul (hgap e))
  let g : ℝ × (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n + 1) → ℝ)) → ℝ := fun x ↦
    x.2.2.1 + x.2.1 * (x.1 - x.2.2.2.2.2 0) + ∑ e : Fin n,
      x.2.2.2.1 e * smoothTransition ((x.1 - x.2.2.2.2.2 e.castSucc) * x.2.2.2.2.1 e)
  have hg : ContDiff ℝ ∞ g := by
    refine ContDiff.add (by fun_prop) (ContDiff.sum fun e _ ↦ ?_)
    exact ContDiff.mul (by fun_prop) (smoothTransition.contDiff.comp (by fun_prop))
  convert IsSmoothAlongFibres.of_contDiff_param hg hφ univ using 1
  funext q
  simp [g, φ, knotMap, div_eq_mul_inv]

end CobordismProgram.Walls.Planar
