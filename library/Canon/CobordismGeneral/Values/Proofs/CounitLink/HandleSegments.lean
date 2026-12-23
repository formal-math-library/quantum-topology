import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedBirth
import Canon.CobordismGeneral.Generation.Proofs.Exports.TurnedProfile
import Canon.CobordismGeneral.Values.Proofs.CounitLink.HandleBend

/-!
# From the bent handle of the exchange to the upper box of a mirrored pair

The square of the first time of the plane plus a profile of the second, low at the outer cuts and
high at the middle one, gives saddle models on the upper box of a mirrored pair with the triangle
below it where the profile has maxima only.  Two segments of such models lead from `a ^ 2 - b ^ 2`
in the box of the exchange to the standard cubic read backwards: the intervals grow around the
saddle, and then the maximum moves to `(1, 1)`.

## Main definitions

* `CobordismGeneral.Values.grownGrid`, `mirroredPairGrid`, `shiftedEdge`: the intervals.
* `CobordismGeneral.Values.topProfile`: the moving maximum.

## Main results

* `CobordismGeneral.Values.isSaddleModel_handle_shifted`: the criterion.
* `CobordismGeneral.Values.isSaddleModel_grow`, `isSaddleModel_raise`: the segments.
-/

open Set Matrix Canon Canon.Bordism CobordismLow CobordismGeneral.Generation
open scoped ContDiff unitInterval
open CobordismLow.Local (pairIndex)
open CobordismLow.Sites (monotone_quad pairProfile)

noncomputable section

namespace CobordismGeneral.Values

section Ends

variable (P : Type) [TopologicalSpace P]

/-- The grown intervals around the saddle. -/
def grownGrid : MovingGrid P fun r ↦ (pairIndex r).len :=
  Sites.Exchange.boxGrid P
    (fun d ↦ match d with
      | 0 => (![-5, -5 / 2, -1 / 16, 2] : Fin 4 → ℝ)
      | 1 => (![-3, -1 / 16, 2] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => (![-4, -2, 1 / 16, 5 / 2] : Fin 4 → ℝ)
      | 1 => (![-2, -1 / 32, 3] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => fun j : Fin 4 ↦ by fin_cases j <;> norm_num
      | 1 => fun j : Fin 3 ↦ by fin_cases j <;> norm_num)
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))

/-- The intervals of a pair read backwards in the second direction of the plane. -/
def mirroredPairGrid : MovingGrid P fun r ↦ (pairIndex r).len :=
  Sites.Exchange.boxGrid P
    (fun d ↦ match d with
      | 0 => (![-4, 1 / 64, 3 / 8, 3] : Fin 4 → ℝ)
      | 1 => (![-3, 1 / 16, 2] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => (![-3, 1 / 32, 5 / 8, 4] : Fin 4 → ℝ)
      | 1 => (![-2, 1 / 8, 3] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => fun j : Fin 4 ↦ by fin_cases j <;> norm_num
      | 1 => fun j : Fin 3 ↦ by fin_cases j <;> norm_num)
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))

/-- The intervals of the lower directions in the shifted placement: those of a pair, doubled. -/
def shiftedEdge : MovingGrid P fun _ : Fin 1 ↦ 1 :=
  edgeGrid P ![-18, 16] ![-16, 18] (fun x ↦ by fin_cases x <;> norm_num)
    (Sites.Exchange.monotone_pair (by norm_num)) (Sites.Exchange.monotone_pair (by norm_num))

end Ends

/-! ### The criterion -/

section Criterion

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {D : MovingGrid P fun r ↦ (pairIndex r).len}
  {X A : MovingGrid P fun _ : Fin 1 ↦ 1} {μ : ℝ × P → ℝ} {w : C(P, Coord 2)}
  {B : C(P, FramingSpace (c + 2) (j + 3))}

/-- **A square plus a profile with maxima**, low at the outer cuts and high at the middle one,
gives saddle models on the part. -/
theorem isSaddleModel_handle_shifted (hμ : IsSmoothAlongFibres μ univ) (hc : c ≤ j + 1)
    (houtside : ∀ x p, (0 : ℝ) ∉ Icc (X.lo 0 x p) (X.hi 0 x p))
    (hfar : ∀ x p, ∀ t ∈ Icc (X.lo 0 x p) (X.hi 0 x p), ∀ a ∈ Ioo (A.lo 0 0 p) (A.hi 0 1 p),
      ∀ b ∈ Ioo (D.lo 0 (1 : Fin 4) p) (D.hi 0 (3 : Fin 4) p),
        a ^ 2 + μ (b, p) - t ^ 2 ≤ D.lo 1 (1 : Fin 3) p)
    (hside : ∀ x p, ∀ a ∈ Icc (A.lo 0 x p) (A.hi 0 x p),
      ∀ b ∈ Ioo (D.lo 0 (1 : Fin 4) p) (D.hi 0 (3 : Fin 4) p),
        D.hi 1 (2 : Fin 3) p ≤ a ^ 2 + μ (b, p))
    (houter : ∀ v : Fin 4, v = 1 ∨ v = 3 → ∀ p, ∀ b ∈ Icc (D.lo 0 v p) (D.hi 0 v p),
      μ (b, p) ≤ D.lo 1 (1 : Fin 3) p)
    (hcut : ∀ p, ∀ b ∈ Icc (D.lo 0 (2 : Fin 4) p) (D.hi 0 (2 : Fin 4) p),
      D.hi 1 (1 : Fin 3) p ≤ μ (b, p))
    (hcrit : ∀ p, ∀ b ∈ Ioo (D.lo 0 (1 : Fin 4) p) (D.hi 0 (3 : Fin 4) p),
      deriv (fun x ↦ μ (x, p)) b = 0 → (∀ y : Fin 3, y ≠ 0 →
        μ (b, p) ∉ Icc (D.lo 1 y p) (D.hi 1 y p)) ∧ deriv (deriv fun x ↦ μ (x, p)) b < 0 ∧
          ∃ v : Coord 2, 0 < 2 * v 0 ^ 2 + deriv (deriv fun x ↦ μ (x, p)) b * v 1 ^ 2 ∧
            w p ⬝ᵥ v = 0)
    (hw : ∀ p, w p ≠ 0) :
    IsSaddleModel (cubeFaces (j + 1) handleShape) (saddleGrid D X A j) (shiftedProfile μ) w B := by
  have hd₀ : ∀ z p, fibreDeriv (shiftedProfile μ) (z, p) (Pi.single 0 1) = 0 → z 0 = 0 :=
    fun z p h ↦ by simpa [fibreDeriv_shiftedProfile hμ] using h
  refine isSaddleModel_handle (isSmoothAlongFibres_shiftedProfile hμ) hc houtside
    (fun x p t ht z hz ↦ hfar x p t ht _ hz.1 _ hz.2) (fun x p z hz ha ↦ hside x p _ ha _ hz.2)
    (fun v hv p z _ hb hd ↦ ?_) (fun p z _ hb hd ↦ ?_) (fun p z hz hd ↦ ?_) hw
  · simpa [shiftedProfile, hd₀ z p hd] using houter v hv p _ hb
  · simpa [shiftedProfile, hd₀ z p hd] using hcut p _ hb
  · obtain ⟨h₀, h₁⟩ := (fibreDeriv_shiftedProfile_eq_zero_iff hμ (z, p)).1 hd
    obtain ⟨hlev, hneg, v, hv, hwv⟩ := hcrit p _ hz.2 h₁
    refine ⟨fun y hy ↦ ?_, ?_, v, ?_, hwv⟩
    · simpa [shiftedProfile, show z 0 = 0 from h₀] using hlev y hy
    · simp [fderiv_fderiv_shiftedProfile hμ]
      nlinarith
    · rw [fderiv_fderiv_shiftedProfile hμ]
      nlinarith

end Criterion

/-! ### The segments -/

variable {j c : ℕ} {B : C(I, FramingSpace (c + 2) (j + 3))}

/-- The planar covector turning to the second coordinate, negated. -/
def raiseCovector : C(I, Coord 2) :=
  ⟨fun t ↦ ![1 - (t : ℝ), (t : ℝ) - 2], by fun_prop⟩

/-- The growing intervals of the second direction of the plane. -/
theorem linearGrid_handle_row (t : I) (v : Fin 4) :
    (linearGrid (handleGrid Unit) (grownGrid Unit)).lo 0 v t =
        (1 - (t : ℝ)) * (![-2, -1 / 16, -1 / 512, 1 / 32] : Fin 4 → ℝ) v +
          (t : ℝ) * (![-5, -5 / 2, -1 / 16, 2] : Fin 4 → ℝ) v ∧
      (linearGrid (handleGrid Unit) (grownGrid Unit)).hi 0 v t =
        (1 - (t : ℝ)) * (![-1, -1 / 32, 1 / 512, 1 / 16] : Fin 4 → ℝ) v +
          (t : ℝ) * (![-4, -2, 1 / 16, 5 / 2] : Fin 4 → ℝ) v :=
  ⟨rfl, rfl⟩

/-- The growing intervals of the level. -/
theorem linearGrid_handle_level (t : I) (y : Fin 3) :
    (linearGrid (handleGrid Unit) (grownGrid Unit)).lo 1 y t =
        (1 - (t : ℝ)) * (![-1, -1 / 10000, 1 / 20000] : Fin 3 → ℝ) y +
          (t : ℝ) * (![-3, -1 / 16, 2] : Fin 3 → ℝ) y ∧
      (linearGrid (handleGrid Unit) (grownGrid Unit)).hi 1 y t =
        (1 - (t : ℝ)) * (![-1 / 2, -1 / 20000, 1 / 10000] : Fin 3 → ℝ) y +
          (t : ℝ) * (![-2, -1 / 32, 3] : Fin 3 → ℝ) y :=
  ⟨rfl, rfl⟩

/-- **The intervals grow around `a ^ 2 - b ^ 2`.** -/
theorem isSaddleModel_grow (hc : c ≤ j + 1) :
    IsSaddleModel (cubeFaces (j + 1) handleShape)
      (saddleGrid (linearGrid (handleGrid Unit) (grownGrid Unit))
        (linearGrid (exchangeEdge Unit) (shiftedEdge Unit))
        (linearGrid (handleEdge Unit) (pairEdge Unit)) j)
      (shiftedProfile fun x : ℝ × I ↦ -x.1 ^ 2) raiseCovector B := by
  refine isSaddleModel_handle_shifted (IsSmoothAlongFibres.of_contDiff (g := fun b : ℝ ↦ -b ^ 2)
    (by fun_prop)) hc (fun x t h ↦ ?_) (fun x t s hs a ha b hb ↦ ?_) (fun x t a ha b hb ↦ ?_)
    (fun v hv t b hb ↦ ?_) (fun t b hb ↦ ?_) (fun t b _ hd ↦ ?_) fun t h ↦ ?_
  · fin_cases x <;> simp [exchangeEdge, shiftedEdge, edgeGrid] at h <;>
      linarith [h.1, h.2, t.2.1, t.2.2]
  · have hs2 : 256 ≤ s ^ 2 := by
      fin_cases x <;> simp [exchangeEdge, shiftedEdge, edgeGrid] at hs <;>
        nlinarith [hs.1, hs.2, t.2.1, t.2.2]
    simp [handleEdge, pairEdge, edgeGrid] at ha
    have ha2 : a ^ 2 ≤ 81 := by nlinarith [ha.1, ha.2, t.2.1, t.2.2]
    rw [(linearGrid_handle_level t 1).1]
    simp
    nlinarith [sq_nonneg b, t.2.1, t.2.2]
  · have ha2 : (13 / 32 + 243 / 32 * (t : ℝ)) ^ 2 ≤ a ^ 2 := by
      fin_cases x <;> simp [handleEdge, pairEdge, edgeGrid] at ha <;>
        nlinarith [ha.1, ha.2, t.2.1, t.2.2]
    rw [(linearGrid_handle_row t 1).1, (linearGrid_handle_row t 3).2] at hb
    simp at hb
    have hb2 : b ^ 2 ≤ (1 / 16 + 39 / 16 * (t : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [hb.1, t.2.1]) (by linarith [hb.2, t.2.1])
    rw [(linearGrid_handle_level t 2).2]
    simp
    nlinarith [t.2.1, t.2.2]
  · have hb2 : (1 / 32 + 63 / 32 * (t : ℝ)) ^ 2 ≤ b ^ 2 := by
      rw [(linearGrid_handle_row t v).1, (linearGrid_handle_row t v).2] at hb
      rcases hv with rfl | rfl <;> simp at hb <;> nlinarith [hb.1, hb.2, t.2.1, t.2.2]
    rw [(linearGrid_handle_level t 1).1]
    simp
    nlinarith [t.2.1, t.2.2, sq_nonneg ((t : ℝ) - 1 / 60)]
  · rw [(linearGrid_handle_row t 2).1, (linearGrid_handle_row t 2).2] at hb
    simp at hb
    have hb2 := sq_le_sq' (a := b) (b := 1 / 512 * (1 - (t : ℝ)) + 1 / 16 * (t : ℝ))
      (by linarith [hb.1]) (by linarith [hb.2])
    rw [(linearGrid_handle_level t 1).2]
    simp
    nlinarith [t.2.1, t.2.2]
  · have hb0 : b = 0 := by simpa using hd
    subst hb0
    refine ⟨fun y hy h ↦ ?_, by simp, ![2 - (t : ℝ), 1 - (t : ℝ)], ?_, ?_⟩
    · rw [(linearGrid_handle_level t y).1, (linearGrid_handle_level t y).2] at h
      fin_cases y <;> simp at h hy <;> linarith [h.1, h.2, t.2.1, t.2.2]
    · simp
      nlinarith [t.2.2]
    · simp [raiseCovector, dotProduct, Fin.sum_univ_two]
      ring
  · have := congrFun h 1
    simp [raiseCovector] at this
    linarith [t.2.2]

/-- The cubic with maximum `t` at `t`, from `-b ^ 2` to the standard cubic read backwards. -/
def topProfile (t b : ℝ) : ℝ := t - (1 + t / 2) * (b - t) ^ 2 - t * (b - t) ^ 3 / 2

/-- It ends at the standard cubic read backwards. -/
theorem topProfile_one (b : ℝ) : topProfile 1 b = pairProfile 0 (-b) := by
  simp only [topProfile, pairProfile]
  ring

/-- The derivative of the moving maximum. -/
theorem hasDerivAt_topProfile (t b : ℝ) :
    HasDerivAt (topProfile t) (-((b - t) * (2 + t + 3 * t * (b - t) / 2))) b := by
  have h := (hasDerivAt_id' b).sub_const t
  exact ((((h.pow 2).const_mul (1 + t / 2)).const_sub t).sub
    (((h.pow 3).const_mul t).div_const 2)).congr_deriv (by norm_num; ring)

/-- The raised intervals of the second direction of the plane. -/
theorem linearGrid_raise_row (t : I) (v : Fin 4) :
    (linearGrid (grownGrid Unit) (mirroredPairGrid Unit)).lo 0 v t =
        (1 - (t : ℝ)) * (![-5, -5 / 2, -1 / 16, 2] : Fin 4 → ℝ) v +
          (t : ℝ) * (![-4, 1 / 64, 3 / 8, 3] : Fin 4 → ℝ) v ∧
      (linearGrid (grownGrid Unit) (mirroredPairGrid Unit)).hi 0 v t =
        (1 - (t : ℝ)) * (![-4, -2, 1 / 16, 5 / 2] : Fin 4 → ℝ) v +
          (t : ℝ) * (![-3, 1 / 32, 5 / 8, 4] : Fin 4 → ℝ) v :=
  ⟨rfl, rfl⟩

/-- The raised intervals of the level. -/
theorem linearGrid_raise_level (t : I) (y : Fin 3) :
    (linearGrid (grownGrid Unit) (mirroredPairGrid Unit)).lo 1 y t =
        (1 - (t : ℝ)) * (![-3, -1 / 16, 2] : Fin 3 → ℝ) y +
          (t : ℝ) * (![-3, 1 / 16, 2] : Fin 3 → ℝ) y ∧
      (linearGrid (grownGrid Unit) (mirroredPairGrid Unit)).hi 1 y t =
        (1 - (t : ℝ)) * (![-2, -1 / 32, 3] : Fin 3 → ℝ) y +
          (t : ℝ) * (![-2, 1 / 8, 3] : Fin 3 → ℝ) y :=
  ⟨rfl, rfl⟩

/-- **The maximum moves to `(1, 1)`.** -/
theorem isSaddleModel_raise (hc : c ≤ j + 1) :
    IsSaddleModel (cubeFaces (j + 1) handleShape)
      (saddleGrid (linearGrid (grownGrid Unit) (mirroredPairGrid Unit))
        (shiftedEdge I) (pairEdge I) j)
      (shiftedProfile fun x : ℝ × I ↦ topProfile x.2 x.1) (ContinuousMap.const I ![0, -1]) B := by
  refine isSaddleModel_handle_shifted (IsSmoothAlongFibres.of_contDiff_param
    (g := fun x : ℝ × ℝ ↦ topProfile x.2 x.1) (by unfold topProfile; fun_prop)
      (φ := fun t : I ↦ (t : ℝ)) continuous_subtype_val univ) hc (fun x t h ↦ ?_)
    (fun x t s hs a ha b hb ↦ ?_) (fun x t a ha b hb ↦ ?_) (fun v hv t b hb ↦ ?_)
    (fun t b hb ↦ ?_) (fun t b hb hd ↦ ?_) fun t h ↦ ?_
  · fin_cases x <;> norm_num [shiftedEdge, edgeGrid] at h
  · have hs2 : 256 ≤ s ^ 2 := by
      fin_cases x <;> simp [shiftedEdge, edgeGrid] at hs <;> nlinarith [hs.1, hs.2]
    simp [pairEdge, edgeGrid] at ha
    have ha2 : a ^ 2 ≤ 81 := by nlinarith [ha.1, ha.2]
    rw [(linearGrid_raise_row t 1).1, (linearGrid_raise_row t 3).2] at hb
    simp at hb
    rw [(linearGrid_raise_level t 1).1]
    simp [topProfile]
    obtain ⟨ht, ht'⟩ := t.2
    have hd : -3 ≤ b - t := by nlinarith [hb.1]
    have : -((1 + (t : ℝ) / 2) * (b - t) ^ 2) - t * (b - t) ^ 3 / 2 ≤ 27 / 2 := by
      rcases le_total 0 (b - t) with h | h
      · nlinarith [mul_nonneg ht (pow_nonneg h 3)]
      · nlinarith [mul_nonneg ht (mul_nonneg (sq_nonneg (b - t))
          (show 0 ≤ b - (t : ℝ) + 3 by linarith))]
    linarith
  · have ha2 : 64 ≤ a ^ 2 := by
      fin_cases x <;> simp [pairEdge, edgeGrid] at ha <;> nlinarith [ha.1, ha.2]
    rw [(linearGrid_raise_row t 1).1, (linearGrid_raise_row t 3).2] at hb
    simp at hb
    rw [(linearGrid_raise_level t 2).2]
    simp [topProfile]
    obtain ⟨ht, ht'⟩ := t.2
    have hd : |b - (t : ℝ)| ≤ 3 := abs_le.2 ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
    have h2 : (b - (t : ℝ)) ^ 2 ≤ 9 := by nlinarith [sq_abs (b - (t : ℝ)), abs_nonneg (b - (t : ℝ))]
    have h3 : (b - (t : ℝ)) ^ 3 ≤ 27 := by nlinarith [(abs_le.1 hd).2, abs_le.1 hd]
    nlinarith
  · rw [(linearGrid_raise_row t v).1, (linearGrid_raise_row t v).2] at hb
    rw [(linearGrid_raise_level t 1).1]
    obtain ⟨ht, ht'⟩ := t.2
    rcases hv with rfl | rfl <;> simp at hb <;> simp [topProfile]
    · obtain ⟨e, rfl⟩ : ∃ e, b = (t : ℝ) - e := ⟨t - b, by ring⟩
      have he : 2 - 33 / 32 * (t : ℝ) ≤ e := by linarith [hb.2]
      have he' : e ≤ 5 / 2 - 97 / 64 * (t : ℝ) := by linarith [hb.1]
      have hfac : 1 + (t : ℝ) / 2 - t * (5 / 2 - 97 / 64 * (t : ℝ)) / 2 ≤
          1 + (t : ℝ) / 2 - t * e / 2 := by
        nlinarith
      have hsq : (2 - 33 / 32 * (t : ℝ)) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (by linarith) he 2
      nlinarith [mul_le_mul hsq hfac (by nlinarith) (sq_nonneg e), sq_nonneg ((t : ℝ) - 1),
        mul_nonneg ht (sub_nonneg.2 ht'), mul_nonneg (sq_nonneg (t : ℝ)) (sub_nonneg.2 ht')]
    · have hd : 2 ≤ b - (t : ℝ) := by linarith [hb.1]
      nlinarith [mul_nonneg ht (pow_nonneg (show 0 ≤ b - (t : ℝ) by linarith) 3),
        mul_le_mul hd hd (by norm_num) (by linarith)]
  · rw [(linearGrid_raise_row t 2).1, (linearGrid_raise_row t 2).2] at hb
    simp at hb
    rw [(linearGrid_raise_level t 1).2]
    simp [topProfile]
    obtain ⟨ht, ht'⟩ := t.2
    have h2 : (b - (t : ℝ)) ^ 2 ≤ (1 / 16 + 9 / 16 * (t : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [hb.1]) (by linarith [hb.2])
    have h3 : (b - (t : ℝ)) ^ 3 ≤ (1 / 16) ^ 3 := by
      rcases le_total (b - (t : ℝ)) 0 with h | h
      · nlinarith [mul_nonneg (sq_nonneg (b - (t : ℝ))) (neg_nonneg.2 h)]
      · exact pow_le_pow_left₀ h (by linarith [hb.2]) 3
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + (t : ℝ) / 2 by linarith),
      mul_le_mul_of_nonneg_left h3 ht]
  · rw [(linearGrid_raise_row t 1).1, (linearGrid_raise_row t 3).2] at hb
    simp at hb
    obtain ⟨ht, ht'⟩ := t.2
    rw [(hasDerivAt_topProfile t b).deriv] at hd
    have hpos : 0 < 2 + (t : ℝ) + 3 * t * (b - t) / 2 := by nlinarith [hb.1]
    have hb0 : b = (t : ℝ) := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 hd) with h | h <;> linarith
    subst hb0
    have h2 : deriv (deriv fun x ↦ topProfile t x) (t : ℝ) = -(2 + (t : ℝ)) := by
      rw [show (deriv fun x ↦ topProfile t x) =
        fun x ↦ -((x - (t : ℝ)) * (2 + (t : ℝ) + 3 * t * (x - t) / 2)) from
          funext fun x ↦ (hasDerivAt_topProfile t x).deriv]
      have h' := (hasDerivAt_id' (t : ℝ)).sub_const (t : ℝ)
      exact ((h'.mul (((h'.const_mul (3 * (t : ℝ))).div_const 2).const_add (2 + (t : ℝ)))).neg
        ).deriv.trans (by simp)
    refine ⟨fun y hy h ↦ ?_, by rw [h2]; linarith, ![1, 0], ?_, by simp [dotProduct]⟩
    · rw [(linearGrid_raise_level t y).1, (linearGrid_raise_level t y).2] at h
      fin_cases y <;> simp [topProfile] at h hy <;> linarith [h.1, h.2]
    · simp [h2]
  · simpa using congrFun h 1

end CobordismGeneral.Values
