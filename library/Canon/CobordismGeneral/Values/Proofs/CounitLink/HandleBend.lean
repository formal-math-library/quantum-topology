import Canon.CobordismGeneral.Generation.Proofs.Exports.ExchangeMember
import Canon.CobordismGeneral.Values.Proofs.CounitLink.HandleShape
import Canon.CobordismGeneral.Values.Proofs.StepPath.Segments

/-!
# The handle of the exchange at one and its bending

At the parameter `1` the handle of the exchange is the box between the left end and the cut right
of the origin, over the middle row, with a cut of the row at zero over the lower level.  Along the
deformation to `a ^ 2 - b ^ 2`, for a covector on whose kernel the saddle is positive, it gives
saddle models on the upper box of a mirrored pair with the triangle below it.

## Main definitions

* `CobordismGeneral.Values.handleGrid`, `handleEdge`: the intervals.

## Main results

* `CobordismGeneral.Values.isSaddleModel_bentHandle`: the models.
-/

open Set Matrix Canon Canon.Bordism CobordismLow CobordismGeneral.Generation
open CobordismGeneral.Sites.ExchangePlane (bent bentSlope bentHessianForm abs_bent_le
  bent_middle_pos bent_end_pos bent_inner_lt)
open CobordismLow.Local (pairIndex)
open CobordismLow.Sites (monotone_quad)

noncomputable section

namespace CobordismGeneral.Values

section Ends

variable (P : Type) [TopologicalSpace P]

/-- The rows, the cut at zero and the two levels of the handle of the exchange. -/
def handleGrid : MovingGrid P fun r ↦ (pairIndex r).len :=
  Sites.Exchange.boxGrid P
    (fun d ↦ match d with
      | 0 => (![-2, -1 / 16, -1 / 512, 1 / 32] : Fin 4 → ℝ)
      | 1 => (![-1, -1 / 10000, 1 / 20000] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => (![-1, -1 / 32, 1 / 512, 1 / 16] : Fin 4 → ℝ)
      | 1 => (![-1 / 2, -1 / 20000, 1 / 10000] : Fin 3 → ℝ))
    (fun d ↦ match d with
      | 0 => fun j : Fin 4 ↦ by fin_cases j <;> norm_num
      | 1 => fun j : Fin 3 ↦ by fin_cases j <;> norm_num)
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))
    (fun d ↦ match d with
      | 0 => monotone_quad (by norm_num) (by norm_num) (by norm_num)
      | 1 => Sites.Exchange.monotone_triple (by norm_num) (by norm_num))

/-- The left end and the cut of the first direction of the plane at the parameter `1`. -/
def handleEdge : MovingGrid P fun _ : Fin 1 ↦ 1 :=
  edgeGrid P ![-9 / 2, 13 / 32] ![-7 / 2, 7 / 16] (fun x ↦ by fin_cases x <;> norm_num)
    (Sites.Exchange.monotone_pair (by norm_num)) (Sites.Exchange.monotone_pair (by norm_num))

end Ends

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {τ : C(P, ℝ)} {w : C(P, Coord 2)}
  {B : C(P, FramingSpace (c + 2) (j + 3))}

/-- **The handle of the exchange along its deformation**, for a covector on whose kernel the
saddle at the origin is positive, gives saddle models. -/
theorem isSaddleModel_bentHandle (hc : c ≤ j + 1) (hτ : ∀ p, τ p ∈ Icc (0 : ℝ) 1)
    (hw : ∀ p, w p ≠ 0)
    (hpos : ∀ p, 0 < bentHessianForm (τ p) (-(w p 1) - 3 / 16 * (1 - τ p) * w p 0) (w p 0)) :
    IsSaddleModel (cubeFaces (j + 1) handleShape)
      (saddleGrid (handleGrid P) (exchangeEdge P) (handleEdge P) j) (bentProfile 1 τ) w B := by
  have hbox : ∀ p, ∀ z ∈ cornerPlane (handleGrid P) (handleEdge P) p,
      z 0 - 3 / 16 * (1 - τ p) * z 1 ≤ 1 / 2 ∧
        |z 0 - 3 / 16 * (1 - τ p) * z 1| ≤ 5 ∧ |z 1| ≤ 1 / 16 := fun p z hz ↦ by
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := hz
    simp [handleGrid, handleEdge, edgeGrid, Sites.Exchange.boxGrid] at h₁ h₂ h₃ h₄
    obtain ⟨ht, ht'⟩ := hτ p
    exact ⟨by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hval : ∀ p (z : Coord 2),
      bentProfile 1 τ (z, p) = bent (τ p) (z 0 - 3 / 16 * (1 - τ p) * z 1) (z 1) := fun p z ↦ by
    simp [bentProfile]
  have hslope : ∀ p (z : Coord 2), fibreDeriv (bentProfile 1 τ) (z, p) (Pi.single 0 1) = 0 →
      bentSlope (τ p) (z 0 - 3 / 16 * (1 - τ p) * z 1) (z 1) = 0 := fun p z h ↦ by
    simpa [fibreDeriv_bentProfile (show (1 : ℝ) * 1 = 1 by norm_num)] using h
  refine isSaddleModel_handle (isSmoothAlongFibres_bentProfile _ _) hc (fun x p h ↦ ?_)
    (fun x p s hs z hz ↦ ?_) (fun x p z hz ha ↦ ?_) (fun v hv p z hz hb hd ↦ ?_)
    (fun p z hz hb hd ↦ ?_) (fun p z hz hd ↦ ?_) hw
  · fin_cases x <;> norm_num [exchangeEdge, edgeGrid] at h
  · have hs2 : 400 ≤ s ^ 2 := by
      fin_cases x <;> simp [exchangeEdge, edgeGrid] at hs <;> nlinarith [hs.1, hs.2]
    obtain ⟨-, ha, hb⟩ := hbox p z hz
    have := abs_le.1 (abs_bent_le (hτ p) ha hb)
    rw [hval]
    simp [handleGrid, Sites.Exchange.boxGrid]
    linarith
  · obtain ⟨-, -, hb⟩ := hbox p z hz
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
    obtain ⟨ht, ht'⟩ := hτ p
    rw [hval]
    change (1 / 10000 : ℝ) ≤ _
    fin_cases x <;> simp [handleEdge, edgeGrid] at ha
    · linarith [bent_end_pos (hτ p) (a := z 0 - 3 / 16 * (1 - τ p) * z 1)
        (by nlinarith [ha.2]) hb]
    · linarith [bent_middle_pos (hτ p) (a := z 0 - 3 / 16 * (1 - τ p) * z 1)
        ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩ hb]
  · obtain ⟨ha, -, hb₂⟩ := hbox p z hz
    have hb₁ : 1 / 32 ≤ |z 1| := by
      rcases hv with rfl | rfl <;> simp [handleGrid, Sites.Exchange.boxGrid] at hb
      · exact le_trans (by linarith [hb.2]) (neg_le_abs _)
      · exact le_trans (by linarith [hb.1]) (le_abs_self _)
    rw [hval]
    change _ ≤ (-1 / 10000 : ℝ)
    linarith [bent_inner_lt (hτ p) hb₁ hb₂ ha (hslope p z hd)]
  · obtain ⟨ha, -, -⟩ := hbox p z hz
    have hb' : |z 1| ≤ 1 / 512 := by
      simp [handleGrid, Sites.Exchange.boxGrid] at hb
      exact abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
    obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb'
    have h := hslope p z hd
    rw [hval]
    change (-1 / 20000 : ℝ) ≤ _
    linarith [neg_bent_le_of_critical (hτ p) ha hb₁ hb₂ h]
  · obtain rfl : z = 0 := bentProfile_eq_zero_of_critical (by norm_num) (hτ p)
      (by simpa using (hbox p z hz).1) hd
    refine ⟨fun y hy hI ↦ ?_, ?_, crossVector (w p), ?_, ?_⟩
    · revert hI hy
      fin_cases y <;> norm_num [handleGrid, Sites.Exchange.boxGrid, bentProfile, bent]
    · simp [planeForm_bentProfile (show (1 : ℝ) * 1 = 1 by norm_num)]
      obtain ⟨ht, ht'⟩ := hτ p
      nlinarith [sq_nonneg (1 - τ p)]
    · refine lt_of_lt_of_eq (hpos p) ?_
      simp [planeForm_bentProfile (show (1 : ℝ) * 1 = 1 by norm_num), crossVector, bentHessianForm]
      ring
    · simp only [crossVector, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
      ring

end CobordismGeneral.Values
