/-
Tubes with standard end discs can be given standard margins around them.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Loops
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Standard margins

A smooth tube whose end discs are the standard ones up to the modulus two agrees there with one
whose end discs are standard up to the modulus three.

## Main results

* `FiniteTypeFoundations.exists_standard_margins`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The affine map of the plane which gives the end disc of a component. -/
def flatEnd (a : ArcIndex g f) (e : Bool) (w : ℂ) : Space :=
  !₂[ArcIndex.endX a e + ArcIndex.footWidth a * (if ArcIndex.rightEnd a e then w.im else -w.im),
    -(w.re / 12), faceHeight (ArcIndex.isTop a)]

theorem flatEnd_eq (a : ArcIndex g f) (e : Bool) {w : ℂ} (hw : ‖w‖ ≤ 3) :
    flatEnd a e w = (endPoint a e w : Space) := by
  have hi := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hr := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have key : ∀ (n : ℕ) (i : Fin n) (b : Bool) (u : ℝ), |u| ≤ 3 →
      pairPoint n i b + 1 / (6 * ((n : ℝ) + 1)) * u ∈ Icc (-1 : ℝ) 1 := by
    intro n i b u hu
    rw [abs_le] at hu
    have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : ∀ s : ℝ, 2 * (((i : ℕ) : ℝ) + 1 + s) / ((n : ℝ) + 1) - 1 +
        1 / (6 * ((n : ℝ) + 1)) * u = (2 * (((i : ℕ) : ℝ) + 1 + s) + u / 6) / ((n : ℝ) + 1) - 1 :=
      fun s => by field_simp; ring
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    cases b <;> simp only [pairPoint, Bool.false_eq_true, ↓reduceIte, e] <;>
      rw [mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hn, div_le_iff₀ hn] <;>
        constructor <;> linarith
  rw [endPoint, coe_facePoint _ ?_ ⟨by linarith, by linarith⟩]
  · rfl
  rcases a with j | j <;> simp only [ArcIndex.endX, ArcIndex.footWidth] <;>
    refine key _ j _ _ ?_ <;> split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- **Margins can be made standard.** -/
theorem exists_standard_margins (a : ArcIndex g f) {K : ℝ × ℂ → Space} (hK : ContDiff ℝ ∞ K)
    (he : ∀ w, ‖w‖ ≤ 2 → K (0, w) = (endPoint a false w : Space) ∧
      K (1, w) = (endPoint a true w : Space)) :
    ∃ K' : ℝ × ℂ → Space, ContDiff ℝ ∞ K' ∧
      (∀ t w, ‖w‖ ≤ 2 → K' (t, w) = K (t, w)) ∧
      (∀ t, fderiv ℝ K' (t, 0) = fderiv ℝ K (t, 0)) ∧
      ∀ w, ‖w‖ ≤ 3 → K' (0, w) = (endPoint a false w : Space) ∧
        K' (1, w) = (endPoint a true w : Space) := by
  let K' : ℝ × ℂ → Space := fun p =>
    K p + ((1 - p.1) • (flatEnd a false p.2 - K (0, p.2)) +
      p.1 • (flatEnd a true p.2 - K (1, p.2)))
  have hs : ∀ t (w : ℂ), ‖w‖ ≤ 2 → K' (t, w) = K (t, w) := fun t w hw => by
    simp only [K', flatEnd_eq a _ (hw.trans (by norm_num)), ← (he w hw).1, ← (he w hw).2,
      sub_self, smul_zero, add_zero]
  have hA : ∀ e, ContDiff ℝ ∞ fun p : ℝ × ℂ => flatEnd a e p.2 := fun e => by
    have hi := Complex.imCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := ∞))
    have hr := Complex.reCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (n := ∞))
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l
    · show ContDiff ℝ ∞ fun p : ℝ × ℂ => ArcIndex.endX a e +
        ArcIndex.footWidth a * (if ArcIndex.rightEnd a e then p.2.im else -p.2.im)
      cases ArcIndex.rightEnd a e
      · exact contDiff_const.add (contDiff_const.mul hi.neg)
      · exact contDiff_const.add (contDiff_const.mul hi)
    · exact (hr.div_const 12).neg
    · exact contDiff_const
  refine ⟨K', hK.add (((contDiff_const.sub contDiff_fst).smul ((hA false).sub
      (hK.comp (contDiff_const.prodMk contDiff_snd)))).add (contDiff_fst.smul
      ((hA true).sub (hK.comp (contDiff_const.prodMk contDiff_snd))))), hs, fun t => ?_,
    fun w hw => ?_⟩
  · refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
      (show ((t, (0 : ℂ)) : ℝ × ℂ) ∈ {p : ℝ × ℂ | ‖p.2‖ < 2} by simp)] with p hp
    exact hs p.1 p.2 (le_of_lt hp)
  · simp [K', ← flatEnd_eq a _ hw]

end FiniteTypeFoundations

end
