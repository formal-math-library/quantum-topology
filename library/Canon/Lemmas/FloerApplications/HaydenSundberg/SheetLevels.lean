/-
Functions with regular levels that cut out a thickened sheet with holes.
-/
import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Level functions of a sheet with holes

A hump of a function is one where that is small and zero where it is large, strictly between in a
window; where it is `0` or `1` it is extremal, so it is stationary, and between it is regular if
the function is.  A hump less disjoint humps inside its plateau cuts out a domain with holes, and
its product with a hump of the square of a transverse coordinate a thick sheet; every level
strictly between `0` and `1` of these is regular.

## Main definitions and results

* `FarFloer.HaydenSundberg.hump`, `FarFloer.HaydenSundberg.holed`,
  `FarFloer.HaydenSundberg.sheetBump`;
* `FarFloer.HaydenSundberg.fderiv_holed_ne_zero`;
* `FarFloer.HaydenSundberg.fderiv_sheetBump_ne_zero`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- One up to `a`, zero from `b` on, decreasing between. -/
def hump (a b s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - a) / (b - a))

section one

variable {a b s : ℝ}

/-- The hump is not negative. -/
theorem hump_nonneg (a b s : ℝ) : 0 ≤ hump a b s :=
  sub_nonneg.2 (Real.smoothTransition.le_one _)

/-- The hump is at most one. -/
theorem hump_le_one (a b s : ℝ) : hump a b s ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

/-- The hump decreases. -/
theorem hump_anti {a b s t : ℝ} (hab : a < b) (h : s ≤ t) : hump a b t ≤ hump a b s :=
  sub_le_sub_left (Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h a) (sub_pos.2 hab).le)) 1

/-- Up to the start of the window the hump is one. -/
theorem hump_eq_one (hab : a < b) (hs : s ≤ a) : hump a b s = 1 := by
  rw [hump, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]

/-- From the end of the window on it vanishes. -/
theorem hump_eq_zero (hab : a < b) (hs : b ≤ s) : hump a b s = 0 := by
  rw [hump, Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
    sub_self]

/-- Where the hump is positive its argument is below the end of the window. -/
theorem lt_of_hump_pos (hab : a < b) (h : 0 < hump a b s) : s < b :=
  lt_of_not_ge fun hs => h.ne' (hump_eq_zero hab hs)

/-- Where the hump is below one its argument is beyond the start of the window. -/
theorem lt_of_hump_lt_one (hab : a < b) (h : hump a b s < 1) : a < s :=
  lt_of_not_ge fun hs => h.ne (hump_eq_one hab hs)

/-- The hump is smooth. -/
theorem contDiff_hump : ContDiff ℝ ∞ (hump a b) :=
  contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

/-- Inside its window the hump decreases strictly. -/
theorem deriv_hump_neg (ha : a < s) (hb : s < b) : deriv (hump a b) s < 0 := by
  have hab : a < b := ha.trans hb
  have h₀ : 0 < (s - a) / (b - a) := div_pos (by linarith) (by linarith)
  have h₁ : (s - a) / (b - a) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h := ((((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((s - a) / (b - a))).hasDerivAt.comp s
    (((hasDerivAt_id s).sub_const a).div_const (b - a)))).const_sub 1
  rw [show hump a b = fun x => 1 - (Real.smoothTransition ∘ fun x => (id x - a) / (b - a)) x
    from rfl, h.deriv, neg_lt_zero]
  exact mul_pos (Real.deriv_smoothTransition_pos h₀ h₁) (div_pos one_pos (by linarith))

end one

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : ℝ} {E U : X → ℝ} {x : X}

/-- A hump of a function is stationary where it is `0` or `1`. -/
theorem fderiv_hump_comp_eq_zero (h : hump a b (E x) = 0 ∨ hump a b (E x) = 1) :
    fderiv ℝ (fun y => hump a b (E y)) x = 0 := by
  rcases h with h | h
  · exact IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => h.le.trans (hump_nonneg a b _))
  · exact IsLocalMax.fderiv_eq_zero
      (Eventually.of_forall fun y => (hump_le_one a b _).trans h.ge)

/-- A hump of a function is regular strictly between `0` and `1` where the function is. -/
theorem fderiv_hump_comp_ne_zero (hab : a < b) (hE : DifferentiableAt ℝ E x)
    (h₀ : 0 < hump a b (E x)) (h₁ : hump a b (E x) < 1) (hd : fderiv ℝ E x ≠ 0) :
    fderiv ℝ (fun y => hump a b (E y)) x ≠ 0 := by
  have hg : DifferentiableAt ℝ (hump a b) (E x) := contDiff_hump.differentiable (by simp) _
  rw [show (fun y => hump a b (E y)) = hump a b ∘ E from rfl,
    (hg.hasDerivAt.comp_hasFDerivAt x hE.hasFDerivAt).fderiv]
  exact smul_ne_zero
    (deriv_hump_neg (lt_of_hump_lt_one hab h₁) (lt_of_hump_pos hab h₀)).ne hd

/-! ### A domain with holes -/

variable {ι : Type*} [Fintype ι] {α β : ι → ℝ} {q : ι → X → ℝ}

/-- A hump less further humps, the holes. -/
def holed (a b : ℝ) (E : X → ℝ) (α β : ι → ℝ) (q : ι → X → ℝ) (x : X) : ℝ :=
  hump a b (E x) - ∑ i, hump (α i) (β i) (q i x)

section holes

variable (hab : a < b) (hαβ : ∀ i, α i < β i) (hin : ∀ i y, q i y < β i → E y ≤ a)
  (hdisj : ∀ i j y, q i y < β i → q j y < β j → i = j)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
include hab hαβ hin hdisj in
/-- Inside a hole the domain is one less that hole, elsewhere it is the outer hump. -/
theorem holed_cases (x : X) :
    (∃ i, q i x < β i ∧ holed a b E α β q x = 1 - hump (α i) (β i) (q i x) ∧
      hump a b (E x) = 1 ∧ ∀ j, j ≠ i → hump (α j) (β j) (q j x) = 0) ∨
    ((∀ i, hump (α i) (β i) (q i x) = 0) ∧ holed a b E α β q x = hump a b (E x)) := by
  classical
  by_cases h : ∃ i, q i x < β i
  · obtain ⟨i, hi⟩ := h
    have hz : ∀ j, j ≠ i → hump (α j) (β j) (q j x) = 0 := fun j hj =>
      hump_eq_zero (hαβ j) (not_lt.1 fun hlt => hj (hdisj j i x hlt hi))
    refine Or.inl ⟨i, hi, ?_, hump_eq_one hab (hin i x hi), hz⟩
    rw [holed, hump_eq_one hab (hin i x hi),
      Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)]
  · simp only [not_exists, not_lt] at h
    have hz : ∀ i, hump (α i) (β i) (q i x) = 0 := fun i => hump_eq_zero (hαβ i) (h i)
    exact Or.inr ⟨hz, by simp [holed, hz]⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
include hab hαβ hin hdisj in
/-- The values lie between `0` and `1`. -/
theorem holed_mem_Icc (x : X) : holed a b E α β q x ∈ Icc (0 : ℝ) 1 := by
  rcases holed_cases hab hαβ hin hdisj x with ⟨i, -, he, -, -⟩ | ⟨-, he⟩ <;> rw [he]
  · exact ⟨sub_nonneg.2 (hump_le_one _ _ _), sub_le_self _ (hump_nonneg _ _ _)⟩
  · exact ⟨hump_nonneg _ _ _, hump_le_one _ _ _⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Inside the outer plateau and off the holes the value is one. -/
theorem holed_eq_one (hab : a < b) (hαβ : ∀ i, α i < β i) (hE : E x ≤ a)
    (hq : ∀ i, β i ≤ q i x) : holed a b E α β q x = 1 := by
  rw [holed, hump_eq_one hab hE,
    Finset.sum_eq_zero fun i _ => hump_eq_zero (hαβ i) (hq i), sub_zero]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
include hab hαβ hin hdisj in
/-- A positive value lies inside the outer window and outside the plateau of every hole. -/
theorem of_holed_pos (h : 0 < holed a b E α β q x) : E x < b ∧ ∀ i, α i < q i x := by
  rcases holed_cases hab hαβ hin hdisj x with ⟨i, hi, he, -, -⟩ | ⟨hz, he⟩ <;> rw [he] at h
  · refine ⟨(hin i x hi).trans_lt hab, fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · exact lt_of_hump_lt_one (hαβ j) (by linarith)
    · exact (hαβ j).trans_le (not_lt.1 fun hlt => hj (hdisj j i x hlt hi))
  · exact ⟨lt_of_hump_pos hab h,
      fun j => lt_of_hump_lt_one (hαβ j) ((hz j).trans_lt one_pos)⟩

/-- The domain is smooth. -/
theorem contDiff_holed (hE : ContDiff ℝ ∞ E) (hq : ∀ i, ContDiff ℝ ∞ (q i)) :
    ContDiff ℝ ∞ (holed a b E α β q) :=
  (contDiff_hump.comp hE).sub (ContDiff.sum fun i _ => contDiff_hump.comp (hq i))

include hab hαβ hin hdisj in
/-- **A domain with holes is regular** at every level strictly between `0` and `1`. -/
theorem fderiv_holed_ne_zero (hE : ContDiff ℝ ∞ E) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hdE : a < E x → E x < b → fderiv ℝ E x ≠ 0)
    (hdq : ∀ i, α i < q i x → q i x < β i → fderiv ℝ (q i) x ≠ 0)
    (h₀ : 0 < holed a b E α β q x) (h₁ : holed a b E α β q x < 1) :
    fderiv ℝ (holed a b E α β q) x ≠ 0 := by
  have hd : ∀ i, DifferentiableAt ℝ (fun y => hump (α i) (β i) (q i y)) x := fun i =>
    (contDiff_hump.comp (hq i)).differentiable (by simp) x
  have hF : fderiv ℝ (holed a b E α β q) x =
      fderiv ℝ (fun y => hump a b (E y)) x - ∑ i, fderiv ℝ (fun y => hump (α i) (β i) (q i y)) x :=
    (((contDiff_hump.comp hE).differentiable (by simp) x).hasFDerivAt.sub
      (HasFDerivAt.fun_sum fun i _ => (hd i).hasFDerivAt)).fderiv
  rw [hF]
  rcases holed_cases hab hαβ hin hdisj x with ⟨i, hi, he, hE1, hz⟩ | ⟨hz, he⟩ <;> rw [he] at h₀ h₁
  · rw [fderiv_hump_comp_eq_zero (Or.inr hE1),
      Finset.sum_eq_single i (fun j _ hj => fderiv_hump_comp_eq_zero (Or.inl (hz j hj))) (by simp),
      zero_sub, neg_ne_zero]
    exact fderiv_hump_comp_ne_zero (hαβ i) ((hq i).differentiable (by simp) x) (by linarith)
      (by linarith) (hdq i (lt_of_hump_lt_one (hαβ i) (by linarith)) hi)
  · rw [Finset.sum_eq_zero fun i _ => fderiv_hump_comp_eq_zero (Or.inl (hz i)), sub_zero]
    exact fderiv_hump_comp_ne_zero hab (hE.differentiable (by simp) x) h₀ h₁
      (hdE (lt_of_hump_lt_one hab h₁) (lt_of_hump_pos hab h₀))

end holes

/-! ### The sheet -/

/-- A function times a hump of the square of a transverse coordinate. -/
def sheetBump (a b : ℝ) (P U : X → ℝ) (x : X) : ℝ :=
  P x * hump a b (U x ^ 2)

/-- The thick sheet is smooth. -/
theorem contDiff_sheetBump {P : X → ℝ} (hP : ContDiff ℝ ∞ P) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (sheetBump a b P U) :=
  hP.mul (contDiff_hump.comp (hU.pow 2))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The values of the thick sheet lie between `0` and `1`. -/
theorem sheetBump_mem_Icc {P : X → ℝ} (hP : P x ∈ Icc (0 : ℝ) 1) :
    sheetBump a b P U x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hP.1 (hump_nonneg _ _ _),
    mul_le_one₀ hP.2 (hump_nonneg _ _ _) (hump_le_one _ _ _)⟩

/-- **A thick sheet is regular** at a level `c` strictly between `0` and `1`, if a direction
leaves `P` fixed and moves `U`, and `P` is regular at that level. -/
theorem fderiv_sheetBump_ne_zero {P : X → ℝ} (ha : 0 ≤ a) (hab : a < b) (hP : ContDiff ℝ ∞ P)
    (hU : ContDiff ℝ ∞ U) (e : X) (hPe : fderiv ℝ P x e = 0) (hUe : fderiv ℝ U x e ≠ 0) {c : ℝ}
    (hc : 0 < c) (hreg : P x = c → fderiv ℝ P x ≠ 0) (h : sheetBump a b P U x = c) :
    fderiv ℝ (sheetBump a b P U) x ≠ 0 := by
  have hd : DifferentiableAt ℝ (fun y => hump a b (U y ^ 2)) x :=
    (contDiff_hump.comp (hU.pow 2)).differentiable (by simp) x
  have hF : fderiv ℝ (sheetBump a b P U) x = P x • fderiv ℝ (fun y => hump a b (U y ^ 2)) x +
      hump a b (U x ^ 2) • fderiv ℝ P x :=
    ((hP.differentiable (by simp) x).hasFDerivAt.mul hd.hasFDerivAt).fderiv
  have hK : 0 < hump a b (U x ^ 2) := lt_of_le_of_ne (hump_nonneg _ _ _) fun h0 => by
    rw [sheetBump, ← h0, mul_zero] at h
    exact hc.ne h
  rw [hF]
  rcases (hump_le_one a b (U x ^ 2)).eq_or_lt with h1 | h1
  · rw [fderiv_hump_comp_eq_zero (E := fun y => U y ^ 2) (Or.inr h1), h1, smul_zero, zero_add,
      one_smul]
    exact hreg (by rwa [sheetBump, h1, mul_one] at h)
  · intro h0
    have hUx : U x ≠ 0 := fun hU0 => by
      have := lt_of_hump_lt_one hab h1
      rw [hU0] at this
      linarith
    have hP0 : P x ≠ 0 := fun h' => by
      rw [sheetBump, h', zero_mul] at h
      exact hc.ne h
    have hg : DifferentiableAt ℝ (hump a b) (U x ^ 2) := contDiff_hump.differentiable (by simp) _
    have hsq := (hU.differentiable (by simp) x).hasFDerivAt.pow 2
    have hcomp := (hg.hasDerivAt.comp_hasFDerivAt x hsq).fderiv
    have he := congrArg (fun L : X →L[ℝ] ℝ => L e) h0
    rw [show (fun y => hump a b (U y ^ 2)) = hump a b ∘ (fun y => U y ^ 2) from rfl, hcomp] at he
    simp [hPe, hP0, hUe, hUx, (deriv_hump_neg (lt_of_hump_lt_one hab h1)
      (lt_of_hump_pos hab hK)).ne] at he

end FarFloer.HaydenSundberg

end
