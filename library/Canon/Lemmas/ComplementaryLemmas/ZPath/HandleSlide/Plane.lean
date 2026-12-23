/-
Planar functions and flows.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.HandleSlide.Count
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Planar functions and flows

We compute the index of a critical point of a function on the plane, and we study paths along a
family of planar fields.
-/

open Set Bundle Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.HandleSlide

/-- The index of a critical point at which the space is the sum of a part on which the Hessian is
negative definite and one on which it is not negative. -/
theorem morseIndex_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {x : E} {V W : Submodule ℝ E}
    (hV : ∀ v ∈ V, v ≠ 0 → secondDerivInChart 𝓘(ℝ, E) g x v v < 0)
    (hW : ∀ v ∈ W, 0 ≤ secondDerivInChart 𝓘(ℝ, E) g x v v)
    (h : finrank ℝ E ≤ finrank ℝ V + finrank ℝ W) : morseIndex 𝓘(ℝ, E) g x = finrank ℝ V := by
  refine IsGreatest.csSup_eq ⟨⟨V, rfl, hV⟩, ?_⟩
  rintro n ⟨U, rfl, hU⟩
  have hd : Disjoint U W := Submodule.disjoint_def.2 fun v hv hv' ↦ by
    by_contra h0
    exact (hU v hv h0).not_ge (hW v hv')
  have := Submodule.finrank_add_finrank_le_of_disjoint hd
  omega

section Plane

variable {g P Q : (Fin 2 → ℝ) → ℝ}

/-- The linear map with the coefficients `a` and `b`. -/
abbrev lin (a b : ℝ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.proj 0 + b • ContinuousLinearMap.proj 1

theorem lin_eq_zero_iff {a b : ℝ} : lin a b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ by simp [lin, h]⟩
  · simpa using DFunLike.congr_fun h ![1, 0]
  · simpa using DFunLike.congr_fun h ![0, 1]

theorem secondDerivInChart_apply (h : ∀ w, HasFDerivAt g (lin (P w) (Q w)) w) {w : Fin 2 → ℝ}
    {P' Q' : (Fin 2 → ℝ) →L[ℝ] ℝ} (hP : HasFDerivAt P P' w) (hQ : HasFDerivAt Q Q' w)
    (u v : Fin 2 → ℝ) :
    secondDerivInChart 𝓘(ℝ, Fin 2 → ℝ) g w u v = P' u * v 0 + Q' u * v 1 := by
  have e : secondDerivInChart 𝓘(ℝ, Fin 2 → ℝ) g w = fderiv ℝ (fderiv ℝ g) w := by
    simp [secondDerivInChart, chartAt_self_eq]
  have hd : fderiv ℝ g = fun w ↦ lin (P w) (Q w) := funext fun w ↦ (h w).fderiv
  have h2 : HasFDerivAt (fun w ↦ lin (P w) (Q w)) _ w :=
    (hP.smul_const (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ)).add
      (hQ.smul_const (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ))
  rw [e, hd, h2.fderiv]
  simp

/-- The index of a saddle. -/
theorem morseIndex_eq_one {w u v : Fin 2 → ℝ}
    (hu : secondDerivInChart 𝓘(ℝ, Fin 2 → ℝ) g w u u < 0) (hv : v ≠ 0)
    (hv' : 0 ≤ secondDerivInChart 𝓘(ℝ, Fin 2 → ℝ) g w v v) :
    morseIndex 𝓘(ℝ, Fin 2 → ℝ) g w = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h1 := finrank_span_singleton (K := ℝ) hu0
  have h2 := finrank_span_singleton (K := ℝ) hv
  have key (a : ℝ) (z : Fin 2 → ℝ) : secondDerivInChart 𝓘(ℝ, Fin 2 → ℝ) g w (a • z) (a • z) =
      a ^ 2 * secondDerivInChart 𝓘(ℝ, Fin 2 → ℝ) g w z z := by
    simp [sq, mul_assoc]
  rw [← h1]
  refine morseIndex_eq (W := Submodule.span ℝ {v}) (fun z hz hz0 ↦ ?_) (fun z hz ↦ ?_) ?_
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [key]
    have ha : a ≠ 0 := by rintro rfl; simp at hz0
    exact mul_neg_of_pos_of_neg (by positivity) hu
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [key]
    positivity
  · rw [h1, h2]
    simp

end Plane

theorem antitoneOn_of_exists {g : ℝ → ℝ} {s t : ℝ} (hg : ContinuousOn g (Icc s t))
    (h : ∀ T ∈ Ioo s t, ∃ d ≤ 0, HasDerivAt g d T) : AntitoneOn g (Icc s t) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc s t) hg ?_ ?_ <;> rw [interior_Icc] <;>
    intro T hT <;> obtain ⟨d, h0, hd⟩ := h T hT
  · exact hd.differentiableAt.differentiableWithinAt
  · exact hd.deriv.le.trans h0

section Potential

variable {lo hi : ℝ} {x : ℝ → ℝ}

/-- The potential of `x` does not rise along a path in the direction of `x - x²`. -/
theorem antitoneOn_potential (hx : ContinuousOn x (Icc lo hi))
    (hd : ∀ T ∈ Ioo lo hi, ∃ C : ℝ, 0 < C ∧ HasDerivAt x (C * (x T - x T ^ 2)) T) :
    AntitoneOn (fun T ↦ x T ^ 3 / 3 - x T ^ 2 / 2) (Icc lo hi) :=
  antitoneOn_of_exists (by fun_prop) fun T hT ↦ by
    obtain ⟨C, hC, hxT⟩ := hd T hT
    refine ⟨-(C * (x T - x T ^ 2) ^ 2), neg_nonpos.2 (by positivity),
      (((hxT.pow 3).div_const 3).sub ((hxT.pow 2).div_const 2)).congr_deriv ?_⟩
    push_cast
    ring

/-- Where the potential of `x` is constant, `x` is `0` or `1`. -/
theorem eq_of_potential_eq (hx : ContinuousOn x (Icc lo hi))
    (hd : ∀ T ∈ Ioo lo hi, ∃ C : ℝ, 0 < C ∧ HasDerivAt x (C * (x T - x T ^ 2)) T) {s t T : ℝ}
    (hs : s ∈ Icc lo hi) (ht : t ∈ Icc lo hi)
    (hst : x s ^ 3 / 3 - x s ^ 2 / 2 = x t ^ 3 / 3 - x t ^ 2 / 2) (hT : T ∈ Ioo s t) :
    x T - x T ^ 2 = 0 ∧ x T ^ 3 / 3 - x T ^ 2 / 2 = x s ^ 3 / 3 - x s ^ 2 / 2 := by
  have hV := antitoneOn_potential hx hd
  have hc {r : ℝ} (hr : r ∈ Ioo s t) : x r ^ 3 / 3 - x r ^ 2 / 2 = x s ^ 3 / 3 - x s ^ 2 / 2 := by
    have hr' : r ∈ Icc lo hi := ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩
    exact le_antisymm (hV hs hr' hr.1.le) (hst.le.trans (hV hr' ht hr.2.le))
  obtain ⟨C, hC, hxT⟩ := hd T ⟨hs.1.trans_lt hT.1, hT.2.trans_le ht.2⟩
  have h1 := (((hxT.pow 3).div_const 3).sub ((hxT.pow 2).div_const 2)).unique
    ((hasDerivAt_const T (x s ^ 3 / 3 - x s ^ 2 / 2)).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem hT).mono fun r hr ↦ hc hr))
  have h2 : C * (x T - x T ^ 2) ^ 2 = 0 := by
    push_cast at h1
    linear_combination -h1
  exact ⟨by simpa [hC.ne'] using h2, hc hT⟩

end Potential

/-- Along a path in the direction of the family of planar fields
`(x - x², (2 x - 1) y + b (x - x²))` between two of the points `(0, 0)` and `(1, 0)`, the coordinate
`y` and the parameter `b` are zero. -/
theorem path_core {lo hi b : ℝ} (hlt : lo < hi) {x y : ℝ → ℝ} (hx : ContinuousOn x (Icc lo hi))
    (hy : ContinuousOn y (Icc lo hi))
    (hd : ∀ T ∈ Ioo lo hi, ∃ C : ℝ, 0 < C ∧ HasDerivAt x (C * (x T - x T ^ 2)) T ∧
      HasDerivAt y (C * ((2 * x T - 1) * y T + b * (x T - x T ^ 2))) T)
    (hinj : ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, x s = x t → y s = y t → s = t)
    (h0 : x lo = 0 ∨ x lo = 1) (h0' : y lo = 0) (h1 : x hi = 0 ∨ x hi = 1) (h1' : y hi = 0) :
    x lo = 0 ∧ x hi = 1 ∧ b = 0 ∧ ∀ T ∈ Icc lo hi, y T = 0 := by
  have hdx (T : ℝ) (hT : T ∈ Ioo lo hi) :
      ∃ C : ℝ, 0 < C ∧ HasDerivAt x (C * (x T - x T ^ 2)) T := by
    obtain ⟨C, hC, h, -⟩ := hd T hT
    exact ⟨C, hC, h⟩
  have hV := antitoneOn_potential hx hdx
  have hE {s t T : ℝ} (hs : s ∈ Icc lo hi) (ht : t ∈ Icc lo hi)
      (hst : x s ^ 3 / 3 - x s ^ 2 / 2 = x t ^ 3 / 3 - x t ^ 2 / 2) (hT : T ∈ Ioo s t) :=
    eq_of_potential_eq hx hdx hs ht hst hT
  have hL {T : ℝ} (h0 : x lo = 0) (hT : T ∈ Icc lo hi) (h : x T = 0) : y T = 0 := by
    have := antitoneOn_of_exists (g := fun r ↦ y r ^ 2) (s := lo) (t := T)
      ((hy.mono (Icc_subset_Icc_right hT.2)).pow 2) fun r hr ↦ by
        obtain ⟨e1, e2⟩ := hE (left_mem_Icc.2 hlt.le) hT (by rw [h0, h]) hr
        obtain ⟨C, hC, -, hyr⟩ := hd r ⟨hr.1, hr.2.trans_le hT.2⟩
        have e : x r = 0 := by rw [h0] at e2; nlinarith
        refine ⟨-(2 * C * y r ^ 2), neg_nonpos.2 (by positivity), (hyr.pow 2).congr_deriv ?_⟩
        rw [e]
        push_cast
        ring
    have := this (left_mem_Icc.2 hT.1) (right_mem_Icc.2 hT.1) hT.1
    simp only [h0'] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using this) (sq_nonneg _))
  have hR {T : ℝ} (h1 : x hi = 1) (hT : T ∈ Icc lo hi) (h : x T = 1) : y T = 0 := by
    have := antitoneOn_of_exists (g := fun r ↦ -y r ^ 2) (s := T) (t := hi)
      ((hy.mono (Icc_subset_Icc_left hT.1)).pow 2).neg fun r hr ↦ by
        obtain ⟨e1, e2⟩ := hE hT (right_mem_Icc.2 hlt.le) (by rw [h1, h]) hr
        obtain ⟨C, hC, -, hyr⟩ := hd r ⟨hT.1.trans_lt hr.1, hr.2⟩
        have e : x r = 1 := by rw [h] at e2; nlinarith
        refine ⟨-(2 * C * y r ^ 2), neg_nonpos.2 (by positivity), (hyr.pow 2).neg.congr_deriv ?_⟩
        rw [e]
        push_cast
        ring
    have := this (left_mem_Icc.2 hT.2) (right_mem_Icc.2 hT.2) hT.2
    simp only [h1'] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using this) (sq_nonneg _))
  have hl := left_mem_Icc.2 hlt.le
  have hr := right_mem_Icc.2 hlt.le
  obtain ⟨m, hm⟩ := exists_between hlt
  have hm' : m ∈ Icc lo hi := Ioo_subset_Icc_self hm
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · obtain ⟨e1, e2⟩ := hE hl hr (by rw [h0, h1]) hm
    have e : x m = 0 := by rw [h0] at e2; nlinarith
    exact absurd (hinj _ hl _ hm' (h0.trans e.symm) (h0'.trans (hL h0 hm' e).symm)) hm.1.ne
  · have hI {T : ℝ} (hT : T ∈ Icc lo hi) :
        (x T - x T ^ 2) * y T - b * (x T ^ 2 / 2 - x T ^ 3 / 3) = 0 := by
      have hc : ContinuousOn (fun T ↦ (x T - x T ^ 2) * y T - b * (x T ^ 2 / 2 - x T ^ 3 / 3))
        (Icc lo hi) := by fun_prop
      have hI : ∀ T ∈ Ioo lo hi,
          HasDerivAt (fun T ↦ (x T - x T ^ 2) * y T - b * (x T ^ 2 / 2 - x T ^ 3 / 3)) 0 T :=
        fun T hT ↦ by
          obtain ⟨C, -, hxT, hyT⟩ := hd T hT
          refine (((hxT.sub (hxT.pow 2)).mul hyT).sub ((((hxT.pow 2).div_const 2).sub
            ((hxT.pow 3).div_const 3)).const_mul b)).congr_deriv ?_
          simp only [Pi.sub_apply, Pi.pow_apply]
          push_cast
          ring
      have e1 := antitoneOn_of_exists hc (fun T hT ↦ ⟨0, le_rfl, hI T hT⟩) hl hT hT.1
      have e2 := antitoneOn_of_exists hc.neg
        (fun T hT ↦ ⟨0, le_rfl, (hI T hT).neg.congr_deriv neg_zero⟩) hl hT hT.1
      simp only [Pi.neg_apply, h0, h0'] at e1 e2
      linarith
    refine ⟨h0, h1, ?_, fun T hT ↦ ?_⟩
    · have := hI hr
      rw [h1, h1'] at this
      linarith
    · have hb := hI hr
      rw [h1, h1'] at hb
      have := hI hT
      rw [show b = 0 by linarith, zero_mul, sub_zero, mul_eq_zero,
        show x T - x T ^ 2 = x T * (1 - x T) by ring, mul_eq_zero, sub_eq_zero] at this
      rcases this with (h | h) | h
      exacts [hL h0 hT h, hR h1 hT h.symm, h]
  · have := hV hl hr hlt.le
    simp only [h0, h1] at this
    norm_num at this
  · obtain ⟨e1, e2⟩ := hE hl hr (by rw [h0, h1]) hm
    have e : x m = 1 := by rw [h0] at e2; nlinarith
    exact absurd (hinj _ hm' _ hr (e.trans h1.symm) ((hR h1 hm' e).trans h1'.symm)) hm.2.ne

end ComplementaryLemmas.ZPath.HandleSlide
