import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Strict saddle functions

A function on a product of two convex open sets is a strict saddle function when its second
derivative is negative definite along the first factor and positive definite along the second.  It
has at most one critical point, and a point critical along the second factor lies below the
critical value unless it is over the critical point.

## Main definitions

* `CobordismGeneral.IsSaddleFun f U V`: a strict saddle function on `U ×ˢ V`.

## Main results

* `CobordismGeneral.IsSaddleFun.eq_of_critical`: at most one critical point.
* `CobordismGeneral.IsSaddleFun.lt_of_partial_snd`: below the critical value off the critical fibre.
* `CobordismGeneral.IsSaddleFun.swap`: exchanging the factors and reversing the sign.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section Segment

variable {f : X → ℝ} {W : Set X} (hW : Convex ℝ W) (hWo : IsOpen W) (hf : ContDiffOn ℝ 2 f W)
  {x y : X} (hx : x ∈ W) (hy : y ∈ W)
include hW hWo hf hx hy

/-- The derivatives of order one and two along a segment. -/
theorem hasDerivAt_segment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (fderiv ℝ f (x + t • (y - x)) (y - x)) t ∧
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • (y - x)) (y - x))
        (fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) (y - x)) t := by
  set d := y - x
  have hm : x + t • d ∈ W := hW.add_smul_sub_mem hx hy ht
  have hd : HasDerivAt (fun t : ℝ ↦ x + t • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hc := hf.contDiffAt (hWo.mem_nhds hm)
  have h₁ : HasFDerivAt f (fderiv ℝ f (x + t • d)) (x + t • d) :=
    (hc.differentiableAt two_ne_zero).hasFDerivAt
  have h₂ : DifferentiableAt ℝ (fderiv ℝ f) (x + t • d) :=
    (hc.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine ⟨h₁.comp_hasDerivAt t hd, ?_⟩
  exact ((ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp_hasDerivAt t
    (h₂.hasFDerivAt.comp_hasDerivAt t hd) : )

/-- **The second order upper bound along a segment.** -/
theorem le_add_of_fderiv2_le {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) (y - x) ≤ C) :
    f y ≤ f x + fderiv ℝ f x (y - x) + C / 2 := by
  set φ' : ℝ → ℝ := fun t ↦ fderiv ℝ f (x + t • (y - x)) (y - x)
  have h₁ : AntitoneOn (fun t ↦ φ' t - C * t) (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (((hasDerivAt_segment hW hWo hf hx hy ht).2).sub
        ((hasDerivAt_id t).const_mul C)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (((hasDerivAt_segment hW hWo hf hx hy (interior_subset ht)).2).sub
        ((hasDerivAt_id t).const_mul C)).hasDerivWithinAt) fun t ht ↦ ?_
    simpa using hC t (interior_subset ht)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun t ↦ f (x + t • (y - x)) - φ' 0 * t - C / 2 * t ^ 2) (φ' t - φ' 0 - C * t) t := by
    intro t ht
    refine ((((hasDerivAt_segment hW hWo hf hx hy ht).1).sub
      ((hasDerivAt_id t).const_mul (φ' 0))).sub
        ((hasDerivAt_pow 2 t).const_mul (C / 2))).congr_deriv ?_
    simp only [φ', Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]
    ring
  have h₂ : AntitoneOn (fun t ↦ f (x + t • (y - x)) - φ' 0 * t - C / 2 * t ^ 2) (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have := h₁ (left_mem_Icc.2 zero_le_one) (interior_subset ht) (interior_subset ht).1
    simp only [mul_zero, sub_zero] at this
    linarith
  have := h₂ (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ', zero_smul, add_zero, one_smul, add_sub_cancel, mul_one, mul_zero, one_pow,
    sub_zero, zero_pow two_ne_zero] at this
  linarith

/-- **Strictly below the tangent** where the second derivative along the segment is negative. -/
theorem lt_add_of_fderiv2_neg
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) (y - x) < 0) :
    f y < f x + fderiv ℝ f x (y - x) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (x + t • (y - x)) (y - x) (y - x)) (Icc 0 1) := by
    refine ((ContinuousOn.comp ?_ (Continuous.continuousOn (by fun_prop))
      fun t ht ↦ hW.add_smul_sub_mem hx hy ht).clm_apply continuousOn_const).clm_apply
        continuousOn_const
    exact (hf.fderiv_of_isOpen hWo (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hWo
      (by norm_num)
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
  have := le_add_of_fderiv2_le hW hWo hf hx hy fun t ht ↦ hmax ht
  linarith [hC t₀ ht₀]

end Segment

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A strict saddle function: two derivatives on a product of convex open sets, the second one
negative definite along the first factor and positive definite along the second. -/
structure IsSaddleFun (f : E × F → ℝ) (U : Set E) (V : Set F) : Prop where
  /-- The first factor is convex. -/
  convex_fst : Convex ℝ U
  /-- The second factor is convex. -/
  convex_snd : Convex ℝ V
  /-- The first factor is open. -/
  isOpen_fst : IsOpen U
  /-- The second factor is open. -/
  isOpen_snd : IsOpen V
  /-- Two continuous derivatives. -/
  contDiffOn : ContDiffOn ℝ 2 f (U ×ˢ V)
  /-- The second derivative is negative along the first factor. -/
  neg : ∀ x ∈ U ×ˢ V, ∀ v ≠ (0 : E), fderiv ℝ (fderiv ℝ f) x (v, 0) (v, 0) < 0
  /-- The second derivative is positive along the second factor. -/
  pos : ∀ x ∈ U ×ˢ V, ∀ w ≠ (0 : F), 0 < fderiv ℝ (fderiv ℝ f) x (0, w) (0, w)

namespace IsSaddleFun

variable {f : E × F → ℝ} {U : Set E} {V : Set F} (h : IsSaddleFun f U V)
include h

/-- The domain is convex. -/
theorem convex : Convex ℝ (U ×ˢ V) := h.convex_fst.prod h.convex_snd

/-- The domain is open. -/
theorem isOpen : IsOpen (U ×ˢ V) := h.isOpen_fst.prod h.isOpen_snd

/-- The derivative at a point of the domain. -/
theorem hasFDerivAt {x : E × F} (hx : x ∈ U ×ˢ V) : HasFDerivAt f (fderiv ℝ f x) x :=
  ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt

/-- The second derivative at a point of the domain. -/
theorem hasFDerivAt_fderiv {x : E × F} (hx : x ∈ U ×ˢ V) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
  (((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

/-- Along the first factor the function is strictly below its tangent. -/
theorem lt_fst {p p' : E} {q : F} (hp : p ∈ U) (hp' : p' ∈ U) (hq : q ∈ V) (hne : p' ≠ p) :
    f (p', q) < f (p, q) + fderiv ℝ f (p, q) (p' - p, 0) := by
  have := lt_add_of_fderiv2_neg h.convex h.isOpen h.contDiffOn (x := (p, q)) (y := (p', q))
    (mk_mem_prod hp hq) (mk_mem_prod hp' hq) fun t ht ↦ by
      rw [show ((p', q) - (p, q) : E × F) = (p' - p, 0) by simp]
      refine h.neg _ ?_ _ (sub_ne_zero.2 hne)
      simpa using mk_mem_prod (h.convex_fst.add_smul_sub_mem hp hp' ht) hq
  simpa using this

omit h in
/-- The derivative of the exchanged function. -/
theorem fderiv_swap (y : F × E) : fderiv ℝ (fun y : F × E ↦ -f (y.2, y.1)) y =
    -(fderiv ℝ f (y.2, y.1) ∘L (ContinuousLinearEquiv.prodComm ℝ F E : F × E →L[ℝ] E × F)) := by
  show fderiv ℝ (-(f ∘ ContinuousLinearEquiv.prodComm ℝ F E)) y = _
  rw [fderiv_neg, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

/-- The second derivative of the exchanged function. -/
theorem fderiv2_swap {y : F × E} (hy : (y.2, y.1) ∈ U ×ˢ V) :
    fderiv ℝ (fderiv ℝ fun y : F × E ↦ -f (y.2, y.1)) y =
      -((ContinuousLinearMap.compL ℝ (F × E) (E × F) ℝ).flip
          (ContinuousLinearEquiv.prodComm ℝ F E : F × E →L[ℝ] E × F) ∘L
        (fderiv ℝ (fderiv ℝ f) (y.2, y.1) ∘L
          (ContinuousLinearEquiv.prodComm ℝ F E : F × E →L[ℝ] E × F))) := by
  rw [funext (fderiv_swap (f := f))]
  exact (((ContinuousLinearMap.compL ℝ (F × E) (E × F) ℝ).flip
    (ContinuousLinearEquiv.prodComm ℝ F E : F × E →L[ℝ] E × F)).hasFDerivAt.comp y
      (HasFDerivAt.comp (g := fderiv ℝ f) y (h.hasFDerivAt_fderiv hy)
        (ContinuousLinearEquiv.prodComm ℝ F E).hasFDerivAt)).neg.fderiv

/-- Exchanging the factors and reversing the sign gives a saddle function. -/
theorem swap : IsSaddleFun (fun y : F × E ↦ -f (y.2, y.1)) V U := by
  refine ⟨h.convex_snd, h.convex_fst, h.isOpen_snd, h.isOpen_fst,
    (h.contDiffOn.comp (ContinuousLinearEquiv.prodComm ℝ F E).contDiff.contDiffOn
      fun y hy ↦ mk_mem_prod hy.2 hy.1).neg, fun y hy v hv ↦ ?_, fun y hy w hw ↦ ?_⟩ <;>
    rw [h.fderiv2_swap (mk_mem_prod hy.2 hy.1)]
  · simpa [ContinuousLinearEquiv.prodComm] using h.pos (y.2, y.1) (mk_mem_prod hy.2 hy.1) v hv
  · simpa [ContinuousLinearEquiv.prodComm] using h.neg (y.2, y.1) (mk_mem_prod hy.2 hy.1) w hw

/-- Along the second factor the function is strictly above its tangent. -/
theorem lt_snd {p : E} {q q' : F} (hp : p ∈ U) (hq : q ∈ V) (hq' : q' ∈ V) (hne : q' ≠ q) :
    f (p, q) + fderiv ℝ f (p, q) (0, q' - q) < f (p, q') := by
  have := h.swap.lt_fst hq hq' hp hne
  have hd : fderiv ℝ (fun y : F × E ↦ -f (y.2, y.1)) (q, p) (q' - q, 0) =
      -fderiv ℝ f (p, q) (0, q' - q) := by
    rw [fderiv_swap]
    rfl
  linarith

variable {c : E × F}

/-- Where the derivative along the second factor vanishes the value is least on the slice. -/
theorem le_of_partial_snd {x : E × F} (hx : x ∈ U ×ˢ V)
    (hd : ∀ w : F, fderiv ℝ f x (0, w) = 0) {q : F} (hq : q ∈ V) : f x ≤ f (x.1, q) := by
  rcases eq_or_ne q x.2 with rfl | hne
  · exact le_rfl
  · have := h.lt_snd hx.1 hx.2 hq hne
    simp only [Prod.mk.eta, hd, add_zero] at this
    exact this.le

/-- **Below the critical value**: a point critical along the second factor and not over the
critical point. -/
theorem lt_of_partial_snd (hc : c ∈ U ×ˢ V) (hc0 : fderiv ℝ f c = 0) {x : E × F}
    (hx : x ∈ U ×ˢ V) (hd : ∀ w : F, fderiv ℝ f x (0, w) = 0) (hne : x.1 ≠ c.1) :
    f x < f c := by
  refine (h.le_of_partial_snd hx hd hc.2).trans_lt ?_
  simpa [hc0] using h.lt_fst hc.1 hx.1 hc.2 hne

/-- Above the critical value: a point critical along the first factor and not over the critical
point of the second. -/
theorem lt_of_partial_fst (hc : c ∈ U ×ˢ V) (hc0 : fderiv ℝ f c = 0) {x : E × F}
    (hx : x ∈ U ×ˢ V) (hd : ∀ v : E, fderiv ℝ f x (v, 0) = 0) (hne : x.2 ≠ c.2) :
    f c < f x := by
  have := h.swap.lt_of_partial_snd (c := (c.2, c.1)) (mk_mem_prod hc.2 hc.1)
    (by rw [fderiv_swap, hc0]; simp)
    (x := (x.2, x.1)) (mk_mem_prod hx.2 hx.1) (fun w ↦ by rw [fderiv_swap]; simp [hd]) hne
  simpa using this

/-- **At most one critical point.** -/
theorem eq_of_critical (hc : c ∈ U ×ˢ V) (hc0 : fderiv ℝ f c = 0) {x : E × F}
    (hx : x ∈ U ×ˢ V) (hx0 : fderiv ℝ f x = 0) : x = c := by
  by_contra hne
  have hd : ∀ z : E × F, fderiv ℝ f x z = 0 ∧ fderiv ℝ f c z = 0 := fun z ↦ by simp [hx0, hc0]
  rcases eq_or_ne x.1 c.1 with h₁ | h₁
  · have h₂ : x.2 ≠ c.2 := fun h₂ ↦ hne (Prod.ext h₁ h₂)
    exact lt_asymm (h.lt_of_partial_fst hc hc0 hx (fun v ↦ (hd _).1) h₂)
      (h.lt_of_partial_fst hx hx0 hc (fun v ↦ (hd _).2) h₂.symm)
  · exact lt_asymm (h.lt_of_partial_snd hc hc0 hx (fun w ↦ (hd _).1) h₁)
      (h.lt_of_partial_snd hx hx0 hc (fun w ↦ (hd _).2) h₁.symm)

end IsSaddleFun

end CobordismGeneral
