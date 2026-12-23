import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Functions with a fold along an axis

A function of coordinates has the axis of index `p` as a fold when, at every point, its Hessian is
negative on the coordinates before `p` and positive on those after `p`, its derivative across the
axis vanishes along the axis, and on the axis its third derivative is positive. Then it is
critical only on the axis, where its restriction is, and there the Hessian is the orthogonal sum
of its block across the axis and the second derivative of the restriction.

## Main definitions

* `CobordismGeneral.axisRestriction`: the restriction to an axis.
* `CobordismGeneral.IsAxisFunction`: the functions with a fold along an axis.

## Main results

* `CobordismGeneral.eq_zero_of_saddle`: one critical point of a saddle.
* `CobordismGeneral.IsAxisFunction.fderiv_eq_zero_iff`: the critical points.
* `CobordismGeneral.IsAxisFunction.hessian_eq`: the Hessian on the axis.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral

section Saddle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- A function with Hessians negative on `u` and positive on `w` has derivatives vanishing on
both at no more than one of the points `c` and `c + (u + w)`, unless these are equal. -/
theorem eq_zero_of_saddle (hf : ContDiff ℝ 2 f) {c u w : E}
    (hneg : u ≠ 0 → ∀ x, fderiv ℝ (fderiv ℝ f) x u u < 0)
    (hpos : w ≠ 0 → ∀ x, 0 < fderiv ℝ (fderiv ℝ f) x w w)
    (hu : fderiv ℝ f c u = 0) (hw : fderiv ℝ f c w = 0)
    (hu' : fderiv ℝ f (c + (u + w)) u = 0) (hw' : fderiv ℝ f (c + (u + w)) w = 0) :
    u = 0 ∧ w = 0 := by
  by_contra hne
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  let φ : ℝ → ℝ := fun t ↦ fderiv ℝ f (c + t • (u + w)) (w - u)
  have hφ : ∀ t, HasDerivAt φ
      (fderiv ℝ (fderiv ℝ f) (c + t • (u + w)) (u + w) (w - u)) t := fun t ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ c + t • (u + w)) (u + w) t := by
      simpa using ((hasDerivAt_id t).smul_const (u + w)).const_add c
    exact ((ContinuousLinearMap.apply ℝ ℝ (w - u)).hasFDerivAt.comp_hasDerivAt t
      ((hd _).hasFDerivAt.comp_hasDerivAt t hl))
  have hpos' : ∀ t, 0 < deriv φ t := fun t ↦ by
    rw [(hφ t).deriv]
    have hs := (hf.contDiffAt (x := c + t • (u + w))).isSymmSndFDerivAt (by simp) u w
    simp only [map_add, map_sub, add_apply]
    rw [hs]
    rcases eq_or_ne u 0 with rfl | hu₀
    · simpa using hpos (fun h ↦ hne ⟨rfl, h⟩) _
    · rcases eq_or_ne w 0 with rfl | hw₀
      · simpa using hneg hu₀ _
      · linarith [hneg hu₀ (c + t • (u + w)), hpos hw₀ (c + t • (u + w))]
  have h := strictMono_of_deriv_pos hpos' zero_lt_one
  simp [φ, hu, hw, hu', hw'] at h

end Saddle

variable {N : ℕ} {p : Fin N} {f g : (Fin N → ℝ) → ℝ}

/-- The restriction of a function to the axis of index `p`. -/
def axisRestriction (f : (Fin N → ℝ) → ℝ) (p : Fin N) (X : ℝ) : ℝ := f (Pi.single p X)

/-- Hessians negative before `p` and positive after it, no derivative across the axis of `p`
along it, and a positive third derivative on it. -/
structure IsAxisFunction (f : (Fin N → ℝ) → ℝ) (p : Fin N) : Prop where
  /-- Negative on the coordinates before `p`. -/
  neg : ∀ x v, v ≠ 0 → (∀ i, p ≤ i → v i = 0) → fderiv ℝ (fderiv ℝ f) x v v < 0
  /-- Positive on the coordinates after `p`. -/
  pos : ∀ x v, v ≠ 0 → (∀ i, i ≤ p → v i = 0) → 0 < fderiv ℝ (fderiv ℝ f) x v v
  /-- No derivative across the axis, along it. -/
  axis : ∀ X v, v p = 0 → fderiv ℝ f (Pi.single p X) v = 0
  /-- The third derivative on the axis is positive. -/
  third : ∀ X, 0 < iteratedDeriv 3 (axisRestriction f p) X

/-- The point of the axis is a multiple of the unit vector. -/
theorem single_eq_smul (p : Fin N) (X : ℝ) :
    (Pi.single p X : Fin N → ℝ) = X • Pi.single p (1 : ℝ) := by
  ext i
  rcases eq_or_ne i p with rfl | h <;> simp [*]

/-- A vector is the sum of its parts across the axis and along it. -/
theorem update_add_single (p : Fin N) (v : Fin N → ℝ) :
    Function.update v p 0 + v p • Pi.single p (1 : ℝ) = v := by
  ext i
  rcases eq_or_ne i p with rfl | h <;> simp [*]

/-- A vector without component along the axis is the sum of the parts before and after it. -/
theorem before_add_after {p : Fin N} {v : Fin N → ℝ} (hv : v p = 0) :
    (fun i ↦ if i < p then v i else 0) + (fun i ↦ if p < i then v i else 0) = v := by
  ext i
  rcases lt_trichotomy i p with h | rfl | h
  · simp [h, h.not_gt]
  · simp [hv]
  · simp [h, h.not_gt]

/-- The derivative along the axis is that of the restriction. -/
theorem deriv_axisRestriction (hf : Differentiable ℝ f) (X : ℝ) :
    deriv (axisRestriction f p) X = fderiv ℝ f (Pi.single p X) (Pi.single p 1) :=
  ((hf _).hasFDerivAt.comp_hasDerivAt X (hasDerivAt_single p X)).deriv

/-- The restriction to the axis is as smooth as the function. -/
theorem contDiff_axisRestriction {r : WithTop ℕ∞} (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (axisRestriction f p) :=
  hf.comp (contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) r p)

/-- The second derivative along the axis is that of the restriction. -/
theorem deriv_deriv_axisRestriction (hf : ContDiff ℝ 2 f) (X : ℝ) :
    deriv (deriv (axisRestriction f p)) X =
      fderiv ℝ (fderiv ℝ f) (Pi.single p X) (Pi.single p 1) (Pi.single p 1) := by
  rw [funext (deriv_axisRestriction (p := p) (hf.differentiable (by simp)))]
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single p (1 : ℝ) : Fin N → ℝ)).hasFDerivAt
    |>.comp_hasDerivAt X ((((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)
      _).hasFDerivAt.comp_hasDerivAt X (hasDerivAt_single p X))).deriv

namespace IsAxisFunction

variable (h : IsAxisFunction f p)
include h

/-- On the axis the derivative is that of the restriction. -/
theorem fderiv_single (hf : Differentiable ℝ f) (X : ℝ) (v : Fin N → ℝ) :
    fderiv ℝ f (Pi.single p X) v = v p * deriv (axisRestriction f p) X := by
  conv_lhs => rw [← update_add_single p v]
  rw [map_add, map_smul, h.axis X _ (by simp), zero_add, smul_eq_mul, deriv_axisRestriction hf]

/-- A point at which the derivative across the axis vanishes lies on it. -/
theorem eq_single (hf : ContDiff ℝ 2 f) {x : Fin N → ℝ}
    (hx : ∀ v, v p = 0 → fderiv ℝ f x v = 0) : x = Pi.single p (x p) := by
  set d := x - Pi.single p (x p) with hd
  have hdp : d p = 0 := by simp [hd]
  set u : Fin N → ℝ := fun i ↦ if i < p then d i else 0
  set w : Fin N → ℝ := fun i ↦ if p < i then d i else 0
  have hsum : u + w = d := before_add_after hdp
  have hx' : Pi.single p (x p) + (u + w) = x := by rw [hsum, hd]; abel
  have hu : u p = 0 := by simp [u]
  have hw : w p = 0 := by simp [w]
  obtain ⟨h₁, h₂⟩ := eq_zero_of_saddle hf (c := Pi.single p (x p)) (u := u) (w := w)
    (fun h₀ y ↦ h.neg y u h₀ fun i hi ↦ by simp [u, hi.not_gt])
    (fun h₀ y ↦ h.pos y w h₀ fun i hi ↦ by simp [w, hi.not_gt])
    (h.axis _ _ hu) (h.axis _ _ hw) (hx'.symm ▸ hx u hu) (hx'.symm ▸ hx w hw)
  have e : x = Pi.single p (x p) := by
    conv_lhs => rw [← hx', h₁, h₂, add_zero, add_zero]
  exact e

/-- **The critical points** are those of the restriction to the axis. -/
theorem fderiv_eq_zero_iff (hf : ContDiff ℝ 2 f) {x : Fin N → ℝ} :
    fderiv ℝ f x = 0 ↔
      x = Pi.single p (x p) ∧ deriv (axisRestriction f p) (x p) = 0 := by
  refine ⟨fun e ↦ ?_, fun ⟨e, e'⟩ ↦ ?_⟩
  · have hx := h.eq_single hf (x := x) fun v _ ↦ by simp [e]
    refine ⟨hx, ?_⟩
    rw [deriv_axisRestriction (hf.differentiable (by simp)), ← hx, e]
    rfl
  · rw [e]
    exact ContinuousLinearMap.ext fun v ↦ by
      simp [h.fderiv_single (hf.differentiable (by simp)), e']

/-- On the axis the Hessian does not mix the axis with the directions across it. -/
theorem hessian_single_left (hf : ContDiff ℝ 2 f) (X : ℝ) {v : Fin N → ℝ} (hv : v p = 0) :
    fderiv ℝ (fderiv ℝ f) (Pi.single p X) (Pi.single p 1) v = 0 := by
  have hd := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt X
    ((((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt
      X (hasDerivAt_single p X))).deriv
  refine hd.symm.trans ?_
  rw [show (⇑(ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ f ∘
    fun X : ℝ ↦ (Pi.single p X : Fin N → ℝ)) = fun _ ↦ (0 : ℝ) from
      funext fun Y ↦ h.axis Y v hv]
  exact deriv_const X 0

/-- **The Hessian on the axis** is its block across the axis and the second derivative of the
restriction. -/
theorem hessian_eq (hf : ContDiff ℝ 2 f) (X : ℝ) (v w : Fin N → ℝ) :
    fderiv ℝ (fderiv ℝ f) (Pi.single p X) v w =
      fderiv ℝ (fderiv ℝ f) (Pi.single p X) (Function.update v p 0) (Function.update w p 0) +
        v p * w p * deriv (deriv (axisRestriction f p)) X := by
  have hs := (hf.contDiffAt (x := Pi.single p X)).isSymmSndFDerivAt (by simp)
  conv_lhs => rw [← update_add_single p v, ← update_add_single p w]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, h.hessian_single_left hf X (v := Function.update w p 0) (by simp),
    hs (Function.update v p 0) (Pi.single p 1),
    h.hessian_single_left hf X (v := Function.update v p 0) (by simp),
    deriv_deriv_axisRestriction hf]
  ring

/-- On the axis the block across it is nondegenerate. -/
theorem eq_zero_of_hessian (hf : ContDiff ℝ 2 f) (X : ℝ) {v : Fin N → ℝ} (hv : v p = 0)
    (hker : ∀ w, w p = 0 → fderiv ℝ (fderiv ℝ f) (Pi.single p X) v w = 0) : v = 0 := by
  set H := fderiv ℝ (fderiv ℝ f) (Pi.single p X) with hH
  set u : Fin N → ℝ := fun i ↦ if i < p then v i else 0 with hu_def
  set w : Fin N → ℝ := fun i ↦ if p < i then v i else 0 with hw_def
  have hsum : u + w = v := before_add_after hv
  have hs := (hf.contDiffAt (x := Pi.single p X)).isSymmSndFDerivAt (by simp) u w
  have e₁ : H u u + H w u = 0 := by
    rw [← add_apply, ← map_add, hsum]
    exact hker u (by simp [hu_def])
  have e₂ : H u w + H w w = 0 := by
    rw [← add_apply, ← map_add, hsum]
    exact hker w (by simp [hw_def])
  rw [← hH] at hs
  rcases eq_or_ne u 0 with hu₀ | hu₀
  · rcases eq_or_ne w 0 with hw₀ | hw₀
    · simp [← hsum, hu₀, hw₀]
    · have := h.pos (Pi.single p X) w hw₀ fun i hi ↦ by simp [hw_def, hi.not_gt]
      rw [← hH] at this
      simp [hu₀] at e₂
      linarith
  · have hun := h.neg (Pi.single p X) u hu₀ fun i hi ↦ by simp [hu_def, hi.not_gt]
    rw [← hH] at hun
    rcases eq_or_ne w 0 with hw₀ | hw₀
    · simp [hw₀] at e₁
      linarith
    · have := h.pos (Pi.single p X) w hw₀ fun i hi ↦ by simp [hw_def, hi.not_gt]
      rw [← hH] at this
      linarith

end IsAxisFunction

end CobordismGeneral
