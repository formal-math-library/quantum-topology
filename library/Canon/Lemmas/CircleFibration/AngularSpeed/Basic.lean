/-
The angular speed of a map to the circle along a vector field, and locally trivial maps.
-/
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.DerivativeAlongField
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Maps to the circle that turn forward along a vector field: basic lemmas

Let `g : M → S¹` be smooth and `X` a tangent vector at `x`.  The angular speed of `g` along `X` is
`re g · d(im g)(X) - im g · d(re g)(X)`, the derivative of a local argument of `g`.  It is linear in
`X` and additive under products of maps.  If it is positive along a field tangent to the boundary
of a compact manifold with boundary, the flow of the normalised field turns `g` at unit speed, so
`g` is locally trivial.  This is the criterion by which combinations of closed one-forms that are
positive on one field are fibrations (Tischler, Thurston).

## Main results

* `Circle.angularSpeed_mul`, `Circle.angularSpeed_pow`: the calculus.
-/

open scoped Topology Manifold ContDiff
open Set Function

namespace Circle

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of a real function as a functional on the model vector space. -/
noncomputable def realDifferential (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) : E →L[ℝ] ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) f x

/-- The angular speed of a map to the circle along a tangent vector: the derivative of a local
argument of the map in that direction. -/
noncomputable def angularSpeed (I : ModelWithCorners ℝ E H) (g : M → Circle) (x : M)
    (X : E) : ℝ :=
  (g x : ℂ).re * realDifferential I (fun y => (g y : ℂ).im) x X -
    (g x : ℂ).im * realDifferential I (fun y => (g y : ℂ).re) x X

/-- The real part of a smooth map to the circle is smooth. -/
theorem contMDiff_re {g : M → Circle} {n : WithTop ℕ∞}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) n fun y => (g y : ℂ)) :
    ContMDiff I 𝓘(ℝ, ℝ) n fun y => (g y : ℂ).re :=
  Complex.reCLM.contDiff.contMDiff.comp hg

/-- The imaginary part of a smooth map to the circle is smooth. -/
theorem contMDiff_im {g : M → Circle} {n : WithTop ℕ∞}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) n fun y => (g y : ℂ)) :
    ContMDiff I 𝓘(ℝ, ℝ) n fun y => (g y : ℂ).im :=
  Complex.imCLM.contDiff.contMDiff.comp hg

/-- The product of two smooth maps to the circle is smooth. -/
theorem contMDiff_mul {g h : M → Circle} {n : WithTop ℕ∞}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) n fun y => (g y : ℂ))
    (hh : ContMDiff I 𝓘(ℝ, ℂ) n fun y => (h y : ℂ)) :
    ContMDiff I 𝓘(ℝ, ℂ) n fun y => ((g y * h y : Circle) : ℂ) := by
  simp only [coe_mul]
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hg.prodMk_space hh)

/-- A natural power of a smooth map to the circle is smooth. -/
theorem contMDiff_pow {g : M → Circle} {n : WithTop ℕ∞}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) n fun y => (g y : ℂ)) :
    ∀ k : ℕ, ContMDiff I 𝓘(ℝ, ℂ) n fun y => ((g y ^ k : Circle) : ℂ)
  | 0 => by simpa using contMDiff_const
  | k + 1 => by simpa only [pow_succ] using contMDiff_mul (contMDiff_pow hg k) hg

/-- The angular speeds of two maps add up to that of their product. -/
theorem angularSpeed_mul {g h : M → Circle} {x : M}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) 1 fun y => (g y : ℂ))
    (hh : ContMDiff I 𝓘(ℝ, ℂ) 1 fun y => (h y : ℂ)) (X : E) :
    angularSpeed I (fun y => g y * h y) x X = angularSpeed I g x X + angularSpeed I h x X := by
  have ha := ((contMDiff_re hg) x).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  have hb := ((contMDiff_im hg) x).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  have hc := ((contMDiff_re hh) x).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  have hd := ((contMDiff_im hh) x).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  set ga := realDifferential I (fun y => (g y : ℂ).re) x with hga
  set gb := realDifferential I (fun y => (g y : ℂ).im) x with hgb
  set ca := realDifferential I (fun y => (h y : ℂ).re) x with hca
  set cb := realDifferential I (fun y => (h y : ℂ).im) x with hcb
  have h1 : realDifferential I (fun y => ((g y * h y : Circle) : ℂ).re) x =
      ((g x : ℂ).re • ca + (h x : ℂ).re • ga) - ((g x : ℂ).im • cb + (h x : ℂ).im • gb) := by
    have e1 : (fun y => ((g y * h y : Circle) : ℂ).re) =
        (fun y => (g y : ℂ).re) * (fun y => (h y : ℂ).re) -
          (fun y => (g y : ℂ).im) * (fun y => (h y : ℂ).im) := by
      funext y; simp [Complex.mul_re]
    rw [e1]
    exact ((ha.mul hc).sub (hb.mul hd)).mfderiv
  have h2 : realDifferential I (fun y => ((g y * h y : Circle) : ℂ).im) x =
      ((g x : ℂ).re • cb + (h x : ℂ).im • ga) + ((g x : ℂ).im • ca + (h x : ℂ).re • gb) := by
    have e2 : (fun y => ((g y * h y : Circle) : ℂ).im) =
        (fun y => (g y : ℂ).re) * (fun y => (h y : ℂ).im) +
          (fun y => (g y : ℂ).im) * (fun y => (h y : ℂ).re) := by
      funext y; simp [Complex.mul_im]
    rw [e2]
    exact ((ha.mul hd).add (hb.mul hc)).mfderiv
  have hgn : (g x : ℂ).re * (g x : ℂ).re + (g x : ℂ).im * (g x : ℂ).im = 1 := by
    rw [← Complex.normSq_apply]; exact normSq_coe _
  have hhn : (h x : ℂ).re * (h x : ℂ).re + (h x : ℂ).im * (h x : ℂ).im = 1 := by
    rw [← Complex.normSq_apply]; exact normSq_coe _
  simp only [angularSpeed, ← hga, ← hgb, ← hca, ← hcb]
  rw [h1, h2]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, coe_mul]
  linear_combination
    ((g x : ℂ).re * gb X - (g x : ℂ).im * ga X) * hhn +
    ((h x : ℂ).re * cb X - (h x : ℂ).im * ca X) * hgn

/-- A constant map has no angular speed. -/
theorem angularSpeed_const (c : Circle) (x : M) (X : E) :
    angularSpeed I (fun _ : M => c) x X = 0 := by
  have h : ∀ r : ℝ, realDifferential I (fun _ : M => r) x = 0 := fun r => mfderiv_const
  simp only [angularSpeed, h]
  simp

/-- A natural power turns that many times as fast. -/
theorem angularSpeed_pow {g : M → Circle} {x : M}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) 1 fun y => (g y : ℂ)) (X : E) :
    ∀ k : ℕ, angularSpeed I (fun y => g y ^ k) x X = k * angularSpeed I g x X
  | 0 => by simpa using angularSpeed_const (I := I) 1 x X
  | k + 1 => by
    have h := angularSpeed_mul (x := x) (contMDiff_pow hg k) hg X
    simp only [← pow_succ] at h
    rw [h, angularSpeed_pow hg X k]
    push_cast
    ring

/-- The angular speed is homogeneous in the vector. -/
theorem angularSpeed_smul (g : M → Circle) (x : M) (c : ℝ) (X : E) :
    angularSpeed I g x (c • X) = c * angularSpeed I g x X := by
  have h : ∀ L : E →L[ℝ] ℝ, L (c • X) = c * L X := fun L => L.map_smul c X
  simp only [angularSpeed, h]
  ring

/-- The angular speed of a smooth map along a smooth field is smooth. -/
theorem contMDiff_angularSpeed [IsManifold I ∞ M] {g : M → Circle}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => angularSpeed I g x (v x) := by
  intro x
  have hb : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => realDifferential I (fun z => (g z : ℂ).im) y (v y)) x :=
    Manifold.contMDiffAt_mfderiv_apply (contMDiff_im hg x) (hv x)
  have ha : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y => realDifferential I (fun z => (g z : ℂ).re) y (v y)) x :=
    Manifold.contMDiffAt_mfderiv_apply (contMDiff_re hg x) (hv x)
  exact ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ)).contMDiff.contMDiffAt.comp x
    ((contMDiff_re hg x).prodMk_space hb)).sub
    ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ)).contMDiff.contMDiffAt.comp x
      ((contMDiff_im hg x).prodMk_space ha))

/-- While the velocity of a curve has angular speed one, on an interval of times around zero,
the map turns at unit speed. -/
theorem apply_eq_exp_mul_of_angularSpeed_eq_one_on {g : M → Circle}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) 1 fun y => (g y : ℂ)) {v : (x : M) → TangentSpace I x}
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ v) {J : Set ℝ} (hJ : IsOpen J) (hJc : IsPreconnected J)
    (h1 : ∀ s ∈ J, angularSpeed I g (γ s) (v (γ s)) = 1) (h0 : (0 : ℝ) ∈ J) {t : ℝ} (ht : t ∈ J) :
    g (γ t) = Circle.exp t * g (γ 0) := by
  have hd : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) 1 f → ∀ s,
      HasDerivAt (fun s => f (γ s)) (realDifferential I f (γ s) (v (γ s))) s := by
    intro f hf s
    have h := ((hf (γ s)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp s (hγ s)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h
    have h'' : HasFDerivAt (fun r => f (γ r)) ((realDifferential I f (γ s)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from v (γ s)))) s := h
    refine h''.hasDerivAt.congr_deriv ?_
    show realDifferential I f (γ s) ((1 : ℝ) • (show E from v (γ s))) = _
    rw [one_smul]
  set a : ℝ → ℝ := fun s => (g (γ s) : ℂ).re with ha
  set b : ℝ → ℝ := fun s => (g (γ s) : ℂ).im with hb
  have hab : ∀ s, a s * a s + b s * b s = 1 := fun s => by
    rw [ha, hb, ← Complex.normSq_apply]; exact normSq_coe _
  have hval : ∀ s ∈ J, HasDerivAt a (-b s) s ∧ HasDerivAt b (a s) s := by
    intro s hs
    have da := hd (contMDiff_re hg) s
    have db := hd (contMDiff_im hg) s
    set p := realDifferential I (fun y => (g y : ℂ).re) (γ s) (v (γ s)) with hp
    set q := realDifferential I (fun y => (g y : ℂ).im) (γ s) (v (γ s)) with hq
    have hrot : a s * q - b s * p = 1 := h1 s hs
    have horth : a s * p + b s * q = 0 := by
      have h : HasDerivAt (fun r => a r * a r + b r * b r) (p * a s + a s * p + (q * b s + b s * q))
          s := (da.mul da).add (db.mul db)
      have hc := h.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hab))
      linarith
    have hp' : p = -b s := by
      have := hab s
      linear_combination (-(p : ℝ)) * this + (-(b s)) * hrot + (a s) * horth
    have hq' : q = a s := by
      have := hab s
      linear_combination (-(q : ℝ)) * this + (a s) * hrot + (b s) * horth
    exact ⟨hp' ▸ da, hq' ▸ db⟩
  set u : ℝ → ℂ := fun s => Complex.exp (-(s : ℂ) * Complex.I) * ((a s : ℂ) + (b s : ℂ) * Complex.I)
    with hu
  have hu' : ∀ s ∈ J, HasDerivAt u 0 s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ) * Complex.I))
        (Complex.exp (-(s : ℂ) * Complex.I) * (-1 * Complex.I)) s :=
      ((((hasDerivAt_id s).ofReal_comp).neg.mul_const Complex.I).cexp)
    have h2 : HasDerivAt (fun s => ((a s : ℂ) + (b s : ℂ) * Complex.I))
        (((-b s : ℝ) : ℂ) + ((a s : ℝ) : ℂ) * Complex.I) s :=
      ((hval s hs).1.ofReal_comp).add (((hval s hs).2.ofReal_comp).mul_const _)
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    push_cast
    linear_combination (-(b s : ℂ) * Complex.exp (-(s : ℂ) * Complex.I)) * Complex.I_sq
  have hconst := hJ.is_const_of_deriv_eq_zero (f := u) hJc
    (fun s hs => (hu' s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hu' s hs).deriv) ht h0
  have hg' : ∀ s, ((a s : ℂ) + (b s : ℂ) * Complex.I) = (g (γ s) : ℂ) := fun s =>
    Complex.re_add_im _
  apply Subtype.ext
  rw [coe_mul, coe_exp]
  simp only [hu, hg'] at hconst
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul,
    Complex.exp_zero, one_mul]

end Calculus

end Circle
