/-
The integral of the product of two exact one-forms over a triangle.
-/
import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.Lemmas.Analysis.HalfCube
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The product of two exact one-forms on a triangle

For `C²` functions `f`, `g` on the plane and a bilinear form `B` the integral of `B(df ∧ dg)` over
the affine simplex is the value `B(f(e₀) - f(0), g(e₁) - g(e₀))` of the cup product of the
increments on the edges, corrected by the alternating sum of iterated integrals along the edges.

## Main results

* `CubeTriangulation.integral_affineSimplex_two_cup`: the formula.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace CubeTriangulation

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] (B : V →L[ℝ] W →L[ℝ] ℝ)

/-- The iterated integral of two curves: the integral of `B(F - F 0, G')` over the unit interval. -/
def iteratedIntegral (F : ℝ → V) (G : ℝ → W) : ℝ :=
  ∫ t in (0 : ℝ)..1, B (F t - F 0) (deriv G t)

/-- The integral of `B(F, G')` splits into the iterated integral and the increment of `G`. -/
theorem integral_apply_deriv [CompleteSpace W] {F : ℝ → V} {G : ℝ → W} (hF : Continuous F)
    (hG : ContDiff ℝ 1 G) :
    ∫ t in (0 : ℝ)..1, B (F t) (deriv G t) = B (F 0) (G 1 - G 0) + iteratedIntegral B F G := by
  have hG' : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hc : Continuous fun t => B (F t - F 0) (deriv G t) :=
    (B.continuous.comp (hF.sub continuous_const)).clm_apply hG'
  have hd : Continuous fun t => B (F 0) (deriv G t) := (B (F 0)).continuous.comp hG'
  rw [← intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (hG.differentiable one_ne_zero).differentiableAt)
      (hG'.intervalIntegrable _ _),
    ← ContinuousLinearMap.intervalIntegral_comp_comm (B (F 0)) (hG'.intervalIntegrable _ _),
    iteratedIntegral, ← intervalIntegral.integral_add (hd.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [map_sub, sub_apply]
  ring

variable [CompleteSpace W]

/-- **The cup product on a triangle**: the integral of `B(df ∧ dg)` over the affine simplex is
the product of the increments of `f` on the edge `01` and of `g` on the edge `12`, plus the
alternating sum of the iterated integrals along the three edges. -/
theorem integral_affineSimplex_two_cup {f : (Fin 2 → ℝ) → V} {g : (Fin 2 → ℝ) → W}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (∫ x in Manifold.affineSimplex 2,
        (B (fderiv ℝ f x ![1, 0]) (fderiv ℝ g x ![0, 1]) -
          B (fderiv ℝ f x ![0, 1]) (fderiv ℝ g x ![1, 0]))) =
      B (f ![1, 0] - f 0) (g ![0, 1] - g ![1, 0]) +
        iteratedIntegral B (fun t => f ![1 - t, t]) (fun t => g ![1 - t, t]) -
          iteratedIntegral B (fun t => f ![0, t]) (fun t => g ![0, t]) +
            iteratedIntegral B (fun t => f ![t, 0]) (fun t => g ![t, 0]) := by
  set F : ℝ × ℝ → V := fun z => f ![z.1 - z.2, z.2]
  set G : ℝ × ℝ → W := fun z => g ![z.1 - z.2, z.2]
  have hcurve : ∀ s t : ℝ,
      HasDerivAt (fun u : ℝ => ![u - t, t]) ![1, 0] s ∧
      HasDerivAt (fun u : ℝ => ![s - u, u]) ![-1, 1] t := fun s t => by
    constructor <;> refine hasDerivAt_pi.2 fun i => ?_ <;> fin_cases i <;> simp
    · exact hasDerivAt_id' s
    · exact hasDerivAt_const s t
    · simpa using (hasDerivAt_id t).const_sub s
    · exact hasDerivAt_id t
  have hG : ContDiff ℝ 2 G := hg.comp (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
  have df : Differentiable ℝ f := hf.differentiable two_ne_zero
  have dg : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hd1 : ∀ s t, HasDerivAt (fun u => G (u, t)) (fderiv ℝ g ![s - t, t] ![1, 0]) s :=
    fun s t => (dg _).hasFDerivAt.comp_hasDerivAt s (hcurve s t).1
  have hd2 : ∀ s t, HasDerivAt (fun u => G (s, u)) (fderiv ℝ g ![s - t, t] ![-1, 1]) t :=
    fun s t => (dg _).hasFDerivAt.comp_hasDerivAt t (hcurve s t).2
  have hf1 : ∀ s t, HasDerivAt (fun u => F (u, t)) (fderiv ℝ f ![s - t, t] ![1, 0]) s :=
    fun s t => (df _).hasFDerivAt.comp_hasDerivAt s (hcurve s t).1
  have hf2 : ∀ s t, HasDerivAt (fun u => F (s, u)) (fderiv ℝ f ![s - t, t] ![-1, 1]) t :=
    fun s t => (df _).hasFDerivAt.comp_hasDerivAt t (hcurve s t).2
  set p : ℝ → ℝ → ℝ := fun s t => B (F (s, t)) (fderiv ℝ G (s, t) (1, 0))
  set q : ℝ → ℝ → ℝ := fun s t => B (F (s, t)) (fderiv ℝ G (s, t) (0, 1))
  have hG1 : ∀ s t, fderiv ℝ G (s, t) (1, 0) = fderiv ℝ g ![s - t, t] ![1, 0] := fun s t =>
    (((hG.differentiable two_ne_zero) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).unique (hd1 s t)
  have hG2 : ∀ s t, fderiv ℝ G (s, t) (0, 1) = fderiv ℝ g ![s - t, t] ![-1, 1] := fun s t =>
    (((hG.differentiable two_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).unique (hd2 s t)
  have hp : ContDiff ℝ 1 (Function.uncurry p) :=
    (B.contDiff.comp (hF.of_le one_le_two)).clm_apply
      ((hG.fderiv_right le_rfl).clm_apply contDiff_const)
  have hq : ContDiff ℝ 1 (Function.uncurry q) :=
    (B.contDiff.comp (hF.of_le one_le_two)).clm_apply
      ((hG.fderiv_right le_rfl).clm_apply contDiff_const)
  have hdd : ∀ s t, deriv (fun u => q u t) s - deriv (p s) t =
      B (fderiv ℝ f ![s - t, t] ![1, 0]) (fderiv ℝ g ![s - t, t] ![0, 1]) -
        B (fderiv ℝ f ![s - t, t] ![0, 1]) (fderiv ℝ g ![s - t, t] ![1, 0]) := fun s t => by
    have hGG : DifferentiableAt ℝ (fderiv ℝ G) (s, t) :=
      ((hG.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).differentiableAt
    have hs : HasDerivAt (fun u => fderiv ℝ G (u, t)) (fderiv ℝ (fderiv ℝ G) (s, t) (1, 0)) s :=
      hGG.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    have ht : HasDerivAt (fun u => fderiv ℝ G (s, u)) (fderiv ℝ (fderiv ℝ G) (s, t) (0, 1)) t :=
      hGG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have hsym : fderiv ℝ (fderiv ℝ G) (s, t) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) (1, 0) :=
      hG.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    have h1 : deriv (fun u => q u t) s =
        B (fderiv ℝ f ![s - t, t] ![1, 0]) (fderiv ℝ g ![s - t, t] ![-1, 1]) +
          B (F (s, t)) (fderiv ℝ (fderiv ℝ G) (s, t) (1, 0) (0, 1)) := by
      have h := B.hasDerivAt_of_bilinear (fun _ => hf1 s t)
        (fun _ => hs.clm_apply (hasDerivAt_const s ((0 : ℝ), (1 : ℝ))))
      rw [h.deriv, hG2]
      simp [add_comm]
    have h2 : deriv (p s) t =
        B (fderiv ℝ f ![s - t, t] ![-1, 1]) (fderiv ℝ g ![s - t, t] ![1, 0]) +
          B (F (s, t)) (fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) (1, 0)) := by
      have h := B.hasDerivAt_of_bilinear (fun _ => hf2 s t)
        (fun _ => ht.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ))))
      rw [h.deriv, hG1]
      simp [add_comm]
    rw [h1, h2, hsym, show (![-1, 1] : Fin 2 → ℝ) = ![0, 1] - ![1, 0] by simp]
    simp only [map_sub, sub_apply]
    ring
  have hρ : Continuous fun x : Fin 2 → ℝ =>
      B (fderiv ℝ f x ![1, 0]) (fderiv ℝ g x ![0, 1]) -
        B (fderiv ℝ f x ![0, 1]) (fderiv ℝ g x ![1, 0]) :=
    ((B.continuous.comp ((hf.continuous_fderiv two_ne_zero).clm_apply continuous_const)).clm_apply
        ((hg.continuous_fderiv two_ne_zero).clm_apply continuous_const)).sub
      ((B.continuous.comp ((hf.continuous_fderiv two_ne_zero).clm_apply continuous_const)).clm_apply
        ((hg.continuous_fderiv two_ne_zero).clm_apply continuous_const))
  have htri := setIntegral_triangle
    (fun y => B (fderiv ℝ f ![y 0 - y 1, y 1] ![1, 0]) (fderiv ℝ g ![y 0 - y 1, y 1] ![0, 1]) -
        B (fderiv ℝ f ![y 0 - y 1, y 1] ![0, 1]) (fderiv ℝ g ![y 0 - y 1, y 1] ![1, 0]))
    (hρ.comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))
  have hlin : ∀ x : Fin 2 → ℝ, linearPart 1 x 0 = x 0 + x 1 ∧ linearPart 1 x 1 = x 1 := fun x => by
    simp [linearPart_apply, Fin.sum_univ_two, Equiv.Perm.one_def]
  have hx : ∀ x : Fin 2 → ℝ, ![linearPart 1 x 0 - linearPart 1 x 1, linearPart 1 x 1] = x :=
    fun x => by
      rw [(hlin x).1, (hlin x).2]
      ext i
      fin_cases i <;> simp
  simp only [hx, Matrix.cons_val_zero, Matrix.cons_val_one] at htri
  rw [show Manifold.affineSimplex 2 = corner 2 from rfl, htri]
  rw [← intervalIntegral.integral_congr fun s _ =>
    intervalIntegral.integral_congr fun t _ => hdd s t, integral_triangle_deriv_sub hp hq]
  have e12 : ∀ t, q 1 t = B (f ![1 - t, t]) (deriv (fun u => g ![1 - u, u]) t) := fun t => by
    simp only [q, F, hG2]
    exact congrArg (B (f ![1 - t, t])) (hd2 1 t).deriv.symm
  have e01 : ∀ t, p t 0 = B (f ![t, 0]) (deriv (fun u => g ![u, 0]) t) := fun t => by
    have h := hd1 t 0
    simp only [G, sub_zero] at h
    simp only [p, F, hG1, sub_zero, h.deriv]
  have e02 : ∀ t, p t t + q t t = B (f ![0, t]) (deriv (fun u => g ![0, u]) t) := fun t => by
    have h : HasDerivAt (fun u : ℝ => ![0, u]) ![0, 1] t :=
      hasDerivAt_pi.2 fun i => by fin_cases i <;> simp [hasDerivAt_id', hasDerivAt_const]
    have hd : HasDerivAt (fun u : ℝ => g ![0, u]) (fderiv ℝ g ![0, t] ![0, 1]) t :=
      (dg _).hasFDerivAt.comp_hasDerivAt t h
    rw [hd.deriv]
    simp only [p, q, F, hG1, hG2, sub_self, ← map_add]
    congr 3
    simp
  have c1 : ContDiff ℝ 2 fun t : ℝ => g ![1 - t, t] :=
    hg.comp (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
  have c2 : ContDiff ℝ 2 fun t : ℝ => g ![t, 0] :=
    hg.comp (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
  have c3 : ContDiff ℝ 2 fun t : ℝ => g ![0, t] :=
    hg.comp (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop)
  simp only [e12, e01, e02]
  rw [integral_apply_deriv B (by fun_prop) (c1.of_le one_le_two),
    integral_apply_deriv B (by fun_prop) (c2.of_le one_le_two),
    integral_apply_deriv B (by fun_prop) (c3.of_le one_le_two)]
  have z : (![0, 0] : Fin 2 → ℝ) = 0 := by simp
  simp only [sub_zero, sub_self, z, map_sub, sub_apply]
  ring

end CubeTriangulation
