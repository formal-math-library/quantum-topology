/-
Flat complex one-forms, and their Pontryagin integrand after a change of the imaginary part.
-/
import Canon.Lemmas.Bordism.P1.ComplexDensity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Flat complex one-forms

Let `J` be a map into the real-linear maps `E → F` for a complex vector space `F`, with
multiplication by `i` given by `j`, whose complex-linear extension is injective.  If
`dJ = J A + j J b` for one-forms `A` and `b` with values in the endomorphisms of `E`, then `A + i b`
is flat.  For a flat form the Pontryagin integrand of `A + i f b` is zero for every function `f`.

## Main results

* `Manifold.curvature_eq_of_fderivWithin_eq`: the form is flat.
* `Manifold.pontryaginDensity_complex_smul_eq_zero`: the integrand is zero.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} {z : V}

section Density

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {S : Type*} [NormedRing S]
  [NormedAlgebra ℝ S] {A b : V → V →L[ℝ] R}

/-- **The Pontryagin integrand of a flat complex one-form stays zero** when its imaginary part is
multiplied by a function. -/
theorem pontryaginDensity_complex_smul_eq_zero {K K' : R →L[ℝ] S} (hK : IsComplexification K K')
    {T : R →L[ℝ] ℝ} {T' : S →L[ℝ] ℝ} (hT : ∀ x y, T (x * y) = T (y * x))
    (hTK : ∀ p q, T' (K p + K' q) = T p) (hz : UniqueDiffWithinAt ℝ U z)
    (hA : DifferentiableWithinAt ℝ A U z) (hb : DifferentiableWithinAt ℝ b U z) {f : V → ℝ}
    (hf : DifferentiableWithinAt ℝ f U z)
    (h : ∀ u v, localCurvature A U z u v = b z u * b z v - b z v * b z u)
    (h' : ∀ u v, mixedCurvature A b U z u v = 0) (v : Fin 4 → V) :
    pontryaginDensity T' (fun y => K.comp (A y) + K'.comp (f y • b y)) U v z = 0 := by
  have hfb : HasFDerivWithinAt (fun y => f y • b y)
      (f z • fderivWithin ℝ b U z + (fderivWithin ℝ f U z).smulRight (b z)) U z :=
    hf.hasFDerivWithinAt.smul hb.hasFDerivWithinAt
  have hm : ∀ u w, mixedCurvature A (fun y => f y • b y) U z u w =
      fderivWithin ℝ f U z u • b z w - fderivWithin ℝ f U z w • b z u := fun u w => by
    have h1 := congrArg (f z • ·) (h' u w)
    simp only [mixedCurvature, smul_zero] at h1 ⊢
    rw [hfb.fderivWithin hz]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mul_smul_comm,
      smul_mul_assoc]
    rw [← sub_eq_zero, ← h1]
    module
  have hc : ∀ u w, localCurvature (fun y => K.comp (A y) + K'.comp (f y • b y)) U z u w =
      K ((1 - f z ^ 2) • (b z u * b z w - b z w * b z u)) +
        K' (fderivWithin ℝ f U z u • b z w - fderivWithin ℝ f U z w • b z u) := fun u w => by
    rw [localCurvature_complex hK hz hA hfb.differentiableWithinAt, hm, h]
    congr 2
    simp only [smul_apply, mul_smul_comm, smul_mul_assoc]
    module
  have h0 := altSum_curvature_product T hT (0 : Fin 4 → Fin 4 → R) fun i => b z (v i)
  have h1 := altSum_curvature_product T hT (fun i j => fderivWithin ℝ f U z (v i) • b z (v j)) 0
  have h2 : altSum (fun σ : Equiv.Perm (Fin 4) =>
      T (fderivWithin ℝ f U z (v (σ 0)) • b z (v (σ 1)) *
        fderivWithin ℝ f U z (v (σ 2)) • b z (v (σ 3)))) = 0 :=
    altSum_eq_zero_of_odd (τ := Equiv.swap (0 : Fin 4) 2) (Equiv.Perm.sign_swap (by decide))
      fun σ => by
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
        ring
  simp only [Pi.zero_apply, sub_zero, zero_add, add_zero, zero_mul, mul_zero, map_zero, h2] at h0 h1
  rw [show altSum (fun _ : Equiv.Perm (Fin 4) => (0 : ℝ)) = 0 by simp [altSum], mul_zero] at h0 h1
  refine (congrArg altSum (funext fun σ => ?_)).trans
    ((altSum_sub (fun σ => (1 - f z ^ 2) * (1 - f z ^ 2) * T _) _).trans
      ((congrArg₂ (· - ·) ((altSum_const_mul _ _).trans (congrArg _ h0)) h1).trans (by simp)))
  rw [hc, hc, hK, hTK, map_sub, smul_mul_smul_comm, map_smul]
  rfl

end Density

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {A b : V → V →L[ℝ] E →L[ℝ] E} {J : V → E →L[ℝ] F} {j : F →L[ℝ] F}

/-- **A complex one-form with a parallel trivialisation is flat.** -/
theorem curvature_eq_of_fderivWithin_eq (hj : ∀ w, j (j w) = -w) (hU : UniqueDiffOn ℝ U)
    (hz : z ∈ U) (hz' : z ∈ closure (interior U)) (hJ : ContDiffWithinAt ℝ 2 J U z)
    (hA : DifferentiableWithinAt ℝ A U z) (hb : DifferentiableWithinAt ℝ b U z)
    (h : ∀ᶠ y in 𝓝[U] z, ∀ w e, fderivWithin ℝ J U y w e = J y (A y w e) + j (J y (b y w e)))
    (hinj : ∀ e e', J z e + j (J z e') = 0 → e = 0 ∧ e' = 0) (u v : V) :
    localCurvature A U z u v = b z u * b z v - b z v * b z u ∧ mixedCurvature A b U z u v = 0 := by
  let K : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E) →L[ℝ] E →L[ℝ] F := ContinuousLinearMap.compL ℝ E E F
  let C : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := ContinuousLinearMap.compL ℝ E F F j
  have hKJ : HasFDerivWithinAt (fun y => K (J y)) (K.comp (fderivWithin ℝ J U z)) U z :=
    HasFDerivAt.comp_hasFDerivWithinAt (G := (E →L[ℝ] E) →L[ℝ] E →L[ℝ] F) z K.hasFDerivAt
      (hJ.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h1 := hKJ.clm_comp hA.hasFDerivWithinAt
  have h2 := (hasFDerivWithinAt_const C z U).clm_comp (hKJ.clm_comp hb.hasFDerivWithinAt)
  have heq : fderivWithin ℝ J U =ᶠ[𝓝[U] z] fun y =>
      (K (J y)).comp (A y) + C.comp ((K (J y)).comp (b y)) := by
    filter_upwards [h] with y hy
    exact ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun e => hy w e
  have hs := (hJ.isSymmSndFDerivWithinAt (by simp) hU hz' hz).eq u v
  rw [heq.fderivWithin_eq_of_mem hz, (h1.fun_add h2).fderivWithin (hU z hz)] at hs
  have hd := h.self_of_nhdsWithin hz
  have key : ∀ e, localCurvature A U z u v e - (b z u * b z v - b z v * b z u) e = 0 ∧
      mixedCurvature A b U z u v e = 0 := fun e => by
    refine hinj _ _ ?_
    have h3 := DFunLike.congr_fun hs e
    simp only [K, C, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, zero_apply, hd, map_add, hj] at h3
    simp only [localCurvature, mixedCurvature, add_apply, sub_apply, mul_apply_eq_comp, map_add,
      map_sub]
    rw [← sub_eq_zero.2 h3]
    abel
  exact ⟨ContinuousLinearMap.ext fun e => sub_eq_zero.1 (key e).1,
    ContinuousLinearMap.ext fun e => (key e).2⟩

end Manifold

end
