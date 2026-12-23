/-
The mean of the differential along segments that change one part of a vector.
-/
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Means of the differential along one part of a vector

Let `P` be a continuous linear endomorphism of a Banach space and `f` a smooth map.  The mean of the
differential of `f` on the segment from `w - P w` to `w` takes `P w` to the increment of `f`.  So it
divides `f` by the part `P w` if `f` vanishes where this part does.  It depends smoothly on `w`.  If
the differentials of `f` are symmetric for an inner product, then so are the means, and the
derivative of the mean has a formal adjoint that depends smoothly on `w` as well.

## Main definitions

* `Hadamard.scalePart P s`: multiplies the part `P w` of a vector `w` by `s`.
* `Hadamard.partMean P f w`: the mean.
* `Hadamard.partMeanAdjoint P f w`: the formal adjoint of its derivative.

## Main results

* `Hadamard.partMean_apply_self`: the increment of `f`.
* `Hadamard.inner_fderiv_partMean`: the formal adjoint.
* `Hadamard.map_partMean`: linear maps commute with means.
-/

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Hadamard

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Multiplies the part `P w` of a vector `w` by `s`. -/
def scalePart (P : E →L[ℝ] E) (s : ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (s - 1) • P

/-- The vector with its part multiplied by `s`. -/
theorem scalePart_apply (P : E →L[ℝ] E) (s : ℝ) (w : E) : scalePart P s w = w + (s - 1) • P w :=
  rfl

/-- The dependence on the factor is smooth. -/
theorem contDiff_scalePart (P : E →L[ℝ] E) : ContDiff ℝ ∞ (scalePart P) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)

/-- The mean of the differential of `f` along the segment from `w - P w` to `w`. -/
def partMean (P : E →L[ℝ] E) (f : E → F) (w : E) : E →L[ℝ] F :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ f (scalePart P s w)

/-- The formal adjoint of the derivative of the mean at `w`, applied to a vector. -/
def partMeanAdjoint (P : E →L[ℝ] E) (f : E → E) (w : E) : E →L[ℝ] E →L[ℝ] E :=
  ∫ s in (0 : ℝ)..1, (ContinuousLinearMap.compL ℝ E E E (scalePart P s)).comp
    (fderiv ℝ (fderiv ℝ f) (scalePart P s w))

variable {P : E →L[ℝ] E}

/-- Smooth maps along the segments. -/
private theorem contDiff_comp_scalePart {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p : E × ℝ => g (scalePart P p.2 p.1) :=
  hg.comp (((contDiff_scalePart P).comp contDiff_snd).clm_apply contDiff_fst)

section Mean

variable {f : E → F} (hf : ContDiff ℝ ∞ f)

include hf

/-- The mean of the differential is smooth. -/
theorem contDiff_partMean [CompleteSpace F] : ContDiff ℝ ∞ (partMean P f) :=
  contDiff_intervalIntegral_of_contDiff (ψ := fun w s => fderiv ℝ f (scalePart P s w))
    (contDiff_comp_scalePart (hf.fderiv_right (by simp)))

/-- The mean of the differential, applied to a vector. -/
theorem partMean_apply [CompleteSpace F] (w v : E) :
    partMean P f w v = ∫ s in (0 : ℝ)..1, fderiv ℝ f (scalePart P s w) v := by
  have h := (contDiff_comp_scalePart (P := P) (hf.fderiv_right (m := ∞) (by simp))).continuous.comp
    (Continuous.prodMk_right w)
  exact ContinuousLinearMap.intervalIntegral_apply (h.intervalIntegrable 0 1) v

/-- **Hadamard's lemma** for one part of a vector. -/
theorem partMean_apply_self [CompleteSpace F] (w : E) :
    partMean P f w (P w) = f w - f (w - P w) := by
  have h1 (s : ℝ) : HasDerivAt (fun s => f (scalePart P s w)) (fderiv ℝ f (scalePart P s w) (P w))
      s := by
    refine ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s ?_
    exact ((((hasDerivAt_id s).sub_const 1).smul_const (P w)).const_add w).congr_deriv
      (one_smul ℝ _)
  have h2 := (contDiff_comp_scalePart (P := P) (hf.fderiv_right (m := ∞) (by simp))).continuous.comp
    (Continuous.prodMk_right w)
  rw [partMean_apply hf, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
    ((h2.clm_apply continuous_const).intervalIntegrable 0 1)]
  simp [scalePart_apply, sub_eq_add_neg]

/-- **The derivative of the mean.** -/
theorem fderiv_partMean_apply [CompleteSpace F] (w k v : E) : fderiv ℝ (partMean P f) w k v =
    ∫ s in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ f) (scalePart P s w) (scalePart P s k) v := by
  have h1 := hf.fderiv_right (m := ∞) (by simp)
  have h2 := h1.fderiv_right (m := ∞) (by simp)
  have h3 : Continuous (Function.uncurry fun (w : E) (s : ℝ) =>
      (fderiv ℝ (fderiv ℝ f) (scalePart P s w)).comp (scalePart P s)) :=
    (contDiff_comp_scalePart (P := P) h2).continuous.clm_comp
      ((contDiff_scalePart P).continuous.comp continuous_snd)
  have h4 := hasFDerivWithinAt_intervalIntegral_of_convex convex_univ
    (ψ := fun w s => fderiv ℝ f (scalePart P s w)) (fun w _ =>
      ((contDiff_comp_scalePart (P := P) h1).continuous.comp
        (Continuous.prodMk_right w)).continuousOn) (fun w _ s _ =>
      (((h1.differentiable (by simp)) _).hasFDerivAt.comp w
        (scalePart P s).hasFDerivAt).hasFDerivWithinAt) h3.continuousOn (mem_univ w)
  have h5 : Continuous fun s : ℝ => (fderiv ℝ (fderiv ℝ f) (scalePart P s w)).comp
    (scalePart P s) := h3.comp (Continuous.prodMk_right w)
  have h6 : Continuous fun s : ℝ => (fderiv ℝ (fderiv ℝ f) (scalePart P s w)).comp
    (scalePart P s) k := h5.clm_apply continuous_const
  rw [show partMean P f = fun w => ∫ s in (0 : ℝ)..1, fderiv ℝ f (scalePart P s w) from rfl,
    (hasFDerivWithinAt_univ.1 h4).fderiv,
    ContinuousLinearMap.intervalIntegral_apply (h5.intervalIntegrable 0 1),
    ContinuousLinearMap.intervalIntegral_apply (h6.intervalIntegrable 0 1)]
  rfl

end Mean

section Adjoint

variable {f : E → E} (hf : ContDiff ℝ ∞ f)

include hf

/-- The formal adjoint is smooth. -/
theorem contDiff_partMeanAdjoint [CompleteSpace E] : ContDiff ℝ ∞ (partMeanAdjoint P f) := by
  have h2 := (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  refine contDiff_intervalIntegral_of_contDiff (ψ := fun w s =>
    (ContinuousLinearMap.compL ℝ E E E (scalePart P s)).comp
      (fderiv ℝ (fderiv ℝ f) (scalePart P s w))) ?_
  exact (((ContinuousLinearMap.compL ℝ E E E).contDiff.comp
    ((contDiff_scalePart P).comp contDiff_snd)).clm_comp (contDiff_comp_scalePart h2))

/-- The values of the formal adjoint. -/
theorem partMeanAdjoint_apply (w k v : E) : partMeanAdjoint P f w k v = ∫ s in (0 : ℝ)..1,
    scalePart P s (fderiv ℝ (fderiv ℝ f) (scalePart P s w) k v) := by
  have h2 := (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have h3 : Continuous fun s : ℝ => (ContinuousLinearMap.compL ℝ E E E (scalePart P s)).comp
      (fderiv ℝ (fderiv ℝ f) (scalePart P s w)) :=
    ((ContinuousLinearMap.compL ℝ E E E).continuous.comp
      (contDiff_scalePart P).continuous).clm_comp
        ((contDiff_comp_scalePart h2).continuous.comp (Continuous.prodMk_right w))
  rw [partMeanAdjoint, ContinuousLinearMap.intervalIntegral_apply (h3.intervalIntegrable 0 1),
    ContinuousLinearMap.intervalIntegral_apply ((h3.clm_apply continuous_const).intervalIntegrable
      0 1)]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : E →L[ℝ] H}
  (hR : ∀ w a b, ⟪R (fderiv ℝ f w a), R b⟫ = ⟪R a, R (fderiv ℝ f w b)⟫)
  (hP : ∀ a b, ⟪R (P a), R b⟫ = ⟪R a, R (P b)⟫)

omit hf in
/-- The inner product with an integral. -/
private theorem inner_intervalIntegral [CompleteSpace E] {g : ℝ → E} (hg : Continuous g) (b : H) :
    ⟪b, R (∫ s in (0 : ℝ)..1, g s)⟫ = ∫ s in (0 : ℝ)..1, ⟪b, R (g s)⟫ :=
  (((innerSL ℝ b).comp R).intervalIntegral_comp_comm (hg.intervalIntegrable 0 1)).symm

include hR

/-- The mean of a symmetric differential is symmetric. -/
theorem inner_partMean [CompleteSpace E] (w a b : E) :
    ⟪R (partMean P f w a), R b⟫ = ⟪R a, R (partMean P f w b)⟫ := by
  have h (v : E) : Continuous fun s => fderiv ℝ f (scalePart P s w) v :=
    ((contDiff_comp_scalePart (P := P) (hf.fderiv_right (m := ∞) (by simp))).continuous.comp
      (Continuous.prodMk_right w)).clm_apply continuous_const
  rw [partMean_apply hf, partMean_apply hf, real_inner_comm, inner_intervalIntegral (h a),
    inner_intervalIntegral (h b)]
  simp only [real_inner_comm (R (fderiv ℝ f _ a)), hR]

/-- The second derivative along `k` is symmetric. -/
theorem inner_fderiv_fderiv (w k a b : E) :
    ⟪R (fderiv ℝ (fderiv ℝ f) w k a), R b⟫ = ⟪R a, R (fderiv ℝ (fderiv ℝ f) w k b)⟫ := by
  have h (c v : E) : HasFDerivAt (fun w => ⟪R c, R (fderiv ℝ f w v)⟫)
      (((innerSL ℝ (R c)).comp R).comp ((ContinuousLinearMap.apply ℝ E v).comp
        (fderiv ℝ (fderiv ℝ f) w))) w :=
    (((innerSL ℝ (R c)).comp R).comp (ContinuousLinearMap.apply ℝ E v)).hasFDerivAt.comp w
      (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) w).hasFDerivAt
  have h1 : (fun w => ⟪R b, R (fderiv ℝ f w a)⟫) = fun w => ⟪R a, R (fderiv ℝ f w b)⟫ :=
    funext fun w => (real_inner_comm _ _).trans (hR w a b)
  have h2 := h b a
  rw [h1] at h2
  rw [real_inner_comm]
  exact DFunLike.congr_fun (h2.unique (h a b)) k

include hP

/-- **The formal adjoint of the derivative of the mean.** -/
theorem inner_fderiv_partMean [CompleteSpace E] (w k v b : E) :
    ⟪R (fderiv ℝ (partMean P f) w k v), R b⟫ = ⟪R k, R (partMeanAdjoint P f w v b)⟫ := by
  have h2 := (contDiff_comp_scalePart (P := P) ((hf.fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp))).continuous.comp (Continuous.prodMk_right w)
  have h3 := (contDiff_scalePart P).continuous
  have h4 : Continuous fun s : ℝ => fderiv ℝ (fderiv ℝ f) (scalePart P s w) (scalePart P s k) v :=
    (h2.clm_apply (h3.clm_apply continuous_const)).clm_apply continuous_const
  have h5 : Continuous fun s : ℝ =>
      scalePart P s (fderiv ℝ (fderiv ℝ f) (scalePart P s w) v b) :=
    h3.clm_apply ((h2.clm_apply continuous_const).clm_apply continuous_const)
  rw [fderiv_partMean_apply hf, partMeanAdjoint_apply hf, real_inner_comm,
    inner_intervalIntegral h4, inner_intervalIntegral h5]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h6 : IsSymmSndFDerivAt ℝ f (scalePart P s w) :=
    hf.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top)
  have h7 (a b : E) : ⟪R (scalePart P s a), R b⟫ = ⟪R a, R (scalePart P s b)⟫ := by
    simp only [scalePart_apply, map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hP]
  rw [h6.eq, real_inner_comm, inner_fderiv_fderiv hf hR, h7]

end Adjoint

section Map

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {P' : E' →L[ℝ] E'} {f : E → E}
  {f' : E' → E'} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') {L : E →L[ℝ] E'}
  (hL : ∀ w, L (f w) = f' (L w))

omit hL in
/-- Linear maps commute with derivatives. -/
private theorem map_fderiv {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : E → V} {g' : E' → V'} (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') {l : V →L[ℝ] V'} (h : ∀ w, l (g w) = g' (L w)) (w v : E) :
    l (fderiv ℝ g w v) = fderiv ℝ g' (L w) (L v) := by
  have h1 := l.hasFDerivAt.comp w ((hg.differentiable (by simp)) w).hasFDerivAt
  have h2 := ((hg'.differentiable (by simp)) (L w)).hasFDerivAt.comp w L.hasFDerivAt
  exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq (.of_forall h))) v

include hf hf' hL

/-- Linear maps commute with second derivatives. -/
private theorem map_fderiv_fderiv (w k v : E) :
    L (fderiv ℝ (fderiv ℝ f) w k v) = fderiv ℝ (fderiv ℝ f') (L w) (L k) (L v) := by
  have h1 := hf.fderiv_right (m := ∞) (by simp)
  have h2 := hf'.fderiv_right (m := ∞) (by simp)
  have h3 := map_fderiv (l := L) (h1.clm_apply (contDiff_const (c := v)))
    (h2.clm_apply (contDiff_const (c := L v))) (fun w => map_fderiv hf hf' hL w v) w k
  rw [fderiv_clm_apply ((h1.differentiable (by simp)) w) (differentiableAt_const v),
    fderiv_clm_apply ((h2.differentiable (by simp)) (L w)) (differentiableAt_const (L v))] at h3
  simpa using h3

variable [CompleteSpace E] [CompleteSpace E'] (hP : ∀ w, L (P w) = P' (L w))

include hP

/-- Linear maps commute with means. -/
theorem map_partMean (w v : E) : L (partMean P f w v) = partMean P' f' (L w) (L v) := by
  have h1 : Continuous fun s : ℝ => fderiv ℝ f (scalePart P s w) v :=
    ((contDiff_comp_scalePart (P := P) (hf.fderiv_right (m := ∞) (by simp))).continuous.comp
      (Continuous.prodMk_right w)).clm_apply continuous_const
  rw [partMean_apply hf, partMean_apply hf',
    ← L.intervalIntegral_comp_comm (h1.intervalIntegrable 0 1)]
  simp only [map_fderiv hf hf' hL, scalePart_apply, map_add, map_smul, hP]

/-- Linear maps commute with derivatives of means. -/
theorem map_fderiv_partMean (w k v : E) : L (fderiv ℝ (partMean P f) w k v) =
    fderiv ℝ (partMean P' f') (L w) (L k) (L v) := by
  have h2 := (contDiff_comp_scalePart (P := P) ((hf.fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp))).continuous.comp (Continuous.prodMk_right w)
  have h1 : Continuous fun s : ℝ => fderiv ℝ (fderiv ℝ f) (scalePart P s w) (scalePart P s k) v :=
    (h2.clm_apply ((contDiff_scalePart P).continuous.clm_apply continuous_const)).clm_apply
      continuous_const
  rw [fderiv_partMean_apply hf, fderiv_partMean_apply hf',
    ← L.intervalIntegral_comp_comm (h1.intervalIntegrable 0 1)]
  simp only [map_fderiv_fderiv hf hf' hL]
  simp only [scalePart_apply, map_add, map_smul, hP]

/-- Linear maps commute with the formal adjoints. -/
theorem map_partMeanAdjoint (w k v : E) : L (partMeanAdjoint P f w k v) =
    partMeanAdjoint P' f' (L w) (L k) (L v) := by
  have h2 := (contDiff_comp_scalePart (P := P) ((hf.fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp))).continuous.comp (Continuous.prodMk_right w)
  have h1 : Continuous fun s : ℝ =>
      scalePart P s (fderiv ℝ (fderiv ℝ f) (scalePart P s w) k v) :=
    (contDiff_scalePart P).continuous.clm_apply ((h2.clm_apply continuous_const).clm_apply
      continuous_const)
  rw [partMeanAdjoint_apply hf, partMeanAdjoint_apply hf',
    ← L.intervalIntegral_comp_comm (h1.intervalIntegrable 0 1)]
  simp only [map_fderiv_fderiv hf hf' hL, scalePart_apply, map_add, map_smul, hP]

end Map

end Hadamard
