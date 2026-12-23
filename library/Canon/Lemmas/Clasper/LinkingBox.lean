/-
A box around a Hopf link at the end of a slot.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.PlaneShear
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A box around a Hopf link at the end of a slot

The line is carried onto `(-2, 2)` by a map that is the identity on `[-33/20, 33/20]`; applying it
to the three coordinates and following it by an affine map gives an embedding of `ℝ³` with image
a box around the point at distance `m` along a slot, in which the planes `h = 0` and `h = x - m`
are the two coordinate planes of the standard Hopf link.

## Main results

* `Clasper.linkingBox m k`: the embedding; `Clasper.mem_range_linkingBox`: its image.
* `Clasper.isLocalDiffeomorph_linkingBox`, `Clasper.preserves_linkingBox`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Clasper

/-- The weight with which a coordinate is bounded. -/
def boundWeight (t : ℝ) : ℝ := Real.smoothTransition ((t - 33 / 20) * (20 / 3))

/-- A map of the line onto `(-2, 2)` that is the identity on `[-33/20, 33/20]`. -/
def boundCoord (t : ℝ) : ℝ :=
  t + boundWeight t * (2 - 9 / 25 * t⁻¹ - t) + boundWeight (-t) * (-2 - 9 / 25 * t⁻¹ - t)

theorem boundWeight_eq_zero {t : ℝ} (h : t ≤ 33 / 20) : boundWeight t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem boundWeight_eq_one {t : ℝ} (h : 9 / 5 ≤ t) : boundWeight t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_boundWeight : ContDiff ℝ ∞ boundWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

theorem boundCoord_eq_self {t : ℝ} (h : |t| ≤ 33 / 20) : boundCoord t = t := by
  rw [abs_le] at h
  rw [boundCoord, boundWeight_eq_zero h.2, boundWeight_eq_zero (by linarith)]
  ring

theorem boundCoord_neg (t : ℝ) : boundCoord (-t) = -boundCoord t := by
  simp only [boundCoord, inv_neg, neg_neg]
  ring

theorem contDiff_boundCoord : ContDiff ℝ ∞ boundCoord := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    exact boundCoord_eq_self (by linarith)
  · have hi : ContDiffAt ℝ ∞ (fun s : ℝ => 9 / 25 * s⁻¹) t :=
      contDiffAt_const.mul (contDiffAt_inv ℝ ht)
    exact (contDiffAt_id.add (contDiff_boundWeight.contDiffAt.mul
      ((contDiffAt_const.sub hi).sub contDiffAt_id))).add
      ((contDiff_boundWeight.comp contDiff_neg).contDiffAt.mul
        ((contDiffAt_const.sub hi).sub contDiffAt_id))

theorem deriv_boundCoord_pos_of_le {t : ℝ} (ht : 33 / 20 ≤ t) : 0 < deriv boundCoord t := by
  have ht0 : t ≠ 0 := by linarith
  have hev : boundCoord =ᶠ[𝓝 t] fun s => s + boundWeight s * (2 - 9 / 25 * s⁻¹ - s) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < t by linarith)] with s hs
    rw [boundCoord, boundWeight_eq_zero (t := -s) (by rw [mem_Ioi] at hs; linarith)]
    ring
  have hw : HasDerivAt boundWeight (deriv boundWeight t) t :=
    (contDiff_boundWeight.differentiable (by simp) t).hasDerivAt
  have hd := (hasDerivAt_id t).add
    (hw.mul ((((hasDerivAt_inv ht0).const_mul (9 / 25)).const_sub 2).sub (hasDerivAt_id t)))
  rw [hev.deriv_eq]
  refine lt_of_lt_of_eq ?_ hd.deriv.symm
  have h0 : 0 ≤ deriv boundWeight t := Monotone.deriv_nonneg
    (fun a b hab => Real.smoothTransition.monotone (by linarith))
  have h1 : 0 ≤ deriv boundWeight t * (2 - 9 / 25 * t⁻¹ - t) := by
    rcases le_or_gt t (9 / 5) with h | h
    · refine mul_nonneg h0 ?_
      have e : 2 - 9 / 25 * t⁻¹ - t = ((9 / 5 - t) * (t - 1 / 5)) / t := by field_simp; ring
      rw [e]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    · have : boundWeight =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h] with s hs using boundWeight_eq_one hs.le
      rw [this.deriv_eq, deriv_const, zero_mul]
  have h2 : 0 < 9 / 25 * (t ^ 2)⁻¹ := by positivity
  have h3 := Real.smoothTransition.nonneg ((t - 33 / 20) * (20 / 3))
  have h4 := Real.smoothTransition.le_one ((t - 33 / 20) * (20 / 3))
  rw [← boundWeight] at h3 h4
  simp only [Pi.sub_apply, id]
  rcases h4.eq_or_lt with h5 | h5
  · rw [h5]; nlinarith
  · nlinarith [mul_nonneg h3 h2.le]

theorem deriv_boundCoord_pos (t : ℝ) : 0 < deriv boundCoord t := by
  rcases le_or_gt (33 / 20) t with h | h
  · exact deriv_boundCoord_pos_of_le h
  rcases le_or_gt t (-(33 / 20)) with h' | h'
  · have e : (fun s => boundCoord (-s)) = fun s => -boundCoord s := funext boundCoord_neg
    have h2 := congrArg (fun f => deriv f (-t)) e
    simp only [deriv_comp_neg, deriv.fun_neg, neg_neg, neg_inj] at h2
    exact h2 ▸ deriv_boundCoord_pos_of_le (by linarith)
  · have hev : boundCoord =ᶠ[𝓝 t] id := by
      filter_upwards [Ioo_mem_nhds h' h] with s hs using
        boundCoord_eq_self (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
    rw [hev.deriv_eq, deriv_id]
    exact one_pos

theorem strictMono_boundCoord : StrictMono boundCoord :=
  strictMono_of_deriv_pos deriv_boundCoord_pos

theorem boundCoord_of_le {t : ℝ} (ht : 9 / 5 ≤ t) : boundCoord t = 2 - 9 / 25 * t⁻¹ := by
  rw [boundCoord, boundWeight_eq_one ht, boundWeight_eq_zero (t := -t) (by linarith)]
  ring

theorem abs_boundCoord_lt (t : ℝ) : |boundCoord t| < 2 := by
  have key : ∀ s, boundCoord s < 2 := fun s => by
    refine (strictMono_boundCoord.monotone (le_max_left s (9 / 5))).trans_lt ?_
    rw [boundCoord_of_le (le_max_right _ _)]
    have : 0 < 9 / 25 * (max s (9 / 5))⁻¹ := by positivity
    linarith
  rw [abs_lt]
  exact ⟨by linarith [key (-t), boundCoord_neg t], key t⟩

theorem exists_boundCoord_eq {c : ℝ} (h : |c| < 2) : ∃ t, boundCoord t = c := by
  have key : ∀ c : ℝ, c < 2 → ∃ T, c < boundCoord T := fun c hc => by
    refine ⟨max (9 / 5) (1 / (2 - c)), ?_⟩
    rw [boundCoord_of_le (le_max_left _ _)]
    have hT : 1 / (2 - c) ≤ max (9 / 5) (1 / (2 - c)) := le_max_right _ _
    have hpos : 0 < 1 / (2 - c) := by
      have : 0 < 2 - c := by linarith
      positivity
    have := inv_anti₀ hpos hT
    rw [one_div, inv_inv] at this
    rw [one_div]
    linarith
  rw [abs_lt] at h
  obtain ⟨T, hT⟩ := key c h.2
  obtain ⟨T', hT'⟩ := key (-c) (by linarith)
  have hT'' : boundCoord (-T') < c := by rw [boundCoord_neg]; linarith
  have hle : -T' ≤ T := (strictMono_boundCoord.lt_iff_lt.1 (hT''.trans hT)).le
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hle contDiff_boundCoord.continuous.continuousOn
    ⟨hT''.le, hT.le⟩
  exact ⟨t, ht⟩

/-- The box in the model `ℝ × ℂ` at distance `m` along slot `0`, as the image of the model. -/
def boxCoord (m : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (boundCoord p.2.im,
    ((m + boundCoord p.2.im - boundCoord p.2.re : ℝ) : ℂ) +
      (boundCoord (p.1 - 1 / 2) : ℂ) * Complex.I)

/-- The box at slot `k`, in the model. -/
def boxModel (m : ℝ) (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ := slotRot k (boxCoord m p)

theorem injective_boxModel (m : ℝ) (k : Fin 3) : Function.Injective (boxModel m k) := by
  intro p q h
  have hk : slotDir k ≠ 0 := Complex.exp_ne_zero _
  have h1 : boundCoord p.2.im = boundCoord q.2.im := congrArg Prod.fst h
  have h2 : (boxCoord m p).2 = (boxCoord m q).2 :=
    mul_left_cancel₀ hk (congrArg Prod.snd h)
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp [boxCoord, h1] at h3 h4
  exact Prod.ext (by simpa using strictMono_boundCoord.injective h4)
    (Complex.ext (strictMono_boundCoord.injective h3) (strictMono_boundCoord.injective h1))

theorem contDiff_boxModel (m : ℝ) (k : Fin 3) : ContDiff ℝ ∞ (boxModel m k) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => boundCoord p.2.re :=
    contDiff_boundCoord.comp (Complex.reCLM.contDiff.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => boundCoord p.2.im :=
    contDiff_boundCoord.comp (Complex.imCLM.contDiff.comp contDiff_snd)
  exact him.prodMk (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.add him).sub hre)).add ((Complex.ofRealCLM.contDiff.comp
      (contDiff_boundCoord.comp (contDiff_fst.sub contDiff_const))).mul contDiff_const)))

theorem det_fderiv_boxModel_pos (m : ℝ) (k : Fin 3) (p : ℝ × ℂ) :
    0 < (fderiv ℝ (boxModel m k) p).det := by
  have hB : ∀ t, HasDerivAt boundCoord (deriv boundCoord t) t := fun t =>
    (contDiff_boundCoord.differentiable (by simp) t).hasDerivAt
  have hfst : HasFDerivAt (fun q : ℝ × ℂ => boundCoord (q.1 - 1 / 2))
      (deriv boundCoord (p.1 - 1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
    (hB (p.1 - 1 / 2)).comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.1 - 1 / 2) p
      (hasFDerivAt_fst.sub_const (1 / 2 : ℝ))
  have hre : HasFDerivAt (fun q : ℝ × ℂ => boundCoord q.2.re)
      (deriv boundCoord p.2.re • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (hB p.2.re).comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.2.re) p
      (Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd)
  have him : HasFDerivAt (fun q : ℝ × ℂ => boundCoord q.2.im)
      (deriv boundCoord p.2.im • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (hB p.2.im).comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.2.im) p
      (Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd)
  have hd : HasFDerivAt (boxCoord m) _ p :=
    him.prodMk ((Complex.ofRealCLM.hasFDerivAt.comp p ((him.const_add m).sub hre)).add
      ((Complex.ofRealCLM.hasFDerivAt.comp p hfst).mul_const Complex.I))
  let R : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((ContinuousLinearMap.mul ℝ ℂ (slotDir k)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hm : HasFDerivAt (boxModel m k) _ p := R.hasFDerivAt.comp p hd
  have hR : LinearMap.det (R : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) = 1 := by
    have e : (R : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
        LinearMap.prodMap LinearMap.id (Algebra.lmul ℝ ℂ (slotDir k)) := by
      refine LinearMap.ext fun q => ?_
      simp [R]
    rw [e, LinearMap.det_prodMap, LinearMap.det_id, ← Algebra.norm_apply,
      Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq,
      norm_slotDir]
    norm_num
  rw [hm.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, hR, one_mul, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
  exact mul_pos (mul_pos (deriv_boundCoord_pos _) (deriv_boundCoord_pos _))
    (deriv_boundCoord_pos _)

/-- The box at slot `k` as a map of Euclidean space. -/
def linkingBox (m : ℝ) (k : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  modelToEuclidean (boxModel m k (modelToEuclidean.symm q))

theorem contMDiff_linkingBox (m : ℝ) (k : Fin 3) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (linkingBox m k) :=
  (modelToEuclidean.contDiff.comp
    ((contDiff_boxModel m k).comp modelToEuclidean.symm.contDiff)).contMDiff

theorem injective_linkingBox (m : ℝ) (k : Fin 3) : Function.Injective (linkingBox m k) :=
  modelToEuclidean.injective.comp ((injective_boxModel m k).comp modelToEuclidean.symm.injective)

theorem preserves_linkingBox (m : ℝ) (k : Fin 3) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (linkingBox m k) := by
  intro q
  obtain ⟨p, rfl⟩ := modelToEuclidean.surjective q
  refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_modelToEuclidean p) ?_
    ((contMDiff_linkingBox m k).mdifferentiableAt (by simp))
    (modelToEuclidean.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
  have e : linkingBox m k ∘ modelToEuclidean = modelToEuclidean ∘ boxModel m k := by
    funext x; simp [linkingBox]
  rw [e]
  exact Manifold.Orientation.PreservesAt.comp (preserves_modelToEuclidean _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_boxModel_pos m k p))
    (modelToEuclidean.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((contDiff_boxModel m k).contMDiff.mdifferentiableAt (n := ∞) (by simp))

theorem isLocalDiffeomorph_linkingBox (m : ℝ) (k : Fin 3) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (linkingBox m k) := fun q => by
  obtain ⟨A, hA, -⟩ := preserves_linkingBox m k q
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => contMDiff_linkingBox m k y) ?_
  have : ⇑(mfderiv (𝓡 3) (𝓡 3) (linkingBox m k) q) = A := funext fun v => (hA v).symm
  rw [this]
  exact A.bijective

/-- The image of the box at slot `k`: in the coordinates `(h, x + i y)` of that slot it is the set
`|h| < 2`, `|x - m - h| < 2`, `|y| < 2`. -/
theorem mem_range_linkingBox {m : ℝ} {k : Fin 3} {p : ℝ × ℂ} :
    modelToEuclidean p ∈ range (linkingBox m k) ↔
      |p.1| < 2 ∧ |((starRingEnd ℂ) (slotDir k) * p.2).re - m - p.1| < 2 ∧
        |((starRingEnd ℂ) (slotDir k) * p.2).im| < 2 := by
  have hc : (starRingEnd ℂ) (slotDir k) * slotDir k = 1 := by
    rw [Complex.conj_mul', norm_slotDir]; simp
  constructor
  · rintro ⟨q, hq⟩
    obtain rfl := modelToEuclidean.injective hq
    simp only [boxModel, slotRot, ← mul_assoc, hc, one_mul]
    refine ⟨abs_boundCoord_lt _, ?_, ?_⟩
    · simp [boxCoord]
      rw [show m + boundCoord (modelToEuclidean.symm q).2.im -
          boundCoord (modelToEuclidean.symm q).2.re - m -
          boundCoord (modelToEuclidean.symm q).2.im =
          -boundCoord (modelToEuclidean.symm q).2.re by ring, abs_neg]
      exact abs_boundCoord_lt _
    · simp [boxCoord]
      exact abs_boundCoord_lt _
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨w, hw⟩ := exists_boundCoord_eq h1
    obtain ⟨u, hu⟩ := exists_boundCoord_eq h3
    obtain ⟨v, hv⟩ := exists_boundCoord_eq
      (c := -(((starRingEnd ℂ) (slotDir k) * p.2).re - m - p.1)) (by rwa [abs_neg])
    refine ⟨modelToEuclidean (u + 1 / 2, ⟨v, w⟩), ?_⟩
    rw [linkingBox, ContinuousLinearEquiv.symm_apply_apply]
    congr 1
    have e : (boxCoord m (u + 1 / 2, ⟨v, w⟩)).2 = (starRingEnd ℂ) (slotDir k) * p.2 := by
      apply Complex.ext <;> simp [boxCoord, hw, hv, hu] <;> ring
    refine Prod.ext hw ?_
    show slotDir k * _ = p.2
    rw [e, ← mul_assoc, mul_comm (slotDir k), hc, one_mul]

end Clasper
