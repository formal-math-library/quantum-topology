/-
The sense of rotation of complex structures of oriented surfaces.
-/
import Canon.Hyperbolic.SimultaneousUniformisation.Proofs.Coefficient
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Complex structures and orientations

A complex structure `J` of the plane turns in the positive sense when the imaginary part of `J 1`
is positive; then every pair `v, J v` has positive determinant.  A structure inducing the
orientation `o` is positive along a map that preserves `o`.  Structures inducing `o` and `-o` turn
in opposite senses at every point, so if the first is positive along a covering by the upper
half-plane, the second is positive along its mirror, whatever the orientation of the covering.

## Main results

* `Kleinian.Uniformisation.im_pullTensor_planeMap_pos`: positivity along the covering.
* `Kleinian.Uniformisation.im_structureAt_mul_neg`: opposite orientations, opposite senses.
* `Kleinian.Uniformisation.im_pullTensor_mirrorMap_pos`: positivity along the mirror.
-/

open Bundle Complex Filter Set Topology Module
open UpperHalfPlane hiding I continuous_im
open scoped Manifold ContDiff ComplexConjugate MatrixGroups

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

namespace Kleinian.Uniformisation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {X Y : Surface.ComplexStructure ℂ S}

/-! ### The sense of rotation -/

/-- A real-linear map of the plane multiplies `Im (conj u * v)` by its determinant. -/
theorem im_conj_map_mul_map (L : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    (conj (L u) * L v).im = L.det * (conj u * v).im := by
  rw [FloerAnalysis.Beltrami.det_eq, FloerAnalysis.Beltrami.map_eq_dz_add_dbar L u,
    FloerAnalysis.Beltrami.map_eq_dz_add_dbar L v, Complex.sq_norm, Complex.sq_norm]
  simp [normSq_apply]
  ring

/-- For a complex structure of the plane, `Im (conj v * J v)` has the sign of `Im (J 1)`. -/
theorem im_conj_mul_structure {J : ℂ →L[ℝ] ℂ} (hJ : ∀ v, J (J v) = -v) {v : ℂ} (hv : v ≠ 0) :
    0 < (J 1).im * (conj v * J v).im := by
  have hdec : ∀ w : ℂ, J w = w.re • J 1 + w.im • J I := fun w => by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • I by simp [Complex.real_smul]]
    rw [map_add, map_smul, map_smul]
  have h1 : J (J 1) = -1 := hJ 1
  rw [hdec (J 1)] at h1
  have e1 := congrArg Complex.re h1
  have e2 := congrArg Complex.im h1
  rw [hdec v]
  simp at e1 e2 ⊢
  have key : (J 1).im * (v.re * (v.re * (J 1).im + v.im * (J I).im) +
      -(v.im * (v.re * (J 1).re + v.im * (J I).re))) =
      (v.re * (J 1).im - v.im * (J 1).re) ^ 2 + v.im ^ 2 := by
    linear_combination (v.re * v.im) * e2 - v.im ^ 2 * e1
  rw [key]
  rcases eq_or_ne v.im 0 with h0 | h0
  · have hre : v.re ≠ 0 := fun h => hv (Complex.ext h h0)
    have hy : (J 1).im ≠ 0 := fun h => by rw [h] at e1 e2; nlinarith [sq_nonneg (J 1).re]
    rw [h0]
    have : v.re * (J 1).im ≠ 0 := mul_ne_zero hre hy
    nlinarith [mul_self_pos.2 this]
  · nlinarith [mul_self_pos.2 h0, sq_nonneg (v.re * (J 1).im - v.im * (J 1).re)]

/-- A complex structure of the plane does not fix the real direction. -/
theorem im_apply_one_ne_zero {J : ℂ →L[ℝ] ℂ} (hJ : ∀ v, J (J v) = -v) : (J 1).im ≠ 0 :=
  fun h => by
    have := im_conj_mul_structure hJ one_ne_zero
    simp [h] at this

/-- A pair `1, w` with `w` off the real line is a basis, positive exactly above it. -/
theorem exists_basis_one_self {w : ℂ} (hw : w.im ≠ 0) :
    ∃ c : Basis (Fin 2) ℝ ℂ, c 0 = 1 ∧ c 1 = w ∧
      (0 < w.im →
        (c.reindex (finCongr finrank_real_complex.symm)).orientation = planeOrientation) ∧
      (w.im < 0 →
        (c.reindex (finCongr finrank_real_complex.symm)).orientation = -planeOrientation) := by
  set L : ℂ →ₗ[ℝ] ℂ := Complex.reLm.smulRight (1 : ℂ) + Complex.imLm.smulRight w
  have hdet : LinearMap.det L = w.im := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
    simp [L]
  set A : ℂ ≃ₗ[ℝ] ℂ := LinearMap.equivOfDetNeZero L (by rwa [hdet])
  have he : (Complex.basisOneI.map A).reindex (finCongr finrank_real_complex.symm) =
      (Complex.basisOneI.reindex (finCongr finrank_real_complex.symm)).map A :=
    DFunLike.ext _ _ fun i => by simp
  refine ⟨Complex.basisOneI.map A, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · change L (Complex.basisOneI 0) = 1
    simp [L]
  · change L (Complex.basisOneI 1) = w
    simp [L]
  · rw [he]
    refine (Basis.orientation_comp_linearEquiv_eq_iff_det_pos _ A).2 ?_
    change 0 < LinearMap.det L
    rwa [hdet]
  · rw [he]
    refine (Basis.orientation_comp_linearEquiv_eq_neg_iff_det_neg _ A).2 ?_
    change LinearMap.det L < 0
    rwa [hdet]

/-- The orientation of a reindexed image of a basis. -/
theorem orientation_map_reindex {V W ι ι' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (b : Basis ι ℝ V)
    (A : V ≃ₗ[ℝ] W) (e : ι ≃ ι') :
    ((b.map A).reindex e).orientation = _root_.Orientation.map ι' A (b.reindex e).orientation := by
  rw [← Basis.orientation_map]
  exact congrArg Basis.orientation (DFunLike.ext _ _ fun i => by simp)

/-- Structures inducing opposite orientations turn in opposite senses at every point. -/
theorem im_structureAt_mul_neg
    (hX : ∀ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) s)), b 1 = X.J s (b 0) →
      (b.reindex (finCongr finrank_real_complex.symm)).orientation = o.toFun s)
    (hY : ∀ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) s)), b 1 = Y.J s (b 0) →
      (b.reindex (finCongr finrank_real_complex.symm)).orientation = -o.toFun s)
    (s : S) : (structureAt X s 1).im * (structureAt Y s 1).im < 0 := by
  have hx := im_apply_one_ne_zero (structureAt_sq X s)
  have hy := im_apply_one_ne_zero (structureAt_sq Y s)
  obtain ⟨c, hc0, hc1, hcp, hcn⟩ := exists_basis_one_self hx
  obtain ⟨d, hd0, hd1, hdp, hdn⟩ := exists_basis_one_self hy
  have h1 := hX s c (show c 1 = structureAt X s (c 0) by rw [hc1, hc0])
  have h2 := hY s d (show d 1 = structureAt Y s (d 0) by rw [hd1, hd0])
  rcases hx.lt_or_gt with hx' | hx' <;> rcases hy.lt_or_gt with hy' | hy'
  · exact absurd ((h1.symm.trans (hcn hx')).trans ((hdn hy').symm.trans h2))
      (Module.Ray.ne_neg_self _)
  · exact mul_neg_of_neg_of_pos hx' hy'
  · exact mul_neg_of_pos_of_neg hx' hy'
  · exact absurd ((h1.symm.trans (hcp hx')).trans ((hdp hy').symm.trans h2))
      (Module.Ray.ne_neg_self _)

/-- A structure inducing `o`, pulled back by a map of the plane that preserves `o`, turns `1` in
the positive sense. -/
theorem im_pullTensor_pos {Q : ℂ → S} {z : ℂ}
    (hQ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) planeOrientation).PreservesAt o Q z)
    (hX : ∀ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) s)), b 1 = X.J s (b 0) →
      (b.reindex (finCongr finrank_real_complex.symm)).orientation = o.toFun s) :
    0 < (pullTensor X Q z 1).im := by
  obtain ⟨A, hA, hAo⟩ := hQ
  have hAd : ∀ v : ℂ, A v = planeDeriv Q z v := hA
  have hb : Function.Bijective (planeDeriv Q z) := by
    rw [show (planeDeriv Q z : ℂ → ℂ) = A from funext fun v => (hAd v).symm]
    exact A.bijective
  refine ((im_apply_one_ne_zero (pullTensor_sq hb)).lt_or_gt.resolve_left fun hlt => ?_)
  obtain ⟨c, hc0, hc1, -, hcn⟩ := exists_basis_one_self hlt.ne
  set b : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) (Q z)) := c.map A
  have hb1 : b 1 = X.J (Q z) (b 0) := by
    change A (c 1) = X.J (Q z) (A (c 0))
    rw [hc0, hc1]
    exact (hAd _).trans ((planeDeriv_pullTensor hb 1).trans
      (congrArg (structureAt X (Q z)) (hAd 1).symm))
  have h := hX _ b hb1
  replace h := (orientation_map_reindex c A (finCongr finrank_real_complex.symm)).symm.trans h
  rw [hcn hlt] at h
  replace h := (_root_.Orientation.map_neg A planeOrientation).symm.trans h
  rw [show finCongr A.finrank_eq = Equiv.refl (Fin (finrank ℝ ℂ)) from
    Equiv.ext fun _ => Fin.ext rfl] at hAo
  exact Module.Ray.ne_neg_self (o.toFun (Q z)) (h.symm.trans (congrArg Neg.neg ((DFunLike.congr_fun
    (_root_.Orientation.reindex_refl (R := ℝ) (ι := Fin (finrank ℝ ℂ))
      (M := TangentSpace 𝓘(ℝ, ℂ) (Q z))) _).symm.trans hAo)))

/-- A structure inducing `o` is positive along an orientation preserving covering. -/
theorem im_pullTensor_planeMap_pos {q : ℍ → S} (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hpres : ∀ oH : Manifold.Orientation 𝓘(ℝ, ℂ) ℍ, (∀ z, oH.toFun z = planeOrientation) →
      oH.Preserves o q)
    (hX : ∀ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) s)), b 1 = X.J s (b 0) →
      (b.reindex (finCongr finrank_real_complex.symm)).orientation = o.toFun s)
    (z : ℂ) (hz : 0 < z.im) : 0 < (pullTensor X (planeMap q) z 1).im := by
  refine im_pullTensor_pos (o := o) ?_ hX
  obtain ⟨oH, hoH⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation ℍ
  refine (hpres oH hoH _).comp ?_ ((hq.contMDiff.mdifferentiable (by simp)) _)
    (hasMFDerivAt_ofComplex hz).mdifferentiableAt
  exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos (rfl : _ = planeOrientation) (hoH _)
    (hasMFDerivAt_ofComplex hz).mfderiv (by simp)

/-- If `X` and `Y` turn in opposite senses and `X` is positive along a covering by the upper
half-plane, then `Y` is positive along its mirror. -/
theorem im_pullTensor_mirrorMap_pos {q : ℍ → S} (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q)
    (hopp : ∀ s, (structureAt X s 1).im * (structureAt Y s 1).im < 0)
    (hXpos : ∀ z : ℂ, 0 < z.im → 0 < (pullTensor X (planeMap q) z 1).im)
    (z : ℂ) (hz : z.im < 0) : 0 < (pullTensor Y (mirrorMap q) z 1).im := by
  have hc : 0 < (conj z).im := by simpa using hz
  obtain ⟨h1, h2⟩ := planeMap_facts hq
  obtain ⟨-, h2'⟩ := mirrorMap_facts hq
  set L := planeDeriv (planeMap q) (conj z)
  set L' := planeDeriv (mirrorMap q) z
  have hL' : ∀ v, L' v = L (conj v) := fun v => by
    have h3 := mfderiv_comp_apply z
      ((h1.contMDiffAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        hc)).mdifferentiableAt (by simp))
      (conjCLE.toContinuousLinearMap.differentiableAt.mdifferentiableAt (x := z)) v
    rw [mfderiv_eq_fderiv, show fderiv ℝ (conj : ℂ → ℂ) z = (conjCLE : ℂ →L[ℝ] ℂ) from
      conjCLE.toContinuousLinearMap.fderiv] at h3
    exact h3
  set s := mirrorMap q z
  set x := (pullTensor X (planeMap q) (conj z) 1).im
  set y := (pullTensor Y (mirrorMap q) z 1).im
  have hx : (conj (L 1) * structureAt X s (L 1)).im = L.det * x := by
    rw [show structureAt X s (L 1) = L (pullTensor X (planeMap q) (conj z) 1) from
      (planeDeriv_pullTensor (X := X) (h2 _ hc) 1).symm, im_conj_map_mul_map]
    simp [x]
  have hy : (conj (L 1) * structureAt Y s (L 1)).im = -(L.det * y) := by
    have e := planeDeriv_pullTensor (X := Y) (h2' z hz) 1
    change L' _ = structureAt Y s (L' 1) at e
    rw [hL', hL' 1, map_one (starRingEnd ℂ)] at e
    rw [← e, im_conj_map_mul_map]
    simp [y]
  have hne : L 1 ≠ 0 := fun h => one_ne_zero ((h2 _ hc).1 (h.trans (map_zero L).symm))
  have hXs := im_conj_mul_structure (structureAt_sq X s) hne
  have hYs := im_conj_mul_structure (structureAt_sq Y s) hne
  rw [hx] at hXs
  rw [hy] at hYs
  have hop := hopp s
  have hxp : 0 < x := hXpos _ hc
  by_contra hle
  rw [not_lt] at hle
  nlinarith [mul_pos hXs hYs, mul_nonneg (mul_self_nonneg L.det) hxp.le,
    mul_nonneg (mul_nonneg (mul_self_nonneg L.det) hxp.le) (neg_nonneg.2 hle)]

end Kleinian.Uniformisation
