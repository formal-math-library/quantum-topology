/-
The almost complex structure of an orthonormal frame in a tube with linear flow.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure

/-!
# The structure of a frame in a tube with linear flow

Left multiplication by the first field of an orthonormal frame is an almost complex structure on the
product with the line. In the coordinates of a tube with linear flow it depends linearly on the
distance to the orbit.

## Main results

* `SeibergWitten.VortexLine.LinearTube.tubeStructure_leftMul`: the structure in the tube.
* `SeibergWitten.VortexLine.LinearTube.normalTerm_leftMul`: the linearised structure.
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold SeibergWitten.VortexSurface Set
open scoped ComplexConjugate ContDiff Manifold Matrix Topology

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {v : M → Fin 3 → ℝ}
  (T : LinearTube e)

/-- The vectors of the frame in the coordinates of the tube. -/
private theorem tubeDeriv_eq {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius) (a : ℝ) (c : Fin 3 → ℝ) :
    tubeDeriv 1 T p (a, c 0, c 0 * flow (T.rotation p.1) (T.shear p.1) p.2 + (c 1 + c 2 * I)) =
      (a, (he.toBasisAt (mem_univ (T p))).equivFun.symm c) := by
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ (T p))
  have hB k : B k = e k (T p) := he.toBasisAt_coe (mem_univ (T p)) k
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p
  have h0 : B 0 = D (1, flow (T.rotation p.1) (T.shear p.1) p.2) :=
    (hB 0).trans (T.mfderiv_line p hp).symm
  have h1 : B 1 = D (0, 1) := (hB 1).trans (T.mfderiv_one p hp).symm
  have h2 : B 2 = D (0, I) := (hB 2).trans (T.mfderiv_I p hp).symm
  refine Prod.ext (one_smul ℝ a) (Eq.symm ?_)
  refine (B.equivFun_symm_apply c).trans ?_
  rw [Fin.sum_univ_three, h0, h1, h2, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  exact congrArg D (Prod.ext (by simp) (by simp [add_assoc]))

include he in
/-- The coordinates of a tube with linear flow are regular. -/
theorem isInvertible_tubeDeriv {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius) :
    (tubeDeriv 1 T p).IsInvertible := by
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ (T p))
  have h1 : Function.Surjective (tubeDeriv 1 T p) := fun y =>
    ⟨_, (T.tubeDeriv_eq he hp y.1 (B.equivFun y.2)).trans
      (Prod.ext rfl (B.equivFun.symm_apply_apply y.2))⟩
  have h2 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (tubeDeriv 1 T p).toLinearMap) (by simp)).2 h1
  exact ⟨(LinearEquiv.ofBijective (tubeDeriv 1 T p).toLinearMap
    ⟨h2, h1⟩).toContinuousLinearEquiv, rfl⟩

/-- Left multiplication by the first field of the frame, in the coordinates of the tube. -/
theorem leftMul_tubeDeriv {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius) (hv : v (T p) = ![1, 0, 0])
    (x : ℝ × ℝ × ℂ) : leftMul he v (T p) (tubeDeriv 1 T p x) =
      tubeDeriv 1 T p (-x.2.1, x.1, x.1 * flow (T.rotation p.1) (T.shear p.1) p.2 +
        I * (x.2.2 - x.2.1 * flow (T.rotation p.1) (T.shear p.1) p.2)) := by
  obtain ⟨a, b, w⟩ := x
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ (T p))
  set A := flow (T.rotation p.1) (T.shear p.1) p.2 with hA
  set u := w - b * A with hu
  have h1 : tubeDeriv 1 T p (a, b, w) = (a, B.equivFun.symm ![b, u.re, u.im]) := by
    refine Eq.trans (congrArg _ ?_) (T.tubeDeriv_eq he hp a ![b, u.re, u.im])
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change w = b * A + (u.re + u.im * I)
    rw [re_add_im, hu, add_sub_cancel]
  have h2 : tubeDeriv 1 T p (-b, a, a * A + I * u) =
      (-b, B.equivFun.symm ![a, -u.im, u.re]) := by
    refine Eq.trans (congrArg _ ?_) (T.tubeDeriv_eq he hp (-b) ![a, -u.im, u.re])
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change a * A + I * u = a * A + ((-u.im : ℝ) + u.re * I)
    nth_rw 1 [← re_add_im u]
    rw [ofReal_neg]
    linear_combination (u.im : ℂ) * I_mul_I
  have h3 (c : Fin 3 → ℝ) : leftMul he v (T p) (a, B.equivFun.symm c) =
      (-(v (T p) ⬝ᵥ c), B.equivFun.symm (a • v (T p) + v (T p) ⨯₃ c)) := by
    refine Eq.trans (b := (-(v (T p) ⬝ᵥ B.equivFun (B.equivFun.symm c)),
      B.equivFun.symm (a • v (T p) + v (T p) ⨯₃ B.equivFun (B.equivFun.symm c)))) rfl ?_
    rw [LinearEquiv.apply_symm_apply]
  rw [h1, h2, h3, hv]
  exact Prod.ext (by simp) (congrArg _ (by simp [cross_apply]))

/-- **The structure of a frame** in a tube with linear flow. -/
theorem tubeStructure_leftMul {p : ℝ × ℂ} (hp : ‖p.2‖ < T.radius) (hv : v (T p) = ![1, 0, 0])
    (x : ℝ × ℝ × ℂ) : tubeStructure (leftMul he v) T p x =
      (-x.2.1, x.1, x.1 * flow (T.rotation p.1) (T.shear p.1) p.2 +
        I * (x.2.2 - x.2.1 * flow (T.rotation p.1) (T.shear p.1) p.2)) :=
  (T.isInvertible_tubeDeriv he hp).inverse_apply_eq.2 (T.leftMul_tubeDeriv he hp hv x)

/-- **The linearised structure of a frame** in a tube with linear flow. -/
theorem normalTerm_leftMul (hv : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → v (T p) = ![1, 0, 0]) (t : ℝ)
    (z : ℂ) : normalTerm (tubeStructure (leftMul he v) T) t z =
      T.rotation t * z - I * T.shear t * star z := by
  let K := tubeStructure (leftMul he v) T
  let A (p : ℝ × ℂ) : ℂ := flow (T.rotation p.1) (T.shear p.1) p.2
  have hO : IsOpen {p : ℝ × ℂ | ‖p.2‖ < T.radius} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hm : ((t, 0) : ℝ × ℂ) ∈ {p : ℝ × ℂ | ‖p.2‖ < T.radius} := by simpa using T.radius_pos
  have hA : ContDiff ℝ ∞ A :=
    ((contDiff_const.mul (ofRealCLM.contDiff.comp (T.contDiff_rotation.comp contDiff_fst))).mul
      contDiff_snd).add ((T.contDiff_shear.comp contDiff_fst).mul
        (conjCLE.contDiff.comp contDiff_snd))
  have hK : DifferentiableAt ℝ K (t, 0) := by
    refine ((contDiffOn_clm_apply.2 fun x => ?_ : ContDiffOn ℝ ∞ K _).contDiffAt
      (hO.mem_nhds hm)).differentiableAt (by simp)
    refine ContDiffOn.congr ?_ fun p hp => T.tubeStructure_leftMul he hp (hv p hp) x
    exact (contDiff_const.prodMk (contDiff_const.prodMk ((contDiff_const.mul hA).add
      (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul hA)))))).contDiffOn
  have h1 := ((hK.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ), (0 : ℂ)) _)).snd).snd
  have h2 : (fun p => (K p (0, 1, 0)).2.2) =ᶠ[𝓝 (t, 0)] fun p => -I * A p := by
    filter_upwards [hO.mem_nhds hm] with p hp
    refine (congrArg (fun x => x.2.2) (T.tubeStructure_leftMul he hp (hv p hp) (0, 1, 0))).trans ?_
    simp [A]
  have hA' := (hA.differentiable (by simp) (t, 0)).hasFDerivAt
  have h3 : normalTerm K t z = -(I * fderiv ℝ A (t, 0) (0, z)) := by
    change (fderiv ℝ K (t, 0) (0, z) (0, 1, 0)).2.2 = _
    simpa using DFunLike.congr_fun
      (h1.unique ((hA'.const_mul (-I)).congr_of_eventuallyEq h2)) (0, z)
  have h4 : HasFDerivAt (fun w => A (t, w)) ((I * T.rotation t) • (.id ℝ ℂ) +
      T.shear t • (conjCLE : ℂ →L[ℝ] ℂ)) 0 :=
    ((I * T.rotation t) • (.id ℝ ℂ) + T.shear t • (conjCLE : ℂ →L[ℝ] ℂ)).hasFDerivAt
  have h5 : fderiv ℝ A (t, 0) (0, z) = I * T.rotation t * z + T.shear t * star z := by
    simpa using DFunLike.congr_fun ((hA'.comp (0 : ℂ) (hasFDerivAt_prodMk_right t 0)).unique h4) z
  rw [h3, h5]
  linear_combination -T.rotation t * z * I_mul_I

/-- Where left multiplication is the structure of the symplectisation, the discs of the tube are
complex at the orbit. -/
theorem apply_mfderiv_of_leftMul_eq {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {t : ℝ}
    (hv : v (T (t, 0)) = ![1, 0, 0])
    (hX : leftMul he v (T (t, 0)) = FarFloer.Taubes.complexStructure α J (T (t, 0))) (w : ℂ) :
    J (T (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, 0) (0, I * w) := by
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, 0)
  let J' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := J (T (t, 0))
  have h1 : ((1 : ℝ) • (0 : ℝ)) • FarFloer.Taubes.reebVector α (T (t, 0)) + J' (D (0, w)) =
      D (0, (0 : ℝ) * flow (T.rotation t) (T.shear t) 0 +
        I * (w - (0 : ℝ) * flow (T.rotation t) (T.shear t) 0)) :=
    congrArg Prod.snd (hX ▸ T.leftMul_tubeDeriv he (p := (t, 0)) (by simpa using T.radius_pos) hv
      (0, 0, w))
  rwa [smul_zero, zero_smul, zero_add, ofReal_zero, zero_mul, zero_add, sub_zero] at h1

end SeibergWitten.VortexLine.LinearTube
