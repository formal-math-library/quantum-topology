/-
The change of coordinates of a tube that gives the dual knot of the surgery triangle.
-/
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold3.OrientedSurgery
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The dualTurn of a tube

Off the core a point of a solid torus has polar coordinates `(t, u + iθ)`, the disc coordinate
being `exp (u + iθ)`.  The dualTurn is the linear map `(t, u + iθ) ↦ (θ - t, u - it)`: it has
determinant `1`, its cube is the identity, and it turns the meridian into the parallel and the
parallel into minus the sum of parallel and meridian.  Carried by a tube to the punctured solid
torus it gives a map that keeps the radius and preserves orientation.

## Main definitions

* `Knot.Tube.dualPolarMap`: `(t, z) ↦ (t, exp z)`.
* `Knot.Tube.dualTurn`: the linear map.
* `Knot.Tube.dualDescend T G`: the map on the manifold given by a periodic map `G` of `ℝ × ℂ`.
* `Knot.Tube.dualTurnMap T`: the dualTurn read in the tube, as a map of `ℝ × ℂ` to the manifold.

## Main results

* `Knot.Tube.dualTurn_cube`: the cube of the dualTurn is the identity.
* `Knot.Tube.dualTurnMap_dualPolarMap`, `Knot.Tube.norm_snd_dualPolarMap_dualTurn`.
* `Knot.Tube.contMDiffAt_dualTurnMap_and_preservesAt`.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.Tube

/-- The polar coordinates of a punctured solid torus: `(t, z) ↦ (t, exp z)`. -/
def dualPolarMap (q : ℝ × ℂ) : ℝ × ℂ := (q.1, Complex.exp q.2)

/-- The dualTurn `(t, u + iθ) ↦ (θ - t, u - it)`. -/
def dualTurn : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => (q.2.im - q.1, ⟨q.2.re, -q.1⟩)
      invFun := fun q => (-q.2.im, ⟨q.2.re, q.1 - q.2.im⟩)
      map_add' := fun x y => by
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> ring
      map_smul' := fun r x => by
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [mul_sub]
      left_inv := fun q => by
        ext <;> simp
      right_inv := fun q => by
        ext <;> simp }

/-- The dualTurn in coordinates. -/
theorem dualTurn_apply (q : ℝ × ℂ) : dualTurn q = (q.2.im - q.1, ⟨q.2.re, -q.1⟩) := rfl

/-- The dualTurn has order three. -/
theorem dualTurn_cube (q : ℝ × ℂ) : dualTurn (dualTurn (dualTurn q)) = q := by
  simp only [dualTurn_apply]
  ext <;> simp [sub_eq_add_neg]

/-- The inverse of the dualTurn is its square. -/
theorem dualTurn_symm_apply (q : ℝ × ℂ) : dualTurn.symm q = dualTurn (dualTurn q) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, dualTurn_cube]

/-- The dualTurn has determinant one. -/
theorem det_dualTurn : (dualTurn : ℝ × ℂ →L[ℝ] ℝ × ℂ).det = 1 := by
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, dualTurn_apply]

/-- The polar coordinates are smooth. -/
theorem contDiff_dualPolarMap : ContDiff ℝ ∞ dualPolarMap :=
  contDiff_fst.prodMk ((Complex.contDiff_exp (𝕜 := ℝ)).comp contDiff_snd)

/-- The differential of the polar coordinates. -/
theorem hasFDerivAt_dualPolarMap (q : ℝ × ℂ) :
    HasFDerivAt dualPolarMap ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((Complex.exp q.2 • (1 : ℂ →L[ℝ] ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) q :=
  hasFDerivAt_fst.prodMk
    ((Complex.hasDerivAt_exp q.2).complexToReal_fderiv.comp q hasFDerivAt_snd)

/-- The polar coordinates have positive Jacobian. -/
theorem det_fderiv_dualPolarMap_pos (q : ℝ × ℂ) : 0 < (fderiv ℝ dualPolarMap q).det := by
  have h : 0 < Complex.normSq (Complex.exp q.2) := Complex.normSq_pos.2 (Complex.exp_ne_zero _)
  rw [(hasFDerivAt_dualPolarMap q).fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix,
    Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
  rw [Complex.normSq_apply] at h
  nlinarith

/-- Every point off the core has polar coordinates. -/
theorem dualPolarMap_log {p : ℝ × ℂ} (hp : p.2 ≠ 0) : dualPolarMap (p.1, Complex.log p.2) = p :=
  Prod.ext rfl (Complex.exp_log hp)

/-- The radius of a point in polar coordinates. -/
theorem norm_snd_dualPolarMap (q : ℝ × ℂ) : ‖(dualPolarMap q).2‖ = Real.exp q.2.re :=
  Complex.norm_exp q.2

/-- The dualTurn keeps the radius. -/
theorem norm_snd_dualPolarMap_dualTurn (q : ℝ × ℂ) :
    ‖(dualPolarMap (dualTurn q)).2‖ = ‖(dualPolarMap q).2‖ := by
  simp [norm_snd_dualPolarMap, dualTurn_apply]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M 1} (T : Tube L)

/-- The point of a tube only depends on the angle modulo `2π`. -/
theorem apply_add_two_pi_int (t : ℝ) (k : ℤ) (w : ℂ) :
    T 0 (t + k * (2 * Real.pi), w) = T 0 (t, w) := by
  have h : Function.Periodic (fun s => T 0 (s, w)) (2 * Real.pi) := fun s => T.periodic 0 s w
  exact h.int_mul k t

/-- The map on the manifold given by a map of `ℝ × ℂ`; its value at `T (t, w)` is `G (t, w)` when
`G` has period `2π` in `t`. -/
def dualDescend {Z : Type*} (G : ℝ × ℂ → Z) (y : M) : Z := G (invFun (T 0) y)

/-- The map given by a periodic map takes its values. -/
theorem dualDescend_apply {Z : Type*} {G : ℝ × ℂ → Z}
    (hG : ∀ t w, G (t + 2 * Real.pi, w) = G (t, w)) (p : ℝ × ℂ) : T.dualDescend G (T 0 p) = G p := by
  obtain ⟨t, w⟩ := p
  have h : T 0 (invFun (T 0) (T 0 (t, w))) = T 0 (t, w) := invFun_eq ⟨_, rfl⟩
  obtain ⟨s, w', hq⟩ : ∃ s w', invFun (T 0) (T 0 (t, w)) = (s, w') := ⟨_, _, rfl⟩
  rw [hq] at h
  obtain ⟨-, rfl, k, hk⟩ := T.injective h
  rw [dualDescend, hq, show s = t + k * (2 * Real.pi) by linarith]
  exact Periodic.int_mul (f := fun r => G (r, w')) (fun r => hG r w') k t

/-- Near a point of the tube the map given by a periodic map is the map read in a local
inverse. -/
theorem dualDescend_eventuallyEq [IsManifold (𝓡 3) ∞ M] {Z : Type*} {G : ℝ × ℂ → Z}
    (hG : ∀ t w, G (t + 2 * Real.pi, w) = G (t, w)) (p : ℝ × ℂ) :
    T.dualDescend G =ᶠ[𝓝 (T 0 p)] G ∘ (T.isLocalDiffeomorphAt_self 0 p).localInverse := by
  filter_upwards [(T.isLocalDiffeomorphAt_self 0 p).localInverse_eventuallyEq_right] with y hy
  rw [comp_apply, ← T.dualDescend_apply hG]
  exact congrArg (T.dualDescend G) (Eq.symm hy)

/-- The map given by a smooth periodic map is smooth. -/
theorem contMDiffAt_dualDescend [IsManifold (𝓡 3) ∞ M] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Z : Type*}
    [TopologicalSpace Z] [ChartedSpace H Z] {G : ℝ × ℂ → Z}
    (hG : ∀ t w, G (t + 2 * Real.pi, w) = G (t, w)) {p : ℝ × ℂ}
    (hp : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ G p) : ContMDiffAt (𝓡 3) I ∞ (T.dualDescend G) (T 0 p) := by
  set h := T.isLocalDiffeomorphAt_self 0 p
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (T.dualDescend_eventuallyEq hG p)
  refine ContMDiffAt.comp (T 0 p) ?_ h.localInverse_contMDiffAt
  rwa [h.localInverse_left_inv h.localInverse_mem_target]

/-- The dualTurn read in the tube. -/
def dualTurnMap (p : ℝ × ℂ) : M := T 0 (dualPolarMap (dualTurn (p.1, Complex.log p.2)))

/-- The dualTurn read in the tube has period `2π`. -/
theorem dualTurnMap_add_two_pi (t : ℝ) (w : ℂ) :
    T.dualTurnMap (t + 2 * Real.pi, w) = T.dualTurnMap (t, w) := by
  have he : Complex.exp ⟨(Complex.log w).re, -(t + 2 * Real.pi)⟩ =
      Complex.exp ⟨(Complex.log w).re, -t⟩ :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, Complex.ext (by simp) (by simp; ring)⟩
  simp only [dualTurnMap, dualTurn_apply, dualPolarMap, he]
  rw [← T.periodic 0 ((Complex.log w).im - (t + 2 * Real.pi))]
  ring_nf

/-- The dualTurn read in the tube in polar coordinates. -/
theorem dualTurnMap_dualPolarMap (q : ℝ × ℂ) : T.dualTurnMap (dualPolarMap q) = T 0 (dualPolarMap (dualTurn q)) := by
  obtain ⟨t, z⟩ := q
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (Complex.exp_log (Complex.exp_ne_zero z))
  have hre : (Complex.log (Complex.exp z)).re = z.re := by rw [hk]; simp
  have him : (Complex.log (Complex.exp z)).im = z.im + k * (2 * Real.pi) := by rw [hk]; simp
  simp only [dualTurnMap, dualTurn_apply, dualPolarMap, hre, him]
  rw [← T.apply_add_two_pi_int (z.im - t) k]
  ring_nf

/-- Near a point off the core the dualTurn read in the tube is smooth, and it preserves the
orientations that the tube preserves. -/
theorem contMDiffAt_dualTurnMap_and_preservesAt [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o) {p : ℝ × ℂ}
    (hp : p.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T.dualTurnMap p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o T.dualTurnMap p := by
  set oM := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  obtain ⟨q, rfl⟩ : ∃ q, dualPolarMap q = p := ⟨_, dualPolarMap_log hp⟩
  have hd : Function.Bijective (fderiv ℝ dualPolarMap q) := by
    have hne : LinearMap.det (fderiv ℝ dualPolarMap q : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) ≠ 0 :=
      (det_fderiv_dualPolarMap_pos q).ne'
    have he := (LinearMap.equivOfDetNeZero _ hne).bijective
    rwa [show ⇑(LinearMap.equivOfDetNeZero _ hne) = fderiv ℝ dualPolarMap q from
      congrArg DFunLike.coe (LinearEquiv.coe_ofIsUnitDet _)] at he
  have hpol : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ dualPolarMap q :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun _ => contDiff_dualPolarMap.contMDiff.contMDiffAt)
      (by rw [mfderiv_eq_fderiv]; exact hd)
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T.dualTurnMap ∘ dualPolarMap) q := by
    rw [show T.dualTurnMap ∘ dualPolarMap = T 0 ∘ dualPolarMap ∘ dualTurn from funext T.dualTurnMap_dualPolarMap]
    exact ((T.contMDiff_self 0).comp ((contDiff_dualPolarMap.comp
      (dualTurn : ℝ × ℂ →L[ℝ] ℝ × ℂ).contDiff).contMDiff)).contMDiffAt
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T.dualTurnMap (dualPolarMap q) :=
    hpol.contMDiffAt_comp_iff.1 hsm
  refine ⟨hs, ?_⟩
  have hP : oM.PreservesAt oM dualPolarMap q :=
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_dualPolarMap_pos q)
  refine Manifold.Orientation.PreservesAt.of_comp_right hP ?_ (hs.mdifferentiableAt (by simp))
    (contDiff_dualPolarMap.contMDiff.mdifferentiableAt (by simp))
  rw [show T.dualTurnMap ∘ dualPolarMap = T 0 ∘ dualPolarMap ∘ dualTurn from funext T.dualTurnMap_dualPolarMap]
  refine Manifold.Orientation.PreservesAt.comp (hT 0 _) ?_
    ((T.contMDiff_self 0).mdifferentiableAt (by simp))
    ((contDiff_dualPolarMap.comp (dualTurn : ℝ × ℂ →L[ℝ] ℝ × ℂ).contDiff).contMDiff.mdifferentiableAt
      (by simp))
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [fderiv_comp q (contDiff_dualPolarMap.differentiable (by simp) _)
    dualTurn.differentiableAt, dualTurn.fderiv, ContinuousLinearMap.det]
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos (det_fderiv_dualPolarMap_pos _) (by
    have := det_dualTurn
    rw [ContinuousLinearMap.det] at this
    rw [this]
    exact one_pos)

end Knot.Tube

end
