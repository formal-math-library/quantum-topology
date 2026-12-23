/-
An explicit tube around a closed braid, with its meridian discs in the half-planes of the axis.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraidTube.Core
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.DiscCircle
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# A tube around a closed braid

The strands of a closed braid turn counterclockwise around the vertical axis, so they are
transverse to the half-planes that start at the axis.  The round discs of a small radius `δ`
around the points of the closed braid, in these half-planes, therefore form a tube of the closed
braid: the point `(t, z)` of the unit torus around the component `c` is the point of the
half-plane through `L c t` that lies `δ im z` further from the axis and `δ re z` higher than
`L c t`.  The direction of the strand, the vertical direction and the direction away from the
axis form a positive frame, so this tube preserves orientation.

* `Braid.ClosedBraid.pageDisc`: the disc bundle map `(t, z) ↦ γ t + (re z) e₃ + (im z) u`, where
  `u` is the horizontal unit vector at the angle `d t`.
* `Braid.ClosedBraid.det_fderiv_pageDisc`: the determinant of its differential along the curve.
* `Knot.Tube.preservesAt_comp_univBall`: orientation of a thin tube in `ℝ³`.
* `Braid.IsClosedBraidFrom.exists_tube`: the tube around a closed braid.
-/

open scoped Manifold ContDiff
open Module

namespace Braid

namespace ClosedBraid

/-- Cylindrical coordinates are additive in the radius and the height. -/
theorem cyl_add (p q : ℝ × ℝ) (θ : ℝ) : cyl (p + q) θ = cyl p θ + cyl q θ := by
  ext i
  fin_cases i <;> simp [cyl, add_mul]

/-- The disc bundle map of a curve `γ` that turns around the vertical axis at the angular speed
`d`: the point `(t, z)` goes to the point of the half-plane at the angle `d t` that lies `im z`
further from the axis and `re z` higher than `γ t`. -/
noncomputable def pageDisc (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (d : ℝ) (p : ℝ × ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  γ p.1 + cyl (p.2.im, p.2.re) (d * p.1)

/-- The disc bundle map restricts to the curve on the zero section. -/
theorem pageDisc_zero (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (d t : ℝ) :
    pageDisc γ d (t, 0) = γ t := by
  have h : cyl ((0 : ℂ).im, (0 : ℂ).re) (d * t) = 0 := by
    ext i
    fin_cases i <;> simp [cyl]
  simp only [pageDisc, h, add_zero]

/-- The disc bundle map of a smooth curve is smooth. -/
theorem contDiff_pageDisc {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (d : ℝ) :
    ContDiff ℝ ∞ (pageDisc γ d) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  exact (hγ.comp contDiff_fst).add (contDiff_cyl (him.prodMk hre) (contDiff_const.mul contDiff_fst))

/-- The disc bundle map of a `2π`-periodic curve at an integer angular speed is `2π`-periodic in
the first variable. -/
theorem pageDisc_add_two_pi {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hper : Function.Periodic γ (2 * Real.pi)) (N : ℕ) (t : ℝ) (z : ℂ) :
    pageDisc γ N (t + 2 * Real.pi, z) = pageDisc γ N (t, z) := by
  have h : (N : ℝ) * (t + 2 * Real.pi) = N * t + ((N : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  simp only [pageDisc, hper t, h, cyl_add_int_mul_two_pi]

/-- The differential of the disc bundle map at a point `(t, 0)` of the zero section sends
`(α, ζ)` to `α γ' t + (re ζ) e₃ + (im ζ) u`, where `u` is the horizontal unit vector at the angle
`d t`. -/
theorem hasFDerivAt_pageDisc_zero {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (d t : ℝ) :
    HasFDerivAt (pageDisc γ d)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv γ t) +
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (cyl (0, 1) 0) +
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (cyl (1, 0) (d * t)))
      (t, 0) := by
  have hfun : pageDisc γ d = fun p : ℝ × ℂ =>
      γ p.1 + p.2.re • cyl (0, 1) 0 + p.2.im • cyl (1, 0) (d * p.1) := by
    funext p
    ext i
    fin_cases i <;> simp [pageDisc, cyl]
  rw [hfun]
  have hγt : HasFDerivAt γ (fderiv ℝ γ t) (((t, 0) : ℝ × ℂ).1) :=
    (hγ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (γ ∘ Prod.fst) ((fderiv ℝ γ t).comp (ContinuousLinearMap.fst ℝ ℝ ℂ))
      ((t, 0) : ℝ × ℂ) :=
    hγt.comp ((t, 0) : ℝ × ℂ) (hasFDerivAt_fst (𝕜 := ℝ) (p := ((t, 0) : ℝ × ℂ)))
  have hre : HasFDerivAt (fun p : ℝ × ℂ => p.2.re)
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    Complex.reCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) (hasFDerivAt_snd (p := ((t, 0) : ℝ × ℂ)))
  have him : HasFDerivAt (fun p : ℝ × ℂ => p.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
    Complex.imCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) (hasFDerivAt_snd (p := ((t, 0) : ℝ × ℂ)))
  have h2 : HasFDerivAt (fun p : ℝ × ℂ => p.2.re • cyl (0, 1) 0)
      ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (cyl (0, 1) 0)) (t, 0) :=
    hre.smul_const _
  have hN : DifferentiableAt ℝ (fun p : ℝ × ℂ => cyl (1, 0) (d * p.1)) (t, 0) :=
    ((contDiff_cyl (f := fun _ : ℝ × ℂ => ((1 : ℝ), (0 : ℝ))) contDiff_const
      (contDiff_const.mul contDiff_fst)).differentiable (by simp)).differentiableAt
  have h3 := him.smul hN.hasFDerivAt
  have h4 := (h1.add h2).add h3
  refine h4.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  simp [fderiv_eq_smul_deriv]

/-- The determinant of the images of the basis `(1, 0)`, `(0, 1)`, `(0, i)` under the
differential of the disc bundle map at a point of the zero section: the angular component of the
velocity of the curve, measured in the half-plane at the angle `d t`. -/
theorem det_fderiv_pageDisc {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (d t : ℝ) :
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
      fderiv ℝ (pageDisc γ d) (t, 0) (Manifold3.realComplexBasis i)) =
      Real.cos (d * t) * deriv γ t 1 - Real.sin (d * t) * deriv γ t 0 := by
  rw [(hasFDerivAt_pageDisc_zero hγ d t).fderiv, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, cyl]
  ring

/-- If the curve turns counterclockwise around the axis, as seen from the half-plane at the
angle `d t`, the differential of the disc bundle map at the point `(t, 0)` of the zero section
is invertible. -/
theorem exists_equiv_fderiv_pageDisc {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    {d t : ℝ} (h : 0 < Real.cos (d * t) * deriv γ t 1 - Real.sin (d * t) * deriv γ t 0) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (pageDisc γ d) (t, 0) := by
  have hdet : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
      (fderiv ℝ (pageDisc γ d) (t, 0) : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
        (Manifold3.realComplexBasis i)) ≠ 0 := by
    have := det_fderiv_pageDisc hγ d t
    exact (this ▸ h).ne'
  exact ⟨(Manifold.linearEquivOfDetNeZero Manifold3.realComplexBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis _ hdet).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun p => Manifold.linearEquivOfDetNeZero_apply _ _ _ hdet p⟩

end ClosedBraid

end Braid

namespace Knot

namespace Tube

/-- Reparametrizing the discs of a disc bundle map `Φ : ℝ × ℂ → ℝ³` by `ℂ` does not change its
orientation along the zero section: if the images of the basis `(1, 0)`, `(0, 1)`, `(0, i)` under
the differential of `Φ` at `(t, 0)` form a positive basis of `ℝ³`, then the reparametrized map
preserves orientation at `(t, 0)`. -/
theorem preservesAt_comp_univBall {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (t, 0)) {ε : ℝ} (hε : 0 < ε)
    (h : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
      fderiv ℝ Φ (t, 0) (Manifold3.realComplexBasis i)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.euclidean 3)
      (fun p : ℝ × ℂ => Φ (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2)) (t, 0) := by
  have hG : HasFDerivAt (fun p : ℝ × ℂ => (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((ε • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, 0) :=
    hasFDerivAt_fst.prodMk
      (HasFDerivAt.comp (t, (0 : ℂ)) (hasFDerivAt_univBall_zero hε) hasFDerivAt_snd)
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (t, 0))
      (((t, (0 : ℂ)) : ℝ × ℂ).1,
        OpenPartialHomeomorph.univBall (0 : ℂ) ε ((t, (0 : ℂ)) : ℝ × ℂ).2) := by
    simp only [OpenPartialHomeomorph.univBall_apply_zero]
    exact hΦ.hasFDerivAt
  have hc : fderiv ℝ (fun p : ℝ × ℂ => Φ (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2))
      (t, 0) = (fderiv ℝ Φ (t, 0)).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((ε • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :=
    (hΦd.comp (t, 0) hG).fderiv
  have e0 : ∀ i, fderiv ℝ (fun p : ℝ × ℂ => Φ (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2))
      (t, 0) (Manifold3.realComplexBasis i) =
      (![1, ε, ε] i) • fderiv ℝ Φ (t, 0) (Manifold3.realComplexBasis i) := by
    intro i
    rw [hc, ContinuousLinearMap.comp_apply, ← map_smul]
    congr 1
    fin_cases i
    · simp [Manifold3.realComplexBasis_zero]
    · simp [Manifold3.realComplexBasis_one]
    · simp [Manifold3.realComplexBasis_two]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex finrank_euclideanSpace_fin Manifold3.realComplexBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Manifold3.stdOrientationRealComplex_eq ?_ ?_
  · exact (Module.Basis.orientation_reindex _ _).symm
  · have e : (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
        (fun p : ℝ × ℂ => Φ (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2)) (t, 0)
        (Manifold3.realComplexBasis i)) =
        fun i => (![1, ε, ε] i) • fderiv ℝ Φ (t, 0) (Manifold3.realComplexBasis i) := by
      funext i
      rw [mfderiv_eq_fderiv]
      exact e0 i
    have key : (0 : ℝ) < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
        (![1, ε, ε] i) • fderiv ℝ Φ (t, 0) (Manifold3.realComplexBasis i) := by
      rw [AlternatingMap.map_smul_univ]
      simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul, smul_eq_mul]
      positivity
    exact e ▸ key

/-- A tube of a link of `ℝ³` each of whose parametrizations preserves orientation at one point
gives, under the inverse stereographic projection, a tube of the link in the 3-sphere that
preserves orientation. -/
private theorem preservesOrientation_toSphere_of_preservesAt {n : ℕ}
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube k)
    (h : ∀ i, ∃ x, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.euclidean 3)
        (T i) x) :
    T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine (preservesOrientation_iff_forall_exists _ _).2 fun i => ?_
  obtain ⟨x, hx⟩ := h i
  exact ⟨x, Manifold.Orientation.PreservesAt.comp (g := stereoInv) (f := T i)
    (preserves_stereoInv _) hx ((contMDiff_stereoInv _).mdifferentiableAt (by simp))
    (((T.contMDiff_self i) x).mdifferentiableAt (by simp))⟩

end Tube

end Knot

namespace Braid

open ClosedBraid

/-- **A tube around a closed braid.**  The closed braid `L` of a word `w` has a tube whose
discs lie in the half-planes that start at the axis and are round there: for some radius `δ`,
the point `(t, z)` of the unit torus of the component `c` is the point of the half-plane
through `L c t` that lies `δ im z` further from the axis and `δ re z` higher than `L c t`.
Seen in the 3-sphere, this tube preserves orientation. -/
theorem IsClosedBraidFrom.exists_tube {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraidFrom w f L) :
    ∃ (T : Knot.Tube L) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 8 ∧
      T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ (c : Fin m) (t : ℝ) (z : ℂ), ‖z‖ = 1 →
        T c (t, z) = cyl (strandPos w (f c) (Function.minimalPeriod (strandPerm w) (f c) * t) +
          (δ * z.im, δ * z.re)) (Function.minimalPeriod (strandPerm w) (f c) * t) := by
  set N : Fin m → ℕ := fun c => Function.minimalPeriod (strandPerm w) (f c) with hN
  set Φ : Fin m → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun c => pageDisc (L c) (N c) with hΦdef
  have hΦ : ∀ c, ContDiff ℝ ∞ (Φ c) := fun c => contDiff_pageDisc (L.contDiff c) _
  have hper : ∀ c t z, Φ c (t + 2 * Real.pi, z) = Φ c (t, z) := fun c =>
    pageDisc_add_two_pi (L.periodic c) (N c)
  have hcore : ∀ c t, Φ c (t, 0) = L c t := fun c t => pageDisc_zero (L c) _ t
  -- the strands turn counterclockwise
  have hang : ∀ c t, 0 < Real.cos (N c * t) * deriv (L c) t 1 -
      Real.sin (N c * t) * deriv (L c) t 0 := by
    intro c t
    have h1 := IsClosedBraid.angular_velocity_pos ⟨f, hL⟩ c t
    have hr := one_le_strandPos_fst w (f c) (N c * t)
    have h0 : L c t 0 = (strandPos w (f c) (N c * t)).1 * Real.cos (N c * t) := by
      rw [hL.2 c t, cyl_apply_zero]
    have h0' : L c t 1 = (strandPos w (f c) (N c * t)).1 * Real.sin (N c * t) := by
      rw [hL.2 c t, cyl_apply_one]
    rw [h0, h0'] at h1
    have h2 : (strandPos w (f c) (N c * t)).1 * (Real.cos (N c * t) * deriv (L c) t 1 -
        Real.sin (N c * t) * deriv (L c) t 0) =
        (strandPos w (f c) (N c * t)).1 * Real.cos (N c * t) * deriv (L c) t 1 -
          (strandPos w (f c) (N c * t)).1 * Real.sin (N c * t) * deriv (L c) t 0 := by ring
    rw [← h2] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 (by linarith)
  have hinv0 : ∀ c t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ c) (t, 0) := fun c t =>
    exists_equiv_fderiv_pageDisc (L.contDiff c) (hang c t)
  obtain ⟨ε, hε, hεδ, T, hT⟩ := Knot.Tube.exists_eq_comp_univBall L Φ hΦ hper hcore hinv0
    (δ := 1 / 8 * √2) (by positivity)
  have h2 : (0 : ℝ) < √2 := by positivity
  have hεeq : ε = ε / √2 * √2 := by field_simp
  refine ⟨T, ε / √2, by positivity, ?_, ?_, fun c t z hz => ?_⟩
  · rw [div_le_iff₀ h2]
    exact hεδ
  · refine Knot.Tube.preservesOrientation_toSphere_of_preservesAt T fun c => ⟨(0, 0), ?_⟩
    have hTc : (T c : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) =
        fun p => Φ c (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2) := funext (hT c)
    rw [hTc]
    refine Knot.Tube.preservesAt_comp_univBall
      (((hΦ c).differentiable (by simp)).differentiableAt) hε ?_
    rw [det_fderiv_pageDisc (L.contDiff c)]
    exact hang c 0
  · rw [hT, hεeq, Knot.univBall_zero_apply_of_norm_eq_one (by positivity) hz, cyl_add,
      ← hL.2 c t]
    simp [Φ, pageDisc, N]

end Braid
