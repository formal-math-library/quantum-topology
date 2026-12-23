import Canon.Bridge.Proofs.Manifold3.TorusBundle.Pieces
import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ExteriorOrientation
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelSteps

/-!
# The tubes of the rings of the necklace, in space

By stereographic projection the planar tubes of the lifted ellipses become tubes in space. Read
with conjugate discs they are positively oriented, and their planar longitudes do not link them:
the ellipse shrinks to a point after it has left its plane.

## Main definitions

* `Canon.TorusNecklace.ringSpace`: the tube of a ring with discs scaled by a radius.

## Main results

* `Canon.TorusNecklace.spherePoint_liftTube_ne_northPole`: the rings avoid the pole;
* `Canon.TorusNecklace.isLocalDiffeomorph_ringSpace`,
  `Canon.TorusNecklace.isOrientedTube_ringSpace`: the tubes are smooth and oriented;
* `Canon.TorusNecklace.linkingNumber_ringSpace`: the longitudes do not link the cores.
-/

noncomputable section

open Set Metric Complex Function Topology Filter
open scoped ComplexConjugate Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.TorusNecklace

open SeifertHandle (liftTube ringIndex ringAlpha)

private abbrev V3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Meridian circles over the whole open disc -/

/-- The coordinates over the open disc of the points which are not the pole. -/
private def spaceCoordDomain : Set V3 :=
  {v | ‖(solidTorusCoord v).2‖ < 1 ∧
    exteriorPoint (solidTorusCoord v).1 (solidTorusCoord v).2 ≠ SphereThree.northPole}

/-- The point in space of coordinates: the angle of the meridian and the point of the disc. -/
private def spaceChart (v : V3) : V3 :=
  ofSphereThree (exteriorPoint (solidTorusCoord v).1 (solidTorusCoord v).2)

private theorem continuous_solidTorusCoord : Continuous solidTorusCoord :=
  TubeGluing.isLocalDiffeomorph_solidTorusCoord.contMDiff.continuous

private theorem isOpen_spaceCoordDomain : IsOpen spaceCoordDomain :=
  (isOpen_lt (continuous_solidTorusCoord.snd.norm) continuous_const).inter
    (isOpen_ne.preimage (continuous_exteriorPoint.comp continuous_solidTorusCoord))

private theorem spaceChart_eq {v : V3} (hv : v ∈ spaceCoordDomain) :
    spaceChart v = exteriorChart (solidTorusCoord v) := by
  have h : ‖(solidTorusCoord v).2‖ ≤ 1 := hv.1.le
  ext i
  fin_cases i <;>
    simp [spaceChart, ofSphereThree, exteriorPoint, SphereThree.ofCoords, SphereThree.mk',
      exteriorChart, max_eq_left h, div_eq_inv_mul]

private theorem contDiffAt_spaceChart {v : V3} (hv : v ∈ spaceCoordDomain) :
    ContDiffAt ℝ ∞ spaceChart v := by
  have hne : 1 - fibreHeight (solidTorusCoord v).2 * Real.cos (v 0) ≠ 0 := fun h => by
    refine hv.2 ((SphereThree.eq_northPole_iff _).2 ?_)
    have h' : ‖(⟨v 1, v 2⟩ : ℂ)‖ ≤ 1 := hv.1.le
    simp [exteriorPoint, SphereThree.ofCoords, SphereThree.mk', max_eq_left h', solidTorusCoord,
      Complex.exp_ofReal_mul_I_re] at h ⊢
    linarith
  have hx : ContDiffAt ℝ ∞ (fun w : V3 => (solidTorusCoord w).2) v :=
    (equivRealProdCLM.symm.contDiff.comp (f := fun w : V3 => (w 1, w 2)) (by fun_prop)).contDiffAt
  have hh : ContDiffAt ℝ ∞ (fun w : V3 => fibreHeight (solidTorusCoord w).2) v :=
    (contDiffAt_const.sub (hx.norm_sq ℝ)).sqrt
      (by have := hv.1; nlinarith [norm_nonneg (solidTorusCoord v).2])
  have e : ContDiffAt ℝ ∞ (fun w : V3 =>
      (1 - fibreHeight (solidTorusCoord w).2 * Real.cos (w 0))⁻¹ •
        !₂[w 1, w 2, -(fibreHeight (solidTorusCoord w).2 * Real.sin (w 0))]) v := by
    refine ((contDiffAt_const.sub (hh.mul (by fun_prop))).inv hne).smul
      (contDiffAt_piLp' 2 fun i => ?_)
    fin_cases i <;> simp
    · fun_prop
    · fun_prop
    · exact (hh.mul (by fun_prop)).neg
  refine e.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_spaceCoordDomain.mem_nhds hv] with w hw
  rw [spaceChart_eq hw]
  simp [exteriorChart, solidTorusCoord, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The two complex coordinates of the point of the sphere. -/
private def sphereCoords (y : V3) : ℂ × ℂ :=
  (SphereThree.firstCoord (toSphereThree y), SphereThree.secondCoord (toSphereThree y))

private theorem contDiff_sphereCoords : ContDiff ℝ ∞ sphereCoords := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : ContDiff ℝ ∞ fun y : V3 => (toSphereThree y : EuclideanSpace ℝ (Fin 4)) :=
    (contMDiff_coe_sphere.comp contMDiff_toSphereThree).contDiff
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ fun y : V3 => (toSphereThree y).1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h
  exact (equivRealProdCLM.symm.contDiff.comp
    (f := fun y : V3 => ((toSphereThree y).1 0, (toSphereThree y).1 1))
      ((hp 0).prodMk (hp 1))).prodMk
    (equivRealProdCLM.symm.contDiff.comp
      (f := fun y : V3 => ((toSphereThree y).1 2, (toSphereThree y).1 3)) ((hp 2).prodMk (hp 3)))

private theorem bijective_fderiv_spaceChart {v : V3} (hv : v ∈ spaceCoordDomain) :
    Bijective (fderiv ℝ spaceChart v) := by
  have hd : DifferentiableAt ℝ spaceChart v :=
    (contDiffAt_spaceChart hv).differentiableAt (by simp)
  have hcomp := (contDiff_sphereCoords.differentiable (by simp) _).hasFDerivAt.comp v hd.hasFDerivAt
  have hi : Injective (fderiv ℝ spaceChart v) := (injective_iff_map_eq_zero _).2 fun a ha => by
    have hline : HasDerivAt (fun t : ℝ => v + t • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add v
    have h0 : HasDerivAt (fun t : ℝ => sphereCoords (spaceChart (v + t • a))) 0 0 :=
      (hcomp.comp_hasDerivAt_of_eq 0 hline (by simp)).congr_deriv (by simp [ha])
    have hev : ∀ᶠ t : ℝ in 𝓝 0, v + t • a ∈ spaceCoordDomain :=
      hline.continuousAt.preimage_mem_nhds (isOpen_spaceCoordDomain.mem_nhds (by simpa using hv))
    have hval : ∀ w ∈ spaceCoordDomain, sphereCoords (spaceChart w) = ((solidTorusCoord w).2,
        (fibreHeight (solidTorusCoord w).2 : ℂ) * (I * (solidTorusCoord w).1)) := fun w hw => by
      simp only [sphereCoords, spaceChart, toSphereThree_ofSphereThree hw.2,
        firstCoord_exteriorPoint hw.1.le, secondCoord_exteriorPoint hw.1.le]
    have h1 : HasDerivAt (fun t : ℝ => (⟨v 1, v 2⟩ : ℂ) + t • (⟨a 1, a 2⟩ : ℂ)) 0 0 := by
      refine ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 h0)
        |>.congr_of_eventuallyEq
        ?_ |>.congr_deriv (map_zero _)
      filter_upwards [hev] with t ht
      show _ = (sphereCoords (spaceChart (v + t • a))).1
      rw [hval _ ht]
      apply Complex.ext <;> simp [solidTorusCoord]
    have ha12 : (⟨a 1, a 2⟩ : ℂ) = 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const (⟨a 1, a 2⟩ : ℂ)).const_add
        (⟨v 1, v 2⟩ : ℂ)).congr_deriv
        (one_smul ℝ _)).unique h1
    obtain ⟨a1, a2⟩ : a 1 = 0 ∧ a 2 = 0 := Complex.ext_iff.1 ha12
    have h2 : HasDerivAt (fun t : ℝ => (fibreHeight ⟨v 1, v 2⟩ : ℂ) *
        (I * cexp (((v 0 + t * a 0 : ℝ) : ℂ) * I))) 0 0 := by
      refine ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 h0)
        |>.congr_of_eventuallyEq
        ?_ |>.congr_deriv (map_zero _)
      filter_upwards [hev] with t ht
      show _ = (sphereCoords (spaceChart (v + t • a))).2
      rw [hval _ ht]
      simp [solidTorusCoord, a1, a2, Circle.coe_exp, add_mul, Complex.exp_add]
    have h2' := ((((((hasDerivAt_id (0 : ℝ)).mul_const (a 0)).const_add (v 0)).ofReal_comp.mul_const
      I).cexp).const_mul I |>.const_mul (fibreHeight ⟨v 1, v 2⟩ : ℂ)).unique h2
    have hh : fibreHeight ⟨v 1, v 2⟩ ≠ 0 := (fibreHeight_pos hv.1).ne'
    simp [hh, I_ne_zero] at h2'
    ext i
    fin_cases i
    exacts [h2', a1, a2]
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

private theorem isLocalDiffeomorphAt_spaceChart {v : V3} (hv : v ∈ spaceCoordDomain) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ spaceChart v :=
  isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_spaceCoordDomain
    (contMDiffOn_iff_contDiffOn.2 fun w hw => (contDiffAt_spaceChart hw).contDiffWithinAt) hv
    (by rw [mfderiv_eq_fderiv]; exact bijective_fderiv_spaceChart hv)

/-! ### The rings in space -/

theorem shrinkPlane_of_le {u : ℂ} (hu : ‖u‖ ≤ 3) : shrinkPlane u = u / 4 := by
  rw [shrinkPlane, min_eq_left (one_div_le_one_div_of_le (by positivity) (by linarith))]
  push_cast
  ring

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem norm_liftTube_fst_le (k : ℤ) {q : Circle × ℂ} (hq : ‖q.2‖ ≤ 1) :
    ‖(liftTube m k q).1‖ ≤ 3 := by
  have := SeifertHandle.norm_tube_fst_le (ringIndex k) q
  show ‖(SeifertHandle.tube (ringIndex k) q).1‖ ≤ 3
  linarith

/-- The planar tubes of the rings avoid the pole, and so do all enlarged rings off their
planes. -/
theorem spherePoint_liftTube_ne_northPole (k : ℤ) (q : Circle × ℂ)
    (hq : q.2.im ≠ 0 ∨ ‖q.2‖ ≤ 1 / 40) :
    spherePoint (liftTube m k q) ≠ SphereThree.northPole := fun h => by
  have h0 : spherePoint (0, 1) = SphereThree.northPole := by
    rw [SphereThree.eq_northPole_iff]
    simp [spherePoint, shrinkPlane, exteriorPoint, SphereThree.ofCoords, SphereThree.mk',
      fibreHeight]
  have e := congrArg planePoint (h.trans h0.symm)
  rw [planePoint_spherePoint, planePoint_spherePoint] at e
  obtain ⟨e1, e2⟩ : (SeifertHandle.tube (ringIndex k) q).1 = 0 ∧
      Circle.exp ((π * k + ringAlpha k q) / m) = 1 := ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hre : (1 + q.2.re) * (q.1 : ℂ).re = 0 ∧ q.2.im = 0 := by
    have := Complex.ext_iff.1 e1
    by_cases hk : Even k
    · simpa [ringIndex, hk, SeifertHandle.tube, SeifertHandle.firstTube] using this
    · simpa [ringIndex, hk, SeifertHandle.tube, SeifertHandle.firstTube, SeifertHandle.exchange,
        and_comm] using this
  obtain ⟨r1, r2⟩ := abs_le.1 ((abs_re_le_norm q.2).trans (hq.resolve_left (not_not.2 hre.2)))
  have hz : (q.1 : ℂ).re = 0 := (mul_eq_zero.1 hre.1).resolve_left (by linarith)
  have hz2 : (q.1 : ℂ).im * (q.1 : ℂ).im = 1 := by
    have := sq_re_add_sq_im q.1
    rw [hz] at this
    linarith
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.1 e2
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  obtain ⟨δ, hδ, hα⟩ : ∃ δ : ℝ, (39 / 40 ≤ δ ∧ δ ≤ 41 / 40 ∨ -41 / 40 ≤ δ ∧ δ ≤ -39 / 40) ∧
      ringAlpha k q = 3 * π / 4 * δ := by
    rcases mul_self_eq_one_iff.1 hz2 with hi | hi <;> by_cases hk : Even k <;>
      simp only [ringAlpha, hk, if_true, if_false, hi]
    · exact ⟨1 + q.2.re, Or.inl ⟨by linarith, by linarith⟩, by ring⟩
    · exact ⟨-(1 + q.2.re), Or.inr ⟨by linarith, by linarith⟩, by ring⟩
    · exact ⟨-(1 + q.2.re), Or.inr ⟨by linarith, by linarith⟩, by ring⟩
    · exact ⟨1 + q.2.re, Or.inl ⟨by linarith, by linarith⟩, by ring⟩
  rw [hα] at hj
  field_simp at hj
  have hN : 3 / 4 * δ = ((2 * j * m - k : ℤ) : ℝ) := by
    push_cast
    linear_combination hj / 4
  rcases hδ with ⟨a, b⟩ | ⟨a, b⟩
  · have h1 : ((0 : ℤ) : ℝ) < ((2 * j * m - k : ℤ) : ℝ) := by rw [← hN]; push_cast; linarith
    have h2 : ((2 * j * m - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by rw [← hN]; push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    omega
  · have h1 : ((-1 : ℤ) : ℝ) < ((2 * j * m - k : ℤ) : ℝ) := by rw [← hN]; push_cast; linarith
    have h2 : ((2 * j * m - k : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by rw [← hN]; push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    omega

/-- The point in space of a point of the planar tube of a ring. -/
def ringPoint (m : ℕ) (k : ℤ) (q : Circle × ℂ) : V3 :=
  ofSphereThree (spherePoint (liftTube m k q))

/-- The tube of a ring in space: the unit disc scaled by `r`, the plane squeezed into twice it. -/
def ringSpace (m : ℕ) (k : ℤ) (r : ℝ) (q : Circle × ℂ) : V3 :=
  ringPoint m k (q.1, (r : ℂ) * discSqueeze 2 q.2)

theorem toSphereThree_ringPoint (k : ℤ) {q : Circle × ℂ} (hq : q.2.im ≠ 0 ∨ ‖q.2‖ ≤ 1 / 40) :
    toSphereThree (ringPoint m k q) = spherePoint (liftTube m k q) :=
  toSphereThree_ofSphereThree (spherePoint_liftTube_ne_northPole k q hq)

theorem norm_radius_discSqueeze_lt {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖(r : ℂ) * discSqueeze 2 w‖ < 2 * r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  nlinarith [norm_discSqueeze_lt two_pos w (ε := 2)]

theorem toSphereThree_ringSpace (k : ℤ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 80) (q : Circle × ℂ) :
    toSphereThree (ringSpace m k r q) =
      spherePoint (liftTube m k (q.1, (r : ℂ) * discSqueeze 2 q.2)) :=
  toSphereThree_ringPoint k (Or.inr ((norm_radius_discSqueeze_lt hr q.2).le.trans (by linarith)))

omit [NeZero m] in
/-- On the unit discs the tube is the planar tube with discs scaled. -/
theorem ringSpace_of_le (k : ℤ) (r : ℝ) {q : Circle × ℂ} (hq : ‖q.2‖ ≤ 1) :
    ringSpace m k r q = ringPoint m k (q.1, (r : ℂ) * q.2) := by
  rw [ringSpace, discSqueeze_eq_self two_pos (by simpa using hq)]

/-- The tubes of different rings are disjoint and each is embedded. -/
theorem ringSpace_eq_imp {k l : ℤ} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 80) {p q : Circle × ℂ}
    (e : ringSpace m k r p = ringSpace m l r q) : p = q ∧ (k : ZMod (2 * m)) = l := by
  have e' := congrArg (planePoint ∘ toSphereThree) e
  simp only [comp_apply, toSphereThree_ringSpace _ hr hr', planePoint_spherePoint] at e'
  obtain ⟨hpq, hkl⟩ := (SeifertHandle.liftTube_eq_iff m
    ((norm_radius_discSqueeze_lt hr p.2).le.trans (by linarith))
    ((norm_radius_discSqueeze_lt hr q.2).le.trans (by linarith))).1 e'
  exact ⟨Prod.ext (congrArg Prod.fst hpq :) (injective_discSqueeze two_pos
    (mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') (congrArg Prod.snd hpq :))), hkl⟩

/-- The enlarged ellipse in its plane, with the displacement off it. -/
private def polarTube (r : ℝ) (v : V3) : V3 :=
  !₂[(1 + r * v 1) * Real.sin (v 0), (1 + r * v 1) * Real.cos (v 0), r * v 2]

/-- The linear part of the passage to the coordinates of the ring. -/
private def ringLinear (m : ℕ) (k : ℤ) : V3 →L[ℝ] V3 :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (if Even k then
      ![(3 * π / 4 / m) • EuclideanSpace.proj 0, (1 / 4 : ℝ) • EuclideanSpace.proj 1,
        (-1 / 4 : ℝ) • EuclideanSpace.proj 2]
    else
      ![(-(3 * π / 4) / m) • EuclideanSpace.proj 0, (1 / 4 : ℝ) • EuclideanSpace.proj 2,
        (-1 / 4 : ℝ) • EuclideanSpace.proj 1]))

/-- The coordinates of the planar tube of a ring. -/
private def ringCoord (m : ℕ) (k : ℤ) (r : ℝ) (v : V3) : V3 :=
  !₂[π * k / m, 0, 0] + ringLinear m k (polarTube r v)

omit [NeZero m] in
private theorem det_ringLinear (k : ℤ) :
    LinearMap.det (ringLinear m k).toLinearMap = -(3 * π / 4 / m / 16) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  by_cases hk : Even k <;> simp [LinearMap.toMatrix_apply, ringLinear, hk] <;> ring

omit [NeZero m] in
private theorem contDiff_ringCoord (k : ℤ) (r : ℝ) : ContDiff ℝ ∞ (ringCoord m k r) := by
  refine contDiff_const.add ((ringLinear m k).contDiff.comp ?_)
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [polarTube] <;> fun_prop

private theorem hasFDerivAt_polarTube (r : ℝ) (v : V3) :
    ∃ A : V3 →L[ℝ] V3, HasFDerivAt (polarTube r) A v ∧ ∀ a : V3, A a =
      !₂[(1 + r * v 1) * Real.cos (v 0) * a 0 + r * Real.sin (v 0) * a 1,
        -((1 + r * v 1) * Real.sin (v 0)) * a 0 + r * Real.cos (v 0) * a 1, r * a 2] := by
  let p : Fin 3 → V3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : V3 => y i) (p i) v := fun i => (p i).hasFDerivAt
  let A : V3 →L[ℝ] V3 :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![((1 + r * v 1) * Real.cos (v 0)) • p 0 + (r * Real.sin (v 0)) • p 1,
          (-((1 + r * v 1) * Real.sin (v 0))) • p 0 + (r * Real.cos (v 0)) • p 1, r • p 2])
  refine ⟨A, ?_, fun a => by ext i; fin_cases i <;> simp [A, p]⟩
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp v (hasFDerivAt_pi.2 fun i => ?_)
  have hP : HasFDerivAt (fun y : V3 => 1 + r * y 1) (r • p 1) v := ((hp 1).const_mul r).const_add 1
  fin_cases i <;> simp
  · exact (hP.mul (hp 0).sin).congr_fderiv (by ext a; simp [p]; ring)
  · exact (hP.mul (hp 0).cos).congr_fderiv (by ext a; simp [p]; ring)
  · exact (hp 2).const_mul r

private theorem bijective_fderiv_ringCoord (k : ℤ) {r : ℝ} (hr : r ≠ 0) {v : V3}
    (hv : 0 < 1 + r * v 1) : Bijective (fderiv ℝ (ringCoord m k r) v) := by
  obtain ⟨A, hA, hAa⟩ := hasFDerivAt_polarTube r v
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hd : HasFDerivAt (ringCoord m k r) ((ringLinear m k).comp A) v :=
    ((ringLinear m k).hasFDerivAt.comp v hA).const_add _
  rw [hd.fderiv]
  have hT : Bijective (ringLinear m k) :=
    (LinearMap.equivOfDetNeZero (ringLinear m k).toLinearMap (by
      rw [det_ringLinear, neg_ne_zero]; positivity)).bijective
  have hi : Injective A := (injective_iff_map_eq_zero _).2 fun a ha => by
    rw [hAa] at ha
    have e0 := congrArg (fun y : V3 => y 0) ha
    have e1 := congrArg (fun y : V3 => y 1) ha
    have e2 := congrArg (fun y : V3 => y 2) ha
    simp at e0 e1 e2
    have hsc := Real.sin_sq_add_cos_sq (v 0)
    have a0 : (1 + r * v 1) * a 0 = 0 := by
      linear_combination Real.cos (v 0) * e0 - Real.sin (v 0) * e1 - (1 + r * v 1) * a 0 * hsc
    have a1 : r * a 1 = 0 := by
      linear_combination Real.sin (v 0) * e0 + Real.cos (v 0) * e1 - r * a 1 * hsc
    ext i
    fin_cases i
    exacts [(mul_eq_zero.1 a0).resolve_left hv.ne', (mul_eq_zero.1 a1).resolve_left hr,
      e2.resolve_left hr]
  exact hT.comp ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

private theorem ringPoint_eq_spaceChart (k : ℤ) {r : ℝ} {v : V3}
    (hv : ‖(r : ℂ) * (solidTorusCoord v).2‖ ≤ 1 / 40) :
    ringCoord m k r v ∈ spaceCoordDomain ∧
      ringPoint m k ((solidTorusCoord v).1, (r : ℂ) * (solidTorusCoord v).2) =
        spaceChart (ringCoord m k r v) := by
  set q : Circle × ℂ := ((solidTorusCoord v).1, (r : ℂ) * (solidTorusCoord v).2) with hq
  have hu : ‖(liftTube m k q).1‖ ≤ 3 := norm_liftTube_fst_le k (hv.trans (by norm_num))
  have e : solidTorusCoord (ringCoord m k r v) =
      ((liftTube m k q).2, conj (shrinkPlane (liftTube m k q).1)) := by
    rw [shrinkPlane_of_le hu, map_div₀, Complex.conj_ofNat]
    refine Prod.ext (congrArg Circle.exp ?_) (Complex.ext ?_ ?_) <;> by_cases hk : Even k <;>
      simp [hq, liftTube, ringIndex, ringAlpha, hk, SeifertHandle.tube, SeifertHandle.firstTube,
        SeifertHandle.exchange, ringCoord, ringLinear, polarTube, solidTorusCoord,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
      ring
  have hp : exteriorPoint (solidTorusCoord (ringCoord m k r v)).1
      (solidTorusCoord (ringCoord m k r v)).2 = spherePoint (liftTube m k q) := by
    rw [e]; rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [e, Complex.norm_conj]
    exact norm_shrinkPlane_lt _
  · rw [hp]
    exact spherePoint_liftTube_ne_northPole k q (Or.inr hv)
  · rw [spaceChart, hp]
    rfl

/-- The tube of a ring is a local diffeomorphism. -/
theorem isLocalDiffeomorph_ringSpace (k : ℤ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 100) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (ringSpace m k r) := fun q => by
  refine (isLocalDiffeomorph_squeezeTorus q).comp _ _
    (g := fun p : Circle × ℂ => ringPoint m k (p.1, (r : ℂ) * p.2)) ?_
  have hs : ‖(squeezeTorus q).2‖ < 2 := norm_squeezeTorus_snd_lt q
  generalize squeezeTorus q = p at hs
  obtain ⟨v, rfl⟩ : ∃ v : V3, solidTorusCoord v = p :=
    ⟨!₂[(p.1 : ℂ).arg, p.2.re, p.2.im], Prod.ext (by simp [solidTorusCoord])
      (by apply Complex.ext <;> simp [solidTorusCoord])⟩
  refine (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).of_comp_right ?_
  have hn : ∀ w : V3, ‖(solidTorusCoord w).2‖ < 2 → ‖(r : ℂ) * (solidTorusCoord w).2‖ ≤ 1 / 40 :=
    fun w hw => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg (solidTorusCoord w).2]
  have hpos : 0 < 1 + r * v 1 := by
    have h1 := abs_le.1 ((abs_re_le_norm (solidTorusCoord v).2).trans hs.le)
    simp [solidTorusCoord] at h1
    nlinarith
  refine (((isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    (contDiff_ringCoord (m := m) k r).contMDiff.contMDiffOn (mem_univ v) ?_).comp _ _
    (isLocalDiffeomorphAt_spaceChart (ringPoint_eq_spaceChart (m := m) k (hn v hs)).1)))
    |>.congr_of_eventuallyEq
    ?_
  · rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_ringCoord k hr.ne' hpos
  · filter_upwards [(isOpen_lt continuous_solidTorusCoord.snd.norm continuous_const).mem_nhds
      (show v ∈ {w : V3 | ‖(solidTorusCoord w).2‖ < 2} from hs)] with w hw
    exact (ringPoint_eq_spaceChart k (hn w hw)).2

/-- The reflection of the last coordinate. -/
private def flipLast : V3 →L[ℝ] V3 :=
  ContinuousLinearMap.id ℝ V3 - (2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3)).smulRight
    (EuclideanSpace.single 2 (1 : ℝ))

private theorem det_flipLast : LinearMap.det flipLast.toLinearMap = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, flipLast]
  norm_num

/-- With its discs conjugated the tube of a ring is positively oriented in the sphere. -/
theorem isOrientedTube_ringSpace (k : ℤ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 100) :
    IsOrientedTube (ManifoldOrientation.sphere 3)
      (coreCircle (toSphereThree ∘ ringSpace m k r ∘ discConj))
      (toSphereThree ∘ ringSpace m k r ∘ discConj) := by
  set τ := toSphereThree ∘ ringSpace m k r ∘ discConj with hτ
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ := fun p =>
    ((discConj.isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorph_ringSpace k hr hr' _)).comp _ _
      (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  have hi : Injective τ := toSphereThree_injective.comp (Injective.comp
    (fun p q e => (ringSpace_eq_imp hr (by linarith) e).1) discConj.injective)
  have hlv : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (τ ∘ solidTorusCoord) := fun v =>
    (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).comp _ _ (hl _)
  refine .of_preservesOrientationAt
    (IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph hi) hl rfl fun v =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hlv y).contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (hlv y) (by simp)) (mem_univ 0) ?_ (mem_univ v)
  -- near the origin the tube is the chart of the exterior after a positive change of coordinates
  let L : V3 → V3 := ringCoord m k r ∘ flipLast
  have hf : ∀ w : V3, (discConj (solidTorusCoord w) : Circle × ℂ) = solidTorusCoord (flipLast w) :=
    fun w => by
      refine Prod.ext ?_ ?_
      · show Circle.exp (w 0) = Circle.exp (flipLast w 0)
        simp [flipLast]
      · show conj (⟨w 1, w 2⟩ : ℂ) = ⟨flipLast w 1, flipLast w 2⟩
        apply Complex.ext <;> simp [flipLast]
        ring
  obtain ⟨A, hA, hAa⟩ := hasFDerivAt_polarTube r (0 : V3)
  have hd : HasFDerivAt L (((ringLinear m k).comp A).comp flipLast) 0 := by
    have h := ((ringLinear m k).hasFDerivAt.comp (0 : V3) hA).const_add !₂[π * k / m, 0, 0]
    refine HasFDerivAt.comp (f := flipLast) (0 : V3) ?_ flipLast.hasFDerivAt
    rw [map_zero]
    exact h
  have hmem : L 0 ∈ chartCoordDomain := by
    by_cases hk : Even k <;>
      simp [L, chartCoordDomain, chartDomain, solidTorusCoord, ringCoord, ringLinear, polarTube, hk,
        Complex.ext_iff, Complex.norm_def, Complex.normSq_mk] <;> norm_num
    exact inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))
  have he : τ ∘ solidTorusCoord =ᶠ[𝓝 0] (toSphereThree ∘ exteriorChart ∘ solidTorusCoord) ∘ L := by
    have hcl : Continuous L := (contDiff_ringCoord k r).continuous.comp flipLast.continuous
    filter_upwards [closedBall_mem_nhds (0 : V3) one_pos,
      hcl.continuousAt.preimage_mem_nhds (isOpen_chartCoordDomain.mem_nhds hmem)] with w hw hwd
    have h1 : ‖(solidTorusCoord (flipLast w)).2‖ ≤ 1 := by
      rw [← hf]
      simp only [discConj, Complex.conjCLE_apply]
      show ‖conj (⟨w 1, w 2⟩ : ℂ)‖ ≤ 1
      rw [Complex.norm_conj]
      have h : ‖(⟨w 1, w 2⟩ : ℂ)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        nlinarith [sq_nonneg (w 0)]
      exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h).trans (mem_closedBall_zero_iff.1 hw)
    simp only [comp_apply, τ, hf, ringSpace_of_le k r h1]
    have hsm : ‖(r : ℂ) * (solidTorusCoord (flipLast w)).2‖ ≤ 1 / 40 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg (solidTorusCoord (flipLast w)).2]
    rw [(ringPoint_eq_spaceChart k hsm).2, spaceChart_eq (ringPoint_eq_spaceChart k hsm).1]
    rfl
  have hL' : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) L 0 := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) (𝓡 3) L 0 = ((ringLinear m k).comp A).comp flipLast from
      hd.hasMFDerivAt.mfderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    have hdA : LinearMap.det A.toLinearMap = r ^ 2 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, hAa]
      ring
    show 0 < LinearMap.det (((ringLinear m k).toLinearMap ∘ₗ A.toLinearMap) ∘ₗ
      flipLast.toLinearMap)
    rw [LinearMap.det_comp, LinearMap.det_comp, hdA, det_flipLast, det_ringLinear]
    have : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))
    rw [show -(3 * π / 4 / m / 16) * r ^ 2 * -1 = 3 * π / 4 / m / 16 * r ^ 2 by ring]
    positivity
  have hE := (isLocalDiffeomorphAt_exteriorChart_coord hmem).mdifferentiableAt (by simp)
  refine PreservesOrientationAt.congr ?_ he
  exact (((preservesOrientationAt_toSphereThree _).comp
    (preservesOrientationAt_exteriorChart_coord hmem)
    ((contMDiff_toSphereThree _).mdifferentiableAt (by simp)) hE).comp hL'
    (((contMDiff_toSphereThree _).mdifferentiableAt (by simp)).comp _ hE)
    hd.differentiableAt.mdifferentiableAt :)

/-! ### The longitudes -/

/-- A loop which shrinks to a point off another loop does not link it. -/
private theorem linkingNumber_eq_zero_of_contraction {γ δ : ℝ → V3} (h : AreDisjointLoops γ δ)
    (H : ℝ → ℝ → V3) (hH : Continuous (uncurry H)) (hp : ∀ u, H u 1 = H u 0)
    (h0 : ∀ t, H 0 t = δ t) {x : V3} (h1 : ∀ t, H 1 t = x) (hne : ∀ u t s, γ s ≠ H u t) :
    Canon.linkingNumber h = 0 := by
  have h' : AreDisjointLoops γ fun _ => x :=
    { contDiff_left := h.contDiff_left
      contDiff_right := contDiff_const
      periodic_left := h.periodic_left
      periodic_right := fun _ => rfl
      apply_ne := fun s t => h1 t ▸ hne 1 t s }
  exact (GridPolygon.linkingNumber_eq_of_deformation h h' hH hp h0 h1 hne).trans
    (linkingNumber_eq_of_eq_intCast h' (by simp [gaussLinkingIntegral, Matrix.det_fin_three]))

/-- The planar longitude of a ring does not link it. -/
theorem linkingNumber_ringSpace (k : ℤ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 40)
    (h : AreDisjointLoops (fun t => ringSpace m k r (Link.tubeCover (t, 0)))
      (fun t => ringSpace m k r (Link.tubeCover (t, 1)))) :
    Canon.linkingNumber h = 0 := by
  let s : ℝ → ℝ := fun u => max 0 (min 1 u)
  let w : ℝ → ℂ := fun u => ⟨r - s u * (1 + r), r * s u⟩
  have hw : ∀ u, (w u).im ≠ 0 ∨ ‖w u‖ ≤ 1 / 40 := fun u => by
    rcases eq_or_ne (s u) 0 with e | e
    · refine Or.inr ?_
      rw [show w u = (r : ℂ) by apply Complex.ext <;> simp [w, e], Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact hr'
    · exact Or.inl (mul_ne_zero hr.ne' e)
  refine linkingNumber_eq_zero_of_contraction h
    (fun u t => ringPoint m k (Circle.exp (2 * π * t), w u)) ?_ (fun u => by simp) (fun t => ?_)
    (x := ringPoint m k (1, w 1)) (fun t => ?_) fun u t x e => ?_
  · refine continuousOn_ofSphereThree.comp_continuous ?_ fun p =>
      spherePoint_liftTube_ne_northPole k (_, w p.1) (hw p.1)
    have hs : Continuous s := by fun_prop
    refine (continuous_exteriorPoint.comp (continuous_snd.prodMk (continuous_conj.comp
      (continuous_shrinkPlane.comp continuous_fst)))).comp ?_
    refine (SeifertHandle.continuous_liftTube m k).comp ((Circle.exp.continuous.comp
      (continuous_const.mul continuous_snd)).prodMk (equivRealProdCLM.symm.continuous.comp
        (f := fun p : ℝ × ℝ => (r - s p.1 * (1 + r), r * s p.1)) ?_))
    exact (continuous_const.sub ((hs.comp continuous_fst).mul continuous_const)).prodMk
      (continuous_const.mul (hs.comp continuous_fst))
  · rw [ringSpace_of_le k r (by simp [Link.tubeCover])]
    exact congrArg (ringPoint m k) (Prod.ext rfl
      (by apply Complex.ext <;> simp [w, s, Link.tubeCover]))
  · refine congrArg ofSphereThree (congrArg spherePoint ?_)
    by_cases hk : Even k <;>
      simp [liftTube, ringIndex, ringAlpha, hk, SeifertHandle.tube, SeifertHandle.firstTube,
        SeifertHandle.exchange, w, s]
  · rw [ringSpace_of_le k r (by simp [Link.tubeCover])] at e
    have e' := congrArg (planePoint ∘ toSphereThree) e
    simp only [comp_apply] at e'
    rw [toSphereThree_ringPoint k (Or.inr (by simp [Link.tubeCover])),
      toSphereThree_ringPoint k (hw u), planePoint_spherePoint, planePoint_spherePoint] at e'
    have h0 : s u = 0 := by
      have e1 := congrArg Prod.fst e'
      simp only [liftTube] at e1
      by_cases hk : Even k
      · have := congrArg Complex.im e1
        simpa [ringIndex, hk, SeifertHandle.tube, SeifertHandle.firstTube, w, hr.ne',
          Link.tubeCover] using this.symm
      · have := congrArg Complex.re e1
        simpa [ringIndex, hk, SeifertHandle.tube, SeifertHandle.firstTube, SeifertHandle.exchange,
          w, hr.ne', Link.tubeCover] using this.symm
    have hwu : w u = (r : ℂ) := by apply Complex.ext <;> simp [w, h0]
    rw [hwu] at e'
    have h2 := congrArg Prod.snd ((SeifertHandle.liftTube_eq_iff m
      (by simp [Link.tubeCover]) (by simp [abs_of_pos hr]; linarith)).1 e').1
    simp only [Link.tubeCover, mul_zero] at h2
    exact hr.ne (ofReal_eq_zero.1 h2.symm).symm

end Canon.TorusNecklace

end
