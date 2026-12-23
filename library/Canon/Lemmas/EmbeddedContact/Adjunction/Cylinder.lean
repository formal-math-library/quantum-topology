/-
Cylinders over closed orbits are holomorphic curves.
-/
import Canon.Lemmas.EmbeddedContact.Index.OrbitCylinder
import Canon.Lemmas.EmbeddedContact.Index.Push
import Canon.Lemmas.EmbeddedContact.Index.Reparametrisation
import Canon.Lemmas.EmbeddedContact.Local.Image
import Canon.Lemmas.EmbeddedContact.PolarPoint

/-!
# The cylinder over a closed orbit

In the coordinate `s + i t` the cylinder over the closed orbit `γ` is `(s, γ t)`.  It is a
holomorphic curve for every compatible structure, with a positive and a negative end at the orbit.

## Main results

* `EmbeddedContact.isCurve_orbitCylinder`: the cylinder is a curve, its image and its ends.
* `EmbeddedContact.Parametrisation.IsCurve.exists_punctures_eq`: each curve with this image is
  immersed and has two punctures.
-/

open Filter Manifold3 Set Topology
open Canon.Models.RiemannSphereOnePoint
open EmbeddedContact.StandardTube (hasMFDerivAt_of_coe contMDiffAt_of_coe)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} {γ : ℝ → M} {T : ℝ}

attribute [local instance] sphereChartedSpace

/-- The cylinder in the coordinate `s + i t`. -/
theorem orbitCylinder_map_exp (hT : 0 < T) (hγ : Function.Periodic γ T) (ζ : ℂ) :
    (orbitCylinder γ T).map ((Complex.exp (2 * Real.pi / T * ζ) : ℂ) : OnePoint ℂ) =
      (ζ.re, γ ζ.im) := by
  have hp := Real.pi_ne_zero
  obtain ⟨n, hn⟩ := Complex.log_exp_exists (2 * Real.pi / T * ζ)
  have h1 : (2 * Real.pi / T * ζ : ℂ) = ((2 * Real.pi / T : ℝ) : ℂ) * ζ := by push_cast; ring
  have h2 : (Complex.exp (2 * Real.pi / T * ζ)).arg =
      2 * Real.pi / T * ζ.im + n * (2 * Real.pi) := by
    rw [← Complex.log_im, hn, h1, Complex.add_im, Complex.im_ofReal_mul]
    simp
  refine Prod.ext ?_ ?_
  · change T / (2 * Real.pi) * Real.log ‖Complex.exp (2 * Real.pi / T * ζ)‖ = ζ.re
    rw [Complex.norm_exp, Real.log_exp, h1, Complex.re_ofReal_mul]
    field_simp
  · change γ (T / (2 * Real.pi) * (Complex.exp (2 * Real.pi / T * ζ)).arg) = γ ζ.im
    rw [h2, show T / (2 * Real.pi) * (2 * Real.pi / T * ζ.im + n * (2 * Real.pi)) = ζ.im + n * T by
      field_simp]
    exact hγ.int_mul n ζ.im

/-- The coordinate `s + i t` near the point `w₀` of the cylinder over an orbit of period `T`. -/
def cylinderLog (T : ℝ) (w₀ w : ℂ) : ℂ :=
  T / (2 * Real.pi) * (Complex.log w₀ + Complex.log (w / w₀))

theorem exp_cylinderLog (hT : 0 < T) {w₀ w : ℂ} (h₀ : w₀ ≠ 0) (hw : w ≠ 0) :
    Complex.exp (2 * Real.pi / T * cylinderLog T w₀ w) = w := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  have h1 : 2 * Real.pi / T * cylinderLog T w₀ w = Complex.log w₀ + Complex.log (w / w₀) := by
    rw [cylinderLog]
    field_simp
  rw [h1, Complex.exp_add, Complex.exp_log h₀, Complex.exp_log (div_ne_zero hw h₀),
    mul_div_cancel₀ _ h₀]

theorem hasDerivAt_cylinderLog {w₀ : ℂ} (h₀ : w₀ ≠ 0) :
    HasDerivAt (cylinderLog T w₀) (T / (2 * Real.pi * w₀)) w₀ := by
  have h1 : w₀ / w₀ ∈ Complex.slitPlane := by simp [h₀, Complex.one_mem_slitPlane]
  have h2 := ((((hasDerivAt_id w₀).div_const w₀).clog h1).const_add (Complex.log w₀)).const_mul
    (T / (2 * Real.pi) : ℂ)
  refine h2.congr_deriv ?_
  simp only [id_eq]
  field_simp

theorem contDiffAt_cylinderLog {w₀ : ℂ} (h₀ : w₀ ≠ 0) : ContDiffAt ℝ ∞ (cylinderLog T w₀) w₀ := by
  have h1 : w₀ / w₀ ∈ Complex.slitPlane := by simp [h₀, Complex.one_mem_slitPlane]
  exact (contDiffAt_const.mul (contDiffAt_const.add (ContDiffAt.comp (f := fun w => w / w₀) w₀
    (Complex.contDiffAt_log h1) (contDiffAt_id.div_const w₀)))).restrict_scalars ℝ

/-- The cylinder near a point. -/
theorem eventually_orbitCylinder_map (hT : 0 < T) (hγ : Function.Periodic γ T) {w₀ : ℂ}
    (h₀ : w₀ ≠ 0) : ∀ᶠ w : ℂ in 𝓝 w₀, (orbitCylinder γ T).map (w : OnePoint ℂ) =
      ((cylinderLog T w₀ w).re, γ (cylinderLog T w₀ w).im) := by
  filter_upwards [isOpen_ne.mem_nhds h₀] with w hw
  rw [← orbitCylinder_map_exp hT hγ, exp_cylinderLog hT h₀ hw]

open Classical in
/-- The punctures of the cylinder. -/
theorem mem_punctures_orbitCylinder {x : (orbitCylinder γ T).Domain} :
    x ∈ (orbitCylinder γ T).punctures ↔ x = OnePoint.infty ∨ x = ((0 : ℂ) : OnePoint ℂ) :=
  (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).trans or_comm

open Classical in
/-- The punctured sphere is the plane less the origin. -/
theorem mem_interior_orbitCylinder {x : OnePoint ℂ} :
    x ∈ (orbitCylinder γ T).interior ↔ ∃ w : ℂ, w ≠ 0 ∧ (w : OnePoint ℂ) = x := by
  change x ∈ ((({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ)) :
    Set (OnePoint ℂ))ᶜ) ↔ _
  induction x using OnePoint.rec with
  | infty => simp
  | coe w => simp

/-- The differential of the height of the cylinder. -/
theorem heightDeriv_orbitCylinder (hT : 0 < T) (hγ : Function.Periodic γ T) {w : ℂ} (h₀ : w ≠ 0)
    (h : ℂ) : (orbitCylinder γ T).heightDeriv (w : OnePoint ℂ) h =
      (T / (2 * Real.pi * w) * h).re := by
  have h1 := Complex.reCLM.hasFDerivAt.comp w
    ((hasDerivAt_cylinderLog (T := T) h₀).hasFDerivAt.restrictScalars ℝ)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun x => ((orbitCylinder γ T).map x).1) (w : OnePoint ℂ)
      _ := hasMFDerivAt_of_coe (h1.hasMFDerivAt.congr_of_eventuallyEq
    ((eventually_orbitCylinder_map hT hγ h₀).mono fun _ h => congrArg Prod.fst h))
  refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L h) h2.mfderiv).trans ?_
  simp [mul_comm]

/-- The cylinder at a point in polar coordinates. -/
theorem orbitCylinder_map_polar (hT : 0 < T) (hγ : Function.Periodic γ T) {r : ℝ} (hr : 0 < r)
    (t : ℝ) : (orbitCylinder γ T).map (StandardTube.polar r t : OnePoint ℂ) =
      (T / (2 * Real.pi) * Real.log r, γ (T * t)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  have h1 : StandardTube.polar r t = Complex.exp (2 * Real.pi / T *
      ((T / (2 * Real.pi) * Real.log r : ℝ) + (T * t : ℝ) * Complex.I)) := by
    rw [StandardTube.polar]
    conv_lhs => rw [← Real.exp_log hr]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  rw [h1, orbitCylinder_map_exp hT hγ, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, mul_one, zero_add]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The differential of the projection of the cylinder. -/
theorem projDeriv_orbitCylinder (hT : 0 < T) (hγ : Function.Periodic γ T)
    (hd : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 3) γ) {w : ℂ} (h₀ : w ≠ 0) (h : ℂ) :
    (orbitCylinder γ T).projDeriv (w : OnePoint ℂ) h = (T / (2 * Real.pi * w) * h).im •
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (cylinderLog T w w).im) 1 := by
  have h1 := Complex.imCLM.hasFDerivAt.comp w
    ((hasDerivAt_cylinderLog (T := T) h₀).hasFDerivAt.restrictScalars ℝ)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun x => ((orbitCylinder γ T).map x).2) (w : OnePoint ℂ)
      _ := hasMFDerivAt_of_coe (((hd (cylinderLog T w w).im).hasMFDerivAt.comp
        (f := Complex.im ∘ cylinderLog T w) w h1.hasMFDerivAt).congr_of_eventuallyEq
    ((eventually_orbitCylinder_map hT hγ h₀).mono fun _ h => congrArg Prod.snd h))
  let V : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (cylinderLog T w w).im
  refine (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L h) h2.mfderiv).trans ?_
  change V (h • (T / (2 * Real.pi * w) : ℂ)).im = _ • V 1
  rw [← map_smul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- The cylinder is smooth off its punctures. -/
theorem contMDiffAt_orbitCylinder (hT : 0 < T) (hγ : Function.Periodic γ T)
    (hd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) {w : ℂ} (h₀ : w ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (orbitCylinder γ T).map (w : OnePoint ℂ) := by
  have h1 := contDiffAt_cylinderLog (T := T) h₀
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => (cylinderLog T w z).re) w :=
    (Complex.reCLM.contDiff.contDiffAt.comp w h1).contMDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => (cylinderLog T w z).im) w :=
    (Complex.imCLM.contDiff.contDiffAt.comp w h1).contMDiffAt
  exact contMDiffAt_of_coe ((h2.prodMk (hd.contMDiffAt.comp w h3)).congr_of_eventuallyEq
    (eventually_orbitCylinder_map hT hγ h₀))

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The cylinder over a closed orbit is holomorphic. -/
theorem isHolomorphicAt_orbitCylinder (hJ : IsCompatibleStructure α J) (hγ : IsReebOrbit α γ T)
    {w : ℂ} (h₀ : w ≠ 0) : (orbitCylinder γ T).IsHolomorphicAt α J (w : OnePoint ℂ) := by
  obtain ⟨hT, hγ, hp, -⟩ := hγ
  let t : ℝ := (cylinderLog T w w).im
  let R : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)
  let A := (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
    (0 : Fin 1)).symm (α (γ t))
  let η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α (γ t)
  have hw : ((orbitCylinder γ T).map (w : OnePoint ℂ)).2 = γ t :=
    congrArg Prod.snd (eventually_orbitCylinder_map hT hp h₀).self_of_nhds
  have h1 : A R = 1 := (hγ.2 t).1
  have h2 (v) : η ![R, v] = 0 := (hγ.2 t).2 v
  have h3 : (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J (γ t)) R = 0 :=
    hJ.2.1 _ _ (hγ.2 t)
  intro h
  rw [heightDeriv_orbitCylinder hT hp h₀, projDeriv_orbitCylinder hT hp hγ.1 h₀,
    projDeriv_orbitCylinder hT hp hγ.1 h₀, hw]
  refine ⟨?_, fun v => ?_⟩
  · change _ = -A (_ • R)
    rw [map_smul, h1, mul_left_comm, Complex.I_mul_re, smul_eq_mul, mul_one]
  · change η ![_ • R - (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J (γ t))
      (_ • R), v] = 0
    rw [map_smul, h3, smul_zero, sub_zero, ContinuousAlternatingMap.vecCons_smul]
    exact (congrArg _ (h2 v)).trans (smul_zero _)

/-- The height over small circles round a puncture tends to infinity. -/
theorem tendsto_neg_mul_log (hT : 0 < T) :
    Tendsto (fun q : ℝ × ℝ => -(T / (2 * Real.pi) * Real.log q.1)) (𝓝[>] (0 : ℝ) ×ˢ ⊤) atTop :=
  tendsto_neg_atBot_atTop.comp
    ((Real.tendsto_log_nhdsGT_zero.const_mul_atBot (by positivity)).comp tendsto_fst)

/-- The cylinder over an orbit has a positive end at infinity. -/
theorem isEnd_orbitCylinder_infty (hγ : IsReebOrbit α γ T) :
    (orbitCylinder γ T).IsEnd α OnePoint.infty 1 (range γ) 1 := by
  have hT := hγ.1
  have e (r t : ℝ) (hr : 0 < r) : (orbitCylinder γ T).map
      ((orbitCylinder γ T).endPoint OnePoint.infty 1 (r, t)) =
        (-(T / (2 * Real.pi) * Real.log r), γ (T * t)) := by
    have he : (orbitCylinder γ T).endPoint OnePoint.infty 1 (r, t) =
        (StandardTube.polar r⁻¹ t : OnePoint ℂ) := by
      refine Eq.trans ?_ (StandardTube.chartInfty_symm_polar hr t)
      show chartInfty.symm _ = _
      congr 3
      simp
    rw [he, orbitCylinder_map_polar hT hγ.2.2.1 (inv_pos.2 hr), Real.log_inv, mul_neg]
  refine ⟨one_pos, γ, T, 0, hγ, rfl, (tendsto_neg_mul_log hT).congr' ?_, fun W hW => ?_⟩
  · filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q hq
    rw [show q = (q.1, q.2) from rfl, e q.1 q.2 hq]
    simp
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) t
    refine subset_of_mem_nhdsSet hW ?_
    rw [e r t hr]
    simp

/-- The cylinder over an orbit has a negative end at the origin. -/
theorem isEnd_orbitCylinder_zero (hγ : IsReebOrbit α γ T) :
    (orbitCylinder γ T).IsEnd α ((0 : ℂ) : OnePoint ℂ) (-1) (range γ) 1 := by
  have hT := hγ.1
  have e (r t : ℝ) (hr : 0 < r) : (orbitCylinder γ T).map
      ((orbitCylinder γ T).endPoint ((0 : ℂ) : OnePoint ℂ) (-1) (r, t)) =
        (T / (2 * Real.pi) * Real.log r, γ (T * t)) := by
    have he : (orbitCylinder γ T).endPoint ((0 : ℂ) : OnePoint ℂ) (-1) (r, t) =
        (StandardTube.polar r t : OnePoint ℂ) := by
      refine Eq.trans ?_ (StandardTube.chartZero_symm_polar r t)
      show chartZero.symm _ = _
      congr 3
      simp
    rw [he, orbitCylinder_map_polar hT hγ.2.2.1 hr]
  refine ⟨one_pos, γ, T, 0, hγ, rfl, (tendsto_neg_mul_log hT).congr' ?_, fun W hW => ?_⟩
  · filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with q hq
    rw [show q = (q.1, q.2) from rfl, e q.1 q.2 hq]
    simp
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) t
    refine subset_of_mem_nhdsSet hW ?_
    rw [e r t hr]
    simp

/-- Parameters of one point of a closed orbit differ by multiples of the period. -/
theorem exists_eq_add_zsmul (hγ : IsReebOrbit α γ T) {a b : ℝ} (h : γ a = γ b) :
    ∃ n : ℤ, a = b + n • T := by
  obtain ⟨hT, -, hp, hinj⟩ := hγ
  have h1 (a : ℝ) : γ (toIcoMod hT 0 a) = γ a := hp.sub_zsmul_eq _
  have h2 : toIcoMod hT 0 a = toIcoMod hT 0 b := hinj (toIcoMod_mem_Ico' hT a)
    (toIcoMod_mem_Ico' hT b) (by rw [h1, h1, h])
  refine ⟨toIcoDiv hT 0 a - toIcoDiv hT 0 b, ?_⟩
  rw [toIcoMod, toIcoMod] at h2
  rw [sub_smul]
  linarith

/-- The cylinder over an orbit is injective. -/
theorem injOn_orbitCylinder (hγ : IsReebOrbit α γ T) :
    InjOn (orbitCylinder γ T).map (orbitCylinder γ T).interior := by
  have hT := hγ.1
  intro x hx y hy h
  obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hx
  obtain ⟨z, hz, rfl⟩ := mem_interior_orbitCylinder.1 hy
  rw [← exp_cylinderLog hT hw hw, ← exp_cylinderLog hT hz hz, orbitCylinder_map_exp hT hγ.2.2.1,
    orbitCylinder_map_exp hT hγ.2.2.1] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨n, hn⟩ := exists_eq_add_zsmul hγ h2
  have h3 : cylinderLog T w w = cylinderLog T z z + n * T * Complex.I :=
    Complex.ext (by simpa using h1) (by simpa using hn)
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  rw [← exp_cylinderLog hT hw hw, ← exp_cylinderLog hT hz hz, h3, mul_add, Complex.exp_add,
    show 2 * Real.pi / T * (n * T * Complex.I) = n * (2 * Real.pi * Complex.I) by field_simp,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The image of the cylinder over an orbit. -/
theorem image_orbitCylinder (hγ : IsReebOrbit α γ T) :
    (orbitCylinder γ T).image = univ ×ˢ range γ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hx
    exact ⟨mem_univ _, mem_range_self _⟩
  · rintro ⟨s, _⟩ ⟨-, t, rfl⟩
    refine ⟨_, mem_interior_orbitCylinder.2 ⟨Complex.exp (2 * Real.pi / T * (s + t * Complex.I)),
      Complex.exp_ne_zero _, rfl⟩, ?_⟩
    rw [orbitCylinder_map_exp hγ.1 hγ.2.2.1]
    simp

/-- The cylinder over an orbit is immersed. -/
theorem eq_zero_of_deriv_orbitCylinder (hγ : IsReebOrbit α γ T) {w h : ℂ} (h₀ : w ≠ 0)
    (h1 : (orbitCylinder γ T).heightDeriv (w : OnePoint ℂ) h = 0)
    (h2 : (orbitCylinder γ T).projDeriv (w : OnePoint ℂ) h = 0) : h = 0 := by
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.1.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [heightDeriv_orbitCylinder hγ.1 hγ.2.2.1 h₀] at h1
  rw [projDeriv_orbitCylinder hγ.1 hγ.2.2.1 hγ.2.1.1 h₀] at h2
  have h3 := (smul_eq_zero.1 h2).resolve_right fun h => by
    have h4 := (hγ.2.1.2 (cylinderLog T w w).im).1
    let A : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ := α (γ (cylinderLog T w w).im)
    exact one_ne_zero (h4.symm.trans ((congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
      A fun _ => v) h).trans (A.map_coord_zero (0 : Fin 1) rfl)))
  exact (mul_eq_zero.1 (Complex.ext h1 h3 : (T / (2 * Real.pi * w) * h : ℂ) = 0)).resolve_left
    (div_ne_zero hT' (by simp [hp, h₀]))

/-- **The cylinder over a closed orbit is a holomorphic curve**, with a positive and a negative end
at the orbit. -/
theorem isCurve_orbitCylinder (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hγ : IsReebOrbit α γ T) :
    (orbitCylinder γ T).IsCurve α J ∧ (orbitCylinder γ T).image = univ ×ˢ range γ ∧
      (orbitCylinder γ T).HasEnds α (.single (range γ) 1) (.single (range γ) 1) := by
  classical
  have hT := hγ.1
  have h1 : ((1 : ℂ) : OnePoint ℂ) ∈ (orbitCylinder γ T).interior :=
    mem_interior_orbitCylinder.2 ⟨1, one_ne_zero, rfl⟩
  let σ (x : OnePoint ℂ) : ℤˣ := if x = OnePoint.infty then 1 else -1
  have hσ0 : σ ((0 : ℂ) : OnePoint ℂ) = -1 := if_neg (OnePoint.coe_ne_infty 0)
  have hσ1 : σ OnePoint.infty = 1 := if_pos rfl
  have hsum (s : ℤˣ) : ∑ x ∈ (orbitCylinder γ T).punctures with σ x = s,
      Finsupp.single (range γ) 1 = Finsupp.single (range γ) 1 := by
    have h3 : ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ)).filter (σ · = s) =
        {if s = 1 then OnePoint.infty else ((0 : ℂ) : OnePoint ℂ)} := by
      rcases Int.units_eq_one_or s with rfl | rfl
      · simp [Finset.filter_insert, Finset.filter_singleton, hσ0, hσ1]
      · simp [Finset.filter_insert, Finset.filter_singleton, hσ0, hσ1]
    exact (congrArg (fun P : Finset (OnePoint ℂ) => ∑ x ∈ P, Finsupp.single (range γ) 1) h3).trans
      (Finset.sum_singleton _ _)
  refine ⟨⟨inferInstanceAs (CompactSpace (OnePoint ℂ)), inferInstanceAs (T2Space (OnePoint ℂ)),
    inferInstanceAs (ConnectedSpace (OnePoint ℂ)), sphere_isManifold, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, ((1 : ℂ) : OnePoint ℂ), h1,
    fun x hx he => injOn_orbitCylinder hγ hx h1 he,
    fun h h3 h4 => eq_zero_of_deriv_orbitCylinder hγ one_ne_zero h3 h4⟩, image_orbitCylinder hγ,
    σ, fun _ => range γ, fun _ => 1, fun x hx => ?_, (hsum 1).symm, (hsum (-1)).symm⟩
  · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hx
    exact (contMDiffAt_orbitCylinder hT hγ.2.2.1 (contMDiff_trajectory hα hγ.2.1)
      hw).contMDiffWithinAt
  · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hx
    exact isHolomorphicAt_orbitCylinder hJ hγ hw
  · rcases mem_punctures_orbitCylinder.1 hx with rfl | rfl
    exacts [⟨1, _, 1, isEnd_orbitCylinder_infty hγ⟩, ⟨-1, _, 1, isEnd_orbitCylinder_zero hγ⟩]
  · rcases mem_punctures_orbitCylinder.1 hx with rfl | rfl
    · exact hσ1 ▸ isEnd_orbitCylinder_infty hγ
    · exact hσ0 ▸ isEnd_orbitCylinder_zero hγ

/-- There is a curve over each closed orbit. -/
theorem exists_isCurve_cylinder (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {C : Set M} (hC : C ∈ reebOrbits α) :
    ∃ v : Parametrisation M, v.IsCurve α J ∧ v.image = univ ×ˢ C := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  exact ⟨_, (isCurve_orbitCylinder hα hJ hγ).1, (isCurve_orbitCylinder hα hJ hγ).2.1⟩

/-- **A curve over a closed orbit is immersed and has two punctures**, a positive and a negative end
at the orbit. -/
theorem Parametrisation.IsCurve.exists_punctures_eq [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {u : Parametrisation M} (hu : u.IsCurve α J) {C : Set M}
    (hC : C ∈ reebOrbits α) (h : u.image = univ ×ˢ C) :
    (∀ z ∈ u.interior, FarFloer.Taubes.curveDeriv u z ≠ 0) ∧
      ∃ p q : u.Domain, p ≠ q ∧ (u.punctures : Set u.Domain) = {p, q} ∧ u.IsEnd α p 1 C 1 ∧
        u.IsEnd α q (-1) C 1 := by
  classical
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  obtain ⟨hv, hi, -⟩ := isCurve_orbitCylinder hα hJ hγ
  obtain ⟨φ, hφ⟩ := exists_isReparametrisation hα hJ hv hu (hi.trans h.symm)
  have := hu.2.2.2.1
  let a : (orbitCylinder γ T).Domain := OnePoint.infty
  let b : (orbitCylinder γ T).Domain := ((0 : ℂ) : OnePoint ℂ)
  refine ⟨fun z hz h0 => ?_, φ a, φ b, fun h => OnePoint.infty_ne_coe 0 (φ.injective h), ?_,
    hφ.isEnd ((φ.symm_apply_apply a).symm ▸ isEnd_orbitCylinder_infty hγ),
    hφ.isEnd ((φ.symm_apply_apply b).symm ▸ isEnd_orbitCylinder_zero hγ)⟩
  · obtain ⟨w, hw, hwz⟩ := mem_interior_orbitCylinder.1 ((hφ.mem_interior_iff z).2 hz)
    obtain ⟨c, hc, h1, h2⟩ := exists_hasMFDerivAt_symm hφ.contMDiff hφ.contMDiff_symm z
    have h3 : pairDeriv (orbitCylinder γ T).map (φ.symm z) (c * c⁻¹) = 0 :=
      (pairDeriv_comp_symm h1 h2 (hφ.map_eventuallyEq hz) c⁻¹).symm.trans
        (DFunLike.congr_fun h0 c⁻¹)
    rw [mul_inv_cancel₀ hc, ← hwz] at h3
    exact one_ne_zero (eq_zero_of_deriv_orbitCylinder hγ hw (congrArg Prod.fst h3)
      (congrArg Prod.snd h3))
  · ext w
    have h1 := hφ.mem_punctures_iff (φ.symm w)
    rw [φ.apply_symm_apply] at h1
    exact h1.trans (mem_punctures_orbitCylinder.trans
      (or_congr φ.symm_apply_eq φ.symm_apply_eq))

end EmbeddedContact
