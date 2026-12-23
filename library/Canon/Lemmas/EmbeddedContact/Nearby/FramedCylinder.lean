/-
Frames of the normal bundles of cylinders over closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Regular.CylinderOperator
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedCurves

/-!
# Framed cylinders over closed orbits

Let `ψ` be a section of the contact planes of area one along a closed orbit. It is a frame of the
normal bundle of the cylinder over the orbit. With the vector field in the direction of the line the
cylinder is a framed curve.

## Main definitions

* `EmbeddedContact.cylinderSide`, `EmbeddedContact.cylinderField`: the signs of the ends and the
  vector field.

## Main results

* `EmbeddedContact.isFramed_orbitCylinder`: **the framed curve**.
-/

open Complex FarFloer.Taubes Filter Manifold3 Set
open Canon.Models.RiemannSphereOnePoint
open EmbeddedContact.StandardTube (hasMFDerivAt_of_coe)
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

attribute [local instance] sphereChartedSpace

/-- The signs of the ends of a cylinder over a closed orbit. -/
def cylinderSide (x : OnePoint ℂ) : ℤˣ := x.elim 1 fun _ => -1

/-- The vector field `∂/∂s` in the coordinate `exp (2 π (s + i t))`. -/
def cylinderField (x : OnePoint ℂ) : ℂ := x.elim 0 fun w => 2 * Real.pi * w

variable {M : Type*} {γ : ℝ → M} {T : ℝ}

/-- The derivatives of the coordinates of the sphere. -/
theorem hasMFDerivAt_chartZero (w : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) chartZero (w : OnePoint ℂ) (.id ℝ ℂ) :=
  hasMFDerivAt_of_coe ((hasFDerivAt_id w).congr_of_eventuallyEq
    (.of_forall chartZero_coe)).hasMFDerivAt

theorem hasMFDerivAt_chartInfty {w : ℂ} (hw : w ≠ 0) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) chartInfty (w : OnePoint ℂ)
      (-(w ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℂ) := by
  refine hasMFDerivAt_of_coe (HasFDerivAt.hasMFDerivAt ?_)
  refine (((hasDerivAt_inv hw).hasFDerivAt.restrictScalars ℝ).congr_of_eventuallyEq ?_).congr_fderiv
    (ContinuousLinearMap.ext fun h => mul_comm h _)
  filter_upwards [isOpen_ne.mem_nhds hw] with y hy
  rw [chartInfty_apply, sphereInv_coe_of_ne hy, chartZero_coe]

theorem chartInfty_coe_sub {w : ℂ} (hw : w ≠ 0) :
    chartInfty (w : OnePoint ℂ) - chartInfty (OnePoint.infty : OnePoint ℂ) = w⁻¹ := by
  rw [chartInfty_apply, chartInfty_apply, sphereInv_coe_of_ne hw, sphereInv_infty, chartZero_coe,
    chartZero_coe, sub_zero]

/-- The coordinate at infinity. -/
theorem chartInfty_eq :
    chartInfty.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ ∧ chartInfty.target = univ := by
  refine ⟨chartInfty_source.trans (Set.ext fun z => ?_), chartInfty_target⟩
  induction z using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, sphereInv_coe_of_ne hz]

/-- The vector field in the coordinate at infinity. -/
theorem fieldInChart_cylinderField {w : ℂ} (hw : w ≠ 0) :
    fieldInChart (orbitCylinder γ T) cylinderField (OnePoint.infty : OnePoint ℂ) w =
      -(2 * Real.pi) * w := by
  have h1 : chartInfty.symm w = ((w⁻¹ : ℂ) : OnePoint ℂ) := sphereInv_coe_of_ne hw
  have h2 := hasMFDerivAt_chartInfty (inv_ne_zero hw)
  rw [← h1] at h2
  have h3 : cylinderField (chartInfty.symm w) = 2 * Real.pi * w⁻¹ := congrArg cylinderField h1
  refine (DFunLike.congr_fun h2.mfderiv _).trans
    ((congrArg (fun c => -((w⁻¹ ^ 2)⁻¹) * c) h3).trans ?_)
  field_simp

/-- **The vector field** of the cylinder. -/
theorem isSurfaceField_orbitCylinder :
    IsSurfaceField (orbitCylinder γ T) cylinderSide 0 cylinderField where
  contDiffOn z₀ := by
    induction z₀ using OnePoint.rec with
    | infty =>
      refine (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun w : ℂ =>
        (-(2 * Real.pi) : ℂ) * w).contDiffOn.congr fun w hw => fieldInChart_cylinderField ?_
      rintro rfl
      obtain ⟨z, -, hz⟩ := mem_interior_orbitCylinder.1 hw.2
      exact OnePoint.coe_ne_infty z (hz.trans sphereInv_zero)
    | coe z =>
      refine (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun w : ℂ =>
        (2 * Real.pi : ℂ) * w).contDiffOn.congr fun w hw => ?_
      exact DFunLike.congr_fun (hasMFDerivAt_chartZero w).mfderiv _
  ne_zero z hz := by
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) hw
  eventually_eq p hp := by
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have : T1Space (orbitCylinder γ T).Domain := inferInstanceAs (T1Space (OnePoint ℂ))
    have h1 (p z : (orbitCylinder γ T).Domain) : 1 = endTurn (orbitCylinder γ T) p (cylinderSide p)
        ((0 : (orbitCylinder γ T).Domain → ℤ) p) z := by
      simp [endTurn]
    have h2 {a b : ℂ} {L : ℂ →L[ℝ] ℂ} (hL : L = a • .id ℝ ℂ) (h : ℂ) : (b • L) h = b * a * h := by
      rw [hL]
      simp [mul_assoc]
    filter_upwards [eventually_mem_interior p] with z hz
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    rcases mem_punctures_orbitCylinder.1 hp with rfl | rfl
    · refine ((h2 (hasMFDerivAt_chartInfty hw).mfderiv _).trans ?_).trans (h1 _ _)
      change -((((1 : ℤˣ) : ℤ) : ℂ) / (2 * Real.pi)) *
        (chartInfty (w : OnePoint ℂ) - chartInfty (OnePoint.infty : OnePoint ℂ))⁻¹ * -(w ^ 2)⁻¹ *
          (2 * Real.pi * w) = 1
      rw [chartInfty_coe_sub hw]
      simp
      field_simp
    · refine ((h2 ((hasMFDerivAt_chartZero w).mfderiv.trans (one_smul ℂ
        (ContinuousLinearMap.id ℝ ℂ)).symm) _).trans ?_).trans (h1 _ _)
      have h3 : chartZero (w : OnePoint ℂ) - chartZero ((0 : ℂ) : OnePoint ℂ) = w := by
        rw [chartZero_coe, chartZero_coe, sub_zero]
      change -((((-1 : ℤˣ) : ℤ) : ℂ) / (2 * Real.pi)) *
        (chartZero (w : OnePoint ℂ) - chartZero ((0 : ℂ) : OnePoint ℂ))⁻¹ * 1 *
          (2 * Real.pi * w) = 1
      rw [h3]
      simp
      field_simp

/-- The coordinates of the two ends are logarithms. -/
theorem exp_endCoordinate_orbitCylinder {p : (orbitCylinder γ T).Domain}
    (hp : p ∈ (orbitCylinder γ T).punctures) {w : ℂ} (hw : w ≠ 0) :
    exp (2 * Real.pi * endCoordinate (orbitCylinder γ T) p (cylinderSide p) (w : OnePoint ℂ)) =
      w := by
  have h1 (s : ℤ) (x : ℂ) : 2 * Real.pi * (-((s : ℂ) / (2 * Real.pi)) * x) = -(s * x) := by
    field_simp [ofReal_ne_zero.2 Real.pi_ne_zero]
  rcases mem_punctures_orbitCylinder.1 hp with rfl | rfl
  · change exp (2 * Real.pi * (-((((1 : ℤˣ) : ℤ) : ℂ) / (2 * Real.pi)) *
      log (chartInfty (w : OnePoint ℂ) - chartInfty (OnePoint.infty : OnePoint ℂ)))) = w
    rw [chartInfty_coe_sub hw, h1, exp_neg]
    simp [exp_log (inv_ne_zero hw)]
  · change exp (2 * Real.pi * (-((((-1 : ℤˣ) : ℤ) : ℂ) / (2 * Real.pi)) *
      log (chartZero (w : OnePoint ℂ) - chartZero ((0 : ℂ) : OnePoint ℂ)))) = w
    rw [chartZero_coe, chartZero_coe, sub_zero, h1]
    simp [exp_log hw]

/-- The cylinder over small circles round a puncture. -/
theorem orbitCylinder_map_endPoint (hT : 0 < T) (hγ : Function.Periodic γ T)
    {p : (orbitCylinder γ T).Domain} (hp : p ∈ (orbitCylinder γ T).punctures) {r : ℝ} (hr : 0 < r)
    (t : ℝ) : ((orbitCylinder γ T).map
      ((orbitCylinder γ T).endPoint p (cylinderSide p) (r, t))).2 = γ (T * t) := by
  obtain ⟨r', hr', h⟩ : ∃ r' : ℝ, 0 < r' ∧
      (orbitCylinder γ T).endPoint p (cylinderSide p) (r, t) =
        (StandardTube.polar r' t : OnePoint ℂ) := by
    rcases mem_punctures_orbitCylinder.1 hp with rfl | rfl
    · refine ⟨r⁻¹, inv_pos.2 hr, Eq.trans ?_ (StandardTube.chartInfty_symm_polar hr t)⟩
      change chartInfty.symm _ = _
      congr 3
      simp [cylinderSide]
    · refine ⟨r, hr, Eq.trans ?_ (StandardTube.chartZero_symm_polar r t)⟩
      change chartZero.symm _ = _
      congr 3
      simp [cylinderSide]
  rw [h]
  exact congrArg Prod.snd (orbitCylinder_map_polar hT hγ hr' t)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [T2Space M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- An immersed curve with a given frame and vector field. -/
theorem exists_isFramedCurve_of_isLineFrame (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) {v : Parametrisation M} (hv : v.IsCurve α J)
    (hi : ∀ z ∈ v.interior, Function.Injective (curveDeriv v z)) {σ : v.Domain → ℤˣ}
    (h : IsEndFrame α J v σ ψ) {k l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}
    (he : IsLineFrame α J ψ v (normalPart α J v) σ k e) (hX : IsSurfaceField v σ l X) :
    ∃ P A, IsFramedCurve α J v σ l e X P A := by
  obtain ⟨C, m, hC⟩ := h.exists_isFrameOn
  obtain ⟨φ, x, τ, θ, i, hφ, hx, hA⟩ := h.exists_flow hα hn hJ hC
  obtain ⟨P, hP, hPf⟩ := exists_isSurfacePotential_normalOperator hα hn hJ hv hi
    (fun p hp => ⟨(hC p hp).1, (hC p hp).2.2⟩) h.contMDiff h.contact_apply he hX hφ hx
  refine ⟨P, _, hv, hi, ⟨ψ, k, h, he⟩, hX, hP, fun p hp =>
    (hasLoopIndex_turnedLoop (hA p hp).2 (k p) (θ p)).2.1, fun f hf => (hPf 0 f hf).trans ?_⟩
  congr 2
  ext z w
  simp

/-- **The framed curve.** -/
theorem isFramed_orbitCylinder (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hγ : IsReebOrbit α γ T)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0)
    (hψ1 : ∀ t, Manifold.extDeriv (𝓡 3) α (γ t) ![ψ (γ t), J (γ t) (ψ (γ t))] = 1) :
    let v := orbitCylinder γ T
    let e (z : v.Domain) : ℝ × Space := (0, ψ (v.map z).2)
    IsEndFrame α J v cylinderSide ψ ∧ IsLineFrame α J ψ v (normalPart α J v) cylinderSide 0 e ∧
      ∃ P A, IsFramedCurve α J v cylinderSide 0 e cylinderField P A := by
  intro v e
  have hv : v.IsCurve α J := (isCurve_orbitCylinder hα hJ hγ).1
  have h1 : IsEndFrame α J v cylinderSide ψ := by
    refine ⟨hψ, hψα, fun p hp => ⟨range γ, 1, ?_, ?_⟩⟩
    · rcases mem_punctures_orbitCylinder.1 hp with rfl | rfl
      exacts [isEnd_orbitCylinder_infty hγ, isEnd_orbitCylinder_zero hγ]
    · rintro _ ⟨t, rfl⟩
      exact hψ1 t
  have h2 (z : v.Domain) : complexLine α J (v.map z).2 (e z) 1 = e z := by
    simp [complexLine_apply]
  have h3 (z : v.Domain) (hz : z ∈ v.interior) : normalPart α J v z (e z) = e z := by
    obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
    exact (congrArg _ (h2 _).symm).trans
      ((normalPart_complexLine_frame hα hγ hw hJ hψα 1).trans (h2 _))
  have h4 : IsLineFrame α J ψ v (normalPart α J v) cylinderSide 0 e := by
    refine ⟨⟨contMDiffOn_const, hψ.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hv.2.2.2.2.1)⟩,
      h3, fun z hz h => ?_, fun p hp => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
      exact zero_ne_one ((ContinuousAlternatingMap.map_coord_zero _ 0
        (congrArg Prod.snd h)).symm.trans (hψ1 (T / (2 * Real.pi) * w.arg)))
    · have : T1Space v.Domain := inferInstanceAs (T1Space (OnePoint ℂ))
      filter_upwards [eventually_mem_interior p] with z hz
      have h5 : endTurn v p (cylinderSide p) ((0 : v.Domain → ℤ) p) z = 1 := by simp [endTurn]
      rw [h5]
      exact (h2 z).symm.trans (congrArg (fun w => complexLine α J (v.map z).2 w 1) (h3 z hz).symm)
  refine ⟨h1, h4, exists_isFramedCurve_of_isLineFrame hα hn hJ hv (fun z hz => ?_) h1 h4
    isSurfaceField_orbitCylinder⟩
  obtain ⟨w, hw, rfl⟩ := mem_interior_orbitCylinder.1 hz
  exact (injective_iff_map_eq_zero _).2 fun h h0 =>
    eq_zero_of_deriv_orbitCylinder hγ hw (congrArg Prod.fst h0) (congrArg Prod.snd h0)

end EmbeddedContact
