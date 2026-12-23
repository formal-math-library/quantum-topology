/-
A band around the equator of the sphere is the standard band up to a diffeomorphism.
-/
import Canon.Lemmas.Manifold.BandLift
import Canon.Lemmas.Manifold.CircleBandGerm
import Canon.Lemmas.Manifold.ImplantTransport
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Sutured.Models.BallExample
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Bands around the equator of the two-sphere

An injective local diffeomorphism `c : Circle × ℝ → S²` which carries `Circle × {0}` into the
equator is, on `Circle × [-2, 2]`, the standard band up to a diffeomorphism of the sphere and,
possibly, the reflection of the circle.  The germ of `c` along the core, read through the standard
band, extends to a diffeomorphism of the cylinder which is the identity far out, and squeezes
along both bands bring `[-2, 2]` into the range of the germ.

## Main definitions

* `Sutured.sphereBand`: the standard band, in the sphere.

## Main results

* `Circle.exists_diffeomorph_line_squeeze`: a compactly supported squeeze of the line.
* `Sutured.exists_diffeomorph_band_eq`: the normal form.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Circle

/-- A diffeomorphism of the line which is the identity far out and carries `[-2, 2]` into
`(-ε, ε)`. -/
theorem exists_diffeomorph_line_squeeze {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (R : ℝ),
      (∀ t, |t| ≤ 2 → |ψ t| < ε) ∧ ∀ t, R ≤ |t| → ψ t = t := by
  obtain ⟨τ, hτs, hτid, hτb, hτd, hτd0⟩ := exists_plateau_abs two_pos
  obtain ⟨φ, C, hφs, hφ1, hφ0, hφ01, hφC⟩ := exists_cutoff
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφC 0)
  set l : ℝ := min (ε / 4) 1 with hl
  have hl0 : 0 < l := lt_min (by linarith) one_pos
  have hl1 : l ≤ 1 := min_le_right _ _
  set L : ℝ := 4 * C + 4 with hL
  have hL0 : 0 < L := by linarith
  set f : ℝ → ℝ := fun t => t - φ (t / L) * ((1 - l) * τ t) with hf
  have hfs : ContDiff ℝ ∞ f :=
    contDiff_id.sub ((hφs.comp (contDiff_id.div_const L)).mul (contDiff_const.mul hτs))
  have hfd : ∀ t, 0 < deriv f t := by
    intro t
    have h : HasDerivAt f _ t := (hasDerivAt_id t).sub
      (((hφs.differentiable (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).div_const L)).mul
        ((hτs.differentiable (by simp) t).hasDerivAt.const_mul (1 - l)))
    rw [h.deriv]
    simp only [id, comp_apply]
    rcases le_or_gt |t| L with hle | hlt
    · have h1 : φ (t / L) = 1 := hφ1 _ (by rwa [abs_div, abs_of_pos hL0, div_le_one hL0])
      have h2 : deriv φ (t / L) = 0 := IsLocalMax.deriv_eq_zero
        (Eventually.of_forall fun x => (hφ01 x).2.trans_eq h1.symm)
      rw [h1, h2]
      nlinarith [(hτd t).1, (hτd t).2]
    · rw [hτd0 t (by linarith)]
      have h5 : |deriv φ (t / L) * (1 / L) * ((1 - l) * τ t)| < 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hL0), mul_one_div, div_mul_eq_mul_div,
          div_lt_one hL0, abs_mul]
        calc |deriv φ (t / L)| * (|1 - l| * |τ t|) ≤ C * (1 * 4) := by
              refine mul_le_mul (hφC _) (mul_le_mul ?_ ((hτb t).trans_eq (by ring)) (abs_nonneg _)
                zero_le_one) (by positivity) hC
              rw [abs_of_nonneg (by linarith)]; linarith
          _ < L := by linarith
      have := (abs_lt.1 h5).2
      simp only [mul_zero, add_zero]
      linarith
  have hfar : ∀ t, 2 * L ≤ |t| → f t = t := fun t ht => by
    simp [hf, hφ0 (t / L) (by rwa [abs_div, abs_of_pos hL0, le_div_iff₀ hL0])]
  have hsurj : Surjective f := hfs.continuous.surjective
    (tendsto_id.congr' ((eventually_ge_atTop (2 * L)).mono fun t ht =>
      (hfar t (ht.trans (le_abs_self t))).symm))
    (tendsto_id.congr' ((eventually_le_atBot (-(2 * L))).mono fun t ht =>
      (hfar t (le_trans (by linarith) (neg_le_abs t))).symm))
  obtain ⟨E, hEs, hfE, hEf⟩ := exists_contDiff_fibrewise_inverse
    (K := fun p : ℝ × ℝ => f p.2) (hfs.comp contDiff_snd)
    (fun p => by
      rw [← (hasDerivAt_snd_slice (f := fun q : ℝ × ℝ => f q.2)
        ((hfs.comp contDiff_snd).differentiable (by simp) p)).deriv]
      exact hfd p.2) (fun _ => hsurj)
  refine ⟨{ toFun := f
            invFun := fun u => E (0, u)
            left_inv := fun t => hEf 0 t
            right_inv := fun u => hfE 0 u
            contMDiff_toFun := hfs.contMDiff
            contMDiff_invFun := (hEs.comp (contDiff_const.prodMk contDiff_id)).contMDiff },
    2 * L, fun t ht => ?_, fun t ht => hfar t ht⟩
  show |f t| < ε
  have h1 : φ (t / L) = 1 :=
    hφ1 _ (by rw [abs_div, abs_of_pos hL0, div_le_one hL0]; linarith)
  have h2 : f t = l * t := by simp only [hf, h1, hτid t ht]; ring
  rw [h2, abs_mul, abs_of_pos hl0]
  calc l * |t| ≤ l * 2 := mul_le_mul_of_nonneg_left ht hl0.le
    _ < ε := by linarith [min_le_left (ε / 4) 1]

end Circle

namespace Sutured

local instance fact_finrank_space : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] finrank_real_complex_fact'

private abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
private abbrev Icyl := ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, ℝ)

/-- The standard band of the sphere, `(z, t) ↦ (z, t) / √(1 + t²)`. -/
def sphereBand (p : Circle × ℝ) : S2 :=
  ⟨Test.bandPoint p, mem_sphere_zero_iff_norm.2 (Test.norm_bandPoint p)⟩

@[simp] theorem coe_sphereBand (p : Circle × ℝ) :
    (sphereBand p : EuclideanSpace ℝ (Fin 3)) = Test.bandPoint p := rfl

/-- The standard band is smooth. -/
theorem contMDiff_sphereBand : ContMDiff Icyl (𝓡 2) ∞ sphereBand :=
  Test.contMDiff_bandPoint.codRestrict_sphere (n := 2) _

/-- The projection of space onto the plane of the equator. -/
def equatorPlane : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3)))

theorem equatorPlane_bandPoint (p : Circle × ℝ) :
    equatorPlane (Test.bandPoint p) = (Real.sqrt (1 + p.2 ^ 2))⁻¹ • (p.1 : ℂ) := by
  apply Complex.ext <;> simp [equatorPlane, Test.bandPoint]

/-- The angle and the tangent of the latitude. -/
def bandCoord (u : EuclideanSpace ℝ (Fin 3)) : Circle × ℝ :=
  (Manifold.SphereCone.radial (E := ℂ) (1 : Circle) (equatorPlane u), u 2 / ‖equatorPlane u‖)

theorem bandCoord_bandPoint (p : Circle × ℝ) : bandCoord (Test.bandPoint p) = p := by
  have h : 0 < (Real.sqrt (1 + p.2 ^ 2))⁻¹ := by positivity
  refine Prod.ext ?_ ?_
  · show Manifold.SphereCone.radial (E := ℂ) (1 : Circle) (equatorPlane _) = p.1
    rw [equatorPlane_bandPoint]
    exact Manifold.SphereCone.radial_smul _ h p.1
  · show Test.bandPoint p 2 / ‖equatorPlane _‖ = p.2
    rw [equatorPlane_bandPoint, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h.le,
      Test.bandPoint_apply_two]
    field_simp

theorem sphereBand_bandCoord {u : S2} (hu : equatorPlane u ≠ 0) :
    sphereBand (bandCoord u) = u := by
  set w := equatorPlane u with hw
  set r := ‖w‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hu
  have hn : r ^ 2 + (u : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    have h := norm_eq_of_mem_sphere u
    have h2 : ‖(u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    rw [hr, hw, Complex.sq_norm, Complex.normSq_apply]
    simp only [Real.norm_eq_abs, sq_abs] at h2
    simp [equatorPlane]
    linarith
  have hs : (Real.sqrt (1 + ((u : EuclideanSpace ℝ (Fin 3)) 2 / r) ^ 2))⁻¹ = r := by
    have h1 : 1 + ((u : EuclideanSpace ℝ (Fin 3)) 2 / r) ^ 2 = (r⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [h1, Real.sqrt_sq (by positivity), inv_inv]
  have hz : r • ((Manifold.SphereCone.radial (E := ℂ) (1 : Circle) w : sphere (0 : ℂ) 1) : ℂ) = w :=
    Manifold.SphereCone.norm_smul_radial _ hu
  apply Subtype.ext
  show Test.bandPoint (bandCoord u) = u
  simp only [Test.bandPoint, bandCoord, ← hw, ← hr, hs]
  ext i
  fin_cases i
  · have := congrArg Complex.re hz
    simpa [hw, equatorPlane] using this
  · have := congrArg Complex.im hz
    simpa [hw, equatorPlane] using this
  · simp
    field_simp

theorem isOpen_offPoles : IsOpen {u : S2 | equatorPlane u ≠ 0} :=
  isOpen_ne.preimage (equatorPlane.continuous.comp continuous_subtype_val)

theorem equatorPlane_sphereBand_ne_zero (p : Circle × ℝ) : equatorPlane (sphereBand p) ≠ 0 := by
  rw [coe_sphereBand, equatorPlane_bandPoint]
  exact smul_ne_zero (by positivity) (Circle.coe_ne_zero _)

theorem contMDiffOn_bandCoord :
    ContMDiffOn (𝓡 2) Icyl ∞ (fun u : S2 => bandCoord u) {u | equatorPlane u ≠ 0} := by
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      ((↑) : S2 → EuclideanSpace ℝ (Fin 3)) := contMDiff_coe_sphere
  refine ContMDiffOn.prodMk ((Manifold.SphereCone.contMDiffOn_radial (E := ℂ) (n := 1) _).comp
    (equatorPlane.contDiff.contMDiff.comp hc).contMDiffOn fun u hu => hu) ?_
  have h : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 3) => v 2 / ‖equatorPlane v‖)
      {v | equatorPlane v ≠ 0} := fun v hv =>
    (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.div
      (equatorPlane.contDiff.contDiffAt.norm ℝ hv) (norm_ne_zero_iff.2 hv))).contDiffWithinAt
  exact h.contMDiffOn.comp hc.contMDiffOn fun u hu => hu

/-- The standard band, as a partial diffeomorphism onto the sphere without its poles. -/
def sphereBandChart : PartialDiffeomorph Icyl (𝓡 2) (Circle × ℝ) S2 ∞ where
  toFun := sphereBand
  invFun u := bandCoord u
  source := univ
  target := {u | equatorPlane u ≠ 0}
  map_source' p _ := equatorPlane_sphereBand_ne_zero p
  map_target' _ _ := mem_univ _
  left_inv' p _ := bandCoord_bandPoint p
  right_inv' _ hu := sphereBand_bandCoord hu
  open_source := isOpen_univ
  open_target := isOpen_offPoles
  contMDiffOn_toFun := contMDiff_sphereBand.contMDiffOn
  contMDiffOn_invFun := contMDiffOn_bandCoord

/-- The standard band is a local diffeomorphism. -/
theorem isLocalDiffeomorph_sphereBand : IsLocalDiffeomorph Icyl (𝓡 2) ∞ sphereBand :=
  fun p => ⟨sphereBandChart, mem_univ p, eqOn_refl _ _⟩

/-- The standard band is injective. -/
theorem injective_sphereBand : Injective sphereBand := fun p q h => by
  have := congrArg (fun u : S2 => bandCoord u) h
  simpa [bandCoord_bandPoint] using this

/-- The reflection in the plane of the equator. -/
def equatorReflection : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2
    ![LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ]

theorem sphereDiffeomorph_reflection_sphereBand (p : Circle × ℝ) :
    Manifold.sphereDiffeomorph (n := 2) equatorReflection (sphereBand p) =
      sphereBand (p.1, -p.2) := by
  apply Subtype.ext
  rw [Manifold.coe_sphereDiffeomorph]
  ext i
  fin_cases i <;> simp [equatorReflection, Test.bandPoint]

section NormalForm

variable {c : Circle × ℝ → S2}

/-- The lift of a band along the equator: the angle and the tangent of the latitude. -/
theorem exists_lift_band (hc : IsLocalDiffeomorph Icyl (𝓡 2) ∞ c) (hinj : Injective c)
    (h0 : ∀ z, (c (z, 0) : EuclideanSpace ℝ (Fin 3)) 2 = 0) :
    ∃ (A b : ℝ × ℝ → ℝ) (a : ℝ) (m : ℤ), 0 < a ∧ (m = 1 ∨ m = -1) ∧
      ContDiffOn ℝ ∞ A {p | |p.2| < a} ∧ ContDiffOn ℝ ∞ b {p | |p.2| < a} ∧
      (∀ (θ t : ℝ) (k : ℤ), |t| < a →
        A (θ + k * (2 * Real.pi), t) = A (θ, t) + m * (k * (2 * Real.pi))) ∧
      (∀ (θ t : ℝ) (k : ℤ), |t| < a → b (θ + k * (2 * Real.pi), t) = b (θ, t)) ∧
      (∀ θ, b (θ, 0) = 0) ∧ (∀ θ, 0 < m * fderiv ℝ A (θ, 0) (1, 0)) ∧
      (∀ θ, fderiv ℝ b (θ, 0) (0, 1) ≠ 0) ∧
      ∀ θ t : ℝ, |t| < a → c (Circle.exp θ, t) = sphereBand (Circle.exp (A (θ, t)), b (θ, t)) := by
  refine Manifold.exists_band_lift hc hinj isLocalDiffeomorph_sphereBand injective_sphereBand
    fun z => ?_
  have hne : equatorPlane (c (z, 0) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => by
    have hn := norm_eq_of_mem_sphere (c (z, 0))
    have hre : (c (z, 0) : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
      simpa [equatorPlane] using congrArg Complex.re h
    have him : (c (z, 0) : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      simpa [equatorPlane] using congrArg Complex.im h
    have : (c (z, 0) : EuclideanSpace ℝ (Fin 3)) = 0 := by
      ext i; fin_cases i <;> [exact hre; exact him; exact h0 z]
    rw [this] at hn
    simp at hn
  refine ⟨(bandCoord (c (z, 0))).1, (sphereBand_bandCoord hne).symm.trans ?_⟩
  refine congrArg sphereBand (Prod.ext rfl ?_)
  show (c (z, 0) : EuclideanSpace ℝ (Fin 3)) 2 / _ = 0
  rw [h0, zero_div]

/-- **Normal form of a band around the equator.**  An injective local diffeomorphism of the
cylinder into the sphere which carries the core into the equator is, on the closed band
`|t| ≤ 2`, the standard band up to a diffeomorphism of the sphere and, possibly, the inversion of
the circle. -/
theorem exists_diffeomorph_band_eq (hc : IsLocalDiffeomorph Icyl (𝓡 2) ∞ c) (hinj : Injective c)
    (h0 : ∀ z, (c (z, 0) : EuclideanSpace ℝ (Fin 3)) 2 = 0) :
    ∃ (Θ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (κ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
      ∀ z t, |t| ≤ 2 → Θ (c (z, t)) = sphereBand (κ z, t) := by
  obtain ⟨A, b, a, m, ha, hm, hAs, hbs, hAper, hbper, hb0, hAd, hbd, hcA⟩ :=
    exists_lift_band hc hinj h0
  have hS : IsOpen {p : ℝ × ℝ | |p.2| < a} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hmem : ∀ θ : ℝ, {p : ℝ × ℝ | |p.2| < a} ∈ 𝓝 (θ, (0 : ℝ)) := fun θ =>
    hS.mem_nhds (by simpa using ha)
  -- the two signs
  have hm2 : (m : ℝ) * m = 1 := by rcases hm with rfl | rfl <;> norm_num
  have hcont : Continuous fun θ : ℝ => fderiv ℝ b (θ, 0) (0, 1) :=
    ((hbs.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const).comp_continuous
      (continuous_id.prodMk continuous_const) fun θ => by simpa using ha
  obtain ⟨s, hs, hbs'⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ θ, 0 < s * fderiv ℝ b (θ, 0) (0, 1) := by
    by_cases h : 0 < fderiv ℝ b (0, 0) (0, 1)
    · refine ⟨1, Or.inl rfl, fun θ => ?_⟩
      rw [one_mul]
      by_contra hle
      push Not at hle
      obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hcont.continuousOn
        (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inl ⟨hle, h.le⟩) : (0 : ℝ) ∈ uIcc
          ((fun θ : ℝ => fderiv ℝ b (θ, 0) (0, 1)) θ) ((fun θ : ℝ => fderiv ℝ b (θ, 0) (0, 1)) 0))
      exact hbd x hx
    · refine ⟨-1, Or.inr rfl, fun θ => ?_⟩
      push Not at h
      by_contra hle
      push Not at hle
      obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hcont.continuousOn
        (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inr ⟨h, by linarith⟩) : (0 : ℝ) ∈ uIcc
          ((fun θ : ℝ => fderiv ℝ b (θ, 0) (0, 1)) θ) ((fun θ : ℝ => fderiv ℝ b (θ, 0) (0, 1)) 0))
      exact hbd x hx
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((m : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hL' : ∀ p : ℝ × ℝ, L p = (m * p.1, p.2) := fun p => by simp [hL]
  have hLS : MapsTo L {p : ℝ × ℝ | |p.2| < a} {p | |p.2| < a} := fun p hp => by simpa [hL'] using hp
  have hflip : ∀ (θ t : ℝ) (k : ℤ), ((m : ℝ) * (θ + k * (2 * Real.pi)), t) =
      (m * θ + ((m * k : ℤ) : ℝ) * (2 * Real.pi), t) := fun θ t k => by push_cast; ring_nf
  obtain ⟨Γ, ε, R, hε, hΓ, hΓR⟩ := Circle.exists_diffeomorph_cylinder_germ
    (A := A ∘ L) (b := fun p => s * b (L p)) ha (hAs.comp L.contDiff.contDiffOn hLS)
    (contDiffOn_const.mul (hbs.comp L.contDiff.contDiffOn hLS))
    (fun θ t k ht => by
      simp only [comp_apply, hL', hflip, hAper _ _ _ ht]
      push_cast
      linear_combination ((k : ℝ) * (2 * Real.pi)) * hm2)
    (fun θ t k ht => by simp only [hL', hflip, hbper _ _ _ ht])
    (fun θ => by simp [hL', hb0])
    (fun θ => by
      have hθ : L (θ, 0) = ((m : ℝ) * θ, 0) := hL' _
      rw [fderiv_comp _ ((hAs.differentiableOn (by simp)).differentiableAt
        (by rw [hθ]; exact hmem _)) L.differentiableAt, L.fderiv]
      show 0 < fderiv ℝ A (L (θ, 0)) (L (1, 0))
      rw [hθ, show L (1, 0) = (m : ℝ) • ((1, 0) : ℝ × ℝ) by simp [hL'], map_smul]
      exact hAd _)
    (fun θ => by
      have hθ : L (θ, 0) = ((m : ℝ) * θ, 0) := hL' _
      have hd := (hbs.differentiableOn (by simp)).differentiableAt (hmem ((m : ℝ) * θ))
      rw [← hθ] at hd
      have hd' : HasFDerivAt (fun p => s * b (L p))
          (s • (fderiv ℝ b (L (θ, 0))).comp L) (θ, 0) :=
        (hd.hasFDerivAt.comp _ L.hasFDerivAt).const_mul s
      rw [hd'.fderiv]
      show 0 < s * fderiv ℝ b (L (θ, 0)) (L (0, 1))
      rw [hθ, show L (0, 1) = ((0, 1) : ℝ × ℝ) by simp [hL']]
      exact hbs' _)
  set ε' := min ε a with hε'
  have hε'0 : 0 < ε' := lt_min hε ha
  -- the inversion of the circle and the reflection of the sphere
  obtain ⟨κ, hκ, hκκ⟩ : ∃ κ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      (∀ θ, κ (Circle.exp θ) = Circle.exp (m * θ)) ∧ ∀ z, κ (κ z) = z := by
    rcases hm with rfl | rfl
    · exact ⟨Diffeomorph.refl _ _ _, fun θ => by simp, fun z => rfl⟩
    · refine ⟨{ toEquiv := Equiv.inv Circle
                contMDiff_toFun := contMDiff_inv _ _
                contMDiff_invFun := contMDiff_inv _ _ }, fun θ => ?_, fun z => inv_inv z⟩
      show (Circle.exp θ)⁻¹ = _
      simp [Circle.exp_neg]
  obtain ⟨Rs, hRs⟩ : ∃ Rs : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2,
      ∀ p, Rs (sphereBand p) = sphereBand (p.1, s * p.2) := by
    rcases hs with rfl | rfl
    · exact ⟨Diffeomorph.refl _ _ _, fun p => by simp⟩
    · refine ⟨{ toEquiv := (Manifold.sphereDiffeomorph (n := 2) equatorReflection).toEquiv
                contMDiff_toFun :=
                  (Manifold.sphereDiffeomorph (n := 2) equatorReflection).contMDiff.of_le le_top
                contMDiff_invFun :=
                  (Manifold.sphereDiffeomorph (n := 2) equatorReflection).symm.contMDiff.of_le
                    le_top }, fun p => ?_⟩
      show Manifold.sphereDiffeomorph (n := 2) equatorReflection (sphereBand p) = _
      simp [sphereDiffeomorph_reflection_sphereBand]
  have hgerm : ∀ z t, |t| < ε' → Rs (c (κ z, t)) = sphereBand (Γ (z, t)) := by
    intro z t ht
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    rw [hκ, hcA _ t (ht.trans_le (min_le_right _ _)), hRs, hΓ θ t (ht.trans_le (min_le_left _ _))]
    simp [hL']
  -- the squeeze and the transports
  obtain ⟨ψ, R', hψ, hψR⟩ := Circle.exists_diffeomorph_line_squeeze hε'0
  obtain ⟨Q, hQ⟩ : ∃ Q : (Circle × ℝ) ≃ₘ^∞⟮Icyl, Icyl⟯ (Circle × ℝ),
      ∀ q, Q q = (q.1, ψ q.2) :=
    ⟨(Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr ψ, fun _ => rfl⟩
  have hK : ∀ r : ℝ, IsCompact ((univ : Set Circle) ×ˢ Icc (-r) r) := fun r =>
    isCompact_univ.prod isCompact_Icc
  have hout : ∀ {r : ℝ} {q : Circle × ℝ}, q ∉ (univ : Set Circle) ×ˢ Icc (-r) r → r ≤ |q.2| :=
    fun {r q} h => by
      by_contra hlt
      push Not at hlt
      exact h ⟨mem_univ _, (abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩
  obtain ⟨S, hSc, -⟩ := Manifold.exists_diffeomorph_comp_eq hinj hc (hK R') Q fun q hq => by
    rw [hQ, hψR _ (hout hq)]
  obtain ⟨P, hPb, -⟩ := Manifold.exists_diffeomorph_comp_eq injective_sphereBand
    isLocalDiffeomorph_sphereBand (hK R') Q fun q hq => by rw [hQ, hψR _ (hout hq)]
  obtain ⟨T, hTb, -⟩ := Manifold.exists_diffeomorph_comp_eq injective_sphereBand
    isLocalDiffeomorph_sphereBand (hK R) Γ fun q hq => hΓR _ (hout hq)
  refine ⟨S.trans (Rs.trans (T.symm.trans P.symm)), κ, fun z t ht => ?_⟩
  have h1 : S (c (z, t)) = c (κ (κ z), ψ t) := by rw [hSc, hκκ, hQ]
  have h2 : P (sphereBand (κ z, t)) = sphereBand (κ z, ψ t) := by rw [hPb, hQ]
  show P.symm (T.symm (Rs (S (c (z, t))))) = _
  rw [h1, hgerm (κ z) (ψ t) (hψ t ht), ← hTb, T.symm_apply_apply]
  rw [← h2, P.symm_apply_apply]

end NormalForm

end Sutured
