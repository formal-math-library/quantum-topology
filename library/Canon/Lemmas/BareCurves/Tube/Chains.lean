/-
Lemmas only: four-chains for the two solid tori in the standard tube.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.SheetChains
import Canon.Lemmas.BareCurves.Tube.Forms
import Canon.Lemmas.BareCurves.Tube.Product
import Canon.Lemmas.BareCurves.Tube.Room
import Canon.Lemmas.BareCurves.Tube.Tori

/-!
# Four-chains for the two solid tori

The rays that leave the two solid tori in the standard tube in the directions `J v` and `-J v`, for
the vertical field `v`, are four-chains.  They lie over the circles `‖z 0‖ = 1` and `‖z 0‖ = 2`, so
curves between the two solid tori do not meet them.

## Main result

* `BareCurves.exists_chainSystem_tube`: the system of these chains.
-/

open Homfly hiding thickening
open Manifold OpenPartialHomeomorph Set SkeinCount SkeinsOnBranes.Flat Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The derivative of the parametrisation of the disc on the real line. -/
private theorem hasDerivAt_univUnitBall (x : ℝ) (d : ℂ) :
    HasDerivAt (fun t : ℝ => univUnitBall (x + t * d : ℂ))
      ((√(1 + x ^ 2))⁻¹ ^ 3 * (d.re + d.im * (1 + x ^ 2) * Complex.I)) 0 := by
  have h1 (t : ℝ) : ‖(x + t * d : ℂ)‖ ^ 2 = (x + t * d.re) ^ 2 + (t * d.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have h2 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h3 : HasDerivAt (fun t : ℝ => 1 + ((x + t * d.re) ^ 2 + (t * d.im) ^ 2))
      (2 * x * d.re) 0 :=
    ((((((hasDerivAt_id (0 : ℝ)).mul_const d.re).const_add x).pow 2).add
      (((hasDerivAt_id (0 : ℝ)).mul_const d.im).pow 2)).const_add 1).congr_deriv (by simp)
  have h4 : HasDerivAt (fun t : ℝ => (x + t * d : ℂ)) d 0 :=
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const d).const_add (x : ℂ)).congr_deriv (by simp)
  have h5 := ((h3.sqrt (by simp [(Real.sqrt_pos.1 h2).ne'])).inv (by simp [h2.ne'])).smul h4
  simp only [univUnitBall_apply, h1]
  refine h5.congr_deriv ?_
  have h6 : (√(1 + x ^ 2) : ℂ) ^ 2 = 1 + x ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Real.sqrt_pos.1 h2).le]
    simp
  have h7 : (√(1 + x ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
  have h8 : (x + (0 : ℝ) * d.re) ^ 2 + ((0 : ℝ) * d.im) ^ 2 = x ^ 2 := by ring
  rw [← h6]
  simp only [Pi.inv_apply, h8, Complex.real_smul]
  push_cast
  generalize (√(1 + x ^ 2) : ℂ) = q at *
  nth_rw 1 [← Complex.re_add_im d]
  field_simp
  linear_combination (d.re : ℂ) * h6

/-- The rings of the two solid tori. -/
private def ring (A : ℝ) : Set ℂ := {w | ‖w‖ ∈ Ioo (2 / A) (4 / A)}

/-- The rays that leave a solid torus. -/
private def rays (κ : ℂ ≃ₗᵢ[ℝ] ℂ) (c : ℂ) (R A e : ℝ) (v : R4) : Fin 3 → ℂ :=
  ![R * κ ⟨v 1, v 2⟩ / ‖(⟨v 1, v 2⟩ : ℂ)‖,
    c * univUnitBall (v 3 + (e * v 0 / (1 + v 3 ^ 2) : ℝ) * Complex.I : ℂ),
    c * (A * ‖(⟨v 1, v 2⟩ : ℂ)‖ - 3 : ℝ)]

variable {κ : ℂ ≃ₗᵢ[ℝ] ℂ} {c : ℂ} {R A e : ℝ}

private theorem interior_ring : interior (ring A) = ring A :=
  (isOpen_Ioo.preimage continuous_norm).interior_eq

/-- The rays lie over a circle. -/
private theorem norm_rays (hR : 0 ≤ R) {v : R4} (hv : (⟨v 1, v 2⟩ : ℂ) ≠ 0) :
    ‖rays κ c R A e v 0‖ = R := by
  refine (norm_div _ _).trans ?_
  rw [norm_mul, κ.norm_map, Complex.norm_real, Complex.norm_real, norm_norm,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hv), Real.norm_of_nonneg hR]

private theorem rays_mem_tube (hc : ‖c‖ = 1) (hR : R ∈ Ioo (1 / 2) 4) (hA : 0 < A) {v : R4}
    (hv : (⟨v 1, v 2⟩ : ℂ) ∈ ring A) : rays κ c R A e v ∈ tube := by
  obtain ⟨h1, h2⟩ := hv
  have h0 : (⟨v 1, v 2⟩ : ℂ) ≠ 0 := norm_pos_iff.1 ((div_pos two_pos hA).trans h1)
  rw [div_lt_iff₀' hA] at h1
  rw [lt_div_iff₀' hA] at h2
  refine ⟨by rwa [norm_rays (by linarith [hR.1]) h0], (norm_mul _ _).trans_lt ?_,
    (norm_mul _ _).trans_lt ?_⟩
  · rw [hc, one_mul]
    exact mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ _))
  · rw [hc, one_mul, Complex.norm_real]
    exact abs_lt.2 ⟨by linarith, by linarith⟩

private theorem contDiffAt_rays {v : R4} (hv : (⟨v 1, v 2⟩ : ℂ) ≠ 0) :
    ContDiffAt ℝ ∞ (rays κ c R A e) v := by
  have hr {g : R4 → ℝ} (hg : ContDiffAt ℝ ∞ g v) : ContDiffAt ℝ ∞ (fun v => (g v : ℂ)) v :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp v hg
  have h1 : ContDiff ℝ ∞ fun v : R4 => (⟨v 1, v 2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun v : R4 => (v 1, v 2))
  have h2 := h1.contDiffAt.norm ℝ hv
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · exact (contDiffAt_const.mul (κ.toContinuousLinearEquiv.contDiff.contDiffAt.comp v
      h1.contDiffAt)).mul ((hr h2).inv (by simpa using hv))
  · refine contDiffAt_const.mul (contDiff_univUnitBall.contDiffAt.comp v
      ((hr (by fun_prop)).add ((hr ?_).mul contDiffAt_const)))
    exact ContDiffAt.div (by fun_prop) (by fun_prop) (by positivity)
  · exact contDiffAt_const.mul (hr ((contDiffAt_const.mul h2).sub contDiffAt_const))

/-- The derivative of the rays in a direction in which only the middle coordinate changes. -/
private theorem fderiv_rays {v τ : R4} (hv : (⟨v 1, v 2⟩ : ℂ) ≠ 0) (h1 : τ 1 = 0) (h2 : τ 2 = 0)
    {d : ℂ} (h : ∀ t : ℝ, ((v 3 + t * τ 3 : ℝ) + (e * (v 0 + t * τ 0) /
      (1 + (v 3 + t * τ 3) ^ 2) : ℝ) * Complex.I : ℂ) = v 3 + t * d) :
    fderiv ℝ (rays κ c R A e) v τ = Pi.single 1
      (c * ((√(1 + v 3 ^ 2))⁻¹ ^ 3 * (d.re + d.im * (1 + v 3 ^ 2) * Complex.I))) := by
  rw [← ((contDiffAt_rays hv).differentiableAt (by simp)).lineDeriv_eq_fderiv]
  refine HasLineDerivAt.lineDeriv (hasDerivAt_pi.2 fun k => ?_)
  fin_cases k
  · refine (hasDerivAt_const (0 : ℝ) (rays κ c R A e v 0)).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    simp [rays, h1, h2]
  · have h3 := (hasDerivAt_univUnitBall (v 3) d).const_mul c
    simp only [← h] at h3
    exact h3
  · refine (hasDerivAt_const (0 : ℝ) (rays κ c R A e v 2)).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
    simp [rays, h1, h2]

/-- The rays are embedded as a closed subset of the tube. -/
private theorem exists_sheet (κ : ℂ ≃ₗᵢ[ℝ] ℂ) (hc : ‖c‖ = 1) (hR : R ∈ Ioo (1 / 2) 4) (hA : 0 < A)
    (he : |e| = 1) : ∃ f : wall (thickening (ring A)) → tube,
      (∀ p, (f p).1 = rays κ c R A e p.1.1) ∧ ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ f ∧
        IsClosedEmbedding f := by
  have hp (p : wall (thickening (ring A))) : (⟨p.1.1 1, p.1.1 2⟩ : ℂ) ∈ ring A :=
    interior_subset p.2
  have hp0 (p : wall (thickening (ring A))) : (⟨p.1.1 1, p.1.1 2⟩ : ℂ) ≠ 0 :=
    norm_pos_iff.1 ((div_pos two_pos hA).trans (hp p).1)
  let f (p : wall (thickening (ring A))) : tube :=
    ⟨rays κ c R A e p.1.1, rays_mem_tube hc hR hA (hp p)⟩
  have hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ f := contMDiff_opens_iff.2 fun p =>
    ContMDiffAt.comp (g := rays κ c R A e) p (contDiffAt_rays (hp0 p)).contMDiffAt
      ((ModelWithCorners.contMDiff (I := 𝓡∂ 4)).comp contMDiff_subtype_val p)
  -- the left inverse
  let y (z : tube) : ℂ := univUnitBall.symm (conj c * z.1 1)
  let w (z : tube) : ℂ := ((3 + (conj c * z.1 2).re) / A : ℝ) * κ.symm (z.1 0 / ‖z.1 0‖)
  have hn (z : ℂ) : ‖conj c * z‖ = ‖z‖ := by rw [norm_mul, RCLike.norm_conj, hc, one_mul]
  have hw (z : tube) : w z ∈ ring A := by
    obtain ⟨h2, h3⟩ := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt ((hn _).trans_lt z.2.2.2))
    have h4 : ‖w z‖ = (3 + (conj c * z.1 2).re) / A := by
      rw [norm_mul, κ.symm.norm_map, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (tube_apply_zero_ne_zero z)), mul_one,
        Real.norm_of_nonneg (div_nonneg (by linarith) hA.le)]
    change ‖w z‖ ∈ Ioo (2 / A) (4 / A)
    rw [h4]
    exact ⟨div_lt_div_of_pos_right (by linarith) hA, div_lt_div_of_pos_right (by linarith) hA⟩
  let g (z : tube) : wall (thickening (ring A)) :=
    ⟨⟨!₂[|(y z).im| * (1 + (y z).re ^ 2), (w z).re, (w z).im, (y z).re],
      mul_nonneg (abs_nonneg _) (by positivity)⟩, interior_ring.superset (hw z)⟩
  have hg : Continuous g := by
    have h1 (k : Fin 3) : Continuous fun z : tube => z.1 k :=
      (continuous_apply k).comp continuous_subtype_val
    have h2 : Continuous y := univUnitBall.continuousOn_symm.comp_continuous
      (continuous_const.mul (h1 1)) fun z => mem_ball_zero_iff.2 ((hn _).trans_lt z.2.2.1)
    have h3 : Continuous w := by
      refine (Complex.continuous_ofReal.comp ((continuous_const.add (Complex.continuous_re.comp
        (continuous_const.mul (h1 2)))).div_const A)).mul (κ.symm.continuous.comp ((h1 0).div
          (Complex.continuous_ofReal.comp (h1 0).norm) fun z => ?_))
      simpa using tube_apply_zero_ne_zero z
    have h4 := Complex.continuous_re.comp h2
    refine Continuous.subtype_mk (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => ?_)) _) _
    fin_cases k
    exacts [(Complex.continuous_im.comp h2).abs.mul (continuous_const.add (h4.pow 2)),
      Complex.continuous_re.comp h3, Complex.continuous_im.comp h3, h4]
  have hgf : Function.LeftInverse g f := fun p => by
    have hc' (z : ℂ) : conj c * (c * z) = z := by
      rw [← mul_assoc, Complex.conj_mul', hc]
      simp
    have h1 : y (f p) = p.1.1 3 + (e * p.1.1 0 / (1 + p.1.1 3 ^ 2) : ℝ) * Complex.I :=
      (congrArg univUnitBall.symm (hc' _)).trans (univUnitBall.left_inv (mem_univ _))
    have h2 : w (f p) = ⟨p.1.1 1, p.1.1 2⟩ := by
      have h3 : ‖(f p).1 0‖ = R :=
        norm_rays (κ := κ) (c := c) (A := A) (e := e) (by linarith [hR.1]) (hp0 p)
      have h4 : conj c * (f p).1 2 = (A * ‖(⟨p.1.1 1, p.1.1 2⟩ : ℂ)‖ - 3 : ℝ) := hc' _
      have h5 : (f p).1 0 = R * κ ⟨p.1.1 1, p.1.1 2⟩ / ‖(⟨p.1.1 1, p.1.1 2⟩ : ℂ)‖ := rfl
      have h6 := hp0 p
      change ((3 + (conj c * (f p).1 2).re) / A : ℝ) * κ.symm ((f p).1 0 / ‖(f p).1 0‖) = _
      rw [h3, h4, h5]
      generalize (⟨p.1.1 1, p.1.1 2⟩ : ℂ) = q at *
      have h7 : (R * κ q / ‖q‖ / R : ℂ) = ‖q‖⁻¹ • κ q := by
        have h9 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hR.1])
        rw [Complex.real_smul, Complex.ofReal_inv]
        field_simp
      rw [h7, map_smul, κ.symm_apply_apply, Complex.ofReal_re, add_sub_cancel,
        mul_div_cancel_left₀ _ hA.ne', Complex.real_smul, Complex.ofReal_inv,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h6))]
    have h3 : (y (f p)).re = p.1.1 3 := by
      rw [h1, Complex.add_re, Complex.re_ofReal_mul]
      simp
    refine Subtype.ext (Subtype.ext ?_)
    ext k
    fin_cases k
    · change |(y (f p)).im| * (1 + (y (f p)).re ^ 2) = p.1.1 0
      have h4 : 0 < 1 + p.1.1 3 ^ 2 := by positivity
      have h5 : (y (f p)).im = e * p.1.1 0 / (1 + p.1.1 3 ^ 2) := by
        rw [h1, Complex.add_im, Complex.im_ofReal_mul]
        simp
      rw [h3, h5, abs_div, abs_mul, he, one_mul, abs_of_nonneg p.1.2, abs_of_pos h4,
        div_mul_cancel₀ _ h4.ne']
    · exact congrArg Complex.re h2
    · exact congrArg Complex.im h2
    · exact h3
  exact ⟨f, fun _ => rfl, hf, hgf.isClosedEmbedding hg hf.continuous⟩

private theorem vertical_ne_zero : vertical ≠ 0 := fun h => by
  simpa [vertical] using congrArg (fun v : R3 => v 2) h

/-- **The four-chain of a solid torus** does not depend on the almost complex structure, as long as
this is multiplication by `i` in the middle coordinate. -/
private theorem exists_isFourChain (κ : ℂ ≃ₗᵢ[ℝ] ℂ) (hc : ‖c‖ = 1) (hR : R ∈ Ioo (1 / 2) 4)
    (hA : 0 < A) {i : thickening (ring A) → tube}
    (hi : ∀ m, (i m).1 = rays κ c R A 0 (edgeLinear m)) {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    (hσ : σ.IsLagrangianEmbedding (𝓡 3) i) :
    ∃ f g : wall (thickening (ring A)) → tube, (∀ p, ‖(f p).1 0‖ = R ∧ ‖(g p).1 0‖ = R) ∧
      ∀ J : EndoField (Fin 3 → ℂ) tube, IsAlmostComplexStructure J → σ.IsTamed J →
        (∀ z (w : ℂ), J z (Pi.single 1 w : Fin 3 → ℂ) =
          (Pi.single 1 (Complex.I * w) : Fin 3 → ℂ)) →
        IsFourChain J i ((Manifold.Orientation.euclidean 3).restrictOpens _) (fun _ => vertical)
          ((halfOrientation.restrictOpens (wall _)).sum (halfOrientation.restrictOpens (wall _)))
          (Sum.elim f g) (Sum.map (wallEdge _) (wallEdge _)) := by
  have hp0 (p : wall (thickening (ring A))) : (⟨p.1.1 1, p.1.1 2⟩ : ℂ) ≠ 0 :=
    norm_pos_iff.1 ((div_pos two_pos hA).trans (interior_subset (s := ring A) p.2).1)
  have h0 (m : thickening (ring A)) : edgeLinear m.1 0 = 0 := congrFun (edgeLinear_apply m.1) 0
  have key {e : ℝ} {f : wall (thickening (ring A)) → tube}
      (hf : ∀ p, (f p).1 = rays κ c R A e p.1.1) (hfs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ f)
      (hfe : IsClosedEmbedding f) :
      (∀ m, f (wallEdge _ m) = i m) ∧ (∀ p, f p ∈ range i → p.1.1 0 = 0) ∧
        ∀ J : EndoField (Fin 3 → ℂ) tube, (∀ z (w : ℂ), J z (Pi.single 1 w : Fin 3 → ℂ) =
          (Pi.single 1 (Complex.I * w) : Fin 3 → ℂ)) →
        ∀ m, (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) f (wallEdge _ m)
            (EuclideanSpace.single 0 1 + edgeLinear 0)) =
          e • turnedField (IM := 𝓡 3) J i (fun _ => vertical) m := by
    have h1 (m : thickening (ring A)) : f (wallEdge _ m) = i m := by
      refine Subtype.ext ((hf _).trans (Eq.trans ?_ (hi m).symm))
      change rays κ c R A e (edgeLinear m.1) = _
      simp [rays, h0]
    refine ⟨h1, ?_, fun J hJ m => ?_⟩
    · rintro p ⟨m, hm⟩
      rw [← hfe.injective ((h1 m).trans hm)]
      exact h0 m
    have hv : (⟨edgeLinear m.1 1, edgeLinear m.1 2⟩ : ℂ) ≠ 0 := hp0 (wallEdge _ m)
    have h2 (v : R4) : (show R4 →L[ℝ] Fin 3 → ℂ from
        mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) f (wallEdge _ m)) v =
          fderiv ℝ (rays κ c R A e) (edgeLinear m.1) v := by
      have h3 := (hasMFDerivAt_comp_val (A := id) differentiableAt_id
        (hfs.mdifferentiableAt (x := wallEdge _ m) (by simp))).mfderiv
      have h4 := (hasMFDerivAt_wall (V := wall (thickening (ring A))) (p := wallEdge _ m)
        ((contDiffAt_rays (κ := κ) (c := c) (R := R) (A := A) (e := e) hv).differentiableAt
          (by simp)).hasFDerivAt).mfderiv
      have h5 : (fun q => id (f q).1) = fun q => rays κ c R A e q.1.1 := funext hf
      rw [fderiv_id, h5] at h3
      exact DFunLike.congr_fun (h3.symm.trans h4) v
    have h3 (v : R3) : (show R3 →L[ℝ] Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) i m) v =
        fderiv ℝ (rays κ c R A e) (edgeLinear m.1) (edgeLinear v) := by
      have h4 := mfderiv_comp m (hfs.mdifferentiableAt (x := wallEdge _ m) (by simp))
        (contMDiff_wallEdge.mdifferentiableAt (by simp))
      rw [show f ∘ wallEdge _ = i from funext h1] at h4
      exact (DFunLike.congr_fun h4 v).trans ((h2 _).trans (congrArg _ (mfderiv_wallEdge m v)))
    let q : ℝ := (√(1 + edgeLinear m.1 3 ^ 2))⁻¹ ^ 3
    have h5 : fderiv ℝ (rays κ c R A e) (edgeLinear m.1) (EuclideanSpace.single 0 1) =
        Pi.single 1 (c * (q * (e * Complex.I))) := by
      refine (fderiv_rays hv (by simp) (by simp)
        (d := (e / (1 + edgeLinear m.1 3 ^ 2) : ℝ) * Complex.I) fun t => ?_).trans ?_
      · simp [h0]
        ring
      · have h7 : (1 + edgeLinear m.1 3 ^ 2 : ℂ) ≠ 0 := by
          norm_cast
          positivity
        rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
          mul_one, Complex.ofReal_zero, zero_add]
        push_cast [q]
        rw [div_mul_cancel₀ _ h7]
    have h6 : fderiv ℝ (rays κ c R A e) (edgeLinear m.1) (edgeLinear vertical) =
        Pi.single 1 (c * q) := by
      refine (fderiv_rays hv (by simp [edgeLinear_apply, vertical])
        (by simp [edgeLinear_apply, vertical]) (d := 1) fun t => ?_).trans ?_
      · simp [h0, edgeLinear_apply, vertical]
      · simp [q]
    have h7 : turnedField (IM := 𝓡 3) J i (fun _ => vertical) m =
        (Pi.single 1 (Complex.I * (c * q)) : Fin 3 → ℂ) :=
      (congrArg (J (i m)) ((h3 vertical).trans h6)).trans (hJ _ _)
    rw [h7, ← Pi.single_smul]
    refine (h2 _).trans ((congrArg _ ?_).trans (h5.trans (congrArg _ ?_)))
    · exact (congrArg (EuclideanSpace.single 0 1 + ·) (map_zero edgeLinear)).trans (add_zero _)
    · rw [Complex.real_smul]
      ring
  obtain ⟨f, hf, hfs, hfe⟩ := exists_sheet κ hc hR hA (e := 1) (by simp)
  obtain ⟨g, hg, hgs, hge⟩ := exists_sheet κ hc hR hA (e := -1) (by simp)
  obtain ⟨f1, f2, f3⟩ := key hf hfs hfe
  obtain ⟨g1, g2, g3⟩ := key hg hgs hge
  have hR0 : 0 ≤ R := by linarith [hR.1]
  exact ⟨f, g, fun p => ⟨by rw [hf, norm_rays hR0 (hp0 p)], by rw [hg, norm_rays hR0 (hp0 p)]⟩,
    fun J hJ' hσJ hJ => isFourChain_sumElim hJ' hσJ hσ
      (contMDiff_opens_vectorField (contMDiff_modelSpace_constField (𝓡 3) vertical))
      (fun _ => vertical_ne_zero) hfs hgs hfe.isProperMap hge.isProperMap f1 g1 f2 g2
      (fun m => ⟨0, (f3 J hJ m).trans (one_smul _ _)⟩)
      fun m => ⟨0, (g3 J hJ m).trans (neg_one_smul _ _)⟩⟩

/-- **Four-chains for the two solid tori**, which do not meet the curves between the tori. -/
theorem exists_chainSystem_tube {l : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hl0 : ∀ t, 0 < l t) :
    ∃ C : ChainSystem tubeIndex (fun t => productStructure (l t) 1) tubeBrane,
      (∀ t (m : thickening tubeRegion), C.direction (t, 0) m = vertical) ∧
        ∀ t (u : BareMap (range tubeBrane)) k,
          (∀ p ∈ (𝓡∂ 2).interior u.carrier, ‖(u.toFun p).1 0‖ ∈ Ioo 1 2) →
            C.hits k (t, 0) u univ = 0 := by
  -- the two tori
  let κ : Fin 2 → ℂ ≃ₗᵢ[ℝ] ℂ := ![Complex.conjLIE, .refl ℝ ℂ]
  let c : Fin 2 → ℂ := ![1, -Complex.I]
  let R : Fin 2 → ℝ := ![1, 2]
  let A : Fin 2 → ℝ := ![8, 2]
  have hR : Function.Injective R := by
    intro j k h
    fin_cases j <;> fin_cases k <;> first | rfl | norm_num [R] at h
  have hm (m : R3) (k) : m ∈ thickening (ring (A k)) ↔ ‖shadow m‖ ∈ Ioo (2 / A k) (4 / A k) :=
    Set.ext_iff.1 interior_ring (shadow m)
  have hp' : ∀ m ∈ thickening tubeRegion, ∀ k,
      m ∈ thickening (ring (A k)) ↔ tubeIndex m = k := by
    intro m h k
    rw [hm, tubeIndex]
    have h1 : ‖shadow m‖ ∈ Ioo (1 / 4) (1 / 2) ∪ Ioo 1 2 :=
      isOpen_tubeRegion.interior_eq.subset h
    fin_cases k <;> rcases h1 with h1 | h1 <;> norm_num [A] <;>
      exact ⟨fun h => by linarith [h.1, h.2, h1.1], fun h =>
        ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩⟩
  have hp (k) : thickening (ring (A k)) ≤ thickening tubeRegion := by
    intro m h
    rw [hm] at h
    refine isOpen_tubeRegion.interior_eq.superset ?_
    fin_cases k <;> norm_num [A] at h
    · exact Or.inl h
    · exact Or.inr h
  have hi (k) (m : thickening (ring (A k))) :
      (tubeBrane ⟨m, hp k m.2⟩).1 = rays (κ k) (c k) (R k) (A k) 0 (edgeLinear m) := by
    have h1 := (hm m k).1 m.2
    have h2 (x : ℝ) : (univUnitBall (x : ℂ) : ℂ) = (univUnitBall x : ℝ) := by
      simp [univUnitBall_apply]
    have h3 : (⟨edgeLinear m.1 1, edgeLinear m.1 2⟩ : ℂ) = shadow m.1 := rfl
    rw [rays, h3]
    rcases tubeBrane_apply ⟨m, hp k m.2⟩ with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> fin_cases k
    · refine h5.trans (funext fun j => ?_)
      fin_cases j <;> simp [κ, c, R, A, h2, edgeLinear_apply]
    · norm_num [A] at h1
      linarith [h1.1, h4.2]
    · norm_num [A] at h1
      linarith [h1.2, h4.1]
    · refine h5.trans (funext fun j => ?_)
      fin_cases j <;> simp [κ, c, R, A, h2, edgeLinear_apply]
  -- their chains
  have hU : ∀ z ∈ tube, z 0 ≠ 0 := fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩
  obtain ⟨σ, hσ⟩ := exists_isProductForm hU one_pos one_pos
  obtain ⟨hic, hL⟩ := isLagrangianEmbedding_tubeBrane hσ
  have hJs := isSmoothFamily_productStructure hU hl hl0 (ρ := fun _ => 1) contDiff_const
    fun _ _ => one_pos
  have hσJ (t) : σ.IsTamed (productStructure (l t) 1) :=
    isTamed_productStructure hU (hl0 t) (fun _ => one_pos) hσ (hJs t).isAlmostComplexStructure
  choose f g hfg hC' using fun k => exists_isFourChain (κ k) (c := c k) (R := R k)
    (by fin_cases k <;> simp [c]) (by fin_cases k <;> norm_num [R]) (by fin_cases k <;> simp [A])
    (hi k) (isLagrangianEmbedding_part hL (hp k))
  have hJ (t : ℝ) (z : tube) (w : ℂ) : productStructure (l t) 1 z (Pi.single 1 w : Fin 3 → ℂ) =
      (Pi.single 1 (Complex.I * w) : Fin 3 → ℂ) := by
    have hI : stretch 1 w = Complex.I * w := by
      rw [stretch_apply]
      apply Complex.ext <;> simp
    refine (productStructure_apply (l t) 1 z _).trans (funext fun j => ?_)
    fin_cases j <;> simp [hI]
  have hC (k t) := hC' k _ (hJs t).isAlmostComplexStructure (hσJ t) (hJ t)
  let C (k : Fin 2) (t : ℝ) : FourChain (productStructure (l t) 1)
      (fun m : thickening (ring (A k)) => tubeBrane ⟨m, hp k m.2⟩)
      ((Manifold.Orientation.euclidean 3).restrictOpens _) (fun _ => vertical) :=
    { hC k t with
      carrier := _
      orientation := _
      toFun := _
      edge := _ }
  have hF (k) : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ (Sum.elim (f k) (g k)) :=
    (hC k 0).contMDiff
  have hF' (k) : IsProperMap (Sum.elim (f k) (g k)) := (hC k 0).isProperMap
  have hn (k) : ∀ w, ‖(Sum.elim (f k) (g k) w).1 0‖ = R k :=
    Sum.rec (fun p => (hfg k p).1) fun p => (hfg k p).2
  -- the system
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3).tangent ∞ fun q : ℝ × thickening tubeRegion =>
      (⟨q.2, vertical⟩ : TangentBundle (𝓡 3) (thickening tubeRegion)) :=
    (contMDiff_opens_vectorField (contMDiff_modelSpace_constField (𝓡 3) vertical)).comp
      contMDiff_snd
  have hr : IsOpenEmbedding fun z : tube => coordinateRoom z := isOpenEmbedding_coordinateRoom
  obtain ⟨S, hS, hSd, hSh⟩ := exists_chainSystem (part := tubeIndex)
    (FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hL.1) hic
    hJs (fun t m x y h => eq_zero_of_threefoldDeriv_eq hL (hσJ t) h)
    hr contMDiff_coordinateRoom (fun t => preserves_coordinateRoom (hl0 t) (fun _ => one_pos) hU)
    (v := fun _ _ => vertical) hv
    (fun _ _ => vertical_ne_zero) hp hp' C (fun k t => Diffeomorph.refl (𝓡∂ 4)
      (wall (thickening (ring (A k))) ⊕ wall (thickening (ring (A k)))) ∞)
    (fun _ _ => Orientation.preservesAt_id _) (fun k => (hF k).comp contMDiff_snd)
    (fun k => isProperMap_id.prodMap (hF' k)) fun k t w m hm h => by
      have h1 : Sum.elim (f (tubeIndex m)) (g (tubeIndex m)) _ = tubeBrane m :=
        (hC (tubeIndex m) 0).apply_edge (Sum.inl ⟨m, (hp' m m.2 _).2 rfl⟩)
      have h2 : R k = R (tubeIndex m) := by rw [← hn k w, ← hn (tubeIndex m), h1, ← h]
      exact hm (hR h2.symm)
  refine ⟨S, hSd, fun t u k hu => ?_⟩
  rw [hSh]
  refine HasHits.hitNumber_eq isOpen_univ (hr.continuous.comp u.continuous_toFun).continuousOn
    (hr.continuous.comp (hF k).continuous) ((hasHits_empty_iff.2 rfl).mono (empty_subset _) ?_)
  rintro ⟨p, w⟩ ⟨⟨-, hpi⟩, -, h⟩
  have h1 := hu p hpi
  rw [hr.injective h] at h1
  have h2 : R k ∈ Ioo (1 : ℝ) 2 := hn k w ▸ h1
  fin_cases k <;> norm_num [R] at h2

end BareCurves
