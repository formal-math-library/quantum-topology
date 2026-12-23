/-
The densities of two-forms on maps of the plane.
-/
import Canon.Lemmas.EmbeddedContact.Index.PlaneCoord
import Canon.Lemmas.EmbeddedContact.Stable.CurveEquation
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ChartPartition
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscFamily
import Canon.Lemmas.Manifold.DifferentialForm.OneFormSum

/-!
# Densities along maps of the plane

The two-form `g ds ∧ α + h dα` on the product of the line with a contact manifold has a density on
each map of the plane. In other complex coordinates it changes by the determinant. Where the map is
smooth it is a sum of determinants of functions.

## Main results

* `EmbeddedContact.tamingDensity_comp`: densities in other complex coordinates.
* `EmbeddedContact.exists_tamingDensity_eq`: densities in terms of functions.
* `EmbeddedContact.continuousOn_tamingDensity`: densities are continuous.
* `EmbeddedContact.exists_tamingDensity_eq_sum`: the form `c α` for a function `c` on the line.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter Metric MeasureTheory Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {φ : ℂ → ℝ × M} {ζ : ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of the height along a map of the plane. -/
theorem hasFDerivAt_comp_fst (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ ζ) :
    HasFDerivAt (fun z => (φ z).1) ((planeMap ∅ φ).heightDeriv ζ) ζ :=
  hasMFDerivAt_iff_hasFDerivAt.1 (mdifferentiableAt_fst.comp ζ hφ).hasMFDerivAt

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a function on `M` along a map of the plane. -/
theorem hasFDerivAt_comp_snd (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ ζ) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (φ ζ).2) :
    HasFDerivAt (fun z => f (φ z).2)
      ((mvfderiv (𝓡 3) f (φ ζ).2).comp ((planeMap ∅ φ).projDeriv ζ)) ζ := by
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (φ z).2) ζ ((planeMap ∅ φ).projDeriv ζ) :=
    (mdifferentiableAt_snd.comp ζ hφ).hasMFDerivAt
  exact hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp ζ hf.hasMFDerivAt h2)

/-- The form on two combinations of two vectors. -/
theorem tamingForm_smul_add_smul (a b : ℝ) (x : M) (v w : ℝ × Space) (p q p' q' : ℝ) :
    tamingForm α a b x (p • v + q • w) (p' • v + q' • w) =
      (p * q' - q * p') * tamingForm α a b x v w := by
  have h1 (v : Space) : α x (fun _ => v) = contactCovector α x v := (contactCovector_apply x v).symm
  have h2 : Manifold.extDeriv (𝓡 3) α x ![p • v.2 + q • w.2, p' • v.2 + q' • w.2] =
      (p * q' - q * p') * Manifold.extDeriv (𝓡 3) α x ![v.2, w.2] :=
    form_smul_add_smul (E := Space) _ _ _ _ _ _ _
  simp only [tamingForm, h1, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, h2, map_add,
    map_smul, smul_eq_mul]
  ring

/-- **Densities in other complex coordinates.** -/
theorem tamingDensity_comp {g h : ℝ × M → ℝ} {ψ : ℂ → ℝ × M} {T : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {ζ : ℂ}
    (hψ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ψ (T ζ)) (hT : HasFDerivAt T L ζ)
    (hL : L Complex.I = Complex.I * L 1) :
    tamingDensity α g h (ψ ∘ T) ζ = |L.det| • tamingDensity α g h ψ (T ζ) := by
  have h1 (v : ℂ) :
      curveDeriv (planeMap ∅ (ψ ∘ T)) ζ v = curveDeriv (planeMap ∅ ψ) (T ζ) (L v) := by
    refine (pairDeriv_comp hψ hT.differentiableAt.mdifferentiableAt v).trans
      (congrArg (pairDeriv ψ (T ζ)) ?_)
    exact DFunLike.congr_fun (mfderiv_eq_fderiv.trans hT.fderiv) v
  have h2 : L.det = (L 1).re ^ 2 + (L 1).im ^ 2 := by
    rw [← FloerTheory.BorderedNice.jacobian_eq_det, FloerTheory.BorderedNice.jacobian, hL]
    simp
    ring
  let B := curveDeriv (planeMap ∅ ψ) (T ζ)
  have h3 (z : ℂ) : B z = z.re • B 1 + z.im • B Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg B (Complex.ext (by simp) (by simp))
  rw [tamingDensity, h1, h1, h2, abs_of_nonneg (by positivity), hL]
  refine (congrArg₂ (tamingForm α _ _ _) (h3 (L 1)) (h3 (Complex.I * L 1))).trans
    ((tamingForm_smul_add_smul ..).trans (congrArg₂ (· * ·) ?_ rfl))
  simp
  ring

/-- Densities on a smaller disc. -/
theorem tamingDensity_add_mul {g h : ℝ × M → ℝ} {z : ℂ} {ρ : ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ (z + ρ * ζ)) :
    tamingDensity α g h (fun ζ => φ (z + ρ * ζ)) ζ =
      ρ ^ 2 * tamingDensity α g h φ (z + ρ * ζ) := by
  have h1 : HasFDerivAt (fun ζ : ℂ => z + ρ * ζ) (ρ • ContinuousLinearMap.id ℝ ℂ) ζ := by
    simpa only [Pi.smul_apply, id, Complex.real_smul] using
      ((hasFDerivAt_id ζ).const_smul ρ).const_add z
  refine (tamingDensity_comp (T := fun ζ : ℂ => z + ρ * ζ) hφ h1 (by simp [mul_comm])).trans ?_
  simp [ContinuousLinearMap.det]

/-- If the density of `dα` vanishes, then so does `dα` on the tangent vectors. -/
theorem extDeriv_projDeriv_eq_zero_of_tamingDensity (h : tamingDensity α 0 1 φ ζ = 0) (v w : ℂ) :
    Manifold.extDeriv (𝓡 3) α (φ ζ).2
      ![(planeMap ∅ φ).projDeriv ζ v, (planeMap ∅ φ).projDeriv ζ w] = 0 := by
  let B := curveDeriv (planeMap ∅ φ) ζ
  have h1 (v : ℂ) : B v = v.re • B 1 + v.im • B Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg B (Complex.ext (by simp) (by simp))
  have h2 := tamingForm_smul_add_smul (α := α) 0 1 (φ ζ).2 (B 1) (B Complex.I) v.re v.im w.re w.im
  rw [← h1, ← h1] at h2
  change Manifold.extDeriv (𝓡 3) α (φ ζ).2 ![(B v).2, (B w).2] = 0
  simpa [tamingForm] using h2.trans (congrArg (_ * ·) h)

/-- Densities depend on the maps near the point. -/
theorem tamingDensity_congr {g h : ℝ × M → ℝ} {ψ : ℂ → ℝ × M}
    (hφ : φ =ᶠ[𝓝 ζ] ψ) :
    tamingDensity α g h φ ζ = tamingDensity α g h ψ ζ := by
  have h1 (v : ℂ) : curveDeriv (planeMap ∅ φ) ζ v = curveDeriv (planeMap ∅ ψ) ζ v :=
    congrFun (pairDeriv_congr hφ) v
  rw [tamingDensity, tamingDensity, h1, h1, hφ.eq_of_nhds]

variable [T2Space M] [CompactSpace M]

/-- **Densities in terms of functions**: the form `a ds ∧ α + b dα` along a map of the plane. -/
theorem exists_tamingDensity_eq (hα : Manifold.IsSmoothForm (𝓡 3) α) :
    ∃ (ι : Type u) (_ : Fintype ι) (f g : ι → C^∞⟮𝓡 3, M; ℝ⟯), ∀ (a b : ℝ × M → ℝ) φ ζ,
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ ζ → tamingDensity α a b φ ζ =
        ∑ i, (a (φ ζ) * f i (φ ζ).2 * planeJacobian (fun z => (φ z).1) (fun z => g i (φ z).2) ζ +
          b (φ ζ) * planeJacobian (fun z => f i (φ z).2) (fun z => g i (φ z).2) ζ) := by
  obtain ⟨ι, hι, f, g, h1, h2⟩ := Manifold.exists_eq_sum_mul_mvfderiv hα
  refine ⟨ι, hι, f, g, fun a b φ ζ hφ => ?_⟩
  let P (v : ℂ) : Space := (planeMap ∅ φ).projDeriv ζ v
  let D (f : C^∞⟮𝓡 3, M; ℝ⟯) (v : ℂ) : ℝ := mvfderiv (𝓡 3) f (φ ζ).2 (P v)
  have h3 (f : C^∞⟮𝓡 3, M; ℝ⟯) (v : ℂ) : fderiv ℝ (fun z => f (φ z).2) ζ v = D f v :=
    DFunLike.congr_fun (hasFDerivAt_comp_snd hφ (f.contMDiff.mdifferentiable (by simp) _)).fderiv v
  have h5 (v : ℂ) : α (φ ζ).2 (fun _ => P v) = ∑ i, f i (φ ζ).2 * D (g i) v := h1 _ _
  have h6 : Manifold.extDeriv (𝓡 3) α (φ ζ).2 ![P 1, P Complex.I] =
      ∑ i, (D (f i) 1 * D (g i) Complex.I - D (f i) Complex.I * D (g i) 1) := h2 _ _ _
  simp only [planeJacobian, h3, (hasFDerivAt_comp_fst hφ).fderiv]
  change a (φ ζ) * ((planeMap ∅ φ).heightDeriv ζ 1 * α (φ ζ).2 (fun _ => P Complex.I) -
    (planeMap ∅ φ).heightDeriv ζ Complex.I * α (φ ζ).2 fun _ => P 1) +
      b (φ ζ) * Manifold.extDeriv (𝓡 3) α (φ ζ).2 ![P 1, P Complex.I] = _
  rw [h5, h5, h6, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Densities are continuous.** -/
theorem continuousOn_tamingDensity (hα : Manifold.IsSmoothForm (𝓡 3) α) {a b : ℝ × M → ℝ}
    (ha : Continuous a) (hb : Continuous b) {U : Set ℂ} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ φ U) :
    ContinuousOn (tamingDensity α a b φ) U := by
  obtain ⟨ι, hι, f, g, h1⟩ := exists_tamingDensity_eq hα
  have h2 : ContDiffOn ℝ ∞ (fun z => (φ z).1) U :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn hφ)
  have h3 (f : C^∞⟮𝓡 3, M; ℝ⟯) : ContDiffOn ℝ ∞ (fun z => f (φ z).2) U :=
    contMDiffOn_iff_contDiffOn.1 ((f.contMDiff.comp contMDiff_snd).comp_contMDiffOn hφ)
  have h4 := hφ.continuousOn
  refine ContinuousOn.congr (f := fun ζ => ∑ i, (a (φ ζ) * f i (φ ζ).2 *
    planeJacobian (fun z => (φ z).1) (fun z => g i (φ z).2) ζ +
      b (φ ζ) * planeJacobian (fun z => f i (φ z).2) (fun z => g i (φ z).2) ζ))
    (continuousOn_finsetSum _ fun i _ => ?_) fun ζ hζ =>
      h1 a b φ ζ ((hφ.contMDiffAt (hU.mem_nhds hζ)).mdifferentiableAt (by simp))
  exact (((ha.comp_continuousOn h4).mul (h3 (f i)).continuousOn).mul
    (continuousOn_planeJacobian hU h2 (h3 (g i)))).add ((hb.comp_continuousOn h4).mul
      (continuousOn_planeJacobian hU (h3 (f i)) (h3 (g i))))

/-- **The form `c α`** for a function `c` on the line with compact support, as a sum of functions
times differentials. -/
theorem exists_tamingDensity_eq_sum (hα : Manifold.IsSmoothForm (𝓡 3) α) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hc' : HasCompactSupport c) :
    ∃ (ι : Type u) (_ : Fintype ι) (F G : ι → ℝ × M → ℝ), (∀ i,
      (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (F i) ∧ HasCompactSupport (F i)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (G i) ∧ HasCompactSupport (G i)) ∧
      ∀ φ ζ, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) φ ζ →
        tamingDensity α (fun x => deriv c x.1) (fun x => c x.1) φ ζ =
          ∑ i, planeJacobian (F i ∘ φ) (G i ∘ φ) ζ := by
  obtain ⟨ι, hι, f, g, h1⟩ := exists_tamingDensity_eq hα
  obtain ⟨ρ, hρ, hρ', hρ1⟩ : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      ∀ s ∈ tsupport c, ρ =ᶠ[𝓝 s] 1 := by
    obtain ⟨R, hR, h3⟩ := hc'.isCompact.isBounded.subset_ball_lt 0 0
    let ρ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
    refine ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, fun s hs => ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (h3 hs)] with t ht using
      ρ.one_of_mem_closedBall (ball_subset_closedBall ht)
  have h3 {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc' : HasCompactSupport c) (f : C^∞⟮𝓡 3, M; ℝ⟯) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ × M => c x.1 * f x.2) ∧
        HasCompactSupport fun x : ℝ × M => c x.1 * f x.2 :=
    ⟨(hc.contMDiff.comp contMDiff_fst).mul (f.contMDiff.comp contMDiff_snd),
      .intro (hc'.isCompact.prod isCompact_univ) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := c) fun h => hx ⟨h, mem_univ _⟩, zero_mul]⟩
  refine ⟨ι, hι, fun i x => c x.1 * f i x.2, fun i x => ρ x.1 * g i x.2, fun i =>
    ⟨h3 hc hc' (f i), h3 hρ hρ' (g i)⟩, fun φ ζ hφ => (h1 _ _ φ ζ hφ).trans
      (Finset.sum_congr rfl fun i _ => ?_)⟩
  have hs := (hasFDerivAt_comp_fst hφ).continuousAt
  by_cases h0 : (φ ζ).1 ∈ tsupport c
  · have h4 : (fun x : ℝ × M => ρ x.1 * g i x.2) ∘ φ =ᶠ[𝓝 ζ] fun z => g i (φ z).2 := by
      filter_upwards [hs.eventually (hρ1 _ h0)] with z hz
      simp only [Function.comp_apply, hz, Pi.one_apply, one_mul]
    have h5 := ((hc.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt ζ
      (hasFDerivAt_comp_fst hφ)).mul
        (hasFDerivAt_comp_snd hφ ((f i).contMDiff.mdifferentiable (by simp) _))
    have h6 : ((fun x : ℝ × M => c x.1 * f i x.2) ∘ φ) =
      (c ∘ fun z => (φ z).1) * fun z => f i (φ z).2 := rfl
    rw [planeJacobian_congr EventuallyEq.rfl h4]
    simp only [planeJacobian, h6, h5.fderiv, (hasFDerivAt_comp_fst hφ).fderiv,
      (hasFDerivAt_comp_snd hφ ((f i).contMDiff.mdifferentiable (by simp) _)).fderiv]
    simp
    ring
  · have h4 : (fun x : ℝ × M => c x.1 * f i x.2) ∘ φ =ᶠ[𝓝 ζ] fun _ => 0 := by
      filter_upwards [hs.eventually (notMem_tsupport_iff_eventuallyEq.1 h0)] with z hz
      simp only [Function.comp_apply, hz, Pi.zero_apply, zero_mul]
    have h5 : deriv c (φ ζ).1 = 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 h0).deriv_eq.trans (deriv_const _ _)
    rw [planeJacobian_congr h4 EventuallyEq.rfl, h5, image_eq_zero_of_notMem_tsupport h0]
    simp [planeJacobian]

end EmbeddedContact
