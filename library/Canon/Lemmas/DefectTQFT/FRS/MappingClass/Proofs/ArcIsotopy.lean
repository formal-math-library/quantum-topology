/-
Isotopies of surfaces that carry an arc to an arc.
-/
import Canon.Lemmas.Checks.Surface.Proofs.RelArcs
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.GermIsotopy
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Rays
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.ImplantDiffeotopy

/-!
# From arc to arc

Two smooth arcs on a surface which start at the same point in the same direction agree near this
point after a small isotopy which keeps the point and the direction.  The arcs may lie in the
boundary.

## Main results

* `Surface.exists_isotopy_map_arc`: inner arcs.
* `Surface.exists_isotopy_map_boundary_arc`: arcs in the boundary.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **From arc to arc**, near an inner point. -/
theorem exists_isotopy_map_arc {a b : ℝ → S} (ha : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ a)
    (hb : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ b) {p : S} (hp : (𝓡∂ 2).IsInteriorPoint p) (hap : a 0 = p)
    (hbp : b 0 = p) {u : EuclideanSpace ℝ (Fin 2)} (hu0 : u ≠ 0)
    (hu : ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) a 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = c • u)
    (hv : ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) b 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = c • u)
    {U : Set S} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ ψ : ℝ → S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S => ψ z.1 z.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡∂ 2) S ∞ ∧ (∀ x ∉ U, ∀ᶠ y in 𝓝 x, ∀ t, ψ t y = y) ∧
      (∀ t, ψ t p = p ∧ ∃ d > (0 : ℝ),
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) p u : EuclideanSpace ℝ (Fin 2)) = d • u) ∧
      ∀ᶠ s in 𝓝 0, ψ 1 (a s) = b s := by
  subst hap
  obtain ⟨c, hc, hu⟩ := hu
  obtain ⟨d, hd, hv⟩ := hv
  have hne : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) a 0 (1 : ℝ) ≠ 0 := fun h =>
    smul_ne_zero hc.ne' hu0 (hu.symm.trans h)
  obtain ⟨P, hP, hPa⟩ :=
    Published2.Links.SmoothPoints.exists_partialDiffeomorph_eq_curve ha hne hp
  have hP0 : P 0 = a 0 := by simpa using hPa.self_of_nhds
  have hat : a 0 ∈ P.target := hP0 ▸ P.map_source hP
  have hof : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) :=
    Complex.continuous_ofReal.tendsto' 0 0 rfl
  -- the second arc in the parameter of the first
  let β : ℝ → ℂ := fun s => P.symm (b s)
  have hDs : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) P.symm (a 0) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) P.symm (a 0)) :=
    ((P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds hat)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) P.symm (a 0) with hD
  have hDu : c • D u = 1 := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (P.symm ∘ a) 0 _ :=
      hDs.comp 0 ((ha 0).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (P.symm ∘ a) 0 Complex.ofRealCLM := by
      refine HasMFDerivAt.congr_of_eventuallyEq Complex.ofRealCLM.hasFDerivAt.hasMFDerivAt ?_
      filter_upwards [hPa, hof.eventually (P.open_source.mem_nhds hP)] with s h3 h4
      exact (congrArg P.symm h3).symm.trans (P.left_inv h4)
    have h3 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) (hasMFDerivAt_unique h1 h2)
    rw [← map_smul, ← hu]
    exact h3.trans (by simp)
  have hβ : HasFDerivAt β (ContinuousLinearMap.toSpanSingleton ℝ ((d / c : ℝ) : ℂ)) 0 := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (P.symm ∘ b) 0 _ :=
      HasMFDerivAt.comp 0 (hbp.symm ▸ hDs) ((hb 0).mdifferentiableAt (by simp)).hasMFDerivAt
    refine (hasMFDerivAt_iff_hasFDerivAt.1 h1).congr_fderiv ?_
    ext
    refine (congrArg D hv).trans ?_
    rw [map_smul, show D u = c⁻¹ • (1 : ℂ) by rw [← hDu, inv_smul_smul₀ hc.ne']]
    show d • c⁻¹ • (1 : ℂ) = (1 : ℝ) • ((d / c : ℝ) : ℂ)
    simp [div_eq_mul_inv]
  let g : ℂ → ℂ := fun z => β z.re + z.im • ((d / c : ℝ) * Complex.I : ℂ)
  let W : Set ℂ := {z | b z.re ∈ P.target}
  have hW : IsOpen W := P.open_target.preimage (hb.continuous.comp Complex.continuous_re)
  have hW0 : (0 : ℂ) ∈ W := by
    show b (0 : ℂ).re ∈ P.target
    rw [Complex.zero_re, hbp]
    exact hat
  have hg : ContDiffOn ℝ ∞ g W := fun z hz => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => P.symm (b z.re)) z :=
      (P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds hz)).comp z
        ((hb z.re).comp z Complex.reCLM.contDiff.contMDiff.contMDiffAt)
    exact (h1.contDiffAt.add (Complex.imCLM.contDiff.contDiffAt.smul
      contDiffAt_const)).contDiffWithinAt
  have hg0 : g 0 = 0 := by
    show P.symm (b (0 : ℂ).re) + (0 : ℂ).im • _ = 0
    rw [Complex.zero_re, Complex.zero_im, zero_smul, add_zero, hbp, ← hP0]
    exact P.left_inv hP
  have hgd : HasFDerivAt g ((d / c) • ContinuousLinearMap.id ℝ ℂ) 0 := by
    have h1 : HasFDerivAt (β ∘ Complex.reCLM) _ (0 : ℂ) :=
      (show HasFDerivAt _ _ (Complex.reCLM 0) from hβ).comp _ Complex.reCLM.hasFDerivAt
    refine (h1.add (Complex.imCLM.hasFDerivAt.smul_const
      ((d / c : ℝ) * Complex.I : ℂ))).congr_fderiv ?_
    ext z
    simp
    linear_combination (d / c : ℂ) * Complex.re_add_im z
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 - s) + s * (d / c) := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h (div_pos hd hc))
  obtain ⟨ψ, τ, hψ, hψ0, hτ1, hτ, hψU, hψP⟩ := Manifold.exists_isotopy_eq_germ (I := 𝓡∂ 2)
    (q := P) ⟨P, hP, fun _ _ => rfl⟩ hW hW0 hg hg0 (fun s hs => by
      rw [hgd.fderiv, smul_smul, ← add_smul]
      exact (LinearEquiv.smulOfNeZero ℝ ℂ _ (hpos s hs).ne').bijective) hU (by rwa [hP0])
  refine ⟨ψ, hψ, hψ0, hψU, fun t => ?_, ?_⟩
  · have hfix : ψ t (a 0) = a 0 := by
      have h1 := hψP.self_of_nhds t
      rwa [hg0, smul_zero, smul_zero, add_zero, hP0] at h1
    refine ⟨hfix, (1 - τ t) + τ t * (d / c), hpos _ (hτ t), ?_⟩
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) (a 0)
    let Q : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) P 0
    have hT : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (ψ t) (a 0) T :=
      ((ψ t).mdifferentiable (by simp) _).hasMFDerivAt
    have hQ : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) P 0 Q :=
      ((P.contMDiffOn.contMDiffAt (P.open_source.mem_nhds hP)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have hQa : Q 1 = c • u := by
      have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (P ∘ Complex.ofRealCLM) 0 _ :=
        HasMFDerivAt.comp (0 : ℝ) (show HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) P (Complex.ofRealCLM 0) Q by
          rwa [map_zero]) Complex.ofRealCLM.hasFDerivAt.hasMFDerivAt
      have h2 := (h1.congr_of_eventuallyEq (hPa.mono fun s hs => hs.symm)).mfderiv
      rw [← hu, h2]
      exact congrArg Q Complex.ofReal_one.symm
    have hk : HasFDerivAt (fun s : ℝ => (1 - τ t) • (s : ℂ) + τ t • g s)
        (((1 - τ t) + τ t * (d / c)) • Complex.ofRealCLM) 0 := by
      have h1 : HasFDerivAt (fun s : ℝ => (s : ℂ)) Complex.ofRealCLM 0 :=
        Complex.ofRealCLM.hasFDerivAt
      have h2 : HasFDerivAt (fun s : ℝ => g s) _ 0 :=
        HasFDerivAt.comp (g := g) (0 : ℝ) (by rwa [Complex.ofReal_zero]) h1
      refine ((h1.const_smul (1 - τ t)).add (h2.const_smul (τ t))).congr_fderiv ?_
      ext
      simp
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (P ∘ fun s : ℝ => (1 - τ t) • (s : ℂ) + τ t • g s) 0 _ :=
      HasMFDerivAt.comp (0 : ℝ) (show HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) P _ Q by
        rwa [Complex.ofReal_zero, hg0, smul_zero, smul_zero, add_zero]) hk.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (ψ t ∘ a) 0 _ :=
      hT.comp 0 ((ha 0).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
      (hasMFDerivAt_unique h2 (h1.congr_of_eventuallyEq (by
        filter_upwards [hPa, hof.eventually hψP] with s h4 h5
        exact (congrArg (ψ t) h4.symm).trans (h5 t))))
    have h4 : T (c • u) = Q (((1 - τ t) + τ t * (d / c)) • (1 : ℂ)) :=
      (congrArg T hu.symm).trans (h3.trans
        (congrArg (fun z : ℂ => Q (((1 - τ t) + τ t * (d / c)) • z)) Complex.ofReal_one))
    rw [map_smul, map_smul, hQa, smul_comm _ c] at h4
    exact smul_right_injective _ hc.ne' h4
  · filter_upwards [hPa, hof.eventually hψP, hof.eventually (hW.mem_nhds hW0)] with s h1 h2 h3
    rw [← h1, h2, hτ1, sub_self, zero_smul, zero_add, one_smul]
    show P (P.symm (b (s : ℂ).re) + (s : ℂ).im • _) = b s
    rw [Complex.ofReal_im, zero_smul, add_zero, Complex.ofReal_re]
    exact P.right_inv h3

/-- **From arc to arc**, in the boundary. -/
theorem exists_isotopy_map_boundary_arc [CompactSpace S] {a b : ℝ → S}
    (ha : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ a) (hb : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ b)
    (hab : ∀ s, a s ∈ (𝓡∂ 2).boundary S) (hbb : ∀ s, b s ∈ (𝓡∂ 2).boundary S) {p : S}
    (hap : a 0 = p) (hbp : b 0 = p) {u : EuclideanSpace ℝ (Fin 2)} (hu0 : u ≠ 0)
    (hu : ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) a 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = c • u)
    (hv : ∃ c > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) b 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = c • u)
    {U : Set S} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ ψ : ℝ → S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × S => ψ z.1 z.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡∂ 2) S ∞ ∧ (∀ x ∉ U, ∀ᶠ y in 𝓝 x, ∀ t, ψ t y = y) ∧
      (∀ t, ψ t p = p) ∧ ∀ᶠ s in 𝓝 0, ψ 1 (a s) = b s := by
  subst hap
  obtain ⟨c, hc, hu⟩ := hu
  obtain ⟨d, hd, hv⟩ := hv
  have hne : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) a 0 (1 : ℝ) ≠ 0 := fun h =>
    smul_ne_zero hc.ne' hu0 (hu.symm.trans h)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S
  let q : ℝ → (𝓡∂ 2).boundary S := fun s => ⟨a s, hab s⟩
  let r : ℝ → (𝓡∂ 2).boundary S := fun s => ⟨b s, hbb s⟩
  have hr : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ r := fun s =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 1) hcs).2 (hb s)
  have hrq : r 0 = q 0 := Subtype.ext hbp
  have hq : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ q 0 :=
    (Checks.BorderedSmoothing.eventually_isLocalDiffeomorphAt_boundary_curve ha hne
      hab).self_of_nhds
  -- the second arc in the parameter of the first
  obtain ⟨Φ, hΦ0, hΦ⟩ := id hq
  let g : ℝ → ℝ := fun s => Φ.symm (r s)
  let W : Set ℝ := r ⁻¹' Φ.target
  have hW : IsOpen W := Φ.open_target.preimage hr.continuous
  have hW0 : (0 : ℝ) ∈ W := by
    show r 0 ∈ Φ.target
    rw [hrq, hΦ hΦ0]
    exact Φ.map_source hΦ0
  have hgr : ∀ s ∈ W, q (g s) = r s := fun s hs =>
    (hΦ (Φ.map_target hs)).trans (Φ.right_inv hs)
  have hg : ContDiffOn ℝ ∞ g W := fun s hs =>
    ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hs)).comp s
      (hr s)).contDiffAt.contDiffWithinAt
  have hg0 : g 0 = 0 := by
    show Φ.symm (r 0) = 0
    rw [hrq, hΦ hΦ0]
    exact Φ.left_inv hΦ0
  have hgc : ContDiffAt ℝ ∞ g 0 := hg.contDiffAt (hW.mem_nhds hW0)
  have hgd : 0 < deriv g 0 := by
    let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) a 0
    have hA : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) a (g 0) A := by
      rw [hg0]
      exact ((ha 0).mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (a ∘ g) 0 _ :=
      hA.comp 0 (hgc.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have h2 := (h1.congr_of_eventuallyEq (eventually_of_mem (hW.mem_nhds hW0) fun s hs =>
      (congrArg Subtype.val (hgr s hs)).symm)).mfderiv
    have h3 : d • u = deriv g 0 • c • u := by
      rw [← hu, ← hv, h2]
      show A (fderiv ℝ g 0 1) = deriv g 0 • A 1
      rw [← map_smul, smul_eq_mul, mul_one]
      rfl
    rw [smul_smul] at h3
    exact pos_of_mul_pos_left (smul_left_injective ℝ hu0 h3 ▸ hd) hc.le
  -- a small neighbourhood in the collar
  obtain ⟨k, hk, hki, hk0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 1) (M := S)
  have hkU : k ⁻¹' U ∈ 𝓝 (Manifold.halfLineMk 0, q 0) :=
    hki.continuous.continuousAt.preimage_mem_nhds (by
      rw [hk0]
      exact hU.mem_nhds hpU)
  obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.1 hkU
  obtain ⟨ε, hε, hεA⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Manifold.continuous_halfLineMk.continuousAt.preimage_mem_nhds hA)
  obtain ⟨K, hK, hKc, hKV⟩ := exists_mem_nhds_isClosed_subset hV
  obtain ⟨χ, τ, hχ, hχ0, hτ1, hτ, hχK, hχq⟩ := Manifold.exists_isotopy_eq_germ hq hW hW0 hg hg0
    (fun s hs => by
      have h1 : 0 < (1 - s) + s * deriv g 0 := by
        rcases hs.1.eq_or_lt with h | h
        · rw [← h]
          norm_num
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h hgd)
      rw [show (1 - s) • ContinuousLinearMap.id ℝ ℝ + s • fderiv ℝ g 0 =
        ((1 - s) + s * deriv g 0) • ContinuousLinearMap.id ℝ ℝ by ext; simp]
      exact (LinearEquiv.smulOfNeZero ℝ ℝ _ h1.ne').bijective) isOpen_interior
    (mem_interior_iff_mem_nhds.2 hK)
  have hχK' : ∀ t, ∀ y ∉ K, χ t y = y := fun t y hy =>
    (hχK y fun h => hy (interior_subset h)).self_of_nhds t
  -- it is slower at greater depth
  let σ : EuclideanHalfSpace 1 → ℝ := fun t =>
    Real.smoothTransition (1 - Manifold.halfLineCoord t / ε)
  have hσ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ σ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_id.div_const ε))).contMDiff.comp Manifold.contMDiff_halfLineCoord
  have hσ0 : σ (Manifold.halfLineMk 0) = 1 := by simp [σ]
  have hσε : ∀ t ∉ Manifold.halfLineMk '' Icc 0 ε, σ t = 0 := fun t ht => by
    refine Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((one_le_div hε).2 (le_of_not_ge ?_)))
    exact fun h => ht ⟨_, ⟨Manifold.halfLineCoord_nonneg t, h⟩, Manifold.halfLineMk_coord t⟩
  have hfam : ∀ {f : ℝ → (𝓡∂ 2).boundary S → (𝓡∂ 2).boundary S},
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun z : ℝ × (𝓡∂ 2).boundary S => f z.1 z.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 1))) ((𝓡∂ 1).prod (𝓡 1)) ∞
        fun z : ℝ × EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S =>
          (z.2.1, f (z.1 * σ z.2.1) z.2.2) := fun hf =>
    (contMDiff_fst.comp contMDiff_snd).prodMk (hf.comp ((contMDiff_fst.mul
      (hσ.comp (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)))
  have : Nonempty (EuclideanHalfSpace 1 × (𝓡∂ 2).boundary S) := ⟨(Manifold.halfLineMk 0, q 0)⟩
  have : CompactSpace ((𝓡∂ 2).boundary S) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)).isCompact
  have hC : IsCompact ((Manifold.halfLineMk '' Icc 0 ε) ×ˢ K) :=
    (isCompact_Icc.image Manifold.continuous_halfLineMk).prod hKc.isCompact
  obtain ⟨ψ, hψ, hψ0, hψk, hψC⟩ := Manifold.exists_diffeomorph_family_implant (I := 𝓡∂ 2)
    hki.injective hk hC (k := fun t z => (z.1, χ (t * σ z.1) z.2))
    (l := fun t z => (z.1, (χ (t * σ z.1)).symm z.2))
    (hfam (f := fun t => χ t) hχ)
    (hfam (f := fun t => (χ t).symm) (Manifold.contMDiff_symm_family hχ fun x hx =>
      absurd BoundarylessManifold.isInteriorPoint (((𝓡 1).isBoundaryPoint_iff_not_isInteriorPoint
        x).1 hx))) (fun t z => by simp) (fun t z => by simp)
    (fun z => by simp [hχ0]) (fun t z hz => by
      refine Prod.ext rfl ?_
      show χ (t * σ z.1) z.2 = z.2
      by_cases h : z.2 ∈ K
      · rw [hσε _ fun h' => hz ⟨h', h⟩, mul_zero, hχ0]
        rfl
      · exact hχK' _ _ h)
  have hψq : ∀ t y, ψ t (y : (𝓡∂ 2).boundary S) = χ t y := fun t y => by
    have h1 := hψk t (Manifold.halfLineMk 0, y)
    simp only [hσ0, mul_one, hk0] at h1
    exact h1
  refine ⟨ψ, hψ, Diffeomorph.ext hψ0, fun x hx => ?_, fun t => ?_, ?_⟩
  · have hx' : x ∉ k '' ((Manifold.halfLineMk '' Icc 0 ε) ×ˢ K) := by
      rintro ⟨⟨_, y⟩, ⟨⟨s, hs, rfl⟩, hy⟩, rfl⟩
      exact hx (hAV ⟨hεA (by simpa [abs_le] using ⟨by linarith [hs.1], hs.2⟩), hKV hy⟩)
    filter_upwards [(hC.image hki.continuous).isClosed.isOpen_compl.mem_nhds hx'] with y hy t
    exact hψC t y hy
  · have h1 := hχq.self_of_nhds t
    rw [hg0, smul_zero, smul_zero, add_zero] at h1
    exact (hψq t (q 0)).trans (congrArg Subtype.val h1)
  · filter_upwards [hχq, hW.mem_nhds hW0] with s h1 h2
    refine (hψq 1 (q s)).trans (congrArg Subtype.val (?_ : χ 1 (q s) = r s))
    rw [h1, hτ1, sub_self, zero_smul, zero_add, one_smul, hgr s h2]

end Surface

end
