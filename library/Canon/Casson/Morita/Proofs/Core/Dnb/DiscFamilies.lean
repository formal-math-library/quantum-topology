/-
Isotopies of a surface supported in an embedded plane.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.RepresentativeTurns
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.GermStraightening
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.LeftInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Isotopies in an embedded plane

A compactly supported family of the plane is carried by an embedded plane to an isotopy of the
surface.  In this way a diffeomorphism fixing the centre is moved, rel the centre, to one that is
the identity near the centre, and a loop of such diffeomorphisms to an isotopy that fixes a
neighbourhood of the centre, up to a number of whole turns.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_discFamily`: the isotopies of the surface.
* `FiniteTypeFoundations.MoritaCore.exists_straightening`: a fixed point straightened.
* `FiniteTypeFoundations.MoritaCore.exists_turned_isotopy`: a loop straightened.
* `FiniteTypeFoundations.MoritaCore.exists_discScale`: shrinking the disc.
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

/-- A cutoff of the squared radius: `1` up to `1 / 8` and `0` from `1 / 4` on. -/
def turnCutoff (u : ℝ) : ℝ := 1 - Real.smoothTransition (8 * u - 1)

/-- The cutoff is smooth. -/
theorem contDiff_turnCutoff : ContDiff ℝ ∞ turnCutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The cutoff is one near zero. -/
theorem turnCutoff_of_le {u : ℝ} (h : u ≤ 1 / 8) : turnCutoff u = 1 := by
  rw [turnCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The cutoff vanishes far out. -/
theorem turnCutoff_of_ge {u : ℝ} (h : 1 / 4 ≤ u) : turnCutoff u = 0 := by
  rw [turnCutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- A turn about the centre by the cutoff is rigid near it. -/
theorem radialTurn_turnCutoff (a : ℝ) {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    Surface.radialTurn (fun u => a * turnCutoff u) z = Complex.exp (a * Complex.I) * z := by
  rw [Surface.radialTurn, turnCutoff_of_le (by nlinarith [norm_nonneg z]), mul_one]

/-- A linear map of the plane with positive determinant which sends `1` to a positive number
sends `I` into the upper half-plane. -/
theorem im_pos_of_det_pos (L : ℂ →L[ℝ] ℂ) {a : ℝ} (ha : 0 < a) (h1 : L 1 = a)
    (hdet : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) : 0 < (L Complex.I).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two] at hdet
  simp [LinearMap.toMatrix_apply, h1] at hdet
  exact pos_of_mul_pos_right hdet ha.le

/-- A supported family has a supported inverse family. -/
theorem exists_inverse_supportedFamily {O : Set ℂ} {Θ : ℝ → ℂ → ℂ}
    (h : Manifold.IsSupportedFamily O Θ) :
    ∃ Θ' : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily O Θ' ∧ ∀ t x, Θ' t (Θ t x) = x := by
  obtain ⟨hs, h0, ⟨Θ', hs', hinv⟩, C, hC, hCO, hid⟩ := h
  refine ⟨Θ', ⟨hs', fun x => ?_, ⟨Θ, hs, fun t x => ⟨(hinv t x).2, (hinv t x).1⟩⟩, C, hC, hCO,
    fun t x hx => ?_⟩, fun t x => (hinv t x).1⟩
  · conv_lhs => rw [← h0 x]
    exact (hinv 0 x).1
  · conv_lhs => rw [← hid t x hx]
    exact (hinv t x).1

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] (o' : Manifold.Orientation (𝓡 2) X) {e : ℂ → X} (he : Injective e)
  (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e) (hbij : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z))

include he hsm hbij

/-- **A supported family of the plane gives an isotopy of the surface.** -/
theorem exists_discFamily {O : Set ℂ} {Θ : ℝ → ℂ → ℂ} (h : Manifold.IsSupportedFamily O Θ) :
    ∃ F : ℝ → X ≃ₜ X, (∀ t, F t ∈ Surface.diffeoGroup o' (∅ : Set X)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × X => F q.1 q.2) ∧
      (∀ t z, F t (e z) = e (Θ t z)) ∧ (∀ t y, y ∉ e '' O → F t y = y) ∧
      ∀ t, (∀ z, Θ t z = z) → F t = 1 := by
  obtain ⟨hs, -, ⟨Θ', hs', hinv⟩, C, hC, hCO, hid⟩ := h
  let Φ : ℝ → ℂ ≃ₜ ℂ := fun t =>
    { toFun := Θ t
      invFun := Θ' t
      left_inv := fun x => (hinv t x).1
      right_inv := fun x => (hinv t x).2
      continuous_toFun := hs.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hs'.continuous.comp (continuous_const.prodMk continuous_id) }
  obtain ⟨F, hF, hFs, hFe, hFo⟩ := Surface.AnnulusExtension.exists_extend_family o' (P := ∅)
    he hsm hC (fun hu => noncompact_univ ℂ (hu ▸ hC))
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (fun z _ => hbij z) (disjoint_empty _) (Φ := Φ)
    (hs.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd))
    (fun t => (hs'.comp (contDiff_const.prodMk contDiff_id)).contMDiff)
    (fun t z hz => hid t z hz)
  have hout : ∀ t y, y ∉ e '' O → F t y = y := fun t y hy => by
    by_cases hr : y ∈ range e
    · obtain ⟨z, rfl⟩ := hr
      rw [hFe]
      exact congrArg e (hid t z fun hz => hy (mem_image_of_mem e (hCO hz)))
    · exact hFo t y hr
  refine ⟨F, hF, hFs, hFe, hout, fun t ht => Homeomorph.ext fun y => ?_⟩
  by_cases hr : y ∈ range e
  · obtain ⟨z, rfl⟩ := hr
    exact (hFe t z).trans (congrArg e (ht z))
  · exact hFo t y hr

/-- Turns about the centre by a smooth angle. -/
theorem exists_turns {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ R : ℝ → X ≃ₜ X, (∀ t, R t ∈ Surface.diffeoGroup o' (∅ : Set X)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × X => R q.1 q.2) ∧
      (∀ t z, R t (e z) = e (Surface.radialTurn (fun u => φ t * turnCutoff u) z)) ∧
      (∀ t y, y ∉ range e → R t y = y) ∧ ∀ t, φ t = 0 → R t = 1 := by
  obtain ⟨R, hR, hRs, hRe, hRo⟩ := Surface.exists_disc_turn_family o' (P := (∅ : Set X)) he hsm
    hbij (fun x hx => hx.elim) (b := 1 / 4) (by norm_num) (A := fun t u => φ t * turnCutoff u)
    ((hφ.comp contDiff_fst).mul (contDiff_turnCutoff.comp contDiff_snd))
    (fun t u hu => by rw [turnCutoff_of_ge hu, mul_zero])
  refine ⟨fun t => (R t).toHomeomorph, hR, hRs, hRe, hRo,
    fun t ht => Homeomorph.ext fun y => ?_⟩
  by_cases hr : y ∈ range e
  · obtain ⟨z, rfl⟩ := hr
    refine (hRe t z).trans (congrArg e ?_)
    simp [Surface.radialTurn, ht]
  · exact hRo t y hr

omit [T2Space X] in
/-- The inverse of the embedding is smooth on its image. -/
theorem contMDiffOn_invFun : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (invFun e) (range e) := by
  rintro _ ⟨z, rfl⟩
  have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun w => hsm w) (hbij z)
  refine (hloc.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with y hy
  exact he ((invFun_eq ⟨_, hloc.localInverse_right_inv hy⟩).trans
    (hloc.localInverse_right_inv hy).symm)

omit [T2Space X] in
/-- **An isotopy read in the plane.** -/
theorem contDiffOn_chartFamily {G : ℝ → X ≃ₜ X}
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × X => G q.1 q.2) :
    IsOpen {p : ℝ × ℂ | G p.1 (e p.2) ∈ range e} ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => invFun e (G p.1 (e p.2)))
        {p : ℝ × ℂ | G p.1 (e p.2) ∈ range e} := by
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 2) ∞ fun p : ℝ × ℂ => G p.1 (e p.2) :=
    hGs.comp (contDiff_fst.contMDiff.prodMk (hsm.comp contDiff_snd.contMDiff))
  exact ⟨(Manifold.isOpenMap_of_bijective_mfderiv (hsm.of_le (by simp)) hbij).isOpen_range.preimage
    hc.continuous, contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_invFun he hsm hbij).comp hc.contMDiffOn fun p hp => hp)⟩

omit [T2Space X] he in
/-- **The orientation in the plane.** The coordinate expression of a diffeomorphism in the group
has positive Jacobian. -/
theorem det_fderiv_pos {G : X ≃ₜ X} (hG : G ∈ Surface.diffeoGroup o' (∅ : Set X)) {φ : ℂ → ℂ}
    {z : ℂ} (hφ : DifferentiableAt ℝ φ z) (heq : ∀ᶠ w in 𝓝 z, G (e w) = e (φ w)) :
    0 < LinearMap.det (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) := by
  set ρ := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv with hρ
  set d : EuclideanSpace ℝ (Fin 2) → X := e ∘ ρ.symm with hd'
  have hds : ContMDiff (𝓡 2) (𝓡 2) ∞ d := hsm.comp ρ.symm.contDiff.contMDiff
  have hdd : ∀ w, HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) ρ.symm w
      (ρ.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := fun w => ρ.symm.hasFDerivAt.hasMFDerivAt
  have hlocal : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d := fun w =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun v => hds v) (by
        rw [hd', mfderiv_comp w (hsm.mdifferentiableAt (by simp)) (hdd w).mdifferentiableAt,
          (hdd w).mfderiv]
        exact (hbij _).comp ρ.symm.bijective)
  obtain ⟨oE, hor⟩ :=
    Manifold.Orientation.exists_ofModel_preserves (n := ∞) (by simp) hlocal o'
  set φ' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := ρ ∘ φ ∘ ρ.symm with hφ'
  have hz : ρ.symm (ρ z) = z := ρ.symm_apply_apply z
  have hφd : HasFDerivAt φ' ((ρ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      ((fderiv ℝ φ z).comp (ρ.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) (ρ z) := by
    refine ρ.hasFDerivAt.comp _ ?_
    exact (hz.symm ▸ hφ.hasFDerivAt : HasFDerivAt φ (fderiv ℝ φ z) (ρ.symm (ρ z))).comp _
      ρ.symm.hasFDerivAt
  have h1 := ((hG.1.1.2.2 (d (ρ z))).comp (hor (ρ z))
    ((Surface.contMDiff_of_mem_diffeoGroup hG).mdifferentiableAt (by simp))
    (hds.mdifferentiableAt (by simp))).congr_of_eventuallyEq (g := d ∘ φ') (by
      have h := ρ.symm.continuous.continuousAt.tendsto (x := ρ z)
      rw [hz] at h
      filter_upwards [h.eventually heq] with w hw
      simp only [comp_apply, hd', hφ', ρ.symm_apply_apply]
      exact hw)
  have h3 := (hor (φ' (ρ z))).of_comp_left h1 (hds.mdifferentiableAt (by simp))
    hφd.differentiableAt.mdifferentiableAt
  have h4 := (Manifold.carriesOrientation_iff_sign_det oE oE oE
    (mfderiv (𝓡 2) (𝓡 2) φ' (ρ z))).1 h3
  simp only [if_true, one_mul, mfderiv_eq_fderiv, hφd.fderiv] at h4
  have h5 : LinearMap.det ((ρ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      ((fderiv ℝ φ z).comp (ρ.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      LinearMap.det (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) :=
    LinearMap.det_conj (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) ρ.toLinearEquiv
  rw [h5] at h4
  exact sign_eq_one_iff.1 h4.symm

/-- **A fixed point straightened.** -/
theorem exists_straightening {k : X ≃ₜ X} (hk : k ∈ Surface.diffeoGroup o' (∅ : Set X))
    (hk0 : k (e 0) = e 0) :
    ∃ P : ℝ → X ≃ₜ X, (∀ t, P t ∈ Surface.diffeoGroup o' (∅ : Set X)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × X => P q.1 q.2) ∧ P 0 = 1 ∧
      (∀ t, P t (e 0) = e 0) ∧ ∃ ε > 0, ∀ z ∈ ball (0 : ℂ) ε, P 1 (k (e z)) = e z := by
  obtain ⟨hW, hφ⟩ := contDiffOn_chartFamily he hsm hbij (G := fun _ => k)
    ((Surface.contMDiff_of_mem_diffeoGroup hk).comp contMDiff_snd)
  set φ : ℂ → ℂ := fun v => invFun e (k (e v)) with hφdef
  set W : Set ℂ := {v | k (e v) ∈ range e} with hWdef
  have hWo : IsOpen W := hW.preimage
    (continuous_const.prodMk continuous_id : Continuous fun v : ℂ => ((0 : ℝ), v))
  have hφs : ContDiffOn ℝ ∞ φ W :=
    hφ.comp (f := fun v : ℂ => ((0 : ℝ), v)) (contDiff_const.prodMk contDiff_id).contDiffOn
      fun v hv => hv
  have h0W : (0 : ℂ) ∈ W := ⟨0, hk0.symm⟩
  have hφ0 : φ 0 = 0 := by rw [hφdef]; simp only [hk0]; exact leftInverse_invFun he 0
  have hd : DifferentiableAt ℝ φ 0 :=
    (hφs.differentiableOn (by simp) 0 h0W).differentiableAt (hWo.mem_nhds h0W)
  have hdet := det_fderiv_pos o' hsm hbij hk hd
    (eventually_of_mem (hWo.mem_nhds h0W) fun w hw => (invFun_eq hw).symm)
  set z₁ : ℂ := fderiv ℝ φ 0 1 with hz₁
  have hz₁0 : z₁ ≠ 0 := fun h => one_ne_zero
    ((LinearMap.equivOfDetNeZero _ hdet.ne').injective
      (show fderiv ℝ φ 0 1 = fderiv ℝ φ 0 0 by rw [map_zero]; exact h))
  set θ : ℝ := Complex.arg z₁ with hθ
  obtain ⟨R, hR, hRs, hRe, hRo, hR0⟩ :=
    exists_turns o' he hsm hbij (φ := fun t => -(t * θ)) (contDiff_id.mul contDiff_const).neg
  set c : ℂ := Complex.exp ((-θ : ℝ) * Complex.I) with hc
  set ψ : ℂ → ℂ := fun v => c * φ v with hψdef
  set W' : Set ℂ := W ∩ φ ⁻¹' ball 0 (1 / 3) with hW'
  have hW'o : IsOpen W' := hφs.continuousOn.isOpen_inter_preimage hWo isOpen_ball
  have h0W' : (0 : ℂ) ∈ W' := ⟨h0W, by simp [hφ0]⟩
  have hRk : ∀ v ∈ W', R 1 (k (e v)) = e (ψ v) := fun v hv => by
    rw [show k (e v) = e (φ v) from (invFun_eq hv.1).symm, hRe,
      radialTurn_turnCutoff _ (by simpa using hv.2), hψdef, hc, one_mul]
  have hψd : fderiv ℝ ψ 0 = c • fderiv ℝ φ 0 := by
    rw [hψdef]; exact fderiv_const_mul hd c
  have hone : fderiv ℝ ψ 0 1 = (‖z₁‖ : ℂ) := by
    rw [hψd, _root_.smul_apply, smul_eq_mul, ← hz₁, hc, hθ]
    conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I z₁]
    rw [mul_left_comm, ← Complex.exp_add]
    simp
  have hdetψ := det_fderiv_pos o' hsm hbij (mul_mem (hR 1) hk) (φ := ψ) (z := 0)
    (hd.const_mul c) (eventually_of_mem (hW'o.mem_nhds h0W') fun w hw => hRk w hw)
  obtain ⟨Θ, hΘ, hΘ0, hnear⟩ := exists_supportedFamily_point (O := ball (0 : ℂ) 1) hW'o h0W'
    (contDiffOn_const.mul (hφs.mono inter_subset_left)) (by simp [hφ0])
    (norm_pos_iff.2 hz₁0) hone (im_pos_of_det_pos _ (norm_pos_iff.2 hz₁0) hone hdetψ) isOpen_ball
    (mem_ball_self one_pos)
  obtain ⟨Θ', hΘ', hinv⟩ := exists_inverse_supportedFamily hΘ
  obtain ⟨Q, hQ, hQs, hQe, -, hQ1⟩ := exists_discFamily o' he hsm hbij hΘ'
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1
    (hnear.and (hW'o.mem_nhds h0W' : ∀ᶠ v in 𝓝 (0 : ℂ), v ∈ W'))
  refine ⟨fun t => Q t * R t, fun t => mul_mem (hQ t) (hR t),
    hQs.comp (contMDiff_fst.prodMk hRs), ?_, fun t => ?_, ε, hε, fun z hz => ?_⟩
  · show Q 0 * R 0 = 1
    rw [hQ1 0 hΘ'.2.1, hR0 0 (by simp), mul_one]
  · show Q t (R t (e 0)) = e 0
    rw [hRe, Surface.radialTurn_zero, hQe]
    exact congrArg e (by conv_lhs => rw [← hΘ0 t, hinv])
  · show Q 1 (R 1 (k (e z))) = e z
    rw [hRk z (hεs z hz).2, hQe]
    exact congrArg e ((congrArg (Θ' 1) (hεs z hz).1).symm.trans (hinv 1 z))

/-- **A loop straightened.** An isotopy from the identity that fixes the centre and ends at a map
fixing a disc about it becomes one that fixes a disc about the centre at all times, and ends at
the map followed by whole turns. -/
theorem exists_turned_isotopy {G : ℝ → X ≃ₜ X}
    (hG : ∀ t, G t ∈ Surface.diffeoGroup o' (∅ : Set X))
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × X => G q.1 q.2) (hG0 : G 0 = 1)
    (hfix : ∀ t, G t (e 0) = e 0) {r : ℝ} (hr : 0 < r)
    (hG1 : ∀ z ∈ ball (0 : ℂ) r, G 1 (e z) = e z) :
    ∃ M : ℝ → X ≃ₜ X, (∀ t, M t ∈ Surface.diffeoGroup o' (∅ : Set X)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × X => M q.1 q.2) ∧ M 0 = 1 ∧
      (∃ ε > 0, ∀ t, ∀ z ∈ ball (0 : ℂ) ε, M t (e z) = e z) ∧
      ∃ m : ℤ, ∀ T : X ≃ₜ X,
        (∀ z, T (e z) = e (Surface.radialTurn (fun u => 2 * π * m * turnCutoff u) z)) →
        (∀ y, y ∉ range e → T y = y) → M 1 = T * G 1 := by
  obtain ⟨hW₀, hφ⟩ := contDiffOn_chartFamily he hsm hbij hGs
  set φ : ℝ × ℂ → ℂ := fun p => invFun e (G p.1 (e p.2)) with hφdef
  set W₀ : Set (ℝ × ℂ) := {p | G p.1 (e p.2) ∈ range e} with hW₀def
  have hmem : ∀ s : ℝ, (s, (0 : ℂ)) ∈ W₀ := fun s => ⟨0, (hfix s).symm⟩
  have hφ0 : ∀ s, φ (s, 0) = 0 := fun s => by
    rw [hφdef]; simp only [hfix]; exact leftInverse_invFun he 0
  have hd : ∀ s, HasFDerivAt φ (fderiv ℝ φ (s, 0)) (s, 0) := fun s =>
    ((hφ.differentiableOn (by simp) _ (hmem s)).differentiableAt
      (hW₀.mem_nhds (hmem s))).hasFDerivAt
  have hslice : ∀ s, HasFDerivAt (fun v => φ (s, v))
      ((fderiv ℝ φ (s, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 := fun s =>
    (hd s).comp 0 (hasFDerivAt_prodMk_right s (0 : ℂ))
  have hfib : ∀ s : ℝ, IsOpen ((fun v : ℂ => (s, v)) ⁻¹' W₀) := fun s =>
    hW₀.preimage (continuous_const.prodMk continuous_id)
  -- the moving vector
  set z : ℝ → ℂ := fun s => fderiv ℝ φ (s, 0) (0, 1) with hzdef
  have hzs : ContDiff ℝ ∞ z := by
    refine contDiffOn_univ.1 (((hφ.fderiv_of_isOpen hW₀ (m := ∞) (by simp)).comp
      (f := fun s : ℝ => (s, (0 : ℂ))) (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s _ => hmem s)).clm_apply contDiffOn_const)
  have hzne : ∀ s, z s ≠ 0 := fun s h => by
    have hdet := det_fderiv_pos o' hsm hbij (hG s) (hslice s).differentiableAt
      (eventually_of_mem ((hfib s).mem_nhds (hmem s)) fun w hw => (invFun_eq hw).symm)
    exact one_ne_zero ((LinearMap.equivOfDetNeZero _ hdet.ne').injective
      (show fderiv ℝ (fun v => φ (s, v)) 0 1 = fderiv ℝ (fun v => φ (s, v)) 0 0 by
        rw [map_zero, (hslice s).fderiv]; exact h))
  have hz_id : ∀ s, (∀ᶠ v in 𝓝 (0 : ℂ), φ (s, v) = v) → z s = 1 := fun s hs => by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).congr_of_eventuallyEq hs
    have h' := DFunLike.congr_fun ((hslice s).unique h) 1
    exact h'
  have hz0 : z 0 = 1 := hz_id 0 (Eventually.of_forall fun v => by
    rw [hφdef]; simp only [hG0]; exact leftInverse_invFun he v)
  have hφ1 : ∀ v ∈ ball (0 : ℂ) r, φ (1, v) = v := fun v hv => by
    rw [hφdef]; simp only [hG1 v hv]; exact leftInverse_invFun he v
  have hz1 : z 1 = 1 := hz_id 1 (eventually_of_mem (ball_mem_nhds _ hr) hφ1)
  obtain ⟨θ, hθs, hθ0, hθ⟩ := Surface.exists_smooth_angle hzs hzne
  obtain ⟨n, hn⟩ : ∃ n : ℤ, θ 1 = 2 * π * n := by
    have h := hθ 1
    simp only [hz0, hz1, div_one, norm_one, Complex.ofReal_one, one_mul] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h.symm
    exact ⟨n, by have := congrArg Complex.im hn; simpa [mul_comm] using this⟩
  -- the turns and the loop of germs
  set β : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1 / 2) with hβdef
  have hβs : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hβ0 : ∀ t, t ≤ 1 / 4 → β t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ1 : ∀ t, 3 / 4 ≤ t → β t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨R, hR, hRs, hRe, hRo, hR0⟩ :=
    exists_turns o' he hsm hbij (φ := fun t => -θ (β t)) (hθs.comp hβs).neg
  set ψ : ℝ × ℂ → ℂ := fun p =>
    Complex.exp (((-θ (β p.1) : ℝ) : ℂ) * Complex.I) * φ (β p.1, p.2) with hψdef
  set P : Set (ℝ × ℂ) := (fun p : ℝ × ℂ => (β p.1, p.2)) ⁻¹' (W₀ ∩ φ ⁻¹' ball 0 (1 / 3)) ∩
    univ ×ˢ ball (0 : ℂ) r with hPdef
  have hmap : ContDiff ℝ ∞ fun p : ℝ × ℂ => (β p.1, p.2) :=
    (hβs.comp contDiff_fst).prodMk contDiff_snd
  have hPo : IsOpen P := ((hφ.continuousOn.isOpen_inter_preimage hW₀ isOpen_ball).preimage
    hmap.continuous).inter (isOpen_univ.prod isOpen_ball)
  have hP0 : ∀ t, (t, (0 : ℂ)) ∈ P := fun t =>
    ⟨⟨hmem _, by simp [hφ0]⟩, mem_univ _, by simpa using hr⟩
  have hψs : ContDiffOn ℝ ∞ ψ P :=
    ((Complex.contDiff_exp.comp (((Complex.ofRealCLM.contDiff.comp
      ((hθs.comp (hβs.comp contDiff_fst)).neg))).mul contDiff_const)).contDiffOn).mul
      (hφ.comp hmap.contDiffOn fun p hp => hp.1.1)
  have hRG : ∀ p ∈ P, R p.1 (G (β p.1) (e p.2)) = e (ψ p) := fun p hp => by
    rw [show G (β p.1) (e p.2) = e (φ (β p.1, p.2)) from (invFun_eq hp.1.1).symm, hRe,
      radialTurn_turnCutoff _ (by simpa using hp.1.2)]
  have hone : ∀ t, fderiv ℝ ψ (t, 0) (0, 1) = (‖z (β t)‖ : ℂ) ∧
      0 < (fderiv ℝ ψ (t, 0) (0, Complex.I)).im := fun t => by
    have hψd : HasFDerivAt (fun v => ψ (t, v))
        ((fderiv ℝ ψ (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 :=
      ((hψs.differentiableOn (by simp) _ (hP0 t)).differentiableAt
        (hPo.mem_nhds (hP0 t))).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right t (0 : ℂ))
    have h1 : fderiv ℝ ψ (t, 0) (0, 1) = (‖z (β t)‖ : ℂ) := by
      have h := DFunLike.congr_fun (hψd.unique ((hslice (β t)).const_mul
        (Complex.exp (((-θ (β t) : ℝ) : ℂ) * Complex.I)))) (1 : ℂ)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        _root_.smul_apply, smul_eq_mul] at h
      rw [h]
      change _ * z (β t) = _
      have hz' := hθ (β t)
      rw [hz0, div_one] at hz'
      conv_lhs => rw [hz']
      rw [mul_left_comm, ← Complex.exp_add]
      simp
    refine ⟨h1, ?_⟩
    have hdet := det_fderiv_pos o' hsm hbij (mul_mem (hR t) (hG (β t))) hψd.differentiableAt
      (eventually_of_mem ((hPo.preimage (continuous_const.prodMk continuous_id :
        Continuous fun v : ℂ => (t, v))).mem_nhds (hP0 t)) fun w hw => hRG (t, w) hw)
    rw [hψd.fderiv] at hdet
    exact im_pos_of_det_pos _ (norm_pos_iff.2 (hzne _)) h1 hdet
  obtain ⟨q, hq, hq1, -, ε, hε, hqψ⟩ := exists_supportedFamily_loop (O := ball (0 : ℂ) 1) hPo
    (fun t _ => hP0 t) hψs (fun t _ => by simp [hψdef, hφ0]) (fun p hp h => by
      have hv : p.2 ∈ ball (0 : ℂ) r := hp.2.2
      rcases h with h | h
      · rw [hψdef]
        simp only [hβ0 _ h.le, hθ0, hφdef, hG0]
        simp [leftInverse_invFun he p.2]
      · rw [hψdef]
        simp only [hβ1 _ h.le, hn, hφ1 _ hv]
        rw [show ((-(2 * π * (n : ℝ)) : ℝ) : ℂ) * Complex.I = (-n : ℤ) * (2 * π * Complex.I) by
          push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, one_mul])
    (fun t _ => ⟨_, norm_pos_iff.2 (hzne _), hone t⟩) isOpen_ball (mem_ball_self one_pos)
  obtain ⟨q', hq', hinv⟩ := exists_inverse_supportedFamily hq
  obtain ⟨Q, hQ, hQs, hQe, -, hQ1⟩ := exists_discFamily o' he hsm hbij hq'
  have hβI : ∀ t, β t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨fun t => Q (β t) * R (β t) * G (β (β t)),
    fun t => mul_mem (mul_mem (hQ _) (hR _)) (hG _), ?_, ?_, ⟨ε, hε, fun t v hv => ?_⟩, -n,
    fun T hT hTo => ?_⟩
  · have hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × X => β q.1 :=
      hβs.contMDiff.comp contMDiff_fst
    exact hQs.comp (hb.prodMk (hRs.comp (hb.prodMk
      (hGs.comp ((hβs.contMDiff.comp hb).prodMk contMDiff_snd)))))
  · show Q (β 0) * R (β 0) * G (β (β 0)) = 1
    rw [hβ0 0 (by norm_num), hQ1 0 hq'.2.1, hR0 0 (by simp [hβ0 0, hθ0]), hβ0 0 (by norm_num),
      hG0, mul_one, mul_one]
  · show Q (β t) (R (β t) (G (β (β t)) (e v))) = e v
    obtain ⟨hmemP, hqv⟩ := hqψ (β t) (hβI t) v hv
    rw [hRG (β t, v) hmemP, hQe, ← hqv, hinv]
  · show Q (β 1) * R (β 1) * G (β (β 1)) = T * G 1
    rw [hβ1 1 (by norm_num), hβ1 1 (by norm_num), hQ1 1 fun v => by
      conv_lhs => rw [← hq1 v, hinv], one_mul]
    refine congrArg (· * G 1) (Homeomorph.ext fun y => ?_)
    by_cases hy : y ∈ range e
    · obtain ⟨v, rfl⟩ := hy
      rw [hRe, hT, hβ1 1 (by norm_num), hn]
      push_cast
      simp only [neg_mul, mul_neg]
    · rw [hRo _ _ hy, hTo _ hy]

/-- **Shrinking the disc** by an isotopy which fixes the centre. -/
theorem exists_discScale {ε R : ℝ} (hε : 0 < ε) (hR : 1 < R) :
    ∃ Ψ : ℝ → X ≃ₜ X, (∀ t, Ψ t ∈ Surface.diffeoGroup o' (∅ : Set X)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × X => Ψ q.1 q.2) ∧ Ψ 0 = 1 ∧
      (∀ t, Ψ t (e 0) = e 0) ∧ (∀ t y, y ∉ e '' ball 0 R → Ψ t y = y) ∧
      ∃ r c : ℝ, 1 < r ∧ 0 < c ∧
        ∀ z ∈ ball (0 : ℂ) r, Ψ 1 (e z) = e (c • z) ∧ c • z ∈ ball (0 : ℂ) ε := by
  set r := (1 + R) / 2 with hr
  set c := min 1 (ε / r) with hc
  have hr1 : 1 < r := by rw [hr]; linarith
  have hc0 : 0 < c := lt_min one_pos (div_pos hε (by linarith))
  have hcr : c * r ≤ ε := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have hrR : r < R := by rw [hr]; linarith
  obtain ⟨Θ, hΘ, hΘ0, hnear⟩ := exists_supportedFamily_scale (r := r) hc0 isOpen_ball
    (closedBall_subset_ball hrR) (closedBall_subset_ball
      ((mul_le_of_le_one_left (by linarith) (min_le_left _ _)).trans_lt hrR))
  obtain ⟨Ψ, hΨ, hΨs, hΨe, hΨo, hΨ1⟩ := exists_discFamily o' he hsm hbij hΘ
  refine ⟨Ψ, hΨ, hΨs, hΨ1 0 hΘ.2.1, fun t => by rw [hΨe, hΘ0], hΨo, r, c, hr1, hc0,
    fun z hz => ⟨by rw [hΨe, hnear.self_of_nhdsSet z (ball_subset_closedBall hz)], ?_⟩⟩
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_smul, Real.norm_of_nonneg hc0.le]
  exact (mul_lt_mul_of_pos_left hz hc0).trans_le hcr

end FiniteTypeFoundations.MoritaCore
