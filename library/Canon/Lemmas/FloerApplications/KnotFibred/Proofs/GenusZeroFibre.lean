/-
A Seifert disc of a knot of the three-sphere is a page of an open book.
-/
import Canon.Bridge.Proofs.Knot.Genus
import Canon.Knot.Fibred
import Canon.Lemmas.FloerApplications.KnotFibred.PageExtension
import Canon.Lemmas.Knot.OpenBookFibration
import Canon.Lemmas.Knot.OrbitBox
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.KnotCarrier
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Other.Proofs.Lemmas.Knot.GenusZero

/-!
# Seifert discs are fibre surfaces

A Seifert surface of genus zero of a knot of space is the image of the round disc under an
immersion of the whole plane without double points.  Thickened along its normal it is the flat
disc moved by a diffeomorphism of space with compact support, so any two Seifert discs in the
three-sphere correspond under a diffeomorphism of the sphere.  Hence every Seifert disc has, like
the pages of the open book of the great circle, a page function, so it is a fibre surface.

## Main results

* `FarFloer.FibredDetection.exists_diffeomorph_image_disc`: a Seifert disc of space is the flat
  disc moved by a diffeomorphism with compact support.
* `FarFloer.FibredDetection.exists_isPageFunction_of_isOfType_zero`: a Seifert disc of a knot of
  the three-sphere has a page function.
* `FarFloer.FibredDetection.isFibred_of_genus_eq_zero`: a knot of the three-sphere of genus zero
  is fibred.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The three-sphere. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The thickening of a parametrised surface along the cross product of its partial derivatives
is smooth, agrees with the parametrisation on the plane and has bijective differentials there. -/
theorem exists_normal_thickening {φ : ℂ → E3} (hφ : ContDiff ℝ ∞ φ)
    (himm : ∀ z, Injective (fderiv ℝ φ z)) :
    ∃ g : E3 → E3, ContDiff ℝ ∞ g ∧
      (∀ x : E3, x 2 = 0 → g x = φ ⟨x 0, x 1⟩) ∧
      ∀ x : E3, x 2 = 0 → Bijective (fderiv ℝ g x) := by
  set q : E3 →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)))
    with hq
  set p : E3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) with hp
  have hd : ∀ w : ℂ, ContDiff ℝ ∞ fun z => fderiv ℝ φ z w := fun w =>
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  set N : ℂ → E3 := fun z => Knot.cross (fderiv ℝ φ z 1) (fderiv ℝ φ z Complex.I) with hNdef
  have hN : ContDiff ℝ ∞ N := Knot.contDiff_cross (hd 1) (hd Complex.I)
  have hN0 : ∀ z w, inner ℝ (N z) (fderiv ℝ φ z w) = 0 := fun z w => by
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp
    rw [hw, map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right,
      Knot.inner_cross_left, Knot.inner_cross_right, mul_zero, mul_zero, add_zero]
  have hNne : ∀ z, N z ≠ 0 := fun z h0 => by
    set a := fderiv ℝ φ z 1
    set b := fderiv ℝ φ z Complex.I
    have ha : a ≠ 0 := fun ha => one_ne_zero (himm z (ha.trans (map_zero _).symm))
    -- a combination of the two partial derivatives which vanishes has vanishing coefficients
    have key : inner ℝ a a • b - inner ℝ a b • a = 0 := by
      have h := Knot.inner_cross_cross a b
      rw [show Knot.cross a b = 0 from h0, inner_zero_left] at h
      refine inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm a b]
      linear_combination inner ℝ a a * h.symm
    rw [← map_smul, ← map_smul, ← map_sub] at key
    have h := congrArg Complex.im (himm z (key.trans (map_zero _).symm))
    exact ha (by simpa [← Complex.ofReal_pow] using h)
  have hg : ContDiff ℝ ∞ fun x : E3 => φ (q x) + p x • N (q x) :=
    (hφ.comp q.contDiff).add (p.contDiff.smul (hN.comp q.contDiff))
  refine ⟨_, hg, fun x hx => ?_, fun x hx => ?_⟩
  · have hqx : q x = ⟨x 0, x 1⟩ := by apply Complex.ext <;> simp [hq]
    simp [hp, hx, hqx]
  have h1 : HasFDerivAt (fun y : E3 => φ (q y) + p y • N (q y))
      ((fderiv ℝ φ (q x)).comp q + (p x • (fderiv ℝ N (q x)).comp q + p.smulRight (N (q x)))) x :=
    ((hφ.differentiable (by simp) (q x)).hasFDerivAt.comp x q.hasFDerivAt).add
      (p.hasFDerivAt.smul ((hN.differentiable (by simp) (q x)).hasFDerivAt.comp x q.hasFDerivAt))
  rw [h1.fderiv]
  have hinj : Injective ((fderiv ℝ φ (q x)).comp q +
      (p x • (fderiv ℝ N (q x)).comp q + p.smulRight (N (q x)))) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : fderiv ℝ φ (q x) (q v) + v 2 • N (q x) = 0 := by
      simpa [hp, hx] using hv
    have h2 : v 2 = 0 := by
      have h := congrArg (inner ℝ (N (q x))) hv'
      rw [inner_add_right, inner_smul_right, hN0, inner_zero_right, zero_add] at h
      exact (mul_eq_zero.1 h).resolve_right fun h => hNne _ (inner_self_eq_zero.1 h)
    rw [h2, zero_smul, add_zero] at hv'
    have hqv : q v = 0 := himm _ (hv'.trans (map_zero _).symm)
    have h0 : v 0 = 0 := by simpa [hq] using congrArg Complex.re hqv
    have h1' : v 1 = 0 := by simpa [hq] using congrArg Complex.im hqv
    ext i
    fin_cases i <;> simp [h0, h1', h2]
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (_ : E3 →L[ℝ] E3).toLinearMap) hinj⟩

/-- The scaling of the third coordinate of space. -/
theorem exists_flattening (ε : ℝ) :
    ∃ D : E3 →L[ℝ] E3, (∀ x, D x 0 = x 0 ∧ D x 1 = x 1 ∧ D x 2 = ε * x 2) ∧ D.det = ε := by
  let T : E3 →ₗ[ℝ] E3 := Matrix.toEuclideanLin (Matrix.diagonal ![1, 1, ε])
  refine ⟨T.toContinuousLinearMap, fun x => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp [T, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  · rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap]
    simp [T, Matrix.toEuclideanLin, Fin.prod_univ_three]

/-- **A parametrised disc is flat after a diffeomorphism with compact support.** -/
theorem exists_diffeomorph_of_parametrised_disc {φ : ℂ → E3} (hφ : ContDiff ℝ ∞ φ)
    (hinj : Injective φ) (himm : ∀ z, Injective (fderiv ℝ φ z)) :
    ∃ (Ψ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (C : Set E3), IsCompact C ∧ (∀ x, x ∉ C → Ψ x = x) ∧
      ∀ x ∈ closedBall (0 : E3) 1, x 2 = 0 →
        Ψ x = φ ⟨x 0, x 1⟩ := by
  obtain ⟨g, hg, hgφ, hgd⟩ := exists_normal_thickening hφ himm
  set P : Set E3 := closedBall 0 1 ∩ {x | x 2 = 0} with hP
  have hPc : IsCompact P := (isCompact_closedBall _ _).inter_right
    (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const)
  have hgi : InjOn g P := fun x hx y hy h => by
    rw [hgφ x hx.2, hgφ y hy.2] at h
    have h' := Complex.ext_iff.1 (hinj h)
    ext i
    fin_cases i
    · exact h'.1
    · exact h'.2
    · exact hx.2.trans hy.2.symm
  obtain ⟨U, hU, hPU, hUinj⟩ := hgi.exists_isOpen_superset hPc
    (fun x _ => hg.continuous.continuousAt) fun x hx => by
      obtain ⟨W, hW, hxW, -, hWi⟩ := Knot.exists_isOpen_injOn_of_injective_fderiv isOpen_univ
        (mem_univ x) hg.contDiffOn (hgd x hx.2).1
      exact ⟨W, hW.mem_nhds hxW, hWi⟩
  have hopen : IsOpen {x : E3 | (fderiv ℝ g x).det ≠ 0} :=
    isOpen_ne_fun (ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv (by simp)))
      continuous_const
  have hPd : P ⊆ U ∩ {x | (fderiv ℝ g x).det ≠ 0} := fun x hx => ⟨hPU hx,
    (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2 (hgd x hx.2))).ne_zero⟩
  obtain ⟨δ, hδ, hδW⟩ := hPc.exists_thickening_subset_open (hU.inter hopen) hPd
  set W := U ∩ {x : E3 | (fderiv ℝ g x).det ≠ 0} with hWdef
  -- squeeze the ball onto a thin neighbourhood of the flat disc, with the positive sign
  set c := (fderiv ℝ g 0).det
  have hc : c ≠ 0 := (hPd (show (0 : E3) ∈ P from ⟨mem_closedBall_self zero_le_one, by simp⟩)).2
  obtain ⟨ε, hεδ, hεc⟩ : ∃ ε : ℝ, |ε| < δ ∧ 0 < c * ε := by
    rcases lt_or_gt_of_ne hc with h | h
    · exact ⟨-(δ / 2), by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith, by nlinarith⟩
    · exact ⟨δ / 2, by rw [abs_of_pos (half_pos hδ)]; linarith, by positivity⟩
  obtain ⟨D, hD, hDdet⟩ := exists_flattening ε
  have hDball : ∀ x ∈ closedBall (0 : E3) 1, D x ∈ W := fun x hx => by
    obtain ⟨D₀, hD₀, -⟩ := exists_flattening 0
    refine hδW (mem_thickening_iff.2 ⟨D₀ x, ⟨?_, by simp [hD₀]⟩, ?_⟩)
    · rw [mem_closedBall_zero_iff] at hx ⊢
      refine le_trans ?_ hx
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
      fin_cases i <;> simp [hD₀, sq_nonneg]
    · have h2 : ‖x 2‖ ≤ 1 := (PiLp.norm_apply_le x 2).trans (mem_closedBall_zero_iff.1 hx)
      have h : D x - D₀ x = EuclideanSpace.single 2 (ε * x 2) := by
        ext i
        fin_cases i <;> simp [hD, hD₀]
      rw [dist_eq_norm, h, PiLp.norm_single, norm_mul, Real.norm_eq_abs ε]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg ε) h2) hεδ
  have hdcomp : ∀ x, fderiv ℝ (g ∘ D) x = (fderiv ℝ g (D x)).comp D := fun x =>
    ((hg.differentiable (by simp) (D x)).hasFDerivAt.comp x D.hasFDerivAt).fderiv
  have hε : ε ≠ 0 := fun h => by simp [h] at hεc
  have hDdet' : LinearMap.det (D : E3 →ₗ[ℝ] E3) = ε := hDdet
  have hDbij : Bijective D := (Module.End.isUnit_iff _).1
    (LinearMap.isUnit_iff_isUnit_det _ |>.2 (isUnit_iff_ne_zero.2 (hDdet' ▸ hε)))
  obtain ⟨Θ, hΘ, hag⟩ := Manifold.exists_supportedFamily_eqOn_ball (ψ := g ∘ D)
    (W := D ⁻¹' W) ((hU.inter hopen).preimage D.continuous) hDball
    (hg.comp D.contDiff).contDiffOn
    (fun x hx y hy h => hDbij.1 (hUinj hx.1 hy.1 h))
    (fun x hx => by
      rw [hdcomp]
      exact ((Module.End.isUnit_iff _).1 (LinearMap.isUnit_iff_isUnit_det _ |>.2
        (isUnit_iff_ne_zero.2 hx.2))).comp hDbij)
    (by
      rw [hdcomp, map_zero, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp]
      rw [hDdet']
      exact hεc)
  obtain ⟨hΘs, -, ⟨Θ', hΘ's, hΘinv⟩, C, hC, -, hid⟩ := hΘ
  let Ψ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun x => (hΘinv 1 x).1
      right_inv := fun x => (hΘinv 1 x).2
      contMDiff_toFun := (hΘs.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hΘ's.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨Ψ, C, hC, hid 1, fun x hx hx2 => ?_⟩
  have hDx : D x = x := by
    ext i
    fin_cases i <;> simp [hD, hx2]
  show Θ 1 x = _
  rw [hag.self_of_nhdsSet x hx, comp_apply, hDx, hgφ x hx2]

/-- **A Seifert disc of space is flat after a diffeomorphism with compact support.** -/
theorem exists_diffeomorph_image_disc {k : Knot.Link (𝓡 3) E3 1} {F : Set E3}
    (hF : Knot.IsSeifertSurface k F) (hg : Surface.IsOfType F 0 1 0) :
    ∃ (Ψ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (C : Set E3), IsCompact C ∧ (∀ x, x ∉ C → Ψ x = x) ∧
      Ψ '' (closedBall 0 1 ∩ {x | x 2 = 0}) = F ∧
      Ψ '' (sphere 0 1 ∩ {x | x 2 = 0}) = k.carrier := by
  obtain ⟨S, hS, hS0⟩ := Knot.Link.exists_other_of_isSeifertSurface hF hg
  obtain ⟨T, hT, hST, hopen, hnhds, hedge⟩ := S.exists_extension
  have hlift : ∀ f : C(S.carrier, Circle), ∃ g : C(S.carrier, ℝ), ∀ x,
      Circle.exp (g x) = f x := fun f => by
    obtain ⟨x₀⟩ : Nonempty S.carrier := S.isConnected.nonempty.to_subtype
    obtain ⟨e⟩ := hS0 x₀
    have : IsEmpty (Fin (2 * 0 + (k.toPeriodOne.numComponents - 1))) := by
      simpa using Fin.isEmpty
    have : Subsingleton (Canon.AbelianizedFundamentalGroup S.carrier x₀) := e.toEquiv.subsingleton
    exact Canon.CircleMaps.exists_lift_of_circleTurns_eq_zero f x₀ _
      (Circle.exp_surjective (f x₀)).choose_spec
      (AddMonoidHom.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero])
  have hregion : Canon.IsRegion T S.carrier k.toPeriodOne.image :=
    { isCompact := S.isCompact
      subset := hST
      isConnected := S.isConnected
      isConnected_boundary := by
        rw [Knot.Link.image_toPeriodOne]
        rw [Knot.carrier_eq_range_of_knot]
        exact isConnected_range (k.contMDiff 0).continuous
      boundary_subset := S.image_subset
      exists_lift := hlift
      mem_nhdsWithin := hnhds
      exists_patch := hedge }
  obtain ⟨φ, hΩ, hφK⟩ := hregion.isClosedDisc hT hopen
  obtain ⟨Ψ, C, hC, hid, hΨ⟩ :=
    exists_diffeomorph_of_parametrised_disc φ.contDiff φ.injective φ.injective_fderiv
  refine ⟨Ψ, C, hC, hid, ?_⟩
  set q : E3 → ℂ := fun x => ⟨x 0, x 1⟩ with hqdef
  have hnorm : ∀ x : E3, x 2 = 0 → ‖q x‖ = ‖x‖ := fun x hx => by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq, Fin.sum_univ_three]
    simp [hqdef, hx]
  have hsurj : ∀ w : ℂ, ∃ x : E3, x 2 = 0 ∧ q x = w := fun w =>
    ⟨!₂[w.re, w.im, 0], by simp, by simp [hqdef]⟩
  have himage : ∀ (s : Set E3) (t : Set ℂ), s ⊆ closedBall 0 1 →
      (∀ x : E3, x 2 = 0 → (x ∈ s ↔ q x ∈ t)) → Ψ '' (s ∩ {x | x 2 = 0}) = φ '' t := by
    intro s t hs hst
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hx, hx2⟩, rfl⟩
      exact ⟨q x, (hst x hx2).1 hx, (hΨ x (hs hx) hx2).symm⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨x, hx2, rfl⟩ := hsurj w
      have hx := (hst x hx2).2 hw
      exact ⟨x, ⟨hx, hx2⟩, hΨ x (hs hx) hx2⟩
  constructor
  · rw [himage _ (closedBall 0 1) Subset.rfl fun x hx => by
      simp only [mem_closedBall_zero_iff, hnorm x hx], ← hΩ, hS]
  · rw [himage _ (sphere 0 1) sphere_subset_closedBall fun x hx => by
      simp only [mem_sphere_zero_iff_norm, hnorm x hx], ← hφK, Knot.Link.image_toPeriodOne]

/-- Every Seifert disc of a knot of the three-sphere is the flat disc moved by a diffeomorphism
of the sphere, with the flat circle going to the knot. -/
theorem exists_diffeomorph_image_disc_sphere {K : Knot.Link (𝓡 3) S3 1} {F : Set S3}
    (hF : Knot.IsSeifertSurface K F) (hg : Surface.IsOfType F 0 1 0) :
    ∃ Ψ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
      Ψ '' (Knot.stereoInv '' (closedBall 0 1 ∩ {x | x 2 = 0})) = F ∧
      Ψ '' (Knot.stereoInv '' (sphere 0 1 ∩ {x | x 2 = 0})) = K.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨q, hq⟩ : ∃ q, q ∉ F := by
    by_contra! hall
    exact hF.ne_univ (eq_univ_of_forall hall)
  obtain ⟨B, hB, -⟩ := Knot.Link.exists_isometry_pole_forall_isotopic
    (q : EuclideanSpace ℝ (Fin 4)) (by simp)
  set R := Manifold.sphereDiffeomorph (n := 3) B.symm with hR
  have hRq : R q = Knot.spherePole := by
    refine Subtype.ext ?_
    rw [hR, Manifold.coe_sphereDiffeomorph, ← hB, LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hcar : (K.rotate B.symm).carrier = R '' K.carrier := Knot.Link.carrier_map _ _ _ _ _
  have hRF : Knot.IsSeifertSurface (K.rotate B.symm) (R '' F) := hF.image R (by simp) hcar
  have hpole : Knot.spherePole ∉ R '' F := by
    rintro ⟨x, hx, e⟩
    exact hq (R.injective (e.trans hRq.symm) ▸ hx)
  obtain ⟨k, hk, -⟩ := Knot.Link.exists_toSphere_eq (K.rotate B.symm) fun i t h =>
    hpole (h ▸ hRF.carrier_subset (mem_iUnion.2 ⟨i, mem_range_self t⟩))
  rw [← hk] at hRF
  obtain ⟨Ψ, C, hC, hid, hΨF, hΨk⟩ := exists_diffeomorph_image_disc (hRF.of_toSphere hpole)
    (Knot.isOfType_preimage_stereoInv hpole (hg.of_homeomorph (R.toHomeomorph.image F)))
  let R' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
    { toEquiv := R.symm.toEquiv
      contMDiff_toFun := R.symm.contMDiff.of_le le_top
      contMDiff_invFun := R.contMDiff.of_le le_top }
  refine ⟨(Knot.stereoExtendDiffeo Ψ hC hid).trans R', ?_, ?_⟩
  · have h : ∀ s : Set E3, Knot.stereoExtendDiffeo Ψ hC hid '' (Knot.stereoInv '' s) =
        Knot.stereoInv '' (Ψ '' s) := fun s => by
      simp only [image_image]
      exact image_congr fun x _ => Knot.stereoExtend_stereoInv _ x
    rw [Diffeomorph.coe_trans, image_comp, h, hΨF, image_preimage_eq_of_subset fun y hy => by
      rw [Knot.range_stereoInv_eq_compl_pole]
      exact fun h => hpole (h ▸ hy)]
    exact R.toEquiv.symm_image_image F
  · have h : ∀ s : Set E3, Knot.stereoExtendDiffeo Ψ hC hid '' (Knot.stereoInv '' s) =
        Knot.stereoInv '' (Ψ '' s) := fun s => by
      simp only [image_image]
      exact image_congr fun x _ => Knot.stereoExtend_stereoInv _ x
    rw [Diffeomorph.coe_trans, image_comp, h, hΨk, ← Knot.Link.carrier_toSphere, hk, hcar]
    exact R.toEquiv.symm_image_image K.carrier

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

open Knot.OpenBook ComplexConjugate in
/-- The second complex coordinate is a page function of the half great sphere at one. -/
theorem isPageFunction_page :
    IsPageFunction Knot.unknot.toSphere (page 1) fun x : S3 => z₂ x := by
  set L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).prod (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))
  have hL : (L : EuclideanSpace ℝ (Fin 4) → ℂ) = z₂ := funext fun x => by
    apply Complex.ext <;> simp [L]
  have hd : ∀ (x : S3) (c : ℂ), (conj (L x) * c).re = 0 →
      ∃ v : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) (fun x : S3 => L x) x v = c := fun x c hc => by
    have hw : pt 0 c ∈ (ℝ ∙ (x : EuclideanSpace ℝ (Fin 4)))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hc, hL]
      simp [PiLp.inner_apply, Fin.sum_univ_four, pt, mul_comm]
    rw [← range_mvfderiv_subtypeVal (n := 3)] at hw
    obtain ⟨v, hv⟩ := hw
    refine ⟨v, ((mfderiv_comp_apply x L.mdifferentiableAt
      ((contMDiff_coe_sphere (m := ∞) (n := 3) x).mdifferentiableAt (by simp)) v).trans ?_)⟩
    rw [L.mfderiv_eq]
    exact (congrArg L hv).trans (by rw [hL, z₂_pt])
  rw [← hL]
  refine ⟨L.contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞) (n := 3)), fun x => ?_,
    fun x hx c => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [carrier_unknot_toSphere, hL]
    rfl
  · rw [carrier_unknot_toSphere] at hx
    exact hd x c (by rw [hL, show z₂ x = 0 from hx, map_zero, zero_mul, Complex.zero_re])
  · rw [carrier_unknot_toSphere] at hx
    have h : conj (L x) * (Complex.I * L x) = (‖L x‖ ^ 2 : ℝ) * Complex.I := by
      rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_pow, mul_comm]
    obtain ⟨v, hv⟩ := hd x (Complex.I * L x) (by
      rw [h, Complex.re_ofReal_mul, Complex.I_re, mul_zero])
    refine ⟨v, ?_⟩
    rw [hv, h, Complex.im_ofReal_mul, Complex.I_im, mul_one, hL]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  · rw [hL]
    simp [page]

/-- **Every Seifert disc has a page function.** -/
theorem exists_isPageFunction_of_isOfType_zero {K : Knot.Link (𝓡 3) S3 1} {F : Set S3}
    (hF : Knot.IsSeifertSurface K F) (hg : Surface.IsOfType F 0 1 0) :
    ∃ f, IsPageFunction K F f := by
  have hpage := Knot.OpenBook.isSeifertSurface_page 1
  obtain ⟨g, hg'⟩ := hpage.1
  obtain rfl : g = 0 :=
    (Knot.OpenBook.isFibreSurface_page 1).isOfType_zero_unknot.genus_unique hg' |>.symm
  obtain ⟨Ψ₀, hD₀, hC₀⟩ := exists_diffeomorph_image_disc_sphere hpage hg'
  obtain ⟨Ψ, hD, hC⟩ := exists_diffeomorph_image_disc_sphere hF hg
  have h := isPageFunction_page.comp_symm (Ψ₀.symm.trans Ψ) le_rfl (K' := K) (by
    rw [← hC₀, ← hC]
    simp [image_image])
  rw [show Ψ₀.symm.trans Ψ '' Knot.OpenBook.page 1 = F by
    rw [← hD₀, ← hD]
    simp [image_image]] at h
  exact ⟨_, h⟩

/-- A knot of the three-sphere of genus zero is fibred. -/
theorem isFibred_of_genus_eq_zero (K : Knot.Link (𝓡 3) S3 1) (h : Knot.genus K = 0) :
    Knot.IsFibred K := by
  obtain ⟨F₁, hF₁⟩ := Knot.exists_isSeifertSurface_sphere (K := K)
  obtain ⟨F, hF, hg⟩ := Knot.exists_isSeifertSurface_genus hF₁
  rw [h] at hg
  obtain ⟨f, hf⟩ := exists_isPageFunction_of_isOfType_zero hF hg
  exact (hf.isFibreSurface hg).isFibred

end FarFloer.FibredDetection
