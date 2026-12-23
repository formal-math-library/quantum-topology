/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.EulerStructure.ScalingTwist
import Canon.Lemmas.EulerStructure.TorusWinding
import Canon.Lemmas.Topology.LocalDegree
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The twist on the quotient of punctured space has one direction only

Along no knot winding once is the class of the turned field carried to the class of the radial
field, and along no knot winding minus once the other way.  Read on punctured space, the two
fields would otherwise be joined by a family with one zero of index one between a small sphere,
where it is null-homotopic, and a large one, where it is antipodal: the identity of the sphere
would be homotopic to the antipodal map.

## Main results

* `ScalingQuotient.turnedClass_ne_radialClass`: the two classes differ.
* `ScalingQuotient.not_isTwistOn`: the obstruction.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric AlgebraicTopology

noncomputable section

namespace ScalingQuotient

/-- The vectors that are not zero. -/
abbrev Punctured := {z : E3 // z ≠ 0}

/-- A map of the sphere without zeros, as a map to punctured space. -/
def toPunctured (A : C(S2, E3)) (hA : ∀ n, A n ≠ 0) : C(S2, Punctured) :=
  ⟨fun n => ⟨A n, hA n⟩, A.continuous.subtype_mk _⟩

/-- The inclusion of the sphere. -/
def inclusion : C(S2, Punctured) :=
  ⟨fun n => ⟨n.1, ne_zero_of_mem_unit_sphere n⟩, by fun_prop⟩

/-- The constant map at the upward vector. -/
def upward : C(S2, Punctured) :=
  ContinuousMap.const _ ⟨EuclideanSpace.single 2 1, by simp⟩

/-- The twisted map is null-homotopic. -/
theorem upward_homotopic_turned :
    upward.Homotopic (toPunctured turned fun n => (turned_ne_zero n).1) := by
  obtain ⟨H, hH, h1, h0⟩ := exists_nullHomotopy_turned
  exact ⟨{
    toFun := fun p => ⟨H (p.1, p.2), hH _ p.1.2 _⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun n => Subtype.ext (by simpa [upward] using h0 n)
    map_one_left := fun n => Subtype.ext (by simpa [toPunctured] using h1 n) }⟩

/-- The antipodal map is not homotopic to the inclusion of the sphere. -/
theorem not_homotopic_inclusion_radial :
    ¬inclusion.Homotopic (toPunctured radial radial_ne_zero) := by
  rintro ⟨H⟩
  have h := SphereDegree.det_eq_one_of_homotopy (LinearIsometryEquiv.neg ℝ)
    (fun p : unitInterval × S2 => (H p).1) (continuous_subtype_val.comp H.continuous)
    (fun p => (H p).2) (fun n => congrArg Subtype.val (H.map_zero_left n))
    (fun n => congrArg Subtype.val (H.map_one_left n))
  have hd : LinearMap.det (((LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3)).toLinearEquiv :
      E3 →ₗ[ℝ] E3) = -1 := by
    rw [show (((LinearIsometryEquiv.neg ℝ : E3 ≃ₗᵢ[ℝ] E3)).toLinearEquiv : E3 →ₗ[ℝ] E3) =
      (-1 : ℝ) • LinearMap.id from LinearMap.ext fun x => by simp, LinearMap.det_smul,
      LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  rw [hd] at h
  norm_num at h

/-- A class of fields gives a homotopy class of maps of the sphere. -/
theorem homotopic_slice {A : C(S2, E3)} (hA : ∀ n, A n ≠ 0)
    {a : ∀ z : Space, TangentSpace (𝓡 3) z} {ha : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) a}
    (h : SmoothEulerStructure.mk a ha =
      SmoothEulerStructure.mk _ (isRelativeVectorField_fieldOf hA))
    (s : ℝ) (B : C(S2, Punctured))
    (hB : ∀ n : S2, (B n).1 = coord (a (proj (Real.exp s • n.1)))) :
    B.Homotopic (toPunctured A hA) := by
  set x : Space := proj (Real.exp (s + Real.pi) • north.1) with hx
  obtain ⟨F, hF, hne, hends⟩ := (Quotient.exact h :
    SmoothEulerStructure.Homologous (𝓡 3) a (fieldOf A)) x
  have hmem : ∀ n : S2, proj (Real.exp s • n.1) ∈ connectedComponent x \ {x} := fun n => by
    refine ⟨by simp [PreconnectedSpace.connectedComponent_eq_univ], fun e => ?_⟩
    have e' := congrArg angle (mem_singleton_iff.1 e)
    rw [hx, proj_exp_smul, proj_exp_smul] at e'
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp s = Circle.exp (s + Real.pi) from e')
    have h2 : (-1 : ℝ) * Real.pi = (2 * k : ℤ) * Real.pi := by push_cast; linarith
    have h3 : (-1 : ℤ) = 2 * k := by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h2
    omega
  have hpc : Continuous fun m : S2 => proj (Real.exp s • m.1) := by
    simp only [proj_exp_smul]
    exact continuous_const.prodMk continuous_id
  have hq : Continuous fun p : unitInterval × S2 => ((p.1 : ℝ), proj (Real.exp s • p.2.1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (hpc.comp continuous_snd)
  have hF' := hF.comp_continuous hq fun p => ⟨p.1.2, hmem p.2⟩
  have hc : Continuous fun p : unitInterval × S2 => coord (F p.1 (proj (Real.exp s • p.2.1))) :=
    (continuous_coord.comp hF' :)
  exact ⟨{
    toFun := fun p => ⟨coord (F p.1 (proj (Real.exp s • p.2.1))), fun e =>
      (hne _ p.1.2 _ (hmem p.2)).1 ((vector_coord (F p.1 _)).symm.trans
        ((congrArg (vector _) e).trans (smul_zero (A := E3) _)))⟩
    continuous_toFun := hc.subtype_mk _
    map_zero_left := fun n => Subtype.ext (by simp [(hends _ (hmem n)).1, hB])
    map_one_left := fun n => Subtype.ext (by
      show coord (F ((1 : unitInterval) : ℝ) _) = A n
      rw [Set.Icc.coe_one, (hends _ (hmem n)).2]
      refine (coord_vector _ _).trans ?_
      rw [proj_exp_smul]
      rfl) }⟩

/-- The classes of the turned and of the radial field differ. -/
theorem turnedClass_ne_radialClass : turnedClass ≠ radialClass := by
  intro h
  refine not_homotopic_inclusion_radial ?_
  have h1 := homotopic_slice radial_ne_zero h 0
    (toPunctured turned fun n => (turned_ne_zero n).1) fun n => by
      show turned n = coord (fieldOf turned _)
      rw [fieldOf, coord_vector, proj_exp_smul]
      rfl
  have h2 := upward_homotopic_turned.trans h1
  let J : C(S2, S2) := ⟨fun n => -n, continuous_neg⟩
  have h3 : upward.Homotopic inclusion := by
    convert ContinuousMap.Homotopic.comp h2 (ContinuousMap.Homotopic.refl J) using 1 <;>
      ext n : 2 <;> simp [J, upward, inclusion, toPunctured, radial]
  exact h3.symm.trans h2

variable {K : Knot.Link (𝓡 3) Space 1} {V : Knot.Tube K}

/-- A tube about a knot that winds once, in either sense, lifts to punctured space. -/
theorem exists_tubeLift
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Space)) →+ ℤ}
    (hα : IsWindingHom (fun z => (angle z : ℂ)) α) {σ : C(stdSimplex ℝ (Fin 2), Space)}
    (hσ : ∀ x, σ x = K 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)) {n : ℤ} (hn : n = 1 ∨ n = -1)
    (hcl : α (cycleClass ℤ (singularChainComplexB ℤ Space) 1
      (singularChainComplexB.ofSimplex ℤ 1 σ)) = n) (V : Knot.Tube K) :
    ∃ (P : ℝ × ℂ → E3) (B : ℝ), ContDiff ℝ ∞ P ∧ Function.Injective P ∧ (∀ p, P p ≠ 0) ∧
      (∀ p, proj (P p) = V 0 p) ∧
      (∀ y, y ≠ 0 → proj y ∈ V.closedTube → ∃ t w, ‖w‖ ≤ 1 ∧ P (t, w) = y) ∧
      ∀ t w, ‖w‖ ≤ 1 → |Real.log ‖P (t, w)‖ - n * t| ≤ B := by
  have hVc : Continuous (V 0) := (V.contMDiff 0).continuous
  obtain ⟨L, hL⟩ := SmoothEulerStructure.exists_continuous_log
    (⟨fun p => ⟨(angle (V 0 p) : ℂ), Circle.coe_ne_zero _⟩,
      (continuous_subtype_val.comp (continuous_fst.comp hVc)).subtype_mk _⟩ :
      C(ℝ × ℂ, {z : ℂ // z ≠ 0}))
  set s : ℝ × ℂ → ℝ := fun p => (L p).im with hsdef
  have hsc : Continuous s := Complex.continuous_im.comp L.continuous
  have hs : ∀ p, Circle.exp (s p) = angle (V 0 p) := fun p => by
    have h : Complex.exp (L p) = (angle (V 0 p) : ℂ) := hL p
    have hre : (L p).re = 0 := by
      have := congrArg (fun z : ℂ => ‖z‖) h
      rwa [Complex.norm_exp, Circle.norm_coe, Real.exp_eq_one_iff] at this
    refine Subtype.ext ?_
    rw [Circle.coe_exp, ← h]
    congr 1
    apply Complex.ext <;> simp [hsdef, hre]
  have hshift : ∀ (t : ℝ) (w : ℂ), s (t + 2 * Real.pi, w) = s (t, w) + n * (2 * Real.pi) := by
    have h0 : s (2 * Real.pi, 0) = s (0, 0) + n * (2 * Real.pi) := by
      have h := hα.2.2 σ ⟨fun x => s (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0) / (2 * Real.pi),
        (hsc.comp ((continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)).prodMk
          continuous_const)).div_const _⟩ ?_ fun x => ?_
      · rw [hcl] at h
        simp at h
        field_simp [Real.pi_ne_zero] at h
        linarith
      · rw [hσ, hσ]
        simpa using ((K.periodic' 0) 0).symm
      · show ((angle (σ x) : Circle) : ℂ) = _
        rw [hσ, ← V.core, ← hs, Circle.coe_exp]
        congr 1
        show (s (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0) : ℂ) * Complex.I = 2 * Real.pi *
          ((s (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I
        push_cast
        field_simp [Real.pi_ne_zero]
    intro t w
    refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (A := ℝ × ℂ)
      (g₁ := fun p : ℝ × ℂ => s (p.1 + 2 * Real.pi, p.2))
      (g₂ := fun p => s p + n * (2 * Real.pi)) (hsc.comp (by fun_prop)) (by fun_prop)
      (funext fun p => ?_) (0, 0) (by simpa using h0)) (t, w)
    show Circle.exp (s (p.1 + 2 * Real.pi, p.2)) = Circle.exp (s p + n * (2 * Real.pi))
    rw [hs, V.periodic, Prod.mk.eta, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hs]
  have hper : ∀ w, Function.Periodic (fun t => s (t, w) - n * t) (2 * Real.pi) := fun w t => by
    show s (t + 2 * Real.pi, w) - n * (t + 2 * Real.pi) = s (t, w) - n * t
    rw [hshift]
    ring
  have hper' : ∀ (k : ℤ) t w, s (t + k * (2 * Real.pi), w) = s (t, w) + n * (k * (2 * Real.pi)) :=
    fun k t w => by
      have h := (hper w).int_mul k t
      linarith
  set P : ℝ × ℂ → E3 := fun p => Real.exp (s p) • (axis (V 0 p)).1
  have hP0 : ∀ p, P p ≠ 0 := fun p =>
    smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere _)
  have hPV : ∀ p, proj (P p) = V 0 p := fun p => by
    rw [proj_exp_smul, hs]
    rfl
  have hlog : ∀ p, Real.log ‖P p‖ = s p := fun p => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_exp]
  have hPc : Continuous P :=
    (Real.continuous_exp.comp hsc).smul (continuous_subtype_val.comp (continuous_snd.comp hVc))
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn
    (f := fun p => s p - n * p.1) (by fun_prop)
  refine ⟨P, B, ?_, ?_, hP0, hPV, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p => ?_
    have hV : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (V 0) := by
      have := V.contMDiff 0
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    have hs' := mem_chart_source (V 0 p)
    have h := eventuallyEq_smul (f := P) (g := fun q => chart (V 0 p) (V 0 q)) (a := p)
      hPc.continuousAt (((chart _).continuousAt hs').comp hVc.continuousAt) (hP0 p)
      (chart_apply hs').1 (Filter.Eventually.mono (hVc.continuousAt.preimage_mem_nhds
        ((chart _).open_source.mem_nhds hs')) fun q hq => (hPV q).trans (chart_apply hq).2.symm)
    refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.const_smul _ ?_) h
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp p (contMDiffAt_extChartAt) hV.contMDiffAt)
  · rintro ⟨t, w⟩ ⟨t', w'⟩ h
    obtain ⟨-, rfl, k, hk⟩ := V.injective (i := 0) (j := 0) ((hPV _).symm.trans
      ((congrArg proj h).trans (hPV _)))
    have hsk := hper' k t' w
    rw [show t' + k * (2 * Real.pi) = t by linarith, ← hlog, h, hlog] at hsk
    have hk0 : (k : ℝ) * (2 * Real.pi) = 0 := by
      rcases hn with rfl | rfl <;> push_cast at hsk <;> linarith
    simp only [Prod.mk.injEq, and_true]
    linarith
  · intro y hy hmem
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hmem
    obtain rfl := Subsingleton.elim i 0
    obtain ⟨k, hk, hd⟩ := exists_int_of_proj_eq ((hPV (t, w)).trans he)
    refine ⟨t + (n * k : ℤ) * (2 * Real.pi), w, mem_closedBall_zero_iff.1 hw, ?_⟩
    have hV' : V 0 (t + (n * k : ℤ) * (2 * Real.pi), w) = V 0 (t, w) :=
      (Function.Periodic.int_mul (f := fun t => V 0 (t, w)) (fun t => V.periodic 0 t w) (n * k) t)
    show Real.exp (s _) • (axis (V 0 _)).1 = y
    rw [hV', he, show axis (proj y) = direction y from rfl]
    have he' : s (t + (n * k : ℤ) * (2 * Real.pi), w) = Real.log ‖y‖ := by
      rw [hper', hk, hlog]
      rcases hn with rfl | rfl <;> push_cast <;> ring
    rw [he', exp_log_smul_direction hy]
  · intro t w hw
    obtain ⟨t', ht', he⟩ := (hper w).exists_mem_Ico₀ Real.two_pi_pos t
    rw [hlog]
    rw [he]
    exact hB (t', w) ⟨Ico_subset_Icc_self ht', mem_closedBall_zero_iff.2 hw⟩

/-- A map that is linear in its argument with continuous coefficients is differentiable at the
origin. -/
theorem hasFDerivAt_apply_self {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : X → X →L[ℝ] Y} (hA : ContinuousAt A 0) :
    HasFDerivAt (fun p => A p p) (A 0) 0 := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  filter_upwards [hA.eventually (closedBall_mem_nhds (A 0) hc)] with p hp
  simp only [sub_zero, map_zero, ← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using hp) (norm_nonneg _))

/-- The differential of a tube, read through its lift. -/
theorem coord_mfderiv_tubeLift {P : ℝ × ℂ → E3} (hP : ContDiff ℝ ∞ P) (hP0 : ∀ p, P p ≠ 0)
    (hPV : ∀ p, proj (P p) = V 0 p) (p v : ℝ × ℂ) :
    coord (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) p v) = ‖P p‖⁻¹ • fderiv ℝ P p v := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
    show V 0 = proj ∘ P from (funext hPV).symm]
  have h := (hasMFDerivAt_proj (hP0 p)).comp p
    ((hP.differentiable (by simp)) p).hasFDerivAt.hasMFDerivAt
  rw [show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (proj ∘ P) p = _ from h.mfderiv]
  exact (congrArg coord (DFunLike.congr_fun (hasMFDerivAt_proj (hP0 p)).mfderiv
    (fderiv ℝ P p v)).symm).trans (coord_mfderiv_proj (hP0 p) _)

/-- The horizontal and vertical part of the interpolation between the two fields in the disc
coordinates, linearly in the point. -/
def modelMap (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (1 + Real.cos (Real.pi * ‖p.2‖)) •
      (ContinuousLinearMap.inl ℝ ℝ ℂ).comp (ContinuousLinearMap.fst ℝ ℝ ℂ) -
    ((Real.pi / 2 * Real.sinc (Real.pi / 2 * ‖p.2‖)) ^ 2 * p.2.re) •
      (ContinuousLinearMap.inl ℝ ℝ ℂ).comp (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) -
    ((Real.pi / 2 * Real.sinc (Real.pi / 2 * ‖p.2‖)) ^ 2 * p.2.im) •
      (ContinuousLinearMap.inl ℝ ℝ ℂ).comp (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
    ((1 / 2 + p.1) * (Real.pi * Real.sinc (Real.pi * ‖p.2‖))) •
      (ContinuousLinearMap.inr ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)

/-- The interpolation with the parameter `1 / 2 - t`, in the disc coordinates. -/
theorem modelMap_apply_self (p : ℝ × ℂ) :
    modelMap p p = ((1 - (1 / 2 - p.1)) * Real.cos (Real.pi * ‖p.2‖) - (1 / 2 - p.1),
      ((1 - (1 / 2 - p.1)) * (Real.sin (Real.pi * ‖p.2‖) / ‖p.2‖) : ℝ) • p.2) := by
  have hsinc : ∀ x : ℝ, Real.sinc x * x = Real.sin x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
  have hr : p.2.re * p.2.re + p.2.im * p.2.im = ‖p.2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hc : Real.cos (Real.pi * ‖p.2‖) = 1 -
      2 * ((Real.pi / 2 * Real.sinc (Real.pi / 2 * ‖p.2‖)) ^ 2 * ‖p.2‖ ^ 2) := by
    have h1 := Real.sin_sq_eq_half_sub (Real.pi / 2 * ‖p.2‖)
    rw [show 2 * (Real.pi / 2 * ‖p.2‖) = Real.pi * ‖p.2‖ by ring, ← hsinc] at h1
    linear_combination 2 * h1
  refine Prod.ext ?_ ?_
  · simp [modelMap]
    rw [hc]
    linear_combination -((Real.pi / 2 * Real.sinc (Real.pi / 2 * ‖p.2‖)) ^ 2) * hr
  · have h0 : (modelMap p p).2 =
        ((1 / 2 + p.1) * (Real.pi * Real.sinc (Real.pi * ‖p.2‖))) • p.2 := by
      simp [modelMap]
    rw [h0]
    rcases eq_or_ne p.2 0 with h | h
    · simp [h]
    · rw [← hsinc (Real.pi * ‖p.2‖)]
      congr 1
      field_simp [norm_ne_zero_iff.2 h]
      ring

/-- At the origin the interpolation preserves orientation. -/
theorem det_modelMap_zero : 0 < LinearMap.det (modelMap 0 : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) := by
  rw [show (modelMap 0 : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) = ((2 : ℝ) • LinearMap.id (M := ℝ)).prodMap
    ((Real.pi / 2) • LinearMap.id (M := ℂ)) from LinearMap.ext fun v =>
      Prod.ext (by simp [modelMap]; norm_num) (by simp [modelMap]; left; ring)]
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
    LinearMap.det_id]
  positivity

/-- Fields twisted along a tube that lifts are joined on punctured space by a family with a
single zero of index one. -/
theorem exists_interpolation {u v : ∀ z : Space, TangentSpace (𝓡 3) z}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (htw : Manifold3.IsChargeStructure.IsTwistOn univ V u v) {n : ℤ} (hn : n = 1 ∨ n = -1)
    {P : ℝ × ℂ → E3} {B : ℝ} (hP : ContDiff ℝ ∞ P) (hinj : Function.Injective P)
    (hP0 : ∀ p, P p ≠ 0) (hPV : ∀ p, proj (P p) = V 0 p)
    (hcover : ∀ y, y ≠ 0 → proj y ∈ V.closedTube → ∃ t w, ‖w‖ ≤ 1 ∧ P (t, w) = y)
    (hB : ∀ t w, ‖w‖ ≤ 1 → |Real.log ‖P (t, w)‖ - n * t| ≤ B) :
    ∃ W : E3 → E3, ContinuousOn W {0}ᶜ ∧ W (P 0) = 0 ∧
      (∀ y, y ≠ 0 → W y = 0 → y = P 0) ∧ IsOrientationPreservingAt W (P 0) ∧
      (∀ y, y ≠ 0 → n * Real.log ‖y‖ ≤ -(B + 1) → W y = coord (u (proj y))) ∧
      ∀ y, y ≠ 0 → B + 1 ≤ n * Real.log ‖y‖ → W y = coord (v (proj y)) := by
  set U₀ : E3 → E3 := fun y => coord (u (proj y))
  set V₀ : E3 → E3 := fun y => coord (v (proj y))
  have hproj : ContinuousOn proj {(0 : E3)}ᶜ :=
    fun y hy => (continuousAt_proj hy).continuousWithinAt
  have hU₀ : ContinuousOn U₀ {0}ᶜ :=
    (continuous_coord.comp_continuousOn (hu.1.comp_continuousOn hproj) :)
  have hV₀ : ContinuousOn V₀ {0}ᶜ :=
    (continuous_coord.comp_continuousOn (hv.1.comp_continuousOn hproj) :)
  have hne : ∀ y, U₀ y ≠ 0 ∧ V₀ y ≠ 0 := fun y => ⟨fun e => hu.2.1 (proj y)
      ((vector_coord _).symm.trans ((congrArg (vector _) e).trans (smul_zero (A := E3) _))),
    fun e => hv.2.1 (proj y)
      ((vector_coord _).symm.trans ((congrArg (vector _) e).trans (smul_zero (A := E3) _)))⟩
  have hoff : ∀ y, proj y ∉ V.closedTube → U₀ y = V₀ y := fun y hy =>
    congrArg coord (htw.2.2 (proj y) (mem_univ _) hy).symm
  have hon : ∀ t w, ‖w‖ ≤ 1 → U₀ (P (t, w)) = ‖P (t, w)‖⁻¹ • fderiv ℝ P (t, w) (-1, 0) ∧
      V₀ (P (t, w)) = ‖P (t, w)‖⁻¹ • fderiv ℝ P (t, w) (Real.cos (Real.pi * ‖w‖),
        ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) := fun t w hw =>
    ⟨(congrArg (fun z => coord (u z)) (hPV (t, w))).trans ((congrArg coord (htw.2.1 t w hw).1).trans
      (coord_mfderiv_tubeLift hP hP0 hPV _ _)),
    (congrArg (fun z => coord (v z)) (hPV (t, w))).trans ((congrArg coord (htw.2.1 t w hw).2).trans
      (coord_mfderiv_tubeLift hP hP0 hPV _ _))⟩
  have hDinj : ∀ p, Function.Injective (fderiv ℝ P p) := fun p a a' h => by
    refine V.mfderiv_injective 0 p ((vector_coord _).symm.trans (Eq.trans ?_ (vector_coord _)))
    refine congrArg (vector _) ?_
    exact (coord_mfderiv_tubeLift hP hP0 hPV p a).trans
      ((congrArg (‖P p‖⁻¹ • ·) h).trans (coord_mfderiv_tubeLift hP hP0 hPV p a').symm)
  set e : ∀ p, (ℝ × ℂ) ≃L[ℝ] E3 := fun p => ((fderiv ℝ P p).toLinearMap.linearEquivOfInjective
    (hDinj p) (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  have hstrict : ∀ p, HasStrictFDerivAt P (e p : ℝ × ℂ →L[ℝ] E3) p := fun p =>
    (hP.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv (ContinuousLinearMap.ext fun x => rfl)
  have hopen : Topology.IsOpenEmbedding P :=
    .of_continuous_injective_isOpenMap hP.continuous hinj
      (isOpenMap_iff_nhds_le.2 fun p => ((hstrict p).map_nhds_eq_of_equiv).ge)
  set cut : ℝ × ℂ → ℝ := fun p => max 0 (min 1 (1 / 2 - p.1))
  set Λ : E3 → ℝ := Function.extend P cut 0
  set W : E3 → E3 := fun y => V₀ y + Λ y • (U₀ y - V₀ y)
  have hWP : ∀ p, W (P p) = V₀ (P p) + cut p • (U₀ (P p) - V₀ (P p)) := fun p => by
    simp only [W, Λ, hinj.extend_apply]
  have hWoff : ∀ y, proj y ∉ V.closedTube → W y = U₀ y ∧ W y = V₀ y := fun y hy => by
    simp [W, hoff y hy]
  have hWc : ContinuousOn W {0}ᶜ := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hr : y ∈ range P
    · obtain ⟨p, rfl⟩ := hr
      refine hopen.continuousAt_iff.1 ?_
      have hU := (hU₀.comp_continuous hP.continuous hP0).continuousAt (x := p)
      have hV := (hV₀.comp_continuous hP.continuous hP0).continuousAt (x := p)
      have hcut : Continuous cut := by fun_prop
      refine (hV.add (hcut.continuousAt.smul (hU.sub hV))).congr
        (Eventually.of_forall fun q => (hWP q).symm)
    · have hnot : proj y ∉ V.closedTube := fun h => by
        obtain ⟨t, w, -, h'⟩ := hcover y hy h
        exact hr ⟨_, h'⟩
      have hVc : Continuous (V 0) := (V.contMDiff 0).continuous
      have hclosed : IsClosed V.closedTube := by
        have he : V.closedTube = V 0 '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1) := by
          ext z
          simp only [Knot.Tube.closedTube, mem_iUnion, mem_image]
          constructor
          · rintro ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩
            obtain rfl := Subsingleton.elim i 0
            obtain ⟨t', ht', h⟩ := Function.Periodic.exists_mem_Ico₀
              (f := fun t => V 0 (t, w)) (fun t => V.periodic 0 t w) Real.two_pi_pos t
            exact ⟨(t', w), ⟨Ico_subset_Icc_self ht', hw⟩, h.symm⟩
          · rintro ⟨q, ⟨-, hw⟩, rfl⟩
            exact ⟨0, q, ⟨mem_univ _, hw⟩, rfl⟩
        rw [he]
        exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image hVc).isClosed
      refine (hV₀.continuousAt (isOpen_compl_singleton.mem_nhds hy)).congr ?_
      filter_upwards [(continuousAt_proj hy).preimage_mem_nhds
        (hclosed.isOpen_compl.mem_nhds hnot)] with z hz
      exact (hWoff z hz).2.symm
  have hbound : ∀ t w, ‖w‖ ≤ 1 → |n * Real.log ‖P (t, w)‖ - t| ≤ B := fun t w hw => by
    rcases hn with rfl | rfl
    · simpa using hB t w hw
    · rw [abs_sub_comm]
      simpa [add_comm] using hB t w hw
  have hWtube : ∀ t w, ‖w‖ ≤ 1 → W (P (t, w)) = ‖P (t, w)‖⁻¹ • fderiv ℝ P (t, w)
      ((1 - cut (t, w)) * Real.cos (Real.pi * ‖w‖) - cut (t, w),
        ((1 - cut (t, w)) * (Real.sin (Real.pi * ‖w‖) / ‖w‖) : ℝ) • w) := fun t w hw => by
    rw [hWP, (hon t w hw).1, (hon t w hw).2]
    set c := cut (t, w)
    rw [show ((1 - c) * Real.cos (Real.pi * ‖w‖) - c,
        ((1 - c) * (Real.sin (Real.pi * ‖w‖) / ‖w‖) : ℝ) • w) =
        (1 - c) • ((Real.cos (Real.pi * ‖w‖),
          ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w) : ℝ × ℂ) + c • ((-1, 0) : ℝ × ℂ) from
      Prod.ext (by simp; ring) (by simp; ring), map_add, map_smul, map_smul]
    module
  have hcut0 : cut 0 = 1 / 2 := by norm_num [cut]
  refine ⟨W, hWc, ?_, fun y hy h0 => ?_, ?_, fun y hy hle => ?_, fun y hy hle => ?_⟩
  · rw [show (0 : ℝ × ℂ) = (0, 0) from rfl, hWtube 0 0 (by simp),
      show cut (0, 0) = 1 / 2 from hcut0]
    norm_num
    exact Or.inr (map_zero _)
  · by_cases hmem : proj y ∈ V.closedTube
    · obtain ⟨t, w, hw, rfl⟩ := hcover y hy hmem
      rw [hWtube t w hw, smul_eq_zero] at h0
      have h := hDinj _ ((h0.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hP0 _)))).trans
        (map_zero (fderiv ℝ P (t, w))).symm)
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have hw0 : w = 0 := by
        rcases smul_eq_zero.1 h2 with h2 | h2
        · rcases mul_eq_zero.1 h2 with h2 | h2
          · rw [h2] at h1
            simp at h1
            linarith
          · rcases div_eq_zero_iff.1 h2 with h2 | h2
            · rcases hw.eq_or_lt with hw1 | hw1
              · simp [hw1] at h1
              · by_contra hne
                exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (norm_pos_iff.2 hne))
                  (by nlinarith [Real.pi_pos])).ne' h2
            · exact norm_eq_zero.1 h2
        · exact h2
      subst hw0
      have hc : cut (t, 0) = 1 / 2 := by
        simp at h1
        linarith
      have ht : t = 0 := by
        simp only [cut] at hc
        rcases le_total (1 / 2 - t) 0 with h' | h'
        · rw [max_eq_left (min_le_of_right_le h')] at hc
          norm_num at hc
        · rcases le_total (1 / 2 - t) 1 with h'' | h''
          · rw [min_eq_right h'', max_eq_right h'] at hc
            linarith
          · rw [min_eq_left h'', max_eq_right zero_le_one] at hc
            norm_num at hc
      subst ht
      rfl
    · exact absurd ((hWoff y hmem).2.symm.trans h0) (hne y).2
  · set A : ℝ × ℂ → (ℝ × ℂ →L[ℝ] E3) := fun p => ‖P p‖⁻¹ • (fderiv ℝ P p).comp (modelMap p)
    have hA : ContinuousAt A 0 := by
      refine ContinuousAt.smul (hP.continuous.norm.continuousAt.inv₀
        (norm_ne_zero_iff.2 (hP0 0))) (Continuous.continuousAt ?_)
      have h1 : Continuous (fderiv ℝ P) := hP.continuous_fderiv (by simp)
      have h2 : Continuous modelMap := by unfold modelMap; fun_prop
      exact h1.clm_comp h2
    have hA0 := hasFDerivAt_apply_self hA
    have hinv := (hstrict 0).to_localInverse
    have hright := (hstrict 0).eventually_right_inverse
    set g := (hstrict 0).localInverse P (e 0) 0
    have hg0 : g (P 0) = 0 := (hstrict 0).localInverse_apply_image
    have hd : HasFDerivAt W ((A 0).comp ((e 0).symm : E3 →L[ℝ] ℝ × ℂ)) (P 0) := by
      have hA1 : HasFDerivAt (fun p => A p p) (A 0) (g (P 0)) := by rw [hg0]; exact hA0
      refine (hA1.comp (P 0) hinv.hasFDerivAt).congr_of_eventuallyEq ?_
      have hnear : {p : ℝ × ℂ | |p.1| < 1 / 2 ∧ ‖p.2‖ < 1} ∈ 𝓝 (g (P 0)) := by
        rw [hg0]
        exact ((isOpen_lt (f := fun p : ℝ × ℂ => |p.1|) (g := fun _ => 1 / 2) (by fun_prop)
          continuous_const).inter (isOpen_lt (f := fun p : ℝ × ℂ => ‖p.2‖) (g := fun _ => 1)
          (by fun_prop) continuous_const)).mem_nhds ⟨by norm_num, by norm_num⟩
      filter_upwards [hright, hinv.continuousAt.preimage_mem_nhds hnear] with y hy hy'
      obtain ⟨h1, h2⟩ := hy'
      show W y = A (g y) (g y)
      conv_lhs => rw [← hy]
      rw [hWtube (g y).1 (g y).2 h2.le, show cut ((g y).1, (g y).2) = 1 / 2 - (g y).1 from by
        obtain ⟨h3, h4⟩ := abs_lt.1 h1
        simp only [cut]
        rw [min_eq_right (by linarith), max_eq_right (by linarith)],
        ← modelMap_apply_self (g y)]
      rfl
    refine isOrientationPreservingAt_of_hasFDerivAt hd ?_ ?_
    · filter_upwards [isOpen_compl_singleton.mem_nhds (hP0 0)] with y hy
      exact hWc.continuousAt (isOpen_compl_singleton.mem_nhds hy)
    · rw [ContinuousLinearMap.det, show (((A 0).comp ((e 0).symm : E3 →L[ℝ] ℝ × ℂ)) :
          E3 →ₗ[ℝ] E3) = ‖P 0‖⁻¹ • ((e 0).toLinearEquiv.toLinearMap ∘ₗ
            (modelMap 0 : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) ∘ₗ (e 0).toLinearEquiv.symm.toLinearMap) from rfl,
        LinearMap.det_smul, LinearMap.det_conj, finrank_euclideanSpace_fin]
      exact mul_pos (pow_pos (inv_pos.2 (norm_pos_iff.2 (hP0 0))) 3) det_modelMap_zero
  · by_cases hmem : proj y ∈ V.closedTube
    · obtain ⟨t, w, hw, rfl⟩ := hcover y hy hmem
      obtain ⟨h1, -⟩ := abs_le.1 (hbound t w hw)
      rw [hWP, show cut (t, w) = 1 from by
        simp only [cut]
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]]
      simp [U₀]
    · exact (hWoff y hmem).1
  · by_cases hmem : proj y ∈ V.closedTube
    · obtain ⟨t, w, hw, rfl⟩ := hcover y hy hmem
      obtain ⟨-, h2⟩ := abs_le.1 (hbound t w hw)
      rw [hWP, show cut (t, w) = 0 from by
        simp only [cut]
        rw [max_eq_left (min_le_of_right_le (by linarith))]]
      simp [V₀]
    · exact (hWoff y hmem).2

/-- **The obstruction.**  No tube about a knot winding once turns the class of the turned field
into the class of the radial one, and none about a knot winding minus once the other way. -/
theorem not_isTwistOn
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Space)) →+ ℤ}
    (hα : IsWindingHom (fun z => (angle z : ℂ)) α) {σ : C(stdSimplex ℝ (Fin 2), Space)}
    (hσ : ∀ x, σ x = K 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1))
    {u v : ∀ z : Space, TangentSpace (𝓡 3) z}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (htw : Manifold3.IsChargeStructure.IsTwistOn univ V u v)
    (h : α (cycleClass ℤ (singularChainComplexB ℤ Space) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ)) = 1 ∧
        SmoothEulerStructure.mk u hu = turnedClass ∧ SmoothEulerStructure.mk v hv = radialClass ∨
      α (cycleClass ℤ (singularChainComplexB ℤ Space) 1
          (singularChainComplexB.ofSimplex ℤ 1 σ)) = -1 ∧
        SmoothEulerStructure.mk u hu = radialClass ∧ SmoothEulerStructure.mk v hv = turnedClass) :
    False := by
  obtain ⟨n, hn, hcl⟩ : ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ α (cycleClass ℤ
      (singularChainComplexB ℤ Space) 1 (singularChainComplexB.ofSimplex ℤ 1 σ)) = n := by
    rcases h with h | h
    · exact ⟨1, .inl rfl, h.1⟩
    · exact ⟨-1, .inr rfl, h.1⟩
  obtain ⟨P, B, hP, hinj, hP0, hPV, hcover, hB⟩ := exists_tubeLift hα hσ hn hcl V
  obtain ⟨W, hWc, hWb, hzero, hpres, hlow, hhigh⟩ :=
    exists_interpolation hu hv htw hn hP hinj hP0 hPV hcover hB
  set b := P 0 with hbdef
  have hb0 : b ≠ 0 := hP0 0
  have hbB : |Real.log ‖b‖| ≤ B := by
    simpa [hbdef, ← Prod.mk_zero_zero] using hB 0 0 (by simp)
  have hnorm : ∀ (t : ℝ) (m : S2), ‖Real.exp t • m.1‖ = Real.exp t := fun t m => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hne0 : ∀ (t : ℝ) (m : S2), Real.exp t • m.1 ≠ 0 := fun t m =>
    smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere m)
  have hWne : ∀ t : ℝ, B + 2 ≤ |t| → ∀ m : S2, W (Real.exp t • m.1) ≠ 0 := fun t ht m e => by
    have h' := congrArg (fun y => Real.log ‖y‖) (hzero _ (hne0 t m) e)
    simp only [hnorm, Real.log_exp] at h'
    rw [← h'] at hbB
    linarith
  set T := B + 2 with hTdef
  have hT0 : 0 ≤ T := by have := (abs_nonneg _).trans hbB; linarith
  set slice : ∀ t : ℝ, T ≤ |t| → C(S2, Punctured) := fun t ht =>
    ⟨fun m => ⟨W (Real.exp t • m.1), hWne t ht m⟩,
      (hWc.comp_continuous (by fun_prop) (hne0 t)).subtype_mk _⟩
  have hT : T ≤ |T| := le_abs_self T
  have hT' : T ≤ |(-T)| := (abs_neg T).symm ▸ hT
  -- the two ends
  obtain ⟨hin, hout⟩ : (slice (-T) hT').Homotopic (toPunctured turned fun m => (turned_ne_zero m).1) ∧
      (slice T hT).Homotopic (toPunctured radial radial_ne_zero) := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain rfl : n = 1 := hcl.symm.trans h1
      exact ⟨homotopic_slice (fun m => (turned_ne_zero m).1) h2 (-T) _ fun m =>
          hlow _ (hne0 _ m) (by rw [hnorm, Real.log_exp]; push_cast; linarith),
        homotopic_slice radial_ne_zero h3 T _ fun m =>
          hhigh _ (hne0 _ m) (by rw [hnorm, Real.log_exp]; push_cast; linarith)⟩
    · obtain rfl : n = -1 := hcl.symm.trans h1
      exact ⟨homotopic_slice (fun m => (turned_ne_zero m).1) h3 (-T) _ fun m =>
          hhigh _ (hne0 _ m) (by rw [hnorm, Real.log_exp]; push_cast; linarith),
        homotopic_slice radial_ne_zero h2 T _ fun m =>
          hlow _ (hne0 _ m) (by rw [hnorm, Real.log_exp]; push_cast; linarith)⟩
  obtain ⟨H⟩ := upward_homotopic_turned.trans hin.symm
  -- the family filled into the small ball
  set ε := Real.exp (-T)
  have hε : 0 < ε := Real.exp_pos _
  have hεb : ε < ‖b‖ := by
    rw [← Real.exp_log (norm_pos_iff.2 hb0), Real.exp_lt_exp]
    linarith [(abs_le.1 hbB).1]
  have hbR : ‖b‖ < Real.exp T := by
    rw [← Real.exp_log (norm_pos_iff.2 hb0), Real.exp_lt_exp]
    linarith [(abs_le.1 hbB).2]
  set F : E3 → E3 := fun y =>
    if ‖y‖ ≤ ε then (H (projIcc 0 1 zero_le_one (2 * ‖y‖ / ε - 1), direction y)).1 else W y
  have hFzero : ∀ y, F y = 0 → y = b := fun y hy => by
    simp only [F] at hy
    split_ifs at hy with hle
    · exact absurd hy (H _).2
    · exact hzero y (fun e => hle (by simp [e, hε.le])) hy
  have hFout : ∀ y, ε < ‖y‖ → F y = W y := fun y hy => if_neg hy.not_ge
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    rcases eq_or_ne y 0 with rfl | hy
    · refine (continuousAt_const (y := EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).congr ?_
      filter_upwards [ball_mem_nhds (0 : E3) (half_pos hε)] with z hz
      rw [mem_ball_zero_iff] at hz
      simp only [F, if_pos (show ‖z‖ ≤ ε by linarith)]
      rw [projIcc_of_le_left _ (by
        rw [sub_nonpos, div_le_one hε]
        linarith)]
      exact (congrArg Subtype.val (H.map_zero_left _)).symm
    · refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
        (isOpen_compl_singleton.mem_nhds hy)
      have hd : Continuous fun z : ({0}ᶜ : Set E3) => direction z.1 :=
        continuous_snd.comp isLocalHomeomorph_proj.continuous
      refine Continuous.if_le (continuous_subtype_val.comp (H.continuous.comp
        ((continuous_projIcc.comp (by fun_prop)).prodMk hd))) hWc.domRestrict
        (by fun_prop) continuous_const fun z hz => ?_
      show (H (_, direction z.1)).1 = W z.1
      rw [hz, show 2 * ε / ε - 1 = 1 by field_simp [hε.ne']; norm_num, projIcc_right]
      refine (congrArg Subtype.val (H.map_one_left _)).trans ?_
      show W (ε • (direction z.1).1) = W z.1
      rw [← hz, ← Real.exp_log (norm_pos_iff.2 z.2), exp_log_smul_direction z.2]
  -- near the zero
  obtain ⟨-, ρ, hρ, φ, ψ, hφ, hψ, hφψ⟩ := hpres
  set δ := min ρ (‖b‖ - ε) / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min hρ (sub_pos.2 hεb))
  have hδρ : δ < ρ := by have := min_le_left ρ (‖b‖ - ε); linarith
  have hδb : δ < ‖b‖ - ε := by have := min_le_right ρ (‖b‖ - ε); linarith
  have hδm : ∀ m : S2, ‖δ • m.1‖ = δ := fun m => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hδ.le]
  let j : C(S2, {y : E3 // y ∈ ball b ρ \ {b}}) :=
    ⟨fun m => ⟨b + δ • m.1, by
      refine ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hδm]; exact hδρ, fun e => ?_⟩
      simp [hδ.ne', ne_zero_of_mem_unit_sphere m] at e⟩, by fun_prop⟩
  have h1 : inclusion.Homotopic (φ.comp j) := by
    refine ContinuousMap.Homotopic.trans (ContinuousMap.Homotopic.symm ?_)
      (ContinuousMap.Homotopic.comp hφψ.symm (.refl j))
    exact ⟨{
      toFun := fun p => ⟨((1 - (p.1 : ℝ)) * δ + p.1) • p.2.1,
        smul_ne_zero (by
          rcases p.1.2.1.eq_or_lt with h0 | h0
          · simp [← h0, hδ.ne']
          · have := mul_nonneg (sub_nonneg.2 p.1.2.2) hδ.le
            linarith) (ne_zero_of_mem_unit_sphere _)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun m => Subtype.ext (by simp [hψ, j])
      map_one_left := fun m => Subtype.ext (by simp [inclusion]) }⟩
  -- the spheres between the small one about the zero and the large one
  have h2 : (slice T hT).Homotopic (φ.comp j) := by
    set r : unitInterval → ℝ := fun τ => (1 - (τ : ℝ)) * Real.exp T + τ * δ
    exact ⟨{
      toFun := fun p => ⟨F ((p.1 : ℝ) • b + r p.1 • p.2.1), fun e => by
        have h := congrArg norm (show r p.1 • p.2.1 = (1 - (p.1 : ℝ)) • b by
          rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]
          exact hFzero _ e)
        rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
          Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)] at h
        have hr := h ▸ le_abs_self (r p.1)
        simp only [r] at hr
        rcases p.1.2.1.eq_or_lt with h0 | h0
        · rw [← h0] at hr
          linarith
        · have := mul_nonneg (sub_nonneg.2 p.1.2.2) (sub_nonneg.2 hbR.le)
          have := mul_pos h0 hδ
          linarith⟩
      continuous_toFun := (hFc.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun m => Subtype.ext (by
        show F ((((0 : unitInterval) : ℝ)) • b + r 0 • m.1) = W (Real.exp T • m.1)
        simp only [r, Set.Icc.coe_zero, zero_smul, zero_add, sub_zero, one_mul, zero_mul, add_zero]
        exact hFout _ (by rw [hnorm]; exact hεb.trans hbR))
      map_one_left := fun m => Subtype.ext (by
        show F ((((1 : unitInterval) : ℝ)) • b + r 1 • m.1) = (φ (j m) : E3)
        simp only [r, Set.Icc.coe_one, one_smul, sub_self, zero_mul, zero_add, one_mul]
        rw [hφ, hWb, sub_zero]
        refine hFout _ ?_
        have := norm_sub_le (b + δ • m.1) (δ • m.1)
        rw [add_sub_cancel_right, hδm] at this
        linarith) }⟩
  exact not_homotopic_inclusion_radial (h1.trans (h2.symm.trans hout))

end ScalingQuotient
