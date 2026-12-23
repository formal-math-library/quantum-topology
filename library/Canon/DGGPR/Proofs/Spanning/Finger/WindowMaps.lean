/-
The windows at a finger as oriented parametrisations.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.Cap
import Canon.DGGPR.Proofs.Spanning.Finger.Window
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Windows as oriented parametrisations

Windows in columns of the cube reverse the orientation of space, and so do the windows of the
outgoing collar over the plane of a site below height `1`, for there they are images of windows
of the cap.  A diffeomorphism of space supported in such a slab acts through a window.

## Main definitions

* `DGGPR.Finger.spaceReversed`: the orientation of the cube opposite to the standard one.

## Main results

* `DGGPR.Finger.preservesAt_windowMap`,
  `DGGPR.Finger.Site.isLocalDiffeomorphAt_and_preservesAt_outWindow`.
* `DGGPR.Finger.contMDiffAt_invFunOn`: parametrisations have smooth inverses.
* `DGGPR.Finger.exists_extend_slab`: diffeomorphisms supported in a slab act through
  parametrisations of it.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter Function Module Manifold
open CGP (cylinderPoint)

noncomputable section

universe u

namespace DGGPR.Finger

/-- The orientation of the cube opposite to the standard one. -/
def spaceReversed : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
  -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation

/-- A map of space into the cube whose derivative has negative determinant carries the standard
orientation to the reversed one. -/
theorem preservesAt_spaceReversed {f : E3 → ℝ × ℝ × ℝ} {p : E3}
    (h : det3 (fderiv ℝ f p (EuclideanSpace.single 0 1)) (fderiv ℝ f p (EuclideanSpace.single 1 1))
      (fderiv ℝ f p (EuclideanSpace.single 2 1)) < 0) :
    (Manifold.Orientation.euclidean 3).PreservesAt spaceReversed f p := by
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) finrank_space
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Basis.ofEquivFun spaceCoord)
    (Basis.orientation_reindex _ _).symm rfl ?_
  have hfun : (fun i => mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) f p
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
      fun i => fderiv ℝ f p (EuclideanSpace.single i 1) := by
    funext i
    rw [mfderiv_eq_fderiv, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  exact lt_of_eq_of_lt ((congrArg (Basis.ofEquivFun spaceCoord).det hfun).trans
    (det_spaceBasis _)) h

/-- Windows with falling heights reverse the orientation of space. -/
theorem preservesAt_windowMap {c : ℝ × ℝ} {w : ℝ} {h : ℝ → ℝ} (hw : 0 < w)
    (hh : ContDiff ℝ ∞ h) {p : E3} (hd : deriv h (p 2) < 0) :
    (Manifold.Orientation.euclidean 3).PreservesAt spaceReversed (windowMap c w h) p := by
  refine preservesAt_spaceReversed ?_
  set A := fderiv ℝ (squash w) (planePart p)
  have hA : 0 < A (EuclideanSpace.single 0 1) 0 * A (EuclideanSpace.single 1 1) 1 -
      A (EuclideanSpace.single 1 1) 0 * A (EuclideanSpace.single 0 1) 1 := by
    have h0 := det_fderiv_squash_pos hw (planePart p)
    rw [ContinuousLinearMap.det, ←
      LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two] at h0
    simpa [LinearMap.toMatrix_apply, A] using h0
  have e0 : planePart (EuclideanSpace.single 0 1 : E3) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp
  have e1 : planePart (EuclideanSpace.single 1 1 : E3) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have e2 : planePart (EuclideanSpace.single 2 1 : E3) = 0 := by
    ext i; fin_cases i <;> simp
  rw [fderiv_windowMap hh, fderiv_windowMap hh, fderiv_windowMap hh, e0, e1, e2]
  simp only [map_zero, det3, PiLp.single_apply, PiLp.zero_apply]
  norm_num
  nlinarith [hA, hd]

/-- A parametrisation has a smooth inverse. -/
theorem contMDiffAt_invFunOn {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {f : E3 → X} {U : Set E3} (hU : IsOpen U) (hinj : InjOn f U) {x : E3}
    (hx : x ∈ U) (hf : IsLocalDiffeomorphAt (𝓡 3) I ∞ f x) :
    ContMDiffAt I (𝓡 3) ∞ (invFunOn f U) (f x) := by
  have hmem := hf.localInverse_mem_source
  have hc : ContinuousAt hf.localInverse (f x) :=
    hf.localInverse.contMDiffOn_toFun.continuousOn.continuousAt
      (hf.localInverse.open_source.mem_nhds hmem)
  have hback : hf.localInverse (f x) = x :=
    hf.localInverse_left_inv hf.localInverse_mem_target
  refine (hf.contmdiffOn_localInverse.contMDiffAt
    (hf.localInverse.open_source.mem_nhds hmem)).congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hmem,
    hc.eventually_mem (hU.mem_nhds (by rwa [hback]))] with y hy hyU
  have e : f (hf.localInverse y) = y := hf.localInverse_right_inv hy
  exact hinj (invFunOn_mem ⟨_, hyU, e⟩) hyU ((invFunOn_eq ⟨_, hyU, e⟩).trans e.symm)

/-- The slab of the heights between `0` and `1`. -/
def slab : Set E3 :=
  {p | p 2 ∈ Ioo (0 : ℝ) 1}

theorem isOpen_slab : IsOpen slab :=
  isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

variable {C : Type u} {R S : DecoratedSurface C} (σ : Site S)

namespace Site

variable (W : BordismB R.surface S.surface)

theorem continuous_outWindow : Continuous (σ.outWindow W) :=
  W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    ((continuous_halfLineMk.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).prodMk
      (σ.contMDiff_plane.continuous.comp planePart.continuous))

theorem injOn_outWindow : InjOn (σ.outWindow W) {p | 0 ≤ p 2} := fun p hp q hq h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (W.injective_outCollar h)
  refine ext_planePart (σ.injective_plane h2) ?_
  have := congrArg halfLineCoord h1
  rwa [halfLineCoord_mk_of_nonneg hp, halfLineCoord_mk_of_nonneg hq] at this

/-- In the slab the window of the collar is the image of the window of the cap. -/
theorem outWindow_eq_comp {p : E3} (hp : p ∈ slab) :
    σ.outWindow W p = cylinderToOutCollar W (BordismB.cylinder S.surface)
      (BordismB.cylinderDiffeomorph S.surface) reparam (σ.capWindow p) := by
  have h := capHeight_mem_Ioo (u := p 2) hp
  simp only [outWindow, capWindow, cylinderToOutCollar, CGP.cylinderDiffeomorph_cylinderPoint,
    projIcc_of_mem _ (Ioo_subset_Icc_self h), reparam_capHeight, sub_sub_cancel]

/-- The window of the collar is a parametrisation of the slab which reverses orientation. -/
theorem isLocalDiffeomorphAt_and_preservesAt_outWindow {p : E3} (hp : p ∈ slab) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ (σ.outWindow W) p ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (-W.orientation) (σ.outWindow W) p := by
  have hne : σ.tubes.nhd.Nonempty := σ.tubes.nhd_nonempty σ.index
  set j := cylinderToOutCollar W (BordismB.cylinder S.surface)
    (BordismB.cylinderDiffeomorph S.surface) reparam
  have hcap : deriv capHeight (p 2) < 0 := by
    rcases (deriv_capHeight_ne_zero (p 2)).lt_or_gt with h | h
    · exact h
    have h2 : deriv (reparam ∘ capHeight) (p 2) = -1 := by
      rw [show reparam ∘ capHeight = fun v => 1 - v from funext reparam_capHeight]
      simp
    rw [deriv_comp _ (isCylinderReparam_reparam.contDiff.differentiable (by simp) _)
      (contDiff_capHeight.differentiable (by simp) _)] at h2
    nlinarith [isCylinderReparam_reparam.deriv_pos (capHeight (p 2))]
  have hnhd : σ.capMap p ∈ σ.tubes.nhd :=
    ⟨⟨σ.index, σ.capMap_mem_tube p⟩, capHeight_mem_Ioo hp⟩
  have hpos : 0 < ((BordismB.cylinderDiffeomorph S.surface
      (σ.tubes.chart hne (σ.capMap p))).1 : ℝ) := by
    rw [σ.chart_capMap hne, capWindow, CGP.cylinderDiffeomorph_cylinderPoint,
      projIcc_of_mem _ (Ioo_subset_Icc_self (capHeight_mem_Ioo hp))]
    exact (capHeight_mem_Ioo hp).1
  have hjd := isLocalDiffeomorphAt_cylinderToOutCollar W (BordismB.cylinder S.surface)
    (BordismB.cylinderDiffeomorph S.surface) isCylinderReparam_reparam hpos
  have hj := preservesAt_cylinderToOutCollar W (BordismB.cylinder S.surface)
    (BordismB.cylinderDiffeomorph S.surface) isCylinderReparam_reparam
    (BordismB.cylinderDiffeomorph_outCollar _) hpos
  have hchart : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (BordismB.cylinder S.surface).orientation (σ.tubes.chart hne) (σ.capMap p) := by
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_
      (σ.tubes.eventuallyEq_chart hne (σ.capMap_mem_tube p)).symm
    have h := CGP.preservesAt_cylinderPoint_comp S.surface
      (σ.tubes.contMDiff_disc σ.index) (σ.tubes.preserves_disc σ.index) one_pos
      (CGP.tubeCentre σ.count σ.index) hnhd.2
    simp only [one_smul] at h
    exact h
  have hcd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) σ.capMap p :=
    ((contDiff_windowMap contDiff_capHeight).differentiable (by simp) p).mdifferentiableAt
  have htd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (σ.tubes.chart hne) (σ.capMap p) :=
    (σ.tubes.contMDiffAt_chart hne hnhd).mdifferentiableAt (by simp)
  have h0 : (Manifold.Orientation.euclidean 3).PreservesAt
      (-(BordismB.cylinder S.surface).orientation) (σ.tubes.chart hne ∘ σ.capMap) p :=
    (Manifold.Orientation.PreservesAt.neg_neg hchart).comp
      (preservesAt_windowMap σ.radius_pos contDiff_capHeight hcap) htd hcd
  set g : E3 → (BordismB.cylinder S.surface).carrier := σ.tubes.chart hne ∘ σ.capMap
  have hjm : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (g p) :=
    hjd.mdifferentiableAt (by simp)
  have h1 : (Manifold.Orientation.euclidean 3).PreservesAt (-W.orientation) (j ∘ g) p :=
    Manifold.Orientation.PreservesAt.comp (Manifold.Orientation.PreservesAt.neg_neg hj) h0 hjm
      (htd.comp p hcd)
  have he : j ∘ g =ᶠ[𝓝 p] σ.outWindow W := by
    filter_upwards [isOpen_slab.mem_nhds hp] with q hq
    exact ((σ.outWindow_eq_comp W hq).trans (congrArg j (σ.chart_capMap hne q).symm)).symm
  have h2 := h1.congr_of_eventuallyEq he
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_, h2⟩
  · filter_upwards [isOpen_slab.mem_nhds hp] with q hq
    refine (W.isLocalDiffeomorph_outCollar.contMDiff.contMDiffAt).comp q
      (ContMDiffAt.prodMk ?_ (σ.contMDiff_plane.comp planePart.contDiff.contMDiff).contMDiffAt)
    rw [contMDiffAt_iff_halfLineCoord_comp]
    refine (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff.contMDiffAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_slab.mem_nhds hq] with r hr
    exact halfLineCoord_mk_of_nonneg hr.1.le
  · obtain ⟨A, hA, -⟩ := h2
    rw [show ⇑(mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (σ.outWindow W) p) = A from funext fun v => (hA v).symm]
    exact A.bijective

end Site

section Extend

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A diffeomorphism of space supported in a compact part of the slab acts through every
parametrisation of the slab, fixing the rest and preserving every orientation. -/
theorem exists_extend_slab {i : E3 → X} (hi : ∀ p ∈ slab, IsLocalDiffeomorphAt (𝓡 3) I ∞ i p)
    (hinj : InjOn i slab) (F : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) {K : Set E3} (hK : IsCompact K)
    (hKs : K ⊆ slab) (hF : ∀ p ∉ K, F p = p) :
    ∃ g : X ≃ₘ^∞⟮I, I⟯ X, (∀ o : Manifold.Orientation I X, o.Preserves o g) ∧
      (∀ p ∈ slab, g (i p) = i (F p)) ∧ ∀ x ∉ i '' K, g x = x := by
  have hin : ∀ (A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3), (∀ p ∉ K, A p = p) → ∀ p ∈ slab, A p ∈ slab :=
    fun A hA p hp => by
      by_cases h : A p ∈ K
      · exact hKs h
      · have e : A p = p := A.injective (hA _ h)
        rwa [e]
  have hF' : ∀ p ∉ K, F.symm p = p := fun p hp => by
    conv_lhs => rw [← hF p hp, F.symm_apply_apply]
  -- space as the slab
  set a : E3 → E3 := fun q => !₂[q 0, q 1, Real.sigmoid (q 2)]
  set b : E3 → E3 := fun p => !₂[p 0, p 1, Real.log (p 2 / (1 - p 2))]
  have ha : ∀ q, a q ∈ slab := fun q => by
    simp only [slab, a, mem_ofPred_eq, Matrix.cons_val]
    exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  have hab : ∀ p ∈ slab, a (b p) = p := fun p hp => by
    have e : Real.sigmoid (Real.log (p 2 / (1 - p 2))) = p 2 := by
      have h1 : 0 < 1 - p 2 := by linarith [hp.2]
      have h0 : p 2 ≠ 0 := hp.1.ne'
      rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hp.1 h1)]
      field_simp
      ring
    ext k; fin_cases k <;> simp [a, b, e]
  have hba : ∀ q, b (a q) = q := fun q => by
    have e : Real.log (Real.sigmoid (q 2) / (1 - Real.sigmoid (q 2))) = q 2 := by
      rw [Real.sigmoid_def, show (1 + Real.exp (-q 2))⁻¹ / (1 - (1 + Real.exp (-q 2))⁻¹) =
        Real.exp (q 2) by rw [Real.exp_neg]; field_simp; ring, Real.log_exp]
    ext k; fin_cases k <;> simp [a, b, e]
  have has : ContDiff ℝ ∞ a := contDiff_euclidean.2 fun k => by
    fin_cases k <;> simp [a]
    exacts [by fun_prop, by fun_prop, (contDiff_sigmoid.of_le le_top).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff]
  have hbs : ∀ p ∈ slab, ContDiffAt ℝ ∞ b p := fun p hp => contDiffAt_euclidean.2 fun k => by
    have h1 : ContDiffAt ℝ ∞ (fun p : E3 => p 2) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt
    fin_cases k <;> simp [b]
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt
    · exact (h1.div (contDiffAt_const.sub h1) (by linarith [hp.2])).log
        (div_pos hp.1 (by linarith [hp.2])).ne'
  have hcd : ∀ (A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3), (∀ p ∉ K, A p = p) →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (b ∘ A ∘ a) := fun A hA => contMDiff_iff_contDiff.2 <|
    contDiff_iff_contDiffAt.2 fun q =>
      (hbs _ (hin A hA _ (ha q))).comp q (A.contDiff.comp has).contDiffAt
  let F' : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
    { toFun := b ∘ F ∘ a
      invFun := b ∘ F.symm ∘ a
      left_inv := fun q => by
        simp only [comp_apply, hab _ (hin F hF _ (ha q)), F.symm_apply_apply, hba]
      right_inv := fun q => by
        simp only [comp_apply, hab _ (hin F.symm hF' _ (ha q)), F.apply_symm_apply, hba]
      contMDiff_toFun := hcd F hF
      contMDiff_invFun := hcd F.symm hF' }
  have had : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ a := fun q =>
    ⟨{ toFun := a
       invFun := b
       source := univ
       target := slab
       map_source' := fun q _ => ha q
       map_target' := fun _ _ => mem_univ _
       left_inv' := fun q _ => hba q
       right_inv' := hab
       open_source := isOpen_univ
       open_target := isOpen_slab
       contMDiffOn_toFun := has.contMDiff.contMDiffOn
       contMDiffOn_invFun := fun p hp =>
        (hbs p hp).contMDiffAt.contMDiffWithinAt },
      mem_univ q, fun _ _ => rfl⟩
  obtain ⟨g, hgo, hg, hgout⟩ := Manifold.exists_diffeomorph_extend_ball (i := i ∘ a)
    (fun q => (had q).comp (hg := hi _ (ha q)))
    (fun q q' e => by rw [← hba q, hinj (ha q) (ha q') e, hba]) F'
    (hK.image_of_continuousOn fun p hp => (hbs p (hKs hp)).continuousAt.continuousWithinAt)
    (fun q hq => by
      show b (F (a q)) = q
      rw [hF _ fun h => hq ⟨_, h, hba q⟩, hba])
  refine ⟨g, hgo, fun p hp => ?_, fun x hx => hgout x ?_⟩
  · have h := hg (b p)
    simp only [comp_apply, hab p hp] at h
    rw [h]
    show i (a (b (F (a (b p))))) = _
    rw [hab p hp, hab _ (hin F hF p hp)]
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact hx ⟨p, hp, by simp [hab p (hKs hp)]⟩

end Extend

end DGGPR.Finger

end
