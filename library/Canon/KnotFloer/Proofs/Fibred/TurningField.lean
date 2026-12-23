/-
A field that turns the angle of a regular surface exterior and runs along the meridian discs next to
the knot.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Signed
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceExterior
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The turning field of a regular surface exterior

When the angle map of a surface exterior has no critical point on the exterior, a smooth field
turns it at unit speed, and next to the knot stays in the meridian discs and changes the height at
minus twice the sign of the exterior with two meridians as sutures.

## Main results

* `FarFloer.FibredDetection.exists_tube_of_height_lt`
* `FarFloer.FibredDetection.eventually_norm_eq_one`
* `FarFloer.FibredDetection.rateAlong_re_im_of_norm_eq_one`
* `FarFloer.FibredDetection.exists_turningField`
-/

noncomputable section

open Set Filter Function Topology Metric Bundle
open Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- A point of the exterior of height less than one is in the tube. -/
theorem exists_tube_of_height_lt (hX : IsSurfaceExterior F τ E φ) {x : SphereThree}
    (h0 : 0 ≤ E.height x) (h1 : E.height x < 1) :
    ∃ z w, x = toSphereThree (τ (z, w)) ∧ 1 ≤ ‖w‖ ∧ ‖w‖ < 2 := by
  by_cases hx : x ∈ (toSphereThree ∘ τ) '' (univ ×ˢ ball 0 2)
  swap
  · linarith [hX.one_le_height x hx]
  obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hx
  rw [mem_ball_zero_iff] at hw
  refine ⟨z, w, rfl, ?_, hw⟩
  rw [comp_apply, hX.height_tube z w hw] at h0
  nlinarith [norm_nonneg w]

/-- The angle has norm one near the exterior. -/
theorem eventually_norm_eq_one (hX : IsSurfaceExterior F τ E φ) {x : SphereThree}
    (hx : 0 ≤ E.height x) : ∀ᶠ y in 𝓝 x, ‖φ y‖ = 1 := by
  rcases hx.lt_or_eq with h | h
  · filter_upwards [(isOpen_lt continuous_const E.isCompactSide.contMDiff.continuous).mem_nhds h]
      with y hy using hX.isSheet.norm_eq_one y (le_of_lt hy)
  obtain ⟨z, w, rfl, hw1, hw2⟩ := exists_tube_of_height_lt hX hx (by rw [← h]; norm_num)
  have ho : IsOpen ((toSphereThree ∘ τ) '' (univ ×ˢ {v : ℂ | 1 / 2 < ‖v‖ ∧ ‖v‖ < 2})) :=
    hX.isSeifertFramedTube.1.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)))
  filter_upwards [ho.mem_nhds (mem_image_of_mem _ (show (z, w) ∈ _ from
    ⟨mem_univ _, by linarith, hw2⟩))] with y hy
  obtain ⟨⟨z', v⟩, ⟨-, hv1, hv2⟩, rfl⟩ := hy
  rw [comp_apply, hX.angle_tube z' v hv1 hv2, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (by linarith)]

/-- A field moves a map of norm one along the circle. -/
theorem rateAlong_re_im_of_norm_eq_one {x : SphereThree} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (h1 : ∀ᶠ y in 𝓝 x, ‖φ y‖ = 1) (X : SphereThree → EuclideanSpace ℝ (Fin 3)) :
    rateAlong X (fun y => (φ y).re) x = -(turnRate X φ x * (φ x).im) ∧
      rateAlong X (fun y => (φ y).im) x = turnRate X φ x * (φ x).re := by
  have hsq : ∀ᶠ y in 𝓝 x, (φ y).re * (φ y).re + (φ y).im * (φ y).im = 1 := by
    filter_upwards [h1] with y hy
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hy, one_pow]
  have hd : rateAlong X (fun y => (φ y).re * (φ y).re + (φ y).im * (φ y).im) x = 0 := by
    rw [rateAlong, (show (fun y => (φ y).re * (φ y).re + (φ y).im * (φ y).im) =ᶠ[𝓝 x]
      fun _ => (1 : ℝ) from hsq).mfderiv_eq, mfderiv_const]
    rfl
  have hr : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).re) x :=
    (Complex.reCLM.contDiff.contMDiff.comp hφ).mdifferentiableAt (n := ∞) (by simp)
  have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
    (Complex.imCLM.contDiff.contMDiff.comp hφ).mdifferentiableAt (n := ∞) (by simp)
  rw [rateAlong_add X (u := fun y => (φ y).re * (φ y).re) (v := fun y => (φ y).im * (φ y).im)
    (hr.mul hr) (hi.mul hi), rateAlong_mul X hr hr, rateAlong_mul X hi hi] at hd
  have h := hsq.self_of_nhds
  constructor
  · rw [turnRate]
    linear_combination (φ x).re / 2 * hd - rateAlong X (fun y => (φ y).re) x * h
  · rw [turnRate]
    linear_combination (φ x).im / 2 * hd - rateAlong X (fun y => (φ y).im) x * h

/-- The rates along a combination of two vectors. -/
private theorem rateAlong_combo (u : SphereThree → ℝ) (x : SphereThree) (a b : ℝ)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    rateAlong (fun _ => a • v + b • w) u x =
      a * rateAlong (fun _ => v) u x + b * rateAlong (fun _ => w) u x := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  show L (a • v + b • w) = a * L v + b * L w
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The derivative along a curve in the disc at a place of the knot. -/
private theorem mfderiv_apply_discCurve {σ : Circle × ℂ → SphereThree} {u : SphereThree → ℝ}
    {z : Circle} {γ : ℝ → ℂ} {c : ℂ} {d : ℝ}
    (hσ : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ (z, γ 0))
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (σ (z, γ 0)))
    (hγ : HasDerivAt γ c 0) (hd : HasDerivAt (fun t => u (σ (z, γ t))) d 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (σ (z, γ 0))
      (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ (z, γ 0) ((0 : EuclideanSpace ℝ (Fin 1)), c)) =
        d := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun t : ℝ => (z, γ t)) 0
      (ContinuousLinearMap.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
        ((1 : ℝ →L[ℝ] ℝ).smulRight c)) :=
    HasMFDerivAt.prodMk (hasMFDerivAt_const z (0 : ℝ)) hγ.hasFDerivAt.hasMFDerivAt
  have hA := mfderiv_comp_apply (0 : ℝ) hu (hσ.comp (0 : ℝ) h.mdifferentiableAt) (1 : ℝ)
  rw [mfderiv_comp_apply (0 : ℝ) hσ h.mdifferentiableAt (1 : ℝ), h.mfderiv] at hA
  have hl : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (u ∘ σ ∘ fun t : ℝ => (z, γ t)) 0 =
      ContinuousLinearMap.toSpanSingleton ℝ d := hd.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [hl] at hA
  have hP : ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
      ((1 : ℝ →L[ℝ] ℝ).smulRight c)) 1 = ((0 : EuclideanSpace ℝ (Fin 1)), c) :=
    Prod.ext rfl (one_smul ℝ c)
  erw [hP] at hA
  exact hA.symm.trans (ContinuousLinearMap.toSpanSingleton_apply_one ℝ d)

/-- The image of a vector tangent to a disc. -/
private theorem tangentMap_discVector (σ : Circle × ℂ → SphereThree) (p : Circle × ℂ) (c : ℂ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ ((equivTangentBundleProd (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ).symm
      ((⟨p.1, 0⟩ : TangentBundle (𝓡 1) Circle), (⟨p.2, c⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ))) =
      ⟨σ p, mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ p ((0 : EuclideanSpace ℝ (Fin 1)), c)⟩ :=
  rfl

/-- A vector at one point is the same vector at an equal point. -/
private theorem tangentBundle_mk_congr {x y : SphereThree} (h : x = y)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (⟨x, v⟩ : TangentBundle (𝓡 3) SphereThree) = ⟨y, v⟩ :=
  h ▸ rfl

/-- In the tube there is a field that turns the angle at unit speed, stays in the meridian discs
and changes the height at rate `4 * z.re` at the place `z`. -/
private theorem exists_discField (hX : IsSurfaceExterior F τ E φ) {g : SphereThree → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hsign : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → g (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re) :
    ∃ V : SphereThree → EuclideanSpace ℝ (Fin 3),
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) SphereThree))
        ((toSphereThree ∘ τ) '' (univ ×ˢ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2})) ∧
      ∀ z w, 1 / 2 < ‖w‖ → ‖w‖ < 2 →
        turnRate V φ (toSphereThree (τ (z, w))) = 1 ∧
        rateAlong V E.height (toSphereThree (τ (z, w))) = -2 * g (toSphereThree (τ (z, w))) ∧
        rateAlong V g (toSphereThree (τ (z, w))) = 0 := by
  classical
  set σ : Circle × ℂ → SphereThree := toSphereThree ∘ τ with hσdef
  have hσe : IsOpenEmbedding σ := hX.isSeifertFramedTube.1.isOpenEmbedding
  have hσd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ :=
    hX.isSeifertFramedTube.1.isLocalDiffeomorph
  have : Nonempty (Circle × ℂ) := ⟨(1, 0)⟩
  set U : Set (Circle × ℂ) := univ ×ˢ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2}
  have hU : IsOpen U := isOpen_univ.prod
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  let c : Circle × ℂ → ℂ := fun p =>
    (((2 * (p.1 : ℂ).re / ‖p.2‖ ^ 2 : ℝ) : ℂ) + Complex.I) * p.2
  have hc : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ c U := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    have h1 : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun p : Circle × ℂ => ((p.1 : ℂ), p.2)) U :=
      (((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst).prodMk_space
        contMDiff_snd).contMDiffOn
    have h2 : ContDiffOn ℝ ∞
        (fun q : ℂ × ℂ => (((2 * q.1.re / ‖q.2‖ ^ 2 : ℝ) : ℂ) + Complex.I) * q.2)
        {q | q.2 ≠ 0} :=
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)).contDiffOn).div
          ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn fun q hq => by
            have : 0 < ‖q.2‖ := norm_pos_iff.2 hq
            show ‖q.2‖ ^ 2 ≠ 0
            positivity)).add contDiffOn_const).mul contDiff_snd.contDiffOn
    exact h2.contMDiffOn.comp h1 fun p hp h => by
      have h' := hp.2.1
      rw [show p.2 = 0 from h, norm_zero] at h'
      linarith
  let X : Circle × ℂ → TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) := fun p =>
    (equivTangentBundleProd (𝓡 1) Circle 𝓘(ℝ, ℂ) ℂ).symm
      ((⟨p.1, 0⟩ : TangentBundle (𝓡 1) Circle), (⟨p.2, c p⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ))
  have hXs : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)).tangent ∞ X U := by
    refine contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
    · exact ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 1) : Circle → Type _)).comp
        contMDiff_fst).contMDiffOn
    · have h : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent ∞
          (fun p : Circle × ℂ => ((p.2, c p) : ModelProd ℂ ℂ)) U :=
        contMDiff_snd.contMDiffOn.prodMk hc
      rw [chartedSpaceSelf_prod] at h
      exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (𝕜 := ℝ) (E := ℂ) (H := ℂ)
        (I := 𝓘(ℝ, ℂ))).comp_contMDiffOn h
  let inv : SphereThree → Circle × ℂ := Function.invFun σ
  have hinv : ∀ p, inv (σ p) = p := Function.leftInverse_invFun hσe.injective
  let V : SphereThree → EuclideanSpace ℝ (Fin 3) := fun x =>
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ (inv x) ((0 : EuclideanSpace ℝ (Fin 1)), c (inv x))
  let T : SphereThree → TangentBundle (𝓡 3) SphereThree := fun x => ⟨σ (inv x), V x⟩
  refine ⟨V, ?_, fun z w hw1 hw2 => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hT : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ T (σ p) := by
      have hi : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ inv (σ p) := by
        refine IsLocalDiffeomorphAt.contMDiffAt_comp_iff (hσd p) |>.1 ?_
        exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall hinv)
      have hXp : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3).tangent ∞
          (fun q => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ (X q)) (inv (σ p)) := by
        rw [hinv]
        exact (ContMDiff.contMDiff_tangentMap (fun x => (hσd x).contMDiffAt) (m := ∞)
          le_rfl).contMDiffAt.comp p (hXs.contMDiffAt (hU.mem_nhds hp))
      exact (hXp.congr_of_eventuallyEq (Eventually.of_forall fun q =>
        (tangentMap_discVector σ q (c q)).symm)).comp (σ p) hi
    refine (hT.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hσe.isOpen_range.mem_nhds (mem_range_self p)] with x hx
    obtain ⟨q, rfl⟩ := hx
    exact tangentBundle_mk_congr (congrArg σ (hinv q)).symm (V (σ q))
  -- the rates are the derivatives along a spiral in the disc
  set k : ℝ := 2 * (z : ℂ).re / ‖w‖ ^ 2 with hk
  let γ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * ((k : ℂ) + Complex.I)) * w
  have hγ0 : γ 0 = w := by simp [γ]
  have hγd : HasDerivAt γ (((k : ℂ) + Complex.I) * w) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const
      ((k : ℂ) + Complex.I)).cexp.mul_const w).congr_deriv ?_
    simp
  have hγn : ∀ t, ‖γ t‖ = Real.exp (t * k) * ‖w‖ := fun t => by
    rw [norm_mul, Complex.norm_exp]
    simp
  have hrate : ∀ (u : SphereThree → ℝ) (d : ℝ),
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (σ (z, w)) → HasDerivAt (fun t => u (σ (z, γ t))) d 0 →
      rateAlong V u (σ (z, w)) = d := fun u d hu hd => by
    have hσw := (hσd (z, γ 0)).contMDiffAt.mdifferentiableAt (by simp)
    have hA := mfderiv_apply_discCurve hσw (by rwa [hγ0]) hγd hd
    rw [hγ0] at hA
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (σ (z, w)) (V (σ (z, w))) = d
    have hV : V (σ (z, w)) = mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) σ (z, w)
        ((0 : EuclideanSpace ℝ (Fin 1)), ((k : ℂ) + Complex.I) * w) := by
      simp only [V]
      rw [hinv]
    rw [hV]
    exact hA
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 < ‖γ t‖ ∧ ‖γ t‖ < 2 :=
    (hγd.continuousAt.norm).eventually
      ((isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 2)).mem_nhds
        (show ‖γ 0‖ ∈ Ioo (1 / 2 : ℝ) 2 by rw [hγ0]; exact ⟨hw1, hw2⟩))
  have hw0 : 0 < ‖w‖ := by linarith
  have hφ := hX.isSheet.contMDiff
  rw [show toSphereThree (τ (z, w)) = σ (z, w) from rfl]
  refine ⟨?_, ?_, ?_⟩
  · -- the angle
    have hang : (fun t => φ (σ (z, γ t))) =ᶠ[𝓝 0]
        fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * φ (σ (z, w)) := by
      filter_upwards [hnear] with t ⟨h1, h2⟩
      rw [show φ (σ (z, γ t)) = _ from hX.angle_tube z _ h1 h2,
        show φ (σ (z, w)) = _ from hX.angle_tube z w hw1 hw2, hγn, Complex.ofReal_mul,
        Complex.ofReal_exp]
      have hw' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
      show Complex.exp ((t : ℂ) * ((k : ℂ) + Complex.I)) * w /
        (Complex.exp ((t * k : ℝ) : ℂ) * (‖w‖ : ℂ)) = _
      rw [mul_add, Complex.exp_add, Complex.ofReal_mul]
      field_simp
    have hd : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * φ (σ (z, w)))
        (Complex.I * φ (σ (z, w))) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp.mul_const
        _).congr_deriv ?_
      simp
    have hre := hrate (fun y => (φ y).re) _
      ((Complex.reCLM.contDiff.contMDiff.comp hφ).mdifferentiableAt (n := ∞) (by simp))
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).congr_of_eventuallyEq
        (hang.fun_comp Complex.re))
    have him := hrate (fun y => (φ y).im) _
      ((Complex.imCLM.contDiff.contMDiff.comp hφ).mdifferentiableAt (n := ∞) (by simp))
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).congr_of_eventuallyEq
        (hang.fun_comp Complex.im))
    rw [turnRate, hre, him]
    have h1 : ‖φ (σ (z, w))‖ = 1 := by
      rw [show φ (σ (z, w)) = _ from hX.angle_tube z w hw1 hw2, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hw0.le, div_self hw0.ne']
    have h2 := Complex.normSq_eq_norm_sq (φ (σ (z, w)))
    rw [h1, Complex.normSq_apply] at h2
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    linear_combination h2
  · -- the height
    have hd : HasDerivAt (fun t : ℝ => (Real.exp (t * k) * ‖w‖) ^ 2 - 1) (2 * k * ‖w‖ ^ 2) 0 := by
      refine (((((hasDerivAt_id (0 : ℝ)).mul_const k).exp).mul_const ‖w‖).pow 2).sub_const 1
        |>.congr_deriv ?_
      simp
      ring
    rw [hrate E.height _ (E.isCompactSide.contMDiff.mdifferentiableAt (by simp))
      (hd.congr_of_eventuallyEq (by
        filter_upwards [hnear] with t ⟨_, h2⟩
        rw [show E.height (σ (z, γ t)) = _ from hX.height_tube z _ h2, hγn])),
      show g (σ (z, w)) = _ from hsign z w hw2, hk]
    field_simp
  · -- the place along the knot
    exact hrate g 0 (hg.mdifferentiableAt (by simp))
      ((hasDerivAt_const (0 : ℝ) (-2 * (z : ℂ).re)).congr_of_eventuallyEq (by
        filter_upwards [hnear] with t ⟨_, h2⟩
        exact hsign z _ h2))

/-- A regular angle map is turned at unit speed by a smooth field that next to the knot stays in
the meridian discs and changes the height at minus twice the sign of the meridians. -/
theorem exists_turningField (hX : IsSurfaceExterior F τ E φ)
    (hreg : ∀ x, 0 ≤ E.height x → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) φ x ≠ 0) {g : SphereThree → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hsign : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → g (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re) :
    ∃ V : SphereThree → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) SphereThree)) ∧
      ∀ x, 0 ≤ E.height x → turnRate V φ x = 1 ∧
        (E.height x ≤ 3 / 4 → rateAlong V E.height x = -2 * g x ∧ rateAlong V g x = 0) := by
  classical
  let t : ∀ x : SphereThree, Set (TangentSpace (𝓡 3) x) := fun x => {v | 0 ≤ E.height x →
    turnRate (fun _ => v) φ x = 1 ∧ (E.height x ≤ 3 / 4 →
      rateAlong (fun _ => v) E.height x = -2 * g x ∧ rateAlong (fun _ => v) g x = 0)}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b _ _ hab hx => by
    obtain ⟨hu1, hu2⟩ := hu hx
    obtain ⟨hv1, hv2⟩ := hv hx
    refine ⟨?_, fun hx' => ⟨?_, ?_⟩⟩
    · simp only [turnRate] at hu1 hv1 ⊢
      erw [rateAlong_combo, rateAlong_combo]
      linear_combination a * hu1 + b * hv1 + hab
    · erw [rateAlong_combo]
      linear_combination a * (hu2 hx').1 + b * (hv2 hx').1 + (-2 * g x) * hab
    · erw [rateAlong_combo]
      linear_combination a * (hu2 hx').2 + b * (hv2 hx').2
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := ⊤)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : SphereThree → Type _) t ht
    fun x₀ => by
    have hh := E.isCompactSide.contMDiff.continuous
    rcases lt_or_ge (E.height x₀) 0 with h0 | h0
    · exact ⟨_, (isOpen_lt hh continuous_const).mem_nhds h0, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : SphereThree → Type _)).contMDiffOn,
        fun y (hy : E.height y < 0) hy' => absurd hy' (not_le.2 hy)⟩
    rcases le_or_gt (E.height x₀) (3 / 4) with h1 | h1
    · obtain ⟨V, hV, hVr⟩ := exists_discField hX hg hsign
      obtain ⟨z, w, rfl, hw1, hw2⟩ := exists_tube_of_height_lt hX h0 (by linarith)
      refine ⟨_, IsOpen.mem_nhds ?_ (mem_image_of_mem (toSphereThree ∘ τ)
        (show (z, w) ∈ univ ×ˢ {v : ℂ | 1 / 2 < ‖v‖ ∧ ‖v‖ < 2} from
          ⟨mem_univ _, by linarith, hw2⟩)), V, hV, ?_⟩
      · exact hX.isSeifertFramedTube.1.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod
          ((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)))
      rintro _ ⟨⟨z', v⟩, ⟨-, hv1, hv2⟩, rfl⟩ -
      obtain ⟨ha, hb, hc⟩ := hVr z' v hv1 hv2
      exact ⟨ha, fun _ => ⟨hb, hc⟩⟩
    -- away from the knot a local field turns the angle
    set e := φ x₀
    let G : SphereThree → ℝ := fun y => e.re * (φ y).im - e.im * (φ y).re
    have hre := Complex.reCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff
    have him := Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff
    have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G :=
      (contMDiff_const.mul him).sub (contMDiff_const.mul hre)
    have hGrate : ∀ (X : SphereThree → EuclideanSpace ℝ (Fin 3)) y, 0 ≤ E.height y →
        rateAlong X G y = turnRate X φ y * (e.re * (φ y).re + e.im * (φ y).im) := fun X y hy => by
      obtain ⟨hr, hi⟩ :=
        rateAlong_re_im_of_norm_eq_one hX.isSheet.contMDiff (eventually_norm_eq_one hX hy) X
      have hadd := rateAlong_add X (u := fun z => e.re * (φ z).im)
        (v := fun z => -e.im * (φ z).re)
        ((contMDiff_const.mul him).mdifferentiableAt (by simp) (x := y))
        ((contMDiff_const.mul hre).mdifferentiableAt (by simp) (x := y))
      rw [rateAlong_mul X (v := fun z => (φ z).im) mdifferentiableAt_const
          (him.mdifferentiableAt (by simp) (x := y)),
        rateAlong_mul X (v := fun z => (φ z).re) mdifferentiableAt_const
          (hre.mdifferentiableAt (by simp) (x := y)),
        rateAlong_const, rateAlong_const] at hadd
      rw [show G = fun z => e.re * (φ z).im + -e.im * (φ z).re from funext fun z => by
        simp only [G]; ring, hadd, hr, hi]
      ring
    have hGne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x₀ ≠ 0 := fun h => hreg x₀ h0 (by
      refine ContinuousLinearMap.ext fun (v : EuclideanSpace ℝ (Fin 3)) => ?_
      have hG0 : rateAlong (fun _ => v) G x₀ = 0 := DFunLike.congr_fun h v
      have he : e.re * e.re + e.im * e.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hX.isSheet.norm_eq_one x₀ h0,
          one_pow]
      rw [hGrate _ x₀ h0, he, mul_one] at hG0
      obtain ⟨hr, hi⟩ := rateAlong_re_im_of_norm_eq_one hX.isSheet.contMDiff
        (eventually_norm_eq_one hX h0) (fun _ => v)
      have hd := hX.isSheet.contMDiff.mdifferentiableAt (by simp) (x := x₀)
      rw [hG0] at hr hi
      rw [rateAlong_comp (fun _ => v) (f := fun q : ℂ => q.re)
        Complex.reCLM.differentiableAt hd] at hr
      rw [rateAlong_comp (fun _ => v) (f := fun q : ℂ => q.im)
        Complex.imCLM.differentiableAt hd] at hi
      rw [show (fun q : ℂ => q.re) = Complex.reCLM from rfl, Complex.reCLM.fderiv] at hr
      rw [show (fun q : ℂ => q.im) = Complex.imCLM from rfl, Complex.imCLM.fderiv] at hi
      refine Complex.ext (hr.trans ?_) (hi.trans ?_) <;>
        simp only [zero_mul, neg_zero] <;> rfl)
    obtain ⟨W, Y, hW, hx₀W, -, hY, hY1⟩ :=
      Canon.exists_local_field_mfderiv_eq_one isOpen_univ hG.contMDiffOn (mem_univ x₀) hGne
    refine ⟨W ∩ {y | 3 / 4 < E.height y}, inter_mem (hW.mem_nhds hx₀W)
      ((isOpen_lt continuous_const hh).mem_nhds h1),
      fun y => (e.re * (φ y).re + e.im * (φ y).im) • Y y,
      (((contMDiff_const.mul hre).add (contMDiff_const.mul him)).contMDiffOn.smul_section
        hY).mono inter_subset_left, ?_⟩
    rintro y ⟨hyW, hy : 3 / 4 < E.height y⟩ hy0
    refine ⟨?_, fun h => absurd h (not_le.2 hy)⟩
    let v : EuclideanSpace ℝ (Fin 3) := Y y
    have h1' : rateAlong (fun _ => v) G y = 1 := hY1 y hyW
    rw [hGrate _ y hy0] at h1'
    have hl : ∀ u : SphereThree → ℝ,
        rateAlong (fun _ => (e.re * (φ y).re + e.im * (φ y).im) • v) u y =
          (e.re * (φ y).re + e.im * (φ y).im) * rateAlong (fun _ => v) u y := fun u =>
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y).map_smul _ v
    simp only [turnRate] at h1' ⊢
    erw [hl, hl]
    linear_combination h1'
  exact ⟨fun x => s x, s.contMDiff, fun x hx => hs x hx⟩

end FarFloer.FibredDetection

end
