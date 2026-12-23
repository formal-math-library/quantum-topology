/-
The family of dilations of the sphere which joins the identity to the Gluck twist.
-/
import Canon.Bordism.GluckTwist
import Canon.Lemmas.Bordism.GluckCriterion.ProjectivePlaneTubes
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The twisting family on the cylinder over `S² × S¹`

At the point `(s, x, θ)` of `[0, 1] × S² × S¹` put `c = (1 - s) + s θ`.  The map
`ζ ↦ c ζ` of the sphere, in the stereographic coordinate, is the identity at `s = 0` and the Gluck
twist at `s = 1`; it fails to be a diffeomorphism only for `c = 0`, at `(1/2, -1)`.  Near there `c`
is a coordinate on the open disc.

## Main definitions

* `Manifold.TwistFamily.scale`: the number `c`.
* `Manifold.TwistFamily.fibreScale c`: the map `ζ ↦ c ζ` of the sphere.
* `Manifold.TwistFamily.fibrewise g`: the fibrewise map `ζ ↦ g c ζ` of the cylinder.
* `Manifold.TwistFamily.southBall`, `Manifold.TwistFamily.northBall`: the balls at the south and
  at the north pole of the sphere over `c = 0`.
-/

open Set Function Metric Module Manifold.CircleSurgery Kirby Kirby.ProjectivePlane
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold.TwistFamily

/-- The number `(1 - s) + s θ`. -/
def scale (b : Icc (0 : ℝ) 1 × Circle) : ℂ :=
  (1 - ((b.1 : ℝ) : ℂ)) + ((b.1 : ℝ) : ℂ) * (b.2 : ℂ)

/-- The projection of the cylinder over `S² × S¹` to `[0, 1] × S¹`. -/
def base (m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    Icc (0 : ℝ) 1 × Circle :=
  (m.1, m.2.2)

/-- The projection is smooth. -/
theorem contMDiff_base :
    ContMDiff ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) ((𝓡∂ 1).prod (𝓡 1)) ∞ base :=
  contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)

/-- The number depends smoothly on the point. -/
theorem contMDiff_scale : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ scale := by
  have hs : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun b : Icc (0 : ℝ) 1 × Circle => ((b.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_fst)
  have h := (contMDiff_const (c := (1 : ℂ))).sub hs |>.add
    ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).smul
      (Manifold.contMDiff_circle_coe.comp contMDiff_snd) :
      ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        fun b : Icc (0 : ℝ) 1 × Circle => (b.1 : ℝ) • (b.2 : ℂ))
  refine h.congr fun b => ?_
  simp [scale, Complex.real_smul]

/-- The square modulus of the number. -/
theorem normSq_scale (b : Icc (0 : ℝ) 1 × Circle) :
    Complex.normSq (scale b) =
      1 - 2 * (b.1 : ℝ) * (1 - (b.1 : ℝ)) * (1 - (b.2 : ℂ).re) := by
  have h : (b.2 : ℂ).re * (b.2 : ℂ).re + (b.2 : ℂ).im * (b.2 : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  simp [scale, Complex.normSq_apply]
  linear_combination (b.1 : ℝ) ^ 2 * h

/-- The number vanishes only over `(1/2, -1)`. -/
theorem eq_half_of_scale_eq_zero {b : Icc (0 : ℝ) 1 × Circle} (h : scale b = 0) :
    (b.1 : ℝ) = 1 / 2 ∧ (b.2 : ℂ) = -1 := by
  have e := normSq_scale b
  rw [h, map_zero] at e
  have hθ : (b.2 : ℂ).re * (b.2 : ℂ).re + (b.2 : ℂ).im * (b.2 : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  obtain ⟨h0, h1⟩ := b.1.2
  have hre : (b.2 : ℂ).re = -1 := by
    nlinarith [sq_nonneg ((b.1 : ℝ) - 1 / 2), sq_nonneg (b.2 : ℂ).im,
      mul_nonneg h0 (sub_nonneg.2 h1)]
  have hs : (b.1 : ℝ) = 1 / 2 := by
    rw [hre] at e
    nlinarith [sq_nonneg ((b.1 : ℝ) - 1 / 2)]
  refine ⟨hs, Complex.ext (by simpa using hre) ?_⟩
  have : (b.2 : ℂ).im * (b.2 : ℂ).im = 0 := by rw [hre] at hθ; linarith
  simpa using this

/-- At the bottom the number is one. -/
theorem scale_zero {s : Icc (0 : ℝ) 1} (hs : (s : ℝ) = 0) (θ : Circle) : scale (s, θ) = 1 := by
  simp [scale, hs]

/-- At the top the number is the point of the circle. -/
theorem scale_one {s : Icc (0 : ℝ) 1} (hs : (s : ℝ) = 1) (θ : Circle) :
    scale (s, θ) = (θ : ℂ) := by
  simp [scale, hs]

/-! ### The dilations of the sphere -/

/-- The vector whose direction is the image of `x` under `ζ ↦ c ζ`. -/
def fibreVector (c : ℂ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (c.re * x 0 - c.im * x 1), 2 * (c.im * x 0 + c.re * x 1),
    (1 + x 2) - Complex.normSq c * (1 - x 2)]

/-- The map `ζ ↦ c ζ` of the sphere in the stereographic coordinate. -/
def fibreScale (c : ℂ) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Schoenflies.sphereRetraction 2 (fibreVector c x)

/-- For `c ≠ 0` the vector does not vanish. -/
theorem fibreVector_ne_zero {c : ℂ} (hc : c ≠ 0) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    fibreVector c x ≠ 0 := by
  intro h
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [fibreVector] at e0 e1 e2
  have hn := Complex.normSq_pos.2 hc
  set a := (x : EuclideanSpace ℝ (Fin 3)) 0
  set b := (x : EuclideanSpace ℝ (Fin 3)) 1
  set d := (x : EuclideanSpace ℝ (Fin 3)) 2
  have ha : a = 0 := by
    have : Complex.normSq c * a = 0 := by
      rw [Complex.normSq_apply]
      linear_combination c.re * e0 + c.im * e1
    exact (mul_eq_zero.1 this).resolve_left hn.ne'
  have hb : b = 0 := by
    have : Complex.normSq c * b = 0 := by
      rw [Complex.normSq_apply]
      linear_combination c.re * e1 - c.im * e0
    exact (mul_eq_zero.1 this).resolve_left hn.ne'
  have hs : a ^ 2 + b ^ 2 + d ^ 2 = 1 := coe_sphere_norm x
  rw [ha, hb] at hs
  rcases sq_eq_one_iff.1 (by linarith : d ^ 2 = 1) with hd | hd <;> rw [hd] at e2 <;> nlinarith

/-- The map depends smoothly on the number and the point. -/
theorem contMDiffAt_fibreScale {c : ℂ} {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hc : c ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℂ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => fibreScale p.1 p.2) (c, x) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have hv : ContDiff ℝ ∞ fun p : ℂ × EuclideanSpace ℝ (Fin 3) => fibreVector p.1 p.2 := by
    have hre : ContDiff ℝ ∞ fun p : ℂ × EuclideanSpace ℝ (Fin 3) => p.1.re :=
      Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ fun p : ℂ × EuclideanSpace ℝ (Fin 3) => p.1.im :=
      Complex.imCLM.contDiff.comp contDiff_fst
    have hx : ∀ i, ContDiff ℝ ∞ fun p : ℂ × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
      (contDiff_piLp_apply 2).comp contDiff_snd
    simp only [fibreVector, Complex.normSq_apply]
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact contDiff_const.mul ((hre.mul (hx 0)).sub (him.mul (hx 1)))
    · exact contDiff_const.mul ((him.mul (hx 0)).add (hre.mul (hx 1)))
    · exact (contDiff_const.add (hx 2)).sub
        (((hre.mul hre).add (him.mul him)).mul (contDiff_const.sub (hx 2)))
  refine (contMDiffAt_sphereRetraction (fibreVector_ne_zero hc x)).comp (c, x)
    (f := fun p : ℂ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => fibreVector p.1 p.2) ?_
  refine hv.contMDiff.contMDiffAt.comp (c, x)
    (f := fun p : ℂ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (p.1, (p.2 : EuclideanSpace ℝ (Fin 3)))) ?_
  have h : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun p : ℂ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (p.1, (p.2 : EuclideanSpace ℝ (Fin 3)))) (c, x) :=
    contMDiffAt_fst.prodMk (contMDiff_coe_sphere.contMDiffAt.comp (c, x) contMDiffAt_snd)
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

/-- The dilation by one is the identity. -/
theorem fibreScale_one (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : fibreScale 1 x = x := by
  have h : fibreVector 1 x = (2 : ℝ) • (x : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i <;> simp [fibreVector]
    ring
  rw [fibreScale, h, retraction_smul two_pos (ne_zero_of_mem_unit_sphere x), retraction_coe]

/-- The dilations fix the south pole. -/
theorem fibreScale_southParam_zero {c : ℂ} (hc : c ≠ 0) :
    fibreScale c (southParam 0) = southParam 0 := by
  have hn := Complex.normSq_pos.2 hc
  have h : fibreVector c (southParam 0) =
      (2 * Complex.normSq c) • (southParam 0 : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i <;>
      simp [fibreVector, southParam, coe_flipSphere, negCoord_apply, coe_toSphere]
    ring
  rw [fibreScale, h, retraction_smul (by positivity) (ne_zero_of_mem_unit_sphere _),
    retraction_coe]

/-- In the coordinate centred at the north pole the dilation multiplies by `c`. -/
theorem fibreScale_toSphere (c : ℂ) (q : EuclideanSpace ℝ (Fin 2)) :
    fibreScale c (toSphere q) = toSphere (planeNumber.symm (c * planeNumber q)) := by
  set q' := planeNumber.symm (c * planeNumber q)
  have hq : planeNumber q' = c * planeNumber q := planeNumber.apply_symm_apply _
  have h0 : q' 0 = c.re * q 0 - c.im * q 1 := by
    simpa [planeNumber_apply] using congrArg Complex.re hq
  have h1 : q' 1 = c.re * q 1 + c.im * q 0 := by
    simpa [planeNumber_apply] using congrArg Complex.im hq
  have hn : ‖q'‖ ^ 2 = Complex.normSq c * ‖q‖ ^ 2 := by
    rw [norm_sq_fin_two, norm_sq_fin_two, h0, h1, Complex.normSq_apply]
    ring
  have hpos : (0 : ℝ) < 1 + ‖q‖ ^ 2 := by positivity
  have h : fibreVector c (toSphere q) = (2 / (1 + ‖q‖ ^ 2)) •
      (!₂[2 * q' 0, 2 * q' 1, 1 - ‖q'‖ ^ 2] : EuclideanSpace ℝ (Fin 3)) := by
    rw [coe_toSphere]
    ext i
    fin_cases i <;> simp [fibreVector, h0, h1, hn] <;> field_simp <;> ring
  rw [fibreScale, h, retraction_smul (by positivity) (toSphereVector_ne_zero q'), toSphere]

/-- A point of the plane about the south pole as one about the north pole. -/
theorem toSphere_eq_southParam {ζ : ℂ} (hζ : ζ ≠ 0) :
    toSphere (planeNumber.symm ζ) = southParam (planeNumber.symm ζ⁻¹) := by
  have hne : planeNumber.symm ζ ≠ 0 := fun e => hζ (by simpa using congrArg planeNumber e)
  have hs : (toSphere (planeNumber.symm ζ) : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := fun e => by
    have h := toSphere_third (planeNumber.symm ζ)
    rw [e, eq_div_iff (by positivity)] at h
    exact hne (by simpa using (by linarith : ‖planeNumber.symm ζ‖ ^ 2 = 0))
  rw [← southParam_southCoord hs, southCoord_toSphere hne]
  congr 1
  refine planeNumber.injective ?_
  rw [planeNumber.apply_symm_apply, LinearIsometryEquiv.norm_map]
  generalize hq : planeNumber.symm ζ = q
  have hζ' : ζ = ⟨q 0, q 1⟩ := by rw [← planeNumber_apply, ← hq, planeNumber.apply_symm_apply]
  rw [planeNumber_apply, planeConj_apply, hζ', Complex.sq_norm]
  apply Complex.ext <;> simp [Complex.inv_re, Complex.inv_im, div_eq_inv_mul]

/-- The south pole, and no other point, is outside the chart at the north pole. -/
theorem exists_toSphere_or_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ q, toSphere q = x) ∨ x = southParam 0 := by
  by_cases h : (x : EuclideanSpace ℝ (Fin 3)) 2 = -1
  · refine Or.inr ?_
    have h1 : (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by rw [h]; norm_num
    have hf : (flipSphere 2 x : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      rw [flipSphere_two_third, h]; norm_num
    have h0 : toPlane (flipSphere 2 x) = 0 := by
      have := norm_sq_toPlane (v := flipSphere 2 x) (by rw [hf]; norm_num)
      rw [hf] at this
      simpa using this
    rw [← southParam_southCoord h1, southCoord, h0, map_zero]
  · exact Or.inl ⟨_, toSphere_toPlane h⟩

/-- The north pole, and no other point, is outside the chart at the south pole. -/
theorem exists_southParam_or_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ q, southParam q = x) ∨ x = toSphere 0 := by
  by_cases h : (x : EuclideanSpace ℝ (Fin 3)) 2 = 1
  · refine Or.inr ?_
    have h1 : (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ -1 := by rw [h]; norm_num
    have h0 : toPlane x = 0 := by
      have := norm_sq_toPlane h1
      rw [h] at this
      simpa using this
    rw [← toSphere_toPlane h1, h0]
  · exact Or.inl ⟨_, southParam_southCoord h⟩

/-- Dilations compose by multiplication. -/
theorem fibreScale_fibreScale {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    fibreScale c (fibreScale d x) = fibreScale (c * d) x := by
  rcases exists_toSphere_or_eq x with ⟨q, rfl⟩ | rfl
  · simp only [fibreScale_toSphere, LinearIsometryEquiv.apply_symm_apply, mul_assoc]
  · rw [fibreScale_southParam_zero hd, fibreScale_southParam_zero hc,
      fibreScale_southParam_zero (mul_ne_zero hc hd)]

/-- In the coordinate centred at the south pole the dilation divides by `c`. -/
theorem fibreScale_southParam {c : ℂ} (hc : c ≠ 0) (η : ℂ) :
    fibreScale c (southParam (planeNumber.symm η)) = southParam (planeNumber.symm (η / c)) := by
  rcases eq_or_ne η 0 with rfl | hη
  · rw [zero_div, map_zero, fibreScale_southParam_zero hc]
  · rw [← inv_inv η, ← toSphere_eq_southParam (inv_ne_zero hη), fibreScale_toSphere,
      planeNumber.apply_symm_apply, toSphere_eq_southParam (mul_ne_zero hc (inv_ne_zero hη))]
    congr 2
    field_simp

/-- A rotation is the dilation by a point of the circle. -/
theorem fibreScale_coe_circle (θ : Circle) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    fibreScale (θ : ℂ) x = (BordismB.gluckTwist (x, θ)).1 := by
  have h : fibreVector θ x =
      (2 : ℝ) • ((BordismB.gluckTwist (x, θ)).1 : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i <;> simp [fibreVector, BordismB.gluckTwist, BordismB.axialRotation]
    ring
  rw [fibreScale, h, retraction_smul two_pos (ne_zero_of_mem_unit_sphere _), retraction_coe]

/-! ### The fibrewise maps of the cylinder -/

/-- The fibrewise dilation by `g c`. -/
def fibrewise (g : ℂ → ℂ) (m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (m.1, fibreScale (g (scale (base m))) m.2.1, m.2.2)

/-- A fibrewise dilation keeps the base point. -/
theorem base_fibrewise (g : ℂ → ℂ)
    (m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    base (fibrewise g m) = base m :=
  rfl

/-- Fibrewise dilations by inverse numbers are inverse. -/
theorem fibrewise_fibrewise {g h : ℂ → ℂ} (hg : ∀ c ≠ 0, g c * h c = 1)
    {m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hm : scale (base m) ≠ 0) : fibrewise g (fibrewise h m) = m := by
  have e := hg _ hm
  have h1 : g (scale (base m)) ≠ 0 := fun e0 => by simp [e0] at e
  have h2 : h (scale (base m)) ≠ 0 := fun e0 => by simp [e0] at e
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show fibreScale (g (scale (base (fibrewise h m)))) (fibreScale _ m.2.1) = m.2.1
  rw [base_fibrewise, fibreScale_fibreScale h1 h2, e, fibreScale_one]

/-- A fibrewise dilation is smooth where the number is smooth and not zero. -/
theorem contMDiffAt_fibrewise {g : ℂ → ℂ}
    {m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hg : ContDiffAt ℝ ∞ g (scale (base m))) (h0 : g (scale (base m)) ≠ 0) :
    ContMDiffAt ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) ∞
      (fibrewise g) m := by
  have hsn : ContMDiffAt ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
      (fun m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
        (g (scale (base m)), m.2.1)) m :=
    (hg.contMDiffAt.comp m ((contMDiff_scale.comp contMDiff_base).contMDiffAt)).prodMk
      ((contMDiff_fst.comp contMDiff_snd).contMDiffAt)
  exact contMDiffAt_fst.prodMk (((contMDiffAt_fibreScale h0).comp m hsn).prodMk
    ((contMDiff_snd.comp contMDiff_snd).contMDiffAt))

/-- The fibrewise dilation by `c⁻¹` off the singular fibre, as a partial diffeomorphism. -/
def fibrewiseDiffeo :
    PartialDiffeomorph ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1)))
      (Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ∞ where
  toFun := fibrewise fun c => c⁻¹
  invFun := fibrewise id
  source := {m | scale (base m) ≠ 0}
  target := {m | scale (base m) ≠ 0}
  map_source' _ h := h
  map_target' _ h := h
  left_inv' _ h := fibrewise_fibrewise (fun _ hc => mul_inv_cancel₀ hc) h
  right_inv' _ h := fibrewise_fibrewise (fun _ hc => inv_mul_cancel₀ hc) h
  open_source := isOpen_ne_fun (contMDiff_scale.comp contMDiff_base).continuous continuous_const
  open_target := isOpen_ne_fun (contMDiff_scale.comp contMDiff_base).continuous continuous_const
  contMDiffOn_toFun _ h :=
    (contMDiffAt_fibrewise (contDiffAt_inv ℝ h) (inv_ne_zero h)).contMDiffWithinAt
  contMDiffOn_invFun _ h := (contMDiffAt_fibrewise contDiffAt_id h).contMDiffWithinAt

/-! ### The two balls over the disc -/

/-- The positive factor `(1 + |w|²)^(-1/2)`. -/
def shrinkFactor (w : ℂ) : ℝ :=
  (√(1 + ‖w‖ ^ 2))⁻¹

/-- The factor is positive. -/
theorem shrinkFactor_pos (w : ℂ) : 0 < shrinkFactor w :=
  inv_pos.2 (Real.sqrt_pos.2 (by positivity))

/-- The factor is smooth. -/
theorem contDiff_shrinkFactor : ContDiff ℝ ∞ shrinkFactor :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w =>
    (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖w‖)).ne').inv fun w =>
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖w‖))).ne'

/-- The shrinking of the plane onto the open disc. -/
def shrink (w : ℂ) : ℂ :=
  shrinkFactor w • w

/-- The shrinking is smooth. -/
theorem contDiff_shrink : ContDiff ℝ ∞ shrink :=
  contDiff_shrinkFactor.smul contDiff_id

/-- The shrinking vanishes only at the centre. -/
theorem shrink_eq_zero_iff {w : ℂ} : shrink w = 0 ↔ w = 0 := by
  rw [shrink, smul_eq_zero]
  exact or_iff_right (shrinkFactor_pos w).ne'

/-- The square norm of a shrunk number. -/
theorem norm_sq_shrink (w : ℂ) : ‖shrink w‖ ^ 2 = ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
  rw [shrink, norm_smul, mul_pow, Real.norm_of_nonneg (shrinkFactor_pos w).le, shrinkFactor,
    inv_pow, Real.sq_sqrt (by positivity), div_eq_inv_mul]

/-- The inverse of the shrinking. -/
def unshrink (c : ℂ) : ℂ :=
  (√(1 - ‖c‖ ^ 2))⁻¹ • c

/-- The shrinking lands in the open disc. -/
theorem norm_sq_shrink_lt (w : ℂ) : ‖shrink w‖ ^ 2 < 1 := by
  rw [norm_sq_shrink, div_lt_one (by positivity)]
  linarith

/-- The shrinking is inverted. -/
theorem unshrink_shrink (w : ℂ) : unshrink (shrink w) = w := by
  have h : √(1 - ‖shrink w‖ ^ 2) = shrinkFactor w := by
    rw [norm_sq_shrink, shrinkFactor, ← Real.sqrt_inv]
    congr 1
    field_simp
    ring
  rw [unshrink, h, shrink, smul_smul, inv_mul_cancel₀ (shrinkFactor_pos w).ne', one_smul]

/-- The shrinking inverts its inverse on the disc. -/
theorem shrink_unshrink {c : ℂ} (hc : ‖c‖ ^ 2 < 1) : shrink (unshrink c) = c := by
  have hp : 0 < 1 - ‖c‖ ^ 2 := by linarith
  have hn : ‖unshrink c‖ ^ 2 = ‖c‖ ^ 2 / (1 - ‖c‖ ^ 2) := by
    rw [unshrink, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hp.le, div_eq_inv_mul]
  have h : shrinkFactor (unshrink c) = √(1 - ‖c‖ ^ 2) := by
    rw [shrinkFactor, hn, ← Real.sqrt_inv]
    congr 1
    field_simp
    ring
  rw [shrink, h, unshrink, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hp).ne', one_smul]

/-- The parameter of a number of the disc. -/
def discTime (c : ℂ) : ℝ :=
  Complex.normSq (c - 1) / (2 * (1 - c.re))

/-- The point of `[0, 1] × S¹` over a number of the plane. -/
def discPoint (w : ℂ) : Icc (0 : ℝ) 1 × Circle :=
  (Set.projIcc 0 1 zero_le_one (discTime (shrink w)),
    PlanarDomain.dir (shrink w - 1 + (discTime (shrink w) : ℂ)))

/-- The parameter lies strictly between `0` and `1`. -/
theorem discTime_mem {c : ℂ} (hc : ‖c‖ ^ 2 < 1) : 0 < discTime c ∧ discTime c < 1 ∧ c.re < 1 ∧
    ‖c - 1 + (discTime c : ℂ)‖ = discTime c := by
  have hn : c.re * c.re + c.im * c.im < 1 := by rwa [← Complex.normSq_apply, ← Complex.sq_norm]
  have hre : c.re < 1 := by nlinarith [sq_nonneg c.im, sq_nonneg (c.re - 1)]
  have hd : 0 < 2 * (1 - c.re) := by linarith
  have hdef : discTime c * (2 * (1 - c.re)) = (c.re - 1) * (c.re - 1) + c.im * c.im := by
    rw [discTime, div_mul_cancel₀ _ hd.ne', Complex.normSq_apply]
    simp
  have h0 : 0 < discTime c := by
    by_contra h
    nlinarith [sq_pos_of_ne_zero (show c.re - 1 ≠ 0 by linarith), sq_nonneg c.im]
  refine ⟨h0, by nlinarith, hre, ?_⟩
  rw [Complex.norm_def, show Complex.normSq (c - 1 + (discTime c : ℂ)) = discTime c ^ 2 by
    simp [Complex.normSq_apply]
    linear_combination -hdef, Real.sqrt_sq h0.le]

/-- The number over a point of the disc. -/
theorem scale_discPoint (w : ℂ) : scale (discPoint w) = shrink w := by
  obtain ⟨h0, h1, -, hn⟩ := discTime_mem (norm_sq_shrink_lt w)
  have hne : shrink w - 1 + (discTime (shrink w) : ℂ) ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    exact h0.ne hn
  simp only [scale, discPoint, projIcc_of_mem zero_le_one ⟨h0.le, h1.le⟩,
    PlanarDomain.coe_dir hne, hn]
  have : (discTime (shrink w) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  field_simp
  ring

/-- The disc chart of `[0, 1] × S¹`. -/
def discDiffeo : PartialDiffeomorph 𝓘(ℝ, ℂ) ((𝓡∂ 1).prod (𝓡 1)) ℂ (Icc (0 : ℝ) 1 × Circle) ∞ where
  toFun := discPoint
  invFun b := unshrink (scale b)
  source := univ
  target := {b | ‖scale b‖ ^ 2 < 1}
  map_source' w _ := by
    show ‖scale (discPoint w)‖ ^ 2 < 1
    rw [scale_discPoint]
    exact norm_sq_shrink_lt w
  map_target' _ _ := mem_univ _
  left_inv' w _ := by rw [scale_discPoint, unshrink_shrink]
  right_inv' b hb := by
    have hb' : ‖scale b‖ ^ 2 < 1 := hb
    obtain ⟨h0, h1, hre, -⟩ := discTime_mem hb'
    have hθ : (b.2 : ℂ).re * (b.2 : ℂ).re + (b.2 : ℂ).im * (b.2 : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    have hs : discTime (scale b) = (b.1 : ℝ) := by
      rw [discTime, div_eq_iff (by linarith)]
      simp [scale, Complex.normSq_apply]
      linear_combination (b.1 : ℝ) ^ 2 * hθ
    rw [hs] at h0 h1
    have hp : ((b.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    simp only [discPoint, shrink_unshrink hb', hs]
    refine Prod.ext (projIcc_val zero_le_one b.1) (Subtype.ext ?_)
    have e : scale b - 1 + ((b.1 : ℝ) : ℂ) = ((b.1 : ℝ) : ℂ) * (b.2 : ℂ) := by
      rw [scale]; ring
    rw [e, PlanarDomain.coe_dir (mul_ne_zero hp (Circle.coe_ne_zero _)), norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    field_simp
  open_source := isOpen_univ
  open_target := isOpen_lt (contMDiff_scale.continuous.norm.pow 2) continuous_const
  contMDiffOn_toFun w _ := by
    obtain ⟨h0, h1, hre, hn⟩ := discTime_mem (norm_sq_shrink_lt w)
    have hne : shrink w - 1 + (discTime (shrink w) : ℂ) ≠ 0 := fun e => by
      rw [e, norm_zero] at hn
      exact h0.ne hn
    have hre' : ContDiff ℝ ∞ fun c : ℂ => c.re := Complex.reCLM.contDiff
    have him' : ContDiff ℝ ∞ fun c : ℂ => c.im := Complex.imCLM.contDiff
    have ht : ContDiffAt ℝ ∞ discTime (shrink w) := by
      show ContDiffAt ℝ ∞ (fun c : ℂ => Complex.normSq (c - 1) / (2 * (1 - c.re))) (shrink w)
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, sub_zero]
      exact ((((hre'.sub contDiff_const).mul (hre'.sub contDiff_const)).add
        (him'.mul him')).contDiffAt).div (contDiff_const.mul (contDiff_const.sub hre')).contDiffAt
        (by linarith)
    have htw : ContDiffAt ℝ ∞ (fun w => discTime (shrink w)) w :=
      ht.comp w contDiff_shrink.contDiffAt
    have hI : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 1) ∞ (Set.projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1)
        (discTime (shrink w)) := contMDiffOn_projIcc _ ⟨h0.le, h1.le⟩
    have h1' : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 1) ∞
        (fun w => Set.projIcc (0 : ℝ) 1 zero_le_one (discTime (shrink w))) w :=
      (hI.contMDiffAt (Icc_mem_nhds h0 h1)).comp w htw.contMDiffAt
    exact (h1'.prodMk ((PlanarDomain.contMDiffAt_dir hne).comp w
      (((contDiff_shrink.contDiffAt.sub contDiffAt_const).add
        (Complex.ofRealCLM.contDiff.contDiffAt.comp w htw)).contMDiffAt))).contMDiffWithinAt
  contMDiffOn_invFun b hb := by
    have hb' : ‖scale b‖ ^ 2 < 1 := hb
    have hu : ContDiffAt ℝ ∞ unshrink (scale b) :=
      (((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt (by linarith : _ ≠ (0 : ℝ))).inv
        (Real.sqrt_pos.2 (by linarith)).ne').smul contDiffAt_id
    exact (hu.contMDiffAt.comp b contMDiff_scale.contMDiffAt).contMDiffWithinAt

/-- The point of the cylinder over a point of the disc and a point of the sphere. -/
def pointOver (b : Icc (0 : ℝ) 1 × Circle) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (b.1, x, b.2)

/-- The ball at the south pole over `c = 0`, in the coordinates `(w, η)`. -/
def southBall (p : EuclideanSpace ℝ (Fin 4)) :
    Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  pointOver (discPoint (toR4.symm p).1) (southParam (planeNumber.symm (toR4.symm p).2))

/-- The half turn of the sphere about its first axis, applied on the cylinder. -/
def halfTurn : (Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    ≃ₘ^∞⟮(𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1)), (𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))⟯
      (Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
  (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr
    (((flipSphere 2).trans (flipSphere 1)).prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞))

/-- The exchange of the two complex coordinates of `ℝ⁴`. -/
def swapCoord : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  toR4.symm.trans ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).trans toR4)

/-- The ball at the north pole over `c = 0`, in the coordinates `(ζ, w)`. -/
def northBall (p : EuclideanSpace ℝ (Fin 4)) :
    Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  pointOver (discPoint (toR4.symm p).2) (toSphere (planeNumber.symm (toR4.symm p).1))

/-- The ball at the north pole is the other one turned over. -/
theorem northBall_eq (p : EuclideanSpace ℝ (Fin 4)) :
    northBall p = halfTurn (southBall (swapCoord p)) := by
  refine Prod.ext (by simp [northBall, southBall, pointOver, halfTurn, swapCoord])
    (Prod.ext ?_ (by simp [northBall, southBall, pointOver, halfTurn, swapCoord]))
  simp only [northBall, southBall, pointOver, halfTurn, swapCoord]
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  refine Subtype.ext (PiLp.ext fun j => ?_)
  show _ = negCoord 1 (flipSphere 2 (southParam _) : EuclideanSpace ℝ (Fin 3)) j
  rw [southParam, flipSphere_flipSphere, negCoord_apply, coe_toSphere, coe_toSphere]
  simp only [LinearIsometryEquiv.norm_map]
  simp only [planeConj_apply]
  fin_cases j <;> simp

/-- The exchange of factors which puts the circle last, as a diffeomorphism. -/
def arrange : ((Icc (0 : ℝ) 1 × Circle) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ≃ₘ^∞⟮((𝓡∂ 1).prod (𝓡 1)).prod (𝓡 2), (𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))⟯
      (Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) where
  toFun p := pointOver p.1 p.2
  invFun m := (base m, m.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
    (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst))
  contMDiff_invFun := contMDiff_base.prodMk (contMDiff_fst.comp contMDiff_snd)

/-- The ball at the south pole is a local diffeomorphism. -/
theorem isLocalDiffeomorph_southBall :
    IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) ∞ southBall := fun p => by
  have h1 : IsLocalDiffeomorph (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ toR4.symm := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact toR4.symm.toDiffeomorph.isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.comp _ _ (h1 p)
    (IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.prodMap (f := discPoint)
        (g := fun η => southParam (planeNumber.symm η)) ⟨discDiffeo, mem_univ _, fun _ _ => rfl⟩
        (IsLocalDiffeomorphAt.comp _ _
          (planeNumber.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)
          (isLocalDiffeomorph_southParam _)))
      (arrange.isLocalDiffeomorph _))

/-- The ball at the north pole is a local diffeomorphism. -/
theorem isLocalDiffeomorph_northBall :
    IsLocalDiffeomorph (𝓡 4) ((𝓡∂ 1).prod ((𝓡 2).prod (𝓡 1))) ∞ northBall := fun p =>
  Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp _ _ (swapCoord.toDiffeomorph.isLocalDiffeomorph p)
      (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_southBall _)
        (halfTurn.isLocalDiffeomorph _)))
    (Filter.Eventually.of_forall fun x => (northBall_eq x).symm)

/-- The number over a point of the ball at the south pole. -/
theorem scale_base_southBall (p : EuclideanSpace ℝ (Fin 4)) :
    scale (base (southBall p)) = shrink (toR4.symm p).1 :=
  scale_discPoint _

/-- The number over a point of the ball at the north pole. -/
theorem scale_base_northBall (p : EuclideanSpace ℝ (Fin 4)) :
    scale (base (northBall p)) = shrink (toR4.symm p).2 :=
  scale_discPoint _

/-- The ball at the south pole is injective. -/
theorem injective_southBall : Injective southBall := fun p q e => by
  obtain ⟨e1, e2, e3⟩ : _ ∧ _ ∧ _ := ⟨congrArg Prod.fst e, congrArg (fun m => m.2.1) e,
    congrArg (fun m => m.2.2) e⟩
  refine toR4.symm.injective (Prod.ext ?_ ?_)
  · have h := congrArg discDiffeo.invFun (Prod.ext e1 e3 :
      discPoint (toR4.symm p).1 = discPoint (toR4.symm q).1)
    exact (discDiffeo.left_inv' (mem_univ _)).symm.trans
      (h.trans (discDiffeo.left_inv' (mem_univ _)))
  · exact planeNumber.symm.injective ((southCoord_southParam _).symm.trans
      ((congrArg southCoord e2).trans (southCoord_southParam _)))

/-- The ball at the north pole is injective. -/
theorem injective_northBall : Injective northBall := fun p q e => by
  rw [northBall_eq, northBall_eq] at e
  exact swapCoord.injective (injective_southBall (halfTurn.injective e))

/-- A point over `c = 0` is over the centre of the disc. -/
theorem eq_pointOver_of_scale_eq_zero
    {m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (h : scale (base m) = 0) : m = pointOver (discPoint 0) m.2.1 := by
  have h0 : scale (discPoint 0) = 0 := by rw [scale_discPoint, shrink_eq_zero_iff]
  obtain ⟨a1, a2⟩ := eq_half_of_scale_eq_zero h
  obtain ⟨b1, b2⟩ := eq_half_of_scale_eq_zero h0
  exact Prod.ext (Subtype.ext (a1.trans b1.symm)) (Prod.ext rfl (Subtype.ext (a2.trans b2.symm)))

/-- The complement of the singular fibre is preconnected. -/
theorem isPreconnected_scale_ne :
    IsPreconnected {m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
      scale (base m) ≠ 0} := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Manifold.connectedSpace_sphere 2
  have hIcc : ∀ s : Set ℝ, IsPreconnected s → s ⊆ Icc 0 1 →
      IsPreconnected {x : Icc (0 : ℝ) 1 | (x : ℝ) ∈ s} := fun s hs hsub => by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert hs
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx, fun hy => ⟨⟨y, hsub hy⟩, hy, rfl⟩⟩
  let A : Set (Icc (0 : ℝ) 1 × Circle) :=
    {x : Icc (0 : ℝ) 1 | (x : ℝ) ∈ Ico (0 : ℝ) (1 / 2)} ×ˢ univ
  let B : Set (Icc (0 : ℝ) 1 × Circle) := {x : Icc (0 : ℝ) 1 | (x : ℝ) ∈ Ioc (1 / 2 : ℝ) 1} ×ˢ univ
  let P : Set (Icc (0 : ℝ) 1 × Circle) := univ ×ˢ (Circle.exp '' Ioo (-Real.pi) Real.pi)
  have hA : IsPreconnected A := (hIcc _ isPreconnected_Ico fun y hy =>
    ⟨hy.1, by linarith [hy.2]⟩).prod isPreconnected_univ
  have hB : IsPreconnected B := (hIcc _ isPreconnected_Ioc fun y hy =>
    ⟨by linarith [hy.1], hy.2⟩).prod isPreconnected_univ
  have hI : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have hP : IsPreconnected P := isPreconnected_univ.prod
    (isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn)
  have hπ : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩
  let b₀ : Icc (0 : ℝ) 1 × Circle := (⟨0, left_mem_Icc.2 zero_le_one⟩, Circle.exp 0)
  let b₁ : Icc (0 : ℝ) 1 × Circle := (⟨1, right_mem_Icc.2 zero_le_one⟩, Circle.exp 0)
  have h₀A : b₀ ∈ A := ⟨show (0 : ℝ) ∈ Ico (0 : ℝ) (1 / 2) by norm_num, mem_univ _⟩
  have h₀P : b₀ ∈ P := ⟨mem_univ _, 0, hπ, rfl⟩
  have h₁P : b₁ ∈ P := ⟨mem_univ _, 0, hπ, rfl⟩
  have h₁B : b₁ ∈ B := ⟨show (1 : ℝ) ∈ Ioc (1 / 2 : ℝ) 1 by norm_num, mem_univ _⟩
  have hU : IsPreconnected (A ∪ P ∪ B) :=
    IsPreconnected.union b₁ (Or.inr h₁P) h₁B (IsPreconnected.union b₀ h₀A h₀P hA hP) hB
  have hset : A ∪ P ∪ B = {b | scale b ≠ 0} := by
    refine Subset.antisymm (fun b hb h0 => ?_) fun b hb => ?_
    · obtain ⟨h1, h2⟩ := eq_half_of_scale_eq_zero h0
      rcases hb with (⟨hb, -⟩ | ⟨-, t, ht, e⟩) | ⟨hb, -⟩
      · exact absurd h1 (ne_of_lt hb.2)
      · have : Circle.exp t = Circle.exp Real.pi := Subtype.ext (by
          rw [e, h2, Circle.coe_exp, Complex.exp_pi_mul_I])
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 this
        have h3 : (-1 : ℝ) < n := by nlinarith [ht.1, ht.2, Real.pi_pos]
        have h4 : (n : ℝ) < 0 := by nlinarith [ht.1, ht.2, Real.pi_pos]
        norm_cast at h3 h4
        omega
      · exact absurd h1 (ne_of_gt hb.1)
    · rcases lt_trichotomy (b.1 : ℝ) (1 / 2) with h | h | h
      · exact Or.inl (Or.inl ⟨⟨b.1.2.1, h⟩, mem_univ _⟩)
      · refine Or.inl (Or.inr ⟨mem_univ _, (b.2 : ℂ).arg, ⟨Complex.neg_pi_lt_arg _,
          lt_of_le_of_ne (Complex.arg_le_pi _) fun e => hb ?_⟩, Circle.exp_arg _⟩)
        have h2 : (b.2 : ℂ) = -1 := by
          rw [← congrArg Subtype.val (Circle.exp_arg b.2), e, Circle.coe_exp, Complex.exp_pi_mul_I]
        rw [scale, h, h2]
        norm_num
      · exact Or.inr ⟨⟨h, b.1.2.2⟩, mem_univ _⟩
  rw [hset] at hU
  have himg : arrange '' ({b | scale b ≠ 0} ×ˢ univ) =
      {m : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        scale (base m) ≠ 0} :=
    Subset.antisymm (by rintro _ ⟨⟨b, x⟩, ⟨hb, -⟩, rfl⟩; exact hb)
      fun m hm => ⟨(base m, m.2.1), ⟨hm, mem_univ _⟩, rfl⟩
  rw [← himg]
  exact (hU.prod isPreconnected_univ).image _ arrange.continuous.continuousOn

end Manifold.TwistFamily
