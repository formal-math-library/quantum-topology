/-
An affine chart for a cylinder in the box of a tangle.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Twist.Standard
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SphereBox
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Determinant

/-!
# Straightening the chart of a cylinder

A positive chart of a neighbourhood of the cylinder in the open box is carried to the affine chart
of a cylinder by a diffeomorphism with compact support in the box.

Route: the box is space through `arctan` in each coordinate, so the disc theorem
`Manifold.exists_supportedFamily_eqOn_ball` applies there; a shrinking of the cylinder inside the
neighbourhood makes the cube of radius one about the centre fit in.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_supportedFamily_straightChart`
-/

open Set Filter Topology Function Metric Real
open Canon (twistCylinder isCompact_twistCylinder)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- The open interval `(a, a + b)` parametrised by the line. -/
def lineInterval (a b x : ℝ) : ℝ :=
  a + b * (arctan x / π + 1 / 2)

/-- Its derivative is positive. -/
theorem hasDerivAt_lineInterval (a b x : ℝ) :
    HasDerivAt (lineInterval a b) (b * (1 / (1 + x ^ 2) / π)) x :=
  ((((hasDerivAt_arctan x).div_const π).add_const (1 / 2)).const_mul b).const_add a

/-- Its values fill the interval. -/
theorem range_lineInterval (a : ℝ) {b : ℝ} (hb : 0 < b) :
    range (lineInterval a b) = Ioo a (a + b) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have h1 : arctan x / π < 1 / 2 := by
      rw [div_lt_iff₀ pi_pos]; linarith [arctan_lt_pi_div_two x]
    have h2 : -(1 / 2) < arctan x / π := by
      rw [lt_div_iff₀ pi_pos]; linarith [neg_pi_div_two_lt_arctan x]
    constructor <;> simp only [lineInterval] <;> nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨tan (π * ((y - a) / b - 1 / 2)), ?_⟩
    have h3 : 0 < (y - a) / b := div_pos (by linarith) hb
    have h4 : (y - a) / b < 1 := (div_lt_one hb).2 (by linarith)
    rw [lineInterval, arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
    field_simp
    ring

/-- Space as the open box. -/
def spaceBox (w h : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (lineInterval 0 w p.1, lineInterval (-1) 2 p.2.1, lineInterval 0 h p.2.2)

/-- Space as the open box is smooth with positive Jacobian. -/
theorem spaceBox_spec {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    ContDiff ℝ ∞ (spaceBox w h) ∧ Injective (spaceBox w h) ∧
      range (spaceBox w h) = TangleB.openBox w h ∧
      ∀ p, 0 < (fderiv ℝ (spaceBox w h) p).det := by
  have hsm : ∀ a b, ContDiff ℝ ∞ (lineInterval a b) := fun a b => by
    exact contDiff_const.add (contDiff_const.mul ((contDiff_arctan.div_const π).add contDiff_const))
  have hinj : ∀ a b, 0 < b → Injective (lineInterval a b) := fun a b hb x y e => by
    simpa [lineInterval, hb.ne', pi_ne_zero, arctan_inj] using e
  refine ⟨?_, fun p q e => ?_, ?_, fun p => ?_⟩
  · exact ((hsm 0 w).comp contDiff_fst).prodMk (((hsm (-1) 2).comp (contDiff_fst.comp
      contDiff_snd)).prodMk ((hsm 0 h).comp (contDiff_snd.comp contDiff_snd)))
  · simp only [spaceBox, Prod.mk.injEq] at e
    exact Prod.ext (hinj _ _ hw e.1) (Prod.ext (hinj _ _ two_pos e.2.1) (hinj _ _ hh e.2.2))
  · have : spaceBox w h = Prod.map (lineInterval 0 w)
        (Prod.map (lineInterval (-1) 2) (lineInterval 0 h)) := rfl
    rw [this, range_prodMap, range_prodMap, range_lineInterval _ hw, range_lineInterval _ two_pos,
      range_lineInterval _ hh]
    ext q
    simp [TangleB.openBox]
    exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ => ⟨a, b, c, by linarith, e, f⟩,
      fun ⟨a, b, c, d, e, f⟩ => ⟨⟨a, b⟩, ⟨c, by linarith⟩, e, f⟩⟩
  · have hd := (hasDerivAt_lineInterval 0 w p.1).hasFDerivAt.prodMap p
      ((hasDerivAt_lineInterval (-1) 2 p.2.1).hasFDerivAt.prodMap p.2
        (hasDerivAt_lineInterval 0 h p.2.2).hasFDerivAt)
    rw [show fderiv ℝ (spaceBox w h) p = _ from hd.fderiv, ContinuousLinearMap.det,
      ContinuousLinearMap.coe_prodMap, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap,
      LinearMap.det_prodMap]
    simp only [LinearMap.det_ring]
    have h1 : ∀ x : ℝ, 0 < 1 / (1 + x ^ 2) / π := fun x => by positivity
    simp
    positivity

/-- A smooth injective map to the box with positive Jacobian near a compact set about the centre
is, near the cube, a diffeomorphism with compact support in the box applied to space as the box. -/
theorem exists_supportedFamily_cube {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    (hDW : closedBall 0 1 ⊆ W) (hf : ContDiffOn ℝ ∞ f W) (hinj : InjOn f W)
    (hmap : MapsTo f W (TangleB.openBox w h)) (hdet : ∀ x ∈ W, 0 < (fderiv ℝ f x).det) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily (TangleB.openBox w h) Θ ∧
      ∀ᶠ x in 𝓝ˢ (closedBall (0 : ℝ × ℝ × ℝ) 1), Θ 1 (spaceBox w h x) = f x := by
  obtain ⟨hs, hsi, hsr, hsd⟩ := spaceBox_spec hw hh
  have hbij : ∀ {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x}, 0 < (fderiv ℝ g x).det →
      Bijective (fderiv ℝ g x) := fun {g x} hd =>
    (LinearMap.equivOfDetNeZero (fderiv ℝ g x).toLinearMap hd.ne').bijective
  set φi := invFunOn (spaceBox w h) univ with hφi
  obtain ⟨-, hφs⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hs.contDiffOn
    hsi.injOn fun x _ => hbij (hsd x)
  rw [image_univ, hsr] at hφs
  have hφf : ∀ x ∈ W, spaceBox w h (φi (f x)) = f x := fun x hx =>
    invFunOn_eq (by
      obtain ⟨y, hy⟩ : f x ∈ range (spaceBox w h) := hsr ▸ hmap hx
      exact ⟨y, mem_univ _, hy⟩)
  have hψ : ContDiffOn ℝ ∞ (fun x => φi (f x)) W := hφs.comp hf hmap
  have hψd : ∀ x ∈ W, 0 < (fderiv ℝ (fun x => φi (f x)) x).det := fun x hx => by
    have hd := ((hψ.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
    have e : fderiv ℝ f x = (fderiv ℝ (spaceBox w h) (φi (f x))).comp
        (fderiv ℝ (fun x => φi (f x)) x) := by
      rw [← fderiv_comp x (hs.differentiable (by simp) _) hd]
      refine EventuallyEq.fderiv_eq ?_
      filter_upwards [hW.mem_nhds hx] with y hy using (hφf y hy).symm
    have := hdet x hx
    rw [e, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at this
    exact pos_of_mul_pos_right this (hsd _).le
  obtain ⟨Θ, hΘ, hΘf⟩ := Manifold.exists_supportedFamily_eqOn_ball hW hDW hψ
    (fun x hx y hy e => hinj hx hy (by rw [← hφf x hx, ← hφf y hy, e]))
    (fun x hx => hbij (hψd x hx)) (hψd 0 (hDW (mem_closedBall_self zero_le_one)))
  obtain ⟨R, hR, hRΘ⟩ := hΘ.exists_conj isOpen_univ hs.contDiffOn hsi.injOn
    fun x _ => hbij (hsd x)
  rw [image_univ, hsr] at hR
  refine ⟨R, hR, ?_⟩
  filter_upwards [hΘf, hW.mem_nhdsSet.2 hDW] with x hx hxW
  rw [hRΘ 1 x (mem_univ _), hx, hφf x hxW]

/-- The affine chart of the cylinder of radius `r` and height `2 h` about `(x₀, 0, z₀)`. -/
def cylinderChart (x₀ r z₀ h : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ × ℝ :=
  (x₀ + r * p 0, r * p 1, z₀ + h * p 2)

/-- The affine chart read in the coordinates of tangles. -/
theorem cylinderChart_spaceEquiv (x₀ r z₀ d : ℝ) (q : ℝ × ℝ × ℝ) :
    cylinderChart x₀ r z₀ d (spaceEquiv q) = (x₀, 0, z₀) + (r * q.1, r * q.2.1, d * q.2.2) := by
  simp [cylinderChart, spaceEquiv_apply, TangleB.toSpace]

/-- **Straightening the chart of a cylinder.** -/
theorem exists_supportedFamily_straightChart {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    {c : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ} {W : Set (EuclideanSpace ℝ (Fin 3))}
    (hW : IsOpen W) (hWc : twistCylinder ⊆ W) (hc : ContDiffOn ℝ ∞ c W) (hinj : InjOn c W)
    (hmap : MapsTo c W (TangleB.openBox w h))
    (hdet : ∀ x ∈ W, 0 < (fderiv ℝ (fun y => TangleB.toSpace (c y)) x).det)
    {x₀ r z₀ d : ℝ} (hr : 0 < r) (hr1 : r < 1) (hx0 : r < x₀) (hxw : x₀ + r < w) (hd : 0 < d)
    (hz0 : d < z₀) (hzh : z₀ + d < h) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily (TangleB.openBox w h) Θ ∧
      ∀ᶠ y in 𝓝ˢ twistCylinder, Θ 1 (c y) = cylinderChart x₀ r z₀ d y := by
  set e := spaceEquiv with he
  set W' : Set (ℝ × ℝ × ℝ) := e ⁻¹' W
  have hW' : IsOpen W' := hW.preimage e.continuous
  set K : Set (ℝ × ℝ × ℝ) := e ⁻¹' twistCylinder
  have hKc : IsCompact K :=
    e.toHomeomorph.isClosedEmbedding.isCompact_preimage isCompact_twistCylinder
  have hKW : K ⊆ W' := preimage_mono hWc
  have hK1 : K ⊆ closedBall 0 1 := fun q ⟨h1, h2⟩ => by
    simp [e, spaceEquiv_apply, TangleB.toSpace] at h1 h2
    rw [mem_closedBall_zero_iff]
    refine max_le (abs_le_one_iff_mul_self_le_one.2 ?_) (max_le
      (abs_le_one_iff_mul_self_le_one.2 ?_) h2) <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]
  have hK0 : (0 : ℝ × ℝ × ℝ) ∈ K := by
    simp [K, twistCylinder]
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, s • q ∈ K := fun s hs q ⟨h1, h2⟩ => by
    simp [e, spaceEquiv_apply, TangleB.toSpace] at h1 h2
    simp [K, twistCylinder, he, spaceEquiv_apply, TangleB.toSpace]
    constructor
    · nlinarith [mul_le_one₀ hs.2 hs.1 hs.2, mul_nonneg hs.1 hs.1, sq_nonneg q.1,
        sq_nonneg q.2.1]
    · rw [abs_of_nonneg hs.1]; exact mul_le_one₀ hs.2 (abs_nonneg _) h2
  obtain ⟨δ, hδ, hδ1, hδW⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ q ∈ closedBall (0 : ℝ × ℝ × ℝ) 1, δ • q ∈ W' := by
    obtain ⟨η, hη, hηW⟩ := Metric.isOpen_iff.1 hW' 0 (hKW hK0)
    refine ⟨min (η / 2) 1, lt_min (half_pos hη) one_pos, min_le_right _ _, fun q hq => hηW ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (le_min (half_pos hη).le zero_le_one)]
    calc min (η / 2) 1 * ‖q‖ ≤ η / 2 * 1 :=
          mul_le_mul (min_le_left _ _) (mem_closedBall_zero_iff.1 hq) (norm_nonneg _)
            (half_pos hη).le
      _ < η := by linarith
  -- shrinking inside the neighbourhood
  obtain ⟨T, τ, hT, -, -, -, hτ1, -, hTf⟩ := Manifold.exists_supportedFamily_extending
    (f := fun s q => (1 - smoothTransition s * (1 - δ)) • q) hKc isOpen_univ (subset_univ _)
    (((contDiff_const.sub ((smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const)).smul contDiff_snd).contDiffOn) (fun q _ => by simp) hW' isOpen_empty
    (fun s y hy => hy.1.elim)
    (fun s _ x _ y _ e' => smul_right_injective _ (by
      nlinarith [smoothTransition.le_one s, smoothTransition.nonneg s]) e')
    (fun s _ q _ => by
      have hne : (1 - smoothTransition s * (1 - δ)) ≠ 0 := by
        nlinarith [smoothTransition.le_one s, smoothTransition.nonneg s]
      rw [show fderiv ℝ (fun q : ℝ × ℝ × ℝ => (1 - smoothTransition s * (1 - δ)) • q) q = _ from
        ((hasFDerivAt_id q).const_smul (1 - smoothTransition s * (1 - δ))).fderiv]
      exact ⟨smul_right_injective _ hne, fun v => ⟨(1 - smoothTransition s * (1 - δ))⁻¹ • v,
        by simp [smul_smul, hne]⟩⟩)
    (fun s _ q hq => Or.inl (hKW (hK _ ⟨by
      nlinarith [smoothTransition.le_one s, smoothTransition.nonneg s], by
      nlinarith [smoothTransition.le_one s, smoothTransition.nonneg s]⟩ q hq)))
  set c' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => c (e q)
  have hc' : ContDiffOn ℝ ∞ c' W' := hc.comp e.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hi' : InjOn c' W' := fun x hx y hy h' => e.injective (hinj hx hy h')
  have hd' : ∀ q ∈ W', 0 < (fderiv ℝ c' q).det := fun q hq => by
    have hdc : DifferentiableAt ℝ c (e q) :=
      (hc.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
    have h1 := hdet _ hq
    have e1 : fderiv ℝ (fun y => TangleB.toSpace (c y)) (e q) =
        (e : (ℝ × ℝ × ℝ) →L[ℝ] _).comp (fderiv ℝ c (e q)) := by
      rw [← e.fderiv (x := c (e q)), ← fderiv_comp _ e.differentiableAt hdc]; rfl
    have e2 : fderiv ℝ c' q = (fderiv ℝ c (e q)).comp (e : (ℝ × ℝ × ℝ) →L[ℝ] _) := by
      rw [← e.fderiv (x := q), ← fderiv_comp _ hdc e.differentiableAt]; rfl
    rw [e1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      ← LinearMap.det_conj _ e.toLinearEquiv.symm] at h1
    rw [e2, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp]
    convert h1 using 2
    ext <;> simp
  obtain ⟨R, hR, hRT⟩ := hT.exists_conj hW' hc' hi' fun q hq =>
    (LinearMap.equivOfDetNeZero (fderiv ℝ c' q).toLinearMap (hd' q hq).ne').bijective
  have hRbox : Manifold.IsSupportedFamily (TangleB.openBox w h) R :=
    hR.mono (image_subset_iff.2 fun q hq => hmap hq)
  -- the shrunk chart and the affine chart from space as the box
  set W'' : Set (ℝ × ℝ × ℝ) := (fun q => δ • q) ⁻¹' W'
  have hW'' : IsOpen W'' := hW'.preimage (by fun_prop)
  obtain ⟨P, hP, hPf⟩ := exists_supportedFamily_cube hw hh hW'' hδW
    (f := fun q => c' (δ • q)) (hc'.comp (by fun_prop) (mapsTo_preimage _ _))
    (fun x hx y hy e' => smul_right_injective _ hδ.ne' (hi' hx hy e'))
    (fun q hq => hmap hq) (fun q hq => by
      have hdc : DifferentiableAt ℝ c' (δ • q) :=
        (hc'.contDiffAt (hW'.mem_nhds hq)).differentiableAt (by simp)
      have e1 : fderiv ℝ (fun q => c' (δ • q)) q = (fderiv ℝ c' (δ • q)).comp
          (δ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) :=
        (hdc.hasFDerivAt.comp q ((hasFDerivAt_id q).const_smul δ)).fderiv
      rw [e1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      refine mul_pos (hd' _ hq) ?_
      simp [LinearMap.det_smul, hδ])
  set A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => cylinderChart x₀ r z₀ d (e q)
  have hAb : ∀ q ∈ closedBall (0 : ℝ × ℝ × ℝ) 1, A q ∈ TangleB.openBox w h := fun q hq => by
    rw [mem_closedBall_zero_iff] at hq
    have h1 := abs_le.1 ((le_max_left _ _).trans hq)
    have h2 := abs_le.1 (((le_max_left _ _).trans (le_max_right _ _)).trans hq)
    have h3 := abs_le.1 (((le_max_right _ _).trans (le_max_right _ _)).trans hq)
    simp only [A, he, cylinderChart_spaceEquiv]
    simp [TangleB.openBox]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  have hAc : ContDiff ℝ ∞ A := by
    simp only [A, he, cylinderChart_spaceEquiv]; fun_prop
  have hbox : IsOpen (TangleB.openBox w h) := by
    rw [← TangleB.interior_closedBox]; exact isOpen_interior
  obtain ⟨Q, hQ, hQf⟩ := exists_supportedFamily_cube hw hh (hbox.preimage hAc.continuous) hAb
    hAc.contDiffOn (fun x _ y _ e' => by
      simp [A, he, cylinderChart_spaceEquiv, hr.ne', hd.ne'] at e'
      exact Prod.ext e'.1 (Prod.ext e'.2.1 e'.2.2))
    (mapsTo_preimage _ _) fun q _ => by
      have hl : HasFDerivAt A ((r • ContinuousLinearMap.id ℝ ℝ).prodMap
          ((r • ContinuousLinearMap.id ℝ ℝ).prodMap (d • ContinuousLinearMap.id ℝ ℝ))) q := by
        have := ((r • ContinuousLinearMap.id ℝ ℝ).prodMap ((r • ContinuousLinearMap.id ℝ
          ℝ).prodMap (d • ContinuousLinearMap.id ℝ ℝ))).hasFDerivAt (x := q) |>.const_add
            ((x₀, 0, z₀) : ℝ × ℝ × ℝ)
        exact this.congr_of_eventuallyEq (.of_forall fun y => cylinderChart_spaceEquiv _ _ _ _ y)
      rw [hl.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap,
        ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap, LinearMap.det_prodMap]
      simp [LinearMap.det_ring]
      positivity
  obtain ⟨P', hP', hPP'⟩ := hP.exists_inverse
  refine ⟨_, hQ.comp (hP'.comp hRbox), ?_⟩
  have hcl : Tendsto e.symm (𝓝ˢ twistCylinder) (𝓝ˢ K) :=
    e.symm.continuous.tendsto_nhdsSet fun y hy => by simpa [K] using hy
  refine (hcl.eventually ((hTf.and (hW'.mem_nhdsSet.2 hKW)).and ((hPf.and hQf).filter_mono
    (nhdsSet_mono hK1)))).mono fun y ⟨⟨hy, hyW⟩, hyP, hyQ⟩ => ?_
  have h1 : R 1 (c y) = c' (δ • e.symm y) := by
    have := hRT 1 _ hyW
    rw [hy 1, hτ1, smoothTransition.one, one_mul, sub_sub_cancel] at this
    simpa [c'] using this
  show Q 1 (P' 1 (R 1 (c y))) = _
  rw [h1, ← hyP, (hPP' 1 _).1, hyQ]
  simp [A]

end FiniteTypeFoundations.RelativeKirby

end
