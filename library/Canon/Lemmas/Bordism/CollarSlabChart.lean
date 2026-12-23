/-
The out-collar of the circle as a slab chart.
-/
import Canon.Lemmas.Bordism.SlabChart
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.PlanarDomain.Orientation
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The out-collar as a slab chart

Let `W` be a two-dimensional bordism whose outgoing end is the circle, and `f` a normalised
Morse function on it.  Near the outgoing circle `f` is the collar coordinate, so the collar
itself, read in the parameters `(t, u) ↦ W.outCollar (1 - u, exp (i t))` of the plane, is a slab
chart of `f` between a level `1 - ε` and the level `1`, whose height is the second coordinate.

The orientation is the point: the plane of the parameters is oriented by the complex coordinate
`u + i t`, the map `u + i t ↦ (1 - u, exp (i t))` to the half-infinite cylinder `[0, ∞) × S¹`
reverses the orientation, and so does the out-collar of a bordism; hence the chart preserves it.

## Main results

* `BordismB.isLocalDiffeomorphAt_halfLineMk_circleExp`,
  `BordismB.preservesAt_neg_halfLineMk_circleExp`: the map `u + i t ↦ (1 - u, exp (i t))` is an
  orientation-reversing local diffeomorphism of the half plane `u < 1` to the cylinder.
* `BordismB.IsMorseOn.exists_isSlabChart_outCollar`: the out-collar is a slab chart.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

open Manifold PlanarDomain

/-- The map `u + i t ↦ (1 - u, exp (i t))` of the plane to the half-infinite cylinder
`[0, ∞) × S¹` is a local diffeomorphism at the points with `u < 1`. -/
theorem isLocalDiffeomorphAt_halfLineMk_circleExp {z : ℂ} (hz : z.re < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun z : ℂ => ((halfLineMk (1 - z.re), Circle.exp z.im) : EuclideanHalfSpace 1 × Circle))
      z := by
  let Φ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯ ℝ × ℝ :=
    { toEquiv := Complex.equivRealProd
      contMDiff_toFun := Complex.reCLM.contDiff.contMDiff.prodMk Complex.imCLM.contDiff.contMDiff
      contMDiff_invFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact Complex.equivRealProdCLM.symm.contDiff.contMDiff }
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℂ => (z.re, z.im)) z := Φ.isLocalDiffeomorph z
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (Prod.map (id : ℝ → ℝ) Circle.exp) (z.re, z.im) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph z.re)
      (isLocalDiffeomorph_circleExp z.im)
  have h3 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (fun p : ℝ × Circle => (halfLineMk (1 - p.1), p.2)) (z.re, Circle.exp z.im) :=
    isLocalDiffeomorphAt_prod_halfLineMk_sub (a := 1) (p := (z.re, Circle.exp z.im)) hz
  exact IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)
    (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × Circle) h1 h2) h3

/-- The map `(s, w) ↦ exp (1 - s) w` of the half-infinite cylinder `[0, ∞) × S¹` into the
complex plane is smooth. -/
theorem contMDiff_exp_one_sub_mul : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
    (fun p : EuclideanHalfSpace 1 × Circle =>
      Complex.exp (1 - (halfLineCoord p.1 : ℂ)) * (p.2 : ℂ)) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ℂ => Complex.exp (1 - (q.1 : ℂ)) * q.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hexp : ContDiff ℝ ∞ Complex.exp :=
      (Complex.contDiff_exp (n := ∞)).restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)
    exact ((hexp.comp (contDiff_const.sub
      (Complex.ofRealCLM.contDiff.comp contDiff_fst))).mul contDiff_snd).contMDiff
  exact h1.comp ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk
    (contMDiff_coe_circle.comp contMDiff_snd))

/-- The map `(s, w) ↦ exp (1 - s) w` of the half-infinite cylinder `[0, ∞) × S¹` into the
complex plane reverses the orientation: the radius decreases along the half line. -/
theorem preservesAt_neg_exp_mul (p : EuclideanHalfSpace 1 × Circle) :
    (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt (-planeOrientation)
      (fun p : EuclideanHalfSpace 1 × Circle =>
        Complex.exp (1 - (halfLineCoord p.1 : ℂ)) * (p.2 : ℂ)) p := by
  obtain ⟨s, w⟩ := p
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  set Lin : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-1 : ℂ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I with hLin
  set G₀ : ℂ := Complex.exp (1 + Lin (halfLineCoord s, θ)) with hG₀
  refine preservesAt_neg_of_im_neg (G := fun q : ℝ × ℝ => Complex.exp (1 + Lin q))
    (u := -G₀) (v := Complex.I * G₀) s θ
    (contMDiff_exp_one_sub_mul.mdifferentiableAt (by simp)) (fun q => ?_) ?_ ?_
  · show Complex.exp (1 - (halfLineCoord q.1 : ℂ)) * (Circle.exp q.2 : ℂ) = _
    rw [Circle.coe_exp, ← Complex.exp_add]
    congr 1
    simp [hLin]
    ring
  · have h1 : HasFDerivAt (fun q : ℝ × ℝ => 1 + Lin q) Lin (halfLineCoord s, θ) :=
      Lin.hasFDerivAt.const_add 1
    refine h1.cexp.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    simp [hLin, hG₀]
    ring
  · have h1 : (starRingEnd ℂ) (-G₀) * (Complex.I * G₀) =
        -((Complex.normSq G₀ : ℝ) : ℂ) * Complex.I := by
      rw [map_neg, Complex.normSq_eq_conj_mul_self]
      ring
    rw [h1]
    have h2 : 0 < Complex.normSq G₀ := Complex.normSq_pos.2 (Complex.exp_ne_zero _)
    simpa using h2

/-- The map `u + i t ↦ (1 - u, exp (i t))` of the plane to the half-infinite cylinder
`[0, ∞) × S¹`, half line first and circle counterclockwise, reverses the orientation at the points
with `u < 1`. -/
theorem preservesAt_neg_halfLineMk_circleExp {z : ℂ} (hz : z.re < 1) :
    planeOrientation.PreservesAt (-(BordismB.halfLine.prod Surface.circleOrientation))
      (fun z : ℂ => ((halfLineMk (1 - z.re), Circle.exp z.im) : EuclideanHalfSpace 1 × Circle))
      z := by
  set A : ℂ → EuclideanHalfSpace 1 × Circle := fun z => (halfLineMk (1 - z.re), Circle.exp z.im)
    with hA
  set K : EuclideanHalfSpace 1 × Circle → ℂ := fun p =>
    Complex.exp (1 - (halfLineCoord p.1 : ℂ)) * (p.2 : ℂ) with hK
  have hKo : (-(BordismB.halfLine.prod Surface.circleOrientation)).PreservesAt planeOrientation K
      (A z) := by
    have h := (preservesAt_neg_exp_mul (A z)).neg
    rwa [Orientation.neg_neg] at h
  have hAd := (isLocalDiffeomorphAt_halfLineMk_circleExp hz).mdifferentiableAt (by simp)
  have hKd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) K (A z) :=
    contMDiff_exp_one_sub_mul.mdifferentiableAt (by simp)
  have hcomp : planeOrientation.PreservesAt planeOrientation (K ∘ A) z := by
    have hev : Complex.exp =ᶠ[𝓝 z] K ∘ A := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz] with w hw
      have hw' : w.re < 1 := hw
      show Complex.exp w = Complex.exp (1 - (halfLineCoord (halfLineMk (1 - w.re)) : ℂ)) *
        (Circle.exp w.im : ℂ)
      rw [halfLineCoord_mk_of_nonneg (by linarith), Circle.coe_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp
    refine Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev
    refine (exists_linearEquiv_mfderiv_map_eq_iff Complex.exp z complexOrientation
      complexOrientation).2 (Or.inl ⟨?_, rfl⟩)
    have h1 := (Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ
    rw [h1.fderiv]
    simp [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  exact Orientation.PreservesAt.of_comp_left hKo hcomp hKd hAd

variable {M : ClosedOrientedManifold 1}

/-- **The out-collar is a slab chart.**  Near the outgoing circle of a two-dimensional bordism,
a normalised Morse function is the collar coordinate; so the collar, read in the parameters
`(t, u) ↦ W.outCollar (1 - u, exp (i t))`, is a slab chart between a level `1 - ε` and the
level `1` whose height is the second coordinate. -/
theorem IsMorseOn.exists_isSlabChart_outCollar {W : BordismB M circle} {f : W.carrier → ℝ}
    (hf : IsMorseOn W f 0 1) :
    ∃ ε > 0, IsSlabChart W f (1 - ε) 1 Prod.snd
      fun p => W.outCollar (Manifold.halfLineMk (1 - p.2), Circle.exp p.1) := by
  obtain ⟨ε₀, hε₀, hcol⟩ := hf.outCollar
  obtain ⟨ε₁, hε₁, hsurj⟩ := hf.exists_outCollar_eq
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨contDiff_snd, fun t u => rfl, ⟨1, one_pos, fun t u _ => rfl⟩,
      ⟨1, one_pos, fun t u _ => rfl⟩, fun t u h0 h1 => ⟨h0, h1⟩⟩
  · intro p k
    show W.outCollar (halfLineMk (1 - (p + Knot.deck k).2), Circle.exp (p + Knot.deck k).1) = _
    rw [Prod.snd_add, Knot.deck_snd, add_zero, Prod.fst_add, Knot.deck_fst]
    have h : Circle.exp (p.1 + k * (2 * Real.pi)) = Circle.exp p.1 :=
      Circle.exp_eq_exp.2 ⟨k, rfl⟩
    rw [h]
  · intro p hp
    have hp' : p.2 ∈ Ioo (1 - min ε₀ ε₁) 1 := hp
    have e : (halfLineMk (1 - p.2)).1 0 = 1 - p.2 :=
      halfLineCoord_mk_of_nonneg (by linarith [hp'.2])
    have h1 := hcol (halfLineMk (1 - p.2), Circle.exp p.1)
      (by rw [e]; linarith [hp'.1, min_le_left ε₀ ε₁])
    rw [e] at h1
    rw [h1]
    ring
  · intro p p' hp hp' h
    have hp1 : p.2 < 1 := hp.2
    have hp1' : p'.2 < 1 := hp'.2
    have h1 := W.injective_outCollar h
    have h2 : halfLineMk (1 - p.2) = halfLineMk (1 - p'.2) := congrArg Prod.fst h1
    have h3 : Circle.exp p.1 = Circle.exp p'.1 := congrArg Prod.snd h1
    have h4 : 1 - p.2 = 1 - p'.2 := by
      have h5 := congrArg halfLineCoord h2
      rwa [halfLineCoord_mk_of_nonneg (by linarith), halfLineCoord_mk_of_nonneg (by linarith)]
        at h5
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h3
    refine ⟨m, Prod.ext ?_ ?_⟩
    · rw [Prod.fst_add, Knot.deck_fst]
      exact hm
    · rw [Prod.snd_add, Knot.deck_snd, add_zero]
      linarith
  · intro x hx
    obtain ⟨y, hy⟩ := hsurj x (by linarith [hx.1, min_le_right ε₀ ε₁])
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective y
    exact ⟨(θ, f x), hx, hy⟩
  · intro p hp
    have hz : ((p.2 : ℂ) + p.1 * Complex.I).re < 1 := by
      have : p.2 < 1 := hp.2
      simpa using this
    have hloc := isLocalDiffeomorphAt_halfLineMk_circleExp hz
    refine ⟨IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier hloc (W.isLocalDiffeomorph_outCollar _),
      ?_⟩
    have hc : (-(BordismB.halfLine.prod Surface.circleOrientation)).PreservesAt W.orientation
        W.outCollar (halfLineMk (1 - ((p.2 : ℂ) + p.1 * Complex.I).re),
          Circle.exp ((p.2 : ℂ) + p.1 * Complex.I).im) := by
      have h0 : (BordismB.halfLine.prod Surface.circleOrientation).PreservesAt (-W.orientation)
          W.outCollar (halfLineMk (1 - ((p.2 : ℂ) + p.1 * Complex.I).re),
            Circle.exp ((p.2 : ℂ) + p.1 * Complex.I).im) := W.reverses_outCollar _
      have h := h0.neg
      rwa [Orientation.neg_neg] at h
    have hcd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar
        ((halfLineMk (1 - ((p.2 : ℂ) + p.1 * Complex.I).re),
          Circle.exp ((p.2 : ℂ) + p.1 * Complex.I).im) : EuclideanHalfSpace 1 × Circle) :=
      (W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp)
    exact Orientation.PreservesAt.comp (M' := EuclideanHalfSpace 1 × Circle) hc
      (preservesAt_neg_halfLineMk_circleExp hz) hcd (hloc.mdifferentiableAt (by simp))

end BordismB
