/-
Calculus for the surgery map of the clasp: ordered interpolation, maps of `ℝ × ℂ` that change
one coordinate, and smooth maps with positive Jacobian determinant.
-/
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.LocalRightInverse
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Calculus for the surgery map of the clasp

The surgery map of the clasp (`Clasper.claspSurgery`) is assembled from maps of
`ℝ × ℂ` each of which changes one coordinate, by a function that increases in that coordinate.
This file provides the tools with which such maps are shown to be smooth and orientation
preserving.

* `Clasper.interp_strongMono`: ordered interpolation.  If `f₀ ≤ f₁` increase at rate at least
  `m` and the weight `θ` increases from `0` to `1`, then `f₀ + θ (f₁ - f₀)` increases at rate
  at least `m`.
* `Clasper.fderiv_apply_pos_of_strongMono`: a differentiable function that increases at a
  definite rate along a direction has a positive derivative along it.
* `Clasper.updFst`, `Clasper.updRe`, `Clasper.updIm`: the maps of `ℝ × ℂ` that replace one of the
  three real coordinates by the value of a function, and the determinants of their
  differentials (`Clasper.det_fderiv_updFst`, ...).
* `Clasper.SmoothPosAt`: smooth at a point with positive Jacobian determinant there.  Such maps
  preserve the standard orientation (`Clasper.SmoothPosAt.preservesAt`), are closed under
  composition (`Clasper.SmoothPosAt.comp`) and under cancellation of such a map on the right
  (`Clasper.SmoothPosAt.of_comp`).
* `Clasper.smoothPosAt_updFst`, `Clasper.smoothPosAt_updRe`, `Clasper.smoothPosAt_updIm`: the
  criterion for the maps that change one coordinate.
-/

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

/-! ### Ordered interpolation -/

/-- Ordered interpolation: if, on a set `S`, the functions `f₀` and `f₁` increase at rate at
least `m`, the weight `θ` increases from `0` (up to `a`) to `1` (from `b` on), and `f₀ ≤ f₁`
between `a` and `b`, then `f₀ + θ (f₁ - f₀)` increases at rate at least `m` on `S`. -/
theorem interp_strongMono {S : Set ℝ} {θ f₀ f₁ : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b) (hbS : b ∈ S)
    (hθ : Monotone θ) (h0 : ∀ x, 0 ≤ θ x) (h1 : ∀ x, θ x ≤ 1) (ha : ∀ x, x ≤ a → θ x = 0)
    (hb : ∀ x, b ≤ x → θ x = 1)
    (hf₀ : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → m * (y - x) ≤ f₀ y - f₀ x)
    (hf₁ : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → m * (y - x) ≤ f₁ y - f₁ x)
    (hle : ∀ x ∈ S, a ≤ x → x ≤ b → f₀ x ≤ f₁ x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≤ y) :
    m * (y - x) ≤ (f₀ y + θ y * (f₁ y - f₀ y)) - (f₀ x + θ x * (f₁ x - f₀ x)) := by
  have hθxy : θ x ≤ θ y := hθ hxy
  have e0 := hf₀ x hx y hy hxy
  have e1 := hf₁ x hx y hy hxy
  by_cases hxa : a ≤ x
  · by_cases hxb : x ≤ b
    · -- expansion at `x`
      have hx' := hle x hx hxa hxb
      have key : (f₀ y + θ y * (f₁ y - f₀ y)) - (f₀ x + θ x * (f₁ x - f₀ x)) =
          (1 - θ y) * (f₀ y - f₀ x) + θ y * (f₁ y - f₁ x) + (θ y - θ x) * (f₁ x - f₀ x) := by
        ring
      rw [key]
      nlinarith [h0 y, h1 y, mul_nonneg (sub_nonneg.2 hθxy) (sub_nonneg.2 hx'),
        mul_le_mul_of_nonneg_left e0 (sub_nonneg.2 (h1 y)), mul_le_mul_of_nonneg_left e1 (h0 y)]
    · have hx1 : θ x = 1 := hb x (le_of_not_ge hxb)
      have hy1 : θ y = 1 := hb y (by linarith [le_of_not_ge hxb])
      rw [hx1, hy1]
      linarith
  · have hx0 : θ x = 0 := ha x (le_of_not_ge hxa)
    by_cases hyb : y ≤ b
    · by_cases hya : a ≤ y
      · have hy' := hle y hy hya hyb
        have key : (f₀ y + θ y * (f₁ y - f₀ y)) - (f₀ x + θ x * (f₁ x - f₀ x)) =
            (1 - θ x) * (f₀ y - f₀ x) + θ x * (f₁ y - f₁ x) + (θ y - θ x) * (f₁ y - f₀ y) := by
          ring
        rw [key, hx0]
        nlinarith [h0 y, mul_nonneg (h0 y) (sub_nonneg.2 hy')]
      · have hy0 : θ y = 0 := ha y (le_of_not_ge hya)
        rw [hx0, hy0]
        linarith
    · have hy1 : θ y = 1 := hb y (le_of_not_ge hyb)
      rw [hx0, hy1]
      have hb1 := hle b hbS hab le_rfl
      have e2 := hf₁ b hbS y hy (le_of_not_ge hyb)
      have e3 := hf₀ x hx b hbS (by linarith [le_of_not_ge hxa])
      linarith

/-! ### Derivatives of increasing functions -/

/-- A function that increases at rate at least `m` to the right of `x` has derivative at least
`m` at `x`. -/
theorem le_deriv_of_strongMono {g : ℝ → ℝ} {x m g' : ℝ} (hg : HasDerivAt g g' x)
    (h : ∀ᶠ y in 𝓝[>] x, m * (y - x) ≤ g y - g x) : m ≤ g' := by
  have ht : Filter.Tendsto (slope g x) (𝓝[>] x) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsGT_le_nhdsNE x)
  refine ge_of_tendsto ht ?_
  filter_upwards [h, self_mem_nhdsWithin] with y hy hxy
  have hpos : 0 < y - x := sub_pos.2 hxy
  rw [slope_def_field, le_div_iff₀ hpos]
  exact hy

/-- A differentiable function on `ℝ × ℂ` that increases at rate at least `m > 0` along the
direction `e` from the point `p` has positive derivative along `e` at `p`. -/
theorem fderiv_apply_pos_of_strongMono {G : ℝ × ℂ → ℝ} {p e : ℝ × ℂ} {m : ℝ} (hm : 0 < m)
    (hG : DifferentiableAt ℝ G p)
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), m * a ≤ G (p + a • e) - G p) : 0 < fderiv ℝ G p e := by
  have hline : HasDerivAt (fun a : ℝ => p + a • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have hG' : HasFDerivAt G (fderiv ℝ G p) ((fun a : ℝ => p + a • e) 0) := by
    simpa using hG.hasFDerivAt
  have hd : HasDerivAt (fun a : ℝ => G (p + a • e)) (fderiv ℝ G p e) 0 :=
    hG'.comp_hasDerivAt 0 hline
  refine lt_of_lt_of_le hm (le_deriv_of_strongMono hd ?_)
  filter_upwards [h] with a ha
  simpa using ha

/-! ### Maps of `ℝ × ℂ` that change one coordinate -/

/-- Replace the first coordinate of a point of `ℝ × ℂ` by the value of `G`. -/
def updFst (G : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ := (G p, p.2)

/-- Replace the real part of the second coordinate of a point of `ℝ × ℂ` by the value of `G`. -/
def updRe (G : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, ((G p : ℝ) : ℂ) + ((p.2.im : ℝ) : ℂ) * Complex.I)

/-- Replace the imaginary part of the second coordinate of a point of `ℝ × ℂ` by the value of
`G`. -/
def updIm (G : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, ((p.2.re : ℝ) : ℂ) + ((G p : ℝ) : ℂ) * Complex.I)

theorem det_fderiv_updFst {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} (hG : DifferentiableAt ℝ G p) :
    (fderiv ℝ (updFst G) p).det = fderiv ℝ G p (1, 0) := by
  have h : HasFDerivAt (updFst G) ((fderiv ℝ G p).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    hG.hasFDerivAt.prodMk hasFDerivAt_snd
  rw [h.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]

theorem det_fderiv_updRe {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} (hG : DifferentiableAt ℝ G p) :
    (fderiv ℝ (updRe G) p).det = fderiv ℝ G p (0, 1) := by
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have hre := Complex.ofRealCLM.hasFDerivAt.comp p hG.hasFDerivAt
  have him := (Complex.ofRealCLM.hasFDerivAt.comp p (Complex.imCLM.hasFDerivAt.comp p h2)).mul_const
    Complex.I
  have h : HasFDerivAt (updRe G) _ p := hasFDerivAt_fst.prodMk (hre.add him)
  rw [h.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]

theorem det_fderiv_updIm {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} (hG : DifferentiableAt ℝ G p) :
    (fderiv ℝ (updIm G) p).det = fderiv ℝ G p (0, Complex.I) := by
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have hre := Complex.ofRealCLM.hasFDerivAt.comp p (Complex.reCLM.hasFDerivAt.comp p h2)
  have him := (Complex.ofRealCLM.hasFDerivAt.comp p hG.hasFDerivAt).mul_const Complex.I
  have h : HasFDerivAt (updIm G) _ p := hasFDerivAt_fst.prodMk (hre.add him)
  rw [h.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]

/-! ### Smooth maps of `ℝ × ℂ` with positive Jacobian -/

/-- The map `F` of `ℝ × ℂ` is smooth at `p` and its differential there has positive
determinant. -/
def SmoothPosAt (F : ℝ × ℂ → ℝ × ℂ) (p : ℝ × ℂ) : Prop :=
  ContDiffAt ℝ ∞ F p ∧ 0 < (fderiv ℝ F p).det

namespace SmoothPosAt

variable {F G : ℝ × ℂ → ℝ × ℂ} {p : ℝ × ℂ}

theorem differentiableAt (h : SmoothPosAt F p) : DifferentiableAt ℝ F p :=
  h.1.differentiableAt (by simp)

theorem continuousAt (h : SmoothPosAt F p) : ContinuousAt F p := h.1.continuousAt

theorem contMDiffAt (h : SmoothPosAt F p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ F p := h.1.contMDiffAt

theorem preservesAt (h : SmoothPosAt F p) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) F p :=
  Manifold.Orientation.preservesAt_ofModel_of_det_pos _ h.2

theorem bijective_fderiv (h : SmoothPosAt F p) : Function.Bijective (fderiv ℝ F p) := by
  let A : (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ) :=
    LinearMap.equivOfDetNeZero (fderiv ℝ F p : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) h.2.ne'
  have hA : (A : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) = (fderiv ℝ F p : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) :=
    LinearEquiv.coe_ofIsUnitDet _
  have : ⇑(fderiv ℝ F p) = ⇑A := by
    funext v
    exact (congrArg (fun f : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ) => f v) hA).symm
  rw [this]
  exact A.bijective

/-- Chain rule. -/
theorem comp (hG : SmoothPosAt G (F p)) (hF : SmoothPosAt F p) : SmoothPosAt (G ∘ F) p := by
  refine ⟨hG.1.comp p hF.1, ?_⟩
  rw [fderiv_comp p hG.differentiableAt hF.differentiableAt]
  have : ((fderiv ℝ G (F p)).comp (fderiv ℝ F p)).det =
      (fderiv ℝ G (F p)).det * (fderiv ℝ F p).det :=
    LinearMap.det_comp _ _
  rw [this]
  exact mul_pos hG.2 hF.2

theorem congr (h : SmoothPosAt F p) (he : F =ᶠ[𝓝 p] G) : SmoothPosAt G p :=
  ⟨h.1.congr_of_eventuallyEq he.symm, by rw [← he.fderiv_eq]; exact h.2⟩

/-- If `φ ∘ j` agrees near `w` with a smooth map of positive Jacobian, and `j` is such a map,
then so is `φ` at `j w`. -/
theorem of_comp {j g φ : ℝ × ℂ → ℝ × ℂ} {w : ℝ × ℂ} (hj : SmoothPosAt j w)
    (hg : SmoothPosAt g w) (h : ∀ᶠ z in 𝓝 w, φ (j z) = g z) : SmoothPosAt φ (j w) := by
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) j w) := by
    rw [mfderiv_eq_fderiv]
    exact hj.bijective_fderiv
  have hφ : ContDiffAt ℝ ∞ φ (j w) :=
    contMDiffAt_iff_contDiffAt.1 (Manifold.contMDiffAt_of_comp_eventuallyEq (by simp)
      hj.contMDiffAt hbij hg.contMDiffAt h)
  refine ⟨hφ, ?_⟩
  have hφd : DifferentiableAt ℝ φ (j w) := hφ.differentiableAt (by simp)
  have he : (φ ∘ j) =ᶠ[𝓝 w] g := h
  have h1 : fderiv ℝ g w = (fderiv ℝ φ (j w)).comp (fderiv ℝ j w) := by
    rw [← he.fderiv_eq, fderiv_comp w hφd hj.differentiableAt]
  have h2 : (fderiv ℝ g w).det = (fderiv ℝ φ (j w)).det * (fderiv ℝ j w).det := by
    rw [h1]
    exact LinearMap.det_comp _ _
  have h3 := hg.2
  rw [h2] at h3
  exact pos_of_mul_pos_left h3 hj.2.le

end SmoothPosAt

/-! ### The Jacobian determinant from partial derivatives -/

/-- The Jacobian determinant of a map of `ℝ × ℂ` in terms of its partial derivatives along the
three coordinates. -/
theorem det_fderiv_of_hasDerivAt {F : ℝ × ℂ → ℝ × ℂ} {p c₀ c₁ c₂ : ℝ × ℂ}
    (hF : DifferentiableAt ℝ F p)
    (h₀ : HasDerivAt (fun t : ℝ => F (t, p.2)) c₀ p.1)
    (h₁ : HasDerivAt (fun t : ℝ => F (p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I)) c₁ p.2.re)
    (h₂ : HasDerivAt (fun t : ℝ => F (p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I)) c₂ p.2.im) :
    (fderiv ℝ F p).det =
      c₀.1 * c₁.2.re * c₂.2.im - c₀.1 * c₂.2.re * c₁.2.im - c₁.1 * c₀.2.re * c₂.2.im +
        c₁.1 * c₂.2.re * c₀.2.im + c₂.1 * c₀.2.re * c₁.2.im - c₂.1 * c₁.2.re * c₀.2.im := by
  have hp : (p.1, (p.2.re : ℂ) + (p.2.im : ℂ) * Complex.I) = p := by
    rw [Complex.re_add_im]
  have e₀ : fderiv ℝ F p (1, 0) = c₀ := by
    have hγ : HasDerivAt (fun t : ℝ => ((t, p.2) : ℝ × ℂ)) (1, 0) p.1 :=
      HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
    have hF' : HasFDerivAt F (fderiv ℝ F p) ((fun t : ℝ => ((t, p.2) : ℝ × ℂ)) p.1) :=
      hF.hasFDerivAt
    exact (hF'.comp_hasDerivAt p.1 hγ).unique h₀
  have e₁ : fderiv ℝ F p (0, 1) = c₁ := by
    have hγ : HasDerivAt (fun t : ℝ => ((p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I) : ℝ × ℂ))
        (0, 1) p.2.re := by
      have h := ((hasDerivAt_id p.2.re).ofReal_comp).add_const ((p.2.im : ℂ) * Complex.I)
      refine (HasDerivAt.prodMk (hasDerivAt_const p.2.re p.1) h).congr_deriv ?_
      simp
    have hF' : HasFDerivAt F (fderiv ℝ F p)
        ((fun t : ℝ => ((p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I) : ℝ × ℂ)) p.2.re) := by
      show HasFDerivAt F (fderiv ℝ F p) (p.1, (p.2.re : ℂ) + (p.2.im : ℂ) * Complex.I)
      rw [hp]
      exact hF.hasFDerivAt
    exact (hF'.comp_hasDerivAt p.2.re hγ).unique h₁
  have e₂ : fderiv ℝ F p (0, Complex.I) = c₂ := by
    have hγ : HasDerivAt (fun t : ℝ => ((p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I) : ℝ × ℂ))
        (0, Complex.I) p.2.im := by
      have h := (((hasDerivAt_id p.2.im).ofReal_comp).mul_const Complex.I).const_add
        (p.2.re : ℂ)
      refine (HasDerivAt.prodMk (hasDerivAt_const p.2.im p.1) h).congr_deriv ?_
      simp
    have hF' : HasFDerivAt F (fderiv ℝ F p)
        ((fun t : ℝ => ((p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I) : ℝ × ℂ)) p.2.im) := by
      show HasFDerivAt F (fderiv ℝ F p) (p.1, (p.2.re : ℂ) + (p.2.im : ℂ) * Complex.I)
      rw [hp]
      exact hF.hasFDerivAt
    exact (hF'.comp_hasDerivAt p.2.im hγ).unique h₂
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two,
    Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, ContinuousLinearMap.coe_coe, e₀, e₁, e₂]

theorem contDiffAt_updFst {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} (hG : ContDiffAt ℝ ∞ G p) :
    ContDiffAt ℝ ∞ (updFst G) p := hG.prodMk contDiffAt_snd

theorem contDiffAt_updRe {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} (hG : ContDiffAt ℝ ∞ G p) :
    ContDiffAt ℝ ∞ (updRe G) p := by
  refine contDiffAt_fst.prodMk ?_
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p hG).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd)).mul contDiffAt_const)

theorem contDiffAt_updIm {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} (hG : ContDiffAt ℝ ∞ G p) :
    ContDiffAt ℝ ∞ (updIm G) p := by
  refine contDiffAt_fst.prodMk ?_
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      (Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_snd)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hG).mul contDiffAt_const)

/-- A map of `ℝ × ℂ` that changes the first coordinate only, increasing it at a definite rate
along its own direction, is smooth with positive Jacobian. -/
theorem smoothPosAt_updFst {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} {m : ℝ} (hm : 0 < m)
    (hG : ContDiffAt ℝ ∞ G p)
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), m * a ≤ G (p.1 + a, p.2) - G p) :
    SmoothPosAt (updFst G) p := by
  have hd : DifferentiableAt ℝ G p := hG.differentiableAt (by simp)
  refine ⟨contDiffAt_updFst hG, ?_⟩
  rw [det_fderiv_updFst hd]
  refine fderiv_apply_pos_of_strongMono hm hd ?_
  filter_upwards [h] with a ha
  have : p + a • ((1 : ℝ), (0 : ℂ)) = (p.1 + a, p.2) := by
    ext <;> simp
  rw [this]
  exact ha

/-- A map of `ℝ × ℂ` that changes the first coordinate only, with positive partial derivative
along its own direction, is smooth with positive Jacobian. -/
theorem smoothPosAt_updFst_of_hasDerivAt {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} {d : ℝ} (hd : 0 < d)
    (hG : ContDiffAt ℝ ∞ G p) (h : HasDerivAt (fun t : ℝ => G (t, p.2)) d p.1) :
    SmoothPosAt (updFst G) p := by
  have hdiff : DifferentiableAt ℝ G p := hG.differentiableAt (by simp)
  refine ⟨contDiffAt_updFst hG, ?_⟩
  rw [det_fderiv_updFst hdiff]
  have hγ : HasDerivAt (fun t : ℝ => ((t, p.2) : ℝ × ℂ)) (1, 0) p.1 :=
    HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
  have hF' : HasFDerivAt G (fderiv ℝ G p) ((fun t : ℝ => ((t, p.2) : ℝ × ℂ)) p.1) :=
    hdiff.hasFDerivAt
  rw [(hF'.comp_hasDerivAt p.1 hγ).unique h]
  exact hd

theorem smoothPosAt_updRe {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} {m : ℝ} (hm : 0 < m)
    (hG : ContDiffAt ℝ ∞ G p)
    (h : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), m * a ≤ G (p.1, p.2 + (a : ℂ)) - G p) :
    SmoothPosAt (updRe G) p := by
  have hd : DifferentiableAt ℝ G p := hG.differentiableAt (by simp)
  refine ⟨contDiffAt_updRe hG, ?_⟩
  rw [det_fderiv_updRe hd]
  refine fderiv_apply_pos_of_strongMono hm hd ?_
  filter_upwards [h] with a ha
  have : p + a • ((0 : ℝ), (1 : ℂ)) = (p.1, p.2 + (a : ℂ)) := by
    ext <;> simp
  rw [this]
  exact ha

theorem smoothPosAt_updIm {G : ℝ × ℂ → ℝ} {p : ℝ × ℂ} {m : ℝ} (hm : 0 < m)
    (hG : ContDiffAt ℝ ∞ G p)
    (h : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), m * a ≤ G (p.1, p.2 + (a : ℂ) * Complex.I) - G p) :
    SmoothPosAt (updIm G) p := by
  have hd : DifferentiableAt ℝ G p := hG.differentiableAt (by simp)
  refine ⟨contDiffAt_updIm hG, ?_⟩
  rw [det_fderiv_updIm hd]
  refine fderiv_apply_pos_of_strongMono hm hd ?_
  filter_upwards [h] with a ha
  have : p + a • ((0 : ℝ), Complex.I) = (p.1, p.2 + (a : ℂ) * Complex.I) := by
    ext <;> simp
  rw [this]
  exact ha

/-! ### Smoothness of the elementary functions, for `fun_prop` -/

theorem contDiff_complex_re {n : WithTop ℕ∞} : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff

theorem contDiff_complex_im {n : WithTop ℕ∞} : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff

theorem contDiff_complex_ofReal {n : WithTop ℕ∞} : ContDiff ℝ n Complex.ofReal :=
  Complex.ofRealCLM.contDiff

theorem contDiff_complex_conj {n : WithTop ℕ∞} : ContDiff ℝ n (starRingEnd ℂ) :=
  Complex.conjCLE.contDiff

theorem contDiff_complex_exp {n : WithTop ℕ∞} : ContDiff ℝ n Complex.exp :=
  (Complex.contDiff_exp (𝕜 := ℂ) (n := n)).restrict_scalars ℝ

/-! ### Coordinates of the maps that change one coordinate -/

@[simp] theorem re_ofReal_add_ofReal_mul_I (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]

@[simp] theorem im_ofReal_add_ofReal_mul_I (a b : ℝ) :
    ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
    Complex.I_im, mul_zero, mul_one, zero_add, add_zero]

@[simp] theorem updFst_fst (G : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : (updFst G p).1 = G p := rfl

@[simp] theorem updFst_snd (G : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : (updFst G p).2 = p.2 := rfl

@[simp] theorem updRe_fst (G : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : (updRe G p).1 = p.1 := rfl

@[simp] theorem updRe_snd_re (G : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : (updRe G p).2.re = G p :=
  re_ofReal_add_ofReal_mul_I _ _

@[simp] theorem updRe_snd_im (G : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : (updRe G p).2.im = p.2.im :=
  im_ofReal_add_ofReal_mul_I _ _

@[simp] theorem updIm_fst (G : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : (updIm G p).1 = p.1 := rfl

@[simp] theorem updIm_snd_re (G : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : (updIm G p).2.re = p.2.re :=
  re_ofReal_add_ofReal_mul_I _ _

@[simp] theorem updIm_snd_im (G : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : (updIm G p).2.im = G p :=
  im_ofReal_add_ofReal_mul_I _ _

/-- Two points of `ℝ × ℂ` with the same three coordinates are equal. -/
theorem prod_complex_ext {p q : ℝ × ℂ} (h1 : p.1 = q.1) (h2 : p.2.re = q.2.re)
    (h3 : p.2.im = q.2.im) : p = q :=
  Prod.ext h1 (Complex.ext h2 h3)

end Clasper
