/-
The exterior of a knot with two meridians as sutures.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.FirstPiece

/-!
# The exterior of a knot with two meridional sutures

On the exterior of an adapted tube the sign `-2 * z.re` of the place `z` along the knot has two
meridians as sutures, each crossed once by the longitude in the sheet of the surface.  Cut along
that sheet, the signs between it and the constant sign of the exterior stay transverse, so the
suture of the cut piece moves among graphs over the knot from a longitude.

## Main results

* `Canon.Sutured.IsSurfaceExterior.exists_meridianExterior`
* `Canon.Sutured.IsSurfaceExterior.eventually_exists_signFamily`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The velocity of a curve is taken by the differential to the derivative along the curve. -/
private theorem exists_mfderiv_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SphereThree → V} {x : SphereThree} {c : ℝ → SphereThree} {v : V}
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g x) (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0)
    (hx : c 0 = x) (h : HasDerivAt (fun t => g (c t)) v 0) :
    ∃ u, mfderiv (𝓡 3) 𝓘(ℝ, V) g x u = v := by
  subst hx
  have h1 := mfderiv_comp (0 : ℝ) hg hc
  rw [show g ∘ c = fun t => g (c t) from rfl, h.hasFDerivAt.hasMFDerivAt.mfderiv] at h1
  exact ⟨_, (congrArg (fun T => T (1 : ℝ)) h1).symm.trans (one_smul ℝ v)⟩

/-- A linear map onto two independent vectors of the plane is onto the plane. -/
private theorem surjective_of_det {L : Space →L[ℝ] ℝ × ℝ} {u v : Space}
    (h : (L u).1 * (L v).2 - (L u).2 * (L v).1 ≠ 0) : Surjective L := fun p => by
  refine ⟨((p.1 * (L v).2 - p.2 * (L v).1) / ((L u).1 * (L v).2 - (L u).2 * (L v).1)) • u +
    (((L u).1 * p.2 - (L u).2 * p.1) / ((L u).1 * (L v).2 - (L u).2 * (L v).1)) • v, ?_⟩
  rw [map_add, map_smul, map_smul]
  refine Prod.ext ?_ ?_ <;>
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring

/-- On the unit circle the squared distance from one is twice the defect of the real part. -/
private theorem normSq_sub_one {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.normSq (u - 1) = 2 - 2 * u.re ∧ u.im * u.im = 1 - u.re * u.re := by
  have h : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  refine ⟨?_, by linarith⟩
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linear_combination h

namespace IsSurfaceExterior

/-- Curves in the discs and along the circles of the tube are differentiable. -/
private theorem mdifferentiableAt_curve (hX : IsSurfaceExterior F τ E φ) {a : ℝ → Circle}
    {γ : ℝ → ℂ} (ha : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) a 0) (hγ : DifferentiableAt ℝ γ 0) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => toSphereThree (τ (a t, γ t))) 0 := by
  have hl : ContMDiff cylinder (𝓡 3) ∞ (toSphereThree ∘ τ) :=
    hX.isSeifertFramedTube.1.isLocalDiffeomorph.contMDiff
  exact (hl.mdifferentiableAt (by simp) (x := (a 0, γ 0))).comp (0 : ℝ)
    (ha.prodMk hγ.mdifferentiableAt)

/-- The rounded cut of a sign that depends on the place along the knot alone near the tube has
transverse sutures once the width is small against the sign. -/
theorem surjective_cut (hX : IsSurfaceExterior F τ E φ) {ε B : ℝ} (hε : 0 < ε)
    (hεB : ε * (B ^ 2 + 1) < 1 / 2) {S : SphereThree → ℝ} (hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S)
    (hB : ∀ x, |S x| ≤ B)
    (hST : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → S (toSphereThree (τ (z, w))) = S (toSphereThree (τ (z, 1))))
    {x : SphereThree} (hx : E.cutHeight φ ε x = 0)
    (hs : Piece.cutGauge φ x * S x - E.height x * (φ x).im = 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y =>
      (E.cutHeight φ ε y, Piece.cutGauge φ y * S y - E.height y * (φ y).im)) x) := by
  have hGH : Piece.cutGauge φ x * E.height x = ε := sub_eq_zero.1 hx
  have hG : 0 < Piece.cutGauge φ x :=
    (Complex.normSq_nonneg _).lt_of_ne' fun h => hε.ne (by
      have h' : Piece.cutGauge φ x = 0 := h
      rwa [h', zero_mul] at hGH)
  have hH : 0 < E.height x := by
    by_contra h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hG.le (not_lt.1 h)]
  have hu := hX.isSheet.norm_eq_one x hH.le
  obtain ⟨hGre, him⟩ := normSq_sub_one hu
  by_cases hxT : x ∈ (toSphereThree ∘ τ) '' (univ ×ˢ ball 0 2)
  swap
  · exfalso
    have h1 := hX.one_le_height x hxT
    set G := Piece.cutGauge φ x with hGdef
    have hGre' : G = 2 - 2 * (φ x).re := hGre
    have hGε : G ≤ ε := by nlinarith
    have hq : (φ x).im * (φ x).im = G * (1 - G / 4) := by rw [him, hGre']; ring
    have h2 : G * G * S x = ε * (φ x).im := by
      linear_combination G * hs + (φ x).im * hGH
    have h3 : G * (G * G * G * (S x) ^ 2) = G * (ε ^ 2 * (1 - G / 4)) := by
      linear_combination (G * G * S x + ε * (φ x).im) * h2 + ε ^ 2 * hq
    have h4 := mul_left_cancel₀ hG.ne' h3
    have hS2 : S x ^ 2 ≤ B ^ 2 := by
      nlinarith [hB x, abs_nonneg (S x), sq_abs (S x)]
    have h5 : G * G * G ≤ ε * ε * ε :=
      mul_le_mul (mul_le_mul hGε hGε hG.le hε.le) hGε hG.le (mul_self_nonneg _)
    have h6 : G * G * G * S x ^ 2 ≤ ε * ε * ε * (B ^ 2 + 1) :=
      mul_le_mul h5 (by linarith) (sq_nonneg _) (by positivity)
    have h7 : ε * ε * (ε * (B ^ 2 + 1)) < ε * ε * (1 / 2) :=
      mul_lt_mul_of_pos_left hεB (by positivity)
    have h8 : ε < 1 := by nlinarith [sq_nonneg B]
    nlinarith [mul_pos hε hε]
  obtain ⟨⟨z, w⟩, ⟨-, hw2⟩, rfl⟩ := hxT
  rw [mem_ball_zero_iff] at hw2
  set f : Circle × ℂ → SphereThree := toSphereThree ∘ τ
  have hw1 : 1 < ‖w‖ := by
    have h : E.height (f (z, w)) = ‖w‖ ^ 2 - 1 := hX.height_tube z w hw2
    nlinarith [norm_nonneg w]
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hw1).ne'
  have hangle : φ (f (z, w)) = w / (‖w‖ : ℂ) := hX.angle_tube z w (by linarith) hw2
  have hheight : E.height (f (z, w)) = ‖w‖ ^ 2 - 1 := hX.height_tube z w hw2
  set g := S (f (z, 1))
  have hSg : S (f (z, w)) = g := hST z w hw2
  set u := φ (f (z, w)) with hudef
  set H₀ := E.height (f (z, w))
  set G₀ := Piece.cutGauge φ (f (z, w)) with hG₀
  have hG₀re : G₀ = 2 - 2 * u.re := hGre
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y =>
      (E.cutHeight φ ε y, Piece.cutGauge φ y * S y - E.height y * (φ y).im)) (f (z, w)) := by
    have hg' := Piece.contMDiff_cutGauge hX.isSheet.contMDiff
    have hh := E.isCompactSide.contMDiff
    have hi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
      Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff
    exact (((hg'.mul hh).sub contMDiff_const).prodMk_space
      ((hg'.mul hS).sub (hh.mul hi))).mdifferentiableAt (by simp)
  -- the radius
  let γ₁ : ℝ → ℂ := fun a => ((1 + a : ℝ) : ℂ) * w
  have hγ₁ : DifferentiableAt ℝ γ₁ 0 := by
    simp only [γ₁]; fun_prop
  have hnear₁ : ∀ᶠ a in 𝓝 (0 : ℝ), 0 < 1 + a ∧ 1 < ‖γ₁ a‖ ∧ ‖γ₁ a‖ < 2 := by
    have hc : Continuous γ₁ := by simp only [γ₁]; fun_prop
    have h : ContinuousAt (fun a => ‖γ₁ a‖) 0 := hc.norm.continuousAt
    have h0 : ‖γ₁ 0‖ = ‖w‖ := by simp [γ₁]
    filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
      (show (0 : ℝ) < 1 + 0 by norm_num), h.eventually (Ioo_mem_nhds (show (1 : ℝ) < ‖γ₁ 0‖ by
        rwa [h0]) (show ‖γ₁ 0‖ < 2 by rwa [h0]))] with a h1 h2
    exact ⟨h1, h2.1, h2.2⟩
  have h₁ : HasDerivAt (fun a => (E.cutHeight φ ε (f (z, γ₁ a)),
      Piece.cutGauge φ (f (z, γ₁ a)) * S (f (z, γ₁ a)) -
        E.height (f (z, γ₁ a)) * (φ (f (z, γ₁ a))).im))
      (2 * ‖w‖ ^ 2 * G₀, -(2 * ‖w‖ ^ 2 * u.im)) 0 := by
    have hN : HasDerivAt (fun a : ℝ => (1 + a) ^ 2 * ‖w‖ ^ 2 - 1) (2 * ‖w‖ ^ 2) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖w‖ ^ 2)).sub_const 1
    have h := ((hN.const_mul G₀).sub_const ε).prodMk
      ((hasDerivAt_const (0 : ℝ) (G₀ * g)).sub (hN.mul_const u.im))
    refine HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_) ?_
    · ext <;> simp [mul_comm]
    filter_upwards [hnear₁] with a ⟨ha, h1, h2⟩
    have hn : ‖γ₁ a‖ = (1 + a) * ‖w‖ := by
      simp only [γ₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hu' : φ (f (z, γ₁ a)) = u := by
      rw [show φ (f (z, γ₁ a)) = _ from hX.angle_tube z _ (by linarith) h2, hn, hangle]
      simp only [γ₁, Complex.ofReal_mul]
      rw [mul_div_mul_left _ _ (by exact_mod_cast ha.ne')]
    have hh' : E.height (f (z, γ₁ a)) = (1 + a) ^ 2 * ‖w‖ ^ 2 - 1 := by
      rw [show E.height (f (z, γ₁ a)) = _ from hX.height_tube z _ h2, hn, mul_pow]
    have hS' : S (f (z, γ₁ a)) = g := hST z _ h2
    have hg' : Piece.cutGauge φ (f (z, γ₁ a)) = G₀ := by
      simp only [hG₀, Piece.cutGauge, hu', hudef]
    simp only [Piece.cutHeight, hu', hh', hS', hg', Prod.mk.injEq]
    constructor <;> simp
  -- the angle
  let γ₂ : ℝ → ℂ := fun b => ((Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I) * w
  have hγ₂ : DifferentiableAt ℝ γ₂ 0 := by
    simp only [γ₂]; fun_prop
  have hn₂ : ∀ b, ‖γ₂ b‖ = ‖w‖ := fun b => by
    simp only [γ₂, norm_mul]
    rw [show (Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I = Complex.exp ((b : ℂ) * Complex.I)
      by rw [Complex.exp_mul_I]; simp, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h₂ : HasDerivAt (fun b => (E.cutHeight φ ε (f (z, γ₂ b)),
      Piece.cutGauge φ (f (z, γ₂ b)) * S (f (z, γ₂ b)) -
        E.height (f (z, γ₂ b)) * (φ (f (z, γ₂ b))).im))
      (2 * u.im * H₀, 2 * u.im * g - H₀ * u.re) 0 := by
    have hre : HasDerivAt (fun b : ℝ => Real.cos b * u.re - Real.sin b * u.im) (-u.im) 0 := by
      simpa using ((Real.hasDerivAt_cos 0).mul_const u.re).fun_sub
        ((Real.hasDerivAt_sin 0).mul_const u.im)
    have himd : HasDerivAt (fun b : ℝ => Real.sin b * u.re + Real.cos b * u.im) u.re 0 := by
      simpa using ((Real.hasDerivAt_sin 0).mul_const u.re).fun_add
        ((Real.hasDerivAt_cos 0).mul_const u.im)
    have hg := (hre.const_mul 2).const_sub 2
    have h := ((hg.mul_const H₀).sub_const ε).prodMk
      ((hg.mul_const g).sub (himd.const_mul H₀))
    refine HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_) (Eventually.of_forall fun b => ?_)
    · ext <;> simp only <;> ring
    have hu' : φ (f (z, γ₂ b)) = ((Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I) * u := by
      rw [show φ (f (z, γ₂ b)) = _ from hX.angle_tube z _ (by rw [hn₂]; linarith)
        (by rw [hn₂]; exact hw2), hn₂, hangle, ← mul_div_assoc]
    have hh' : E.height (f (z, γ₂ b)) = H₀ := by
      rw [show E.height (f (z, γ₂ b)) = _ from hX.height_tube z _ (by rw [hn₂]; exact hw2), hn₂]
      exact hheight.symm
    have hS' : S (f (z, γ₂ b)) = g := hST z _ (by rw [hn₂]; exact hw2)
    have hre' : (φ (f (z, γ₂ b))).re = Real.cos b * u.re - Real.sin b * u.im := by
      rw [hu']; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    have him' : (φ (f (z, γ₂ b))).im = Real.sin b * u.re + Real.cos b * u.im := by
      rw [hu']; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]; ring
    have hside : 0 ≤ E.height (f (z, γ₂ b)) := hh'.symm ▸ hH.le
    have hg' : Piece.cutGauge φ (f (z, γ₂ b)) = 2 - 2 * (φ (f (z, γ₂ b))).re :=
      (normSq_sub_one (hX.isSheet.norm_eq_one _ hside)).1
    simp only [Piece.cutHeight, hg', hre', him', hh', hS', Prod.mk.injEq]
    constructor <;> simp
  have hc₁ := hX.mdifferentiableAt_curve (a := fun _ => z) mdifferentiableAt_const hγ₁
  have hc₂ := hX.mdifferentiableAt_curve (a := fun _ => z) mdifferentiableAt_const hγ₂
  obtain ⟨v₁, hv₁⟩ := exists_mfderiv_eq hd hc₁ (by simp [γ₁, f]) h₁
  obtain ⟨v₂, hv₂⟩ := exists_mfderiv_eq hd hc₂ (by simp [γ₂, f]) h₂
  refine surjective_of_det (u := v₁) (v := v₂) ?_
  erw [hv₁, hv₂]
  have hgs : G₀ * g = H₀ * u.im := by rw [← hSg]; linarith
  have hre1 : u.re < 1 := by linarith [hG₀re ▸ hG]
  have hre2 : -1 ≤ u.re := by nlinarith [mul_self_nonneg u.im]
  have key : 2 * ‖w‖ ^ 2 * G₀ * (2 * u.im * g - H₀ * u.re) -
      -(2 * ‖w‖ ^ 2 * u.im) * (2 * u.im * H₀) =
      4 * ‖w‖ ^ 2 * H₀ * ((1 - u.re) * (2 + u.re)) := by
    linear_combination (4 * ‖w‖ ^ 2 * u.im) * hgs + (-(2 * ‖w‖ ^ 2 * H₀ * u.re)) * hG₀re +
      (8 * ‖w‖ ^ 2 * H₀) * him
  show 2 * ‖w‖ ^ 2 * G₀ * (2 * u.im * g - H₀ * u.re) -
      -(2 * ‖w‖ ^ 2 * u.im) * (2 * u.im * H₀) ≠ 0
  rw [key]
  exact (mul_pos (mul_pos (by nlinarith) hH) (mul_pos (by linarith) (by linarith))).ne'

/-- The exterior of the tube has a sign with the meridians at `z = ±i` as sutures, and the sheet
of the surface is a sheet of it. -/
theorem exists_meridianExterior (hX : IsSurfaceExterior F τ E φ) :
    ∃ E₁ : Piece SphereThree, E₁.height = E.height ∧ E₁.filled = ∅ ∧
      (∀ z, ∀ w : ℂ, ‖w‖ < 2 → E₁.sign (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re) ∧
      (∀ x, |E₁.sign x| ≤ 2) ∧ E₁.IsSheet φ := by
  set f : Circle × ℂ → SphereThree := toSphereThree ∘ τ
  have hfe : IsOpenEmbedding f := hX.isSeifertFramedTube.1.isOpenEmbedding
  have hfl : IsLocalDiffeomorph cylinder (𝓡 3) ∞ f := hX.isSeifertFramedTube.1.isLocalDiffeomorph
  let ψ : Circle × ℂ → ℝ := fun p =>
    -2 * (p.1 : ℂ).re * (1 - Real.smoothTransition (‖p.2‖ ^ 2 - 4))
  have hψ : ContMDiff cylinder 𝓘(ℝ, ℝ) ∞ ψ := by
    have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    have h1 : ContMDiff cylinder 𝓘(ℝ, ℝ) ∞ fun p : Circle × ℂ => -2 * (p.1 : ℂ).re :=
      (contDiff_const.mul Complex.reCLM.contDiff).contMDiff.comp
        ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst)
    have h2 : ContMDiff cylinder 𝓘(ℝ, ℝ) ∞ fun p : Circle × ℂ =>
        1 - Real.smoothTransition (‖p.2‖ ^ 2 - 4) :=
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_norm_sq ℝ).sub contDiff_const))).contMDiff.comp contMDiff_snd
    exact h1.mul h2
  have hψ0 : ∀ p ∉ (univ ×ˢ closedBall 0 3 : Set (Circle × ℂ)), ψ p = 0 := fun p hp => by
    have h3 : 3 < ‖p.2‖ := by simpa using hp
    simp [ψ, Real.smoothTransition.one_of_one_le (show 1 ≤ ‖p.2‖ ^ 2 - 4 by nlinarith)]
  let s : SphereThree → ℝ := extend f ψ fun _ => (0 : ℝ)
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s :=
    contMDiff_extend_zero hfe hfl hψ (isCompact_univ.prod (isCompact_closedBall _ _)) hψ0
  have hsf : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → s (f (z, w)) = -2 * (z : ℂ).re := fun z w hw => by
    rw [show s (f (z, w)) = ψ (z, w) from hfe.injective.extend_apply _ _ _]
    simp [ψ, Real.smoothTransition.zero_of_nonpos
      (show ‖w‖ ^ 2 - 4 ≤ 0 by nlinarith [norm_nonneg w])]
  have hbd : ∀ x, |s x| ≤ 2 := fun x => by
    by_cases hx : x ∈ range f
    · obtain ⟨p, rfl⟩ := hx
      rw [show s (f p) = ψ p from hfe.injective.extend_apply _ _ _]
      have h1 : |(p.1 : ℂ).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe p.1)
      have h2 := Real.smoothTransition.nonneg (‖p.2‖ ^ 2 - 4)
      have h3 := Real.smoothTransition.le_one (‖p.2‖ ^ 2 - 4)
      simp only [ψ, abs_mul, abs_neg, abs_two]
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - Real.smoothTransition (‖p.2‖ ^ 2 - 4))]
      nlinarith [abs_nonneg (p.1 : ℂ).re]
    · simp [s, extend_apply' _ _ _ hx]
  have hedge : ∀ x, E.height x = 0 → ∃ z w, f (z, w) = x ∧ ‖w‖ = 1 := fun x hx => by
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := hX.edge_eq.le (show x ∈ E.edge from hx)
    exact ⟨z, w, rfl, mem_sphere_zero_iff_norm.1 hw⟩
  -- the radius and the place along the knot at a point of the edge
  have hrad : ∀ z w, ‖w‖ = 1 → HasDerivAt
      (fun a : ℝ => E.height (f (z, ((1 + a : ℝ) : ℂ) * w))) 2 0 ∧
      HasDerivAt (fun a : ℝ => s (f (z, ((1 + a : ℝ) : ℂ) * w))) 0 0 := fun z w hw => by
    have hnear : ∀ᶠ a in 𝓝 (0 : ℝ), -1 < a ∧ a < 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
    have hn : ∀ a, -1 < a → ‖((1 + a : ℝ) : ℂ) * w‖ = 1 + a := fun a ha => by
      rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    constructor
    · have h : HasDerivAt (fun a : ℝ => (1 + a) ^ 2 - 1) 2 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const 1
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hnear] with a ⟨h1, h2⟩
      rw [show E.height (f (z, _)) = _ from hX.height_tube z _ (by rw [hn a h1]; linarith), hn a h1]
    · refine (hasDerivAt_const (0 : ℝ) (-2 * (z : ℂ).re)).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with a ⟨h1, h2⟩
      exact hsf z _ (by rw [hn a h1]; linarith)
  have halong : ∀ z w, ‖w‖ = 1 → HasDerivAt
      (fun a : ℝ => E.height (f (z * Circle.exp a, w))) 0 0 ∧
      HasDerivAt (fun a : ℝ => s (f (z * Circle.exp a, w))) (2 * (z : ℂ).im) 0 := fun z w hw => by
    have hlt : ‖w‖ < 2 := by linarith
    constructor
    · refine (hasDerivAt_const (0 : ℝ) (‖w‖ ^ 2 - 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun a => hX.height_tube _ w hlt)
    · have h : HasDerivAt (fun a : ℝ => -2 * ((z : ℂ).re * Real.cos a - (z : ℂ).im * Real.sin a))
          (2 * (z : ℂ).im) 0 := by
        simpa using (((Real.hasDerivAt_cos 0).const_mul (z : ℂ).re).fun_sub
          ((Real.hasDerivAt_sin 0).const_mul (z : ℂ).im)).const_mul (-2)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
      simp only []
      rw [hsf _ w hlt, Circle.coe_mul, Circle.coe_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
  have hc₁ : ∀ z w, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3)
      (fun a : ℝ => f (z, ((1 + a : ℝ) : ℂ) * w)) 0 := fun z w =>
    hX.mdifferentiableAt_curve (a := fun _ => z) mdifferentiableAt_const (by fun_prop)
  have hc₂ : ∀ z w, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3)
      (fun a : ℝ => f (z * Circle.exp a, w)) 0 := fun z w =>
    hX.mdifferentiableAt_curve (γ := fun _ => w)
      (((contMDiff_mul_left (a := z)).comp contMDiff_circleExp).mdifferentiableAt
        (n := ∞) (by simp)) (differentiableAt_const w)
  have hd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (E.height y, s y)) x := fun x =>
    (E.isCompactSide.contMDiff.prodMk_space hs).mdifferentiableAt (by simp)
  let E₁ : Piece SphereThree :=
    { height := E.height
      sign := s
      filled := ∅
      isCompactSide := E.isCompactSide
      contMDiff_sign := hs
      transverse := fun x hx hsx => by
        obtain ⟨z, w, rfl, hw⟩ := hedge x hx
        obtain ⟨v₁, hv₁⟩ := exists_mfderiv_eq (hd (f (z, w))) (hc₁ z w) (by simp)
          ((hrad z w hw).1.prodMk (hrad z w hw).2)
        obtain ⟨v₂, hv₂⟩ := exists_mfderiv_eq (hd (f (z, w))) (hc₂ z w) (by simp)
          ((halong z w hw).1.prodMk (halong z w hw).2)
        refine surjective_of_det (u := v₁) (v := v₂) ?_
        erw [hv₁, hv₂]
        rw [hsf z w (by linarith), abs_le] at hsx
        have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
        intro h0
        simp only at h0
        nlinarith
      isConnected := E.isConnected
      filled_subset := empty_subset _
      filled_components := fun _ h => h.elim }
  refine ⟨E₁, rfl, rfl, hsf, hbd, ⟨hX.isSheet.contMDiff, hX.isSheet.norm_eq_one,
    hX.isSheet.regular, hX.isSheet.transverse, fun x hx hsx h1 => ?_, fun x hx => hx.elim⟩⟩
  obtain ⟨z, w, rfl, hw⟩ := hedge x hx
  have hw1 : w = 1 := by
    rwa [show φ (f (z, w)) = _ from hX.angle_tube z w (by linarith) (by linarith), hw,
      Complex.ofReal_one, div_one] at h1
  subst hw1
  have hzre : (z : ℂ).re = 0 := by
    have h : s (f (z, 1)) = -2 * (z : ℂ).re := hsf z 1 (by norm_num)
    have hsx' : s (f (z, 1)) = 0 := hsx
    linarith
  have hzim : (z : ℂ).im ≠ 0 := fun h => by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply, hzre, h] at this
    norm_num at this
  have hd3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (E.height y, s y, (φ y).im)) (f (z, 1)) :=
    (E.isCompactSide.contMDiff.prodMk_space (hs.prodMk_space
      (Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff))).mdifferentiableAt (by simp)
  let γ : ℝ → ℂ := fun b => (Real.cos b : ℂ) + (Real.sin b : ℂ) * Complex.I
  have hγn : ∀ b, ‖γ b‖ = 1 := fun b => by
    rw [show γ b = Complex.exp ((b : ℂ) * Complex.I) by rw [Complex.exp_mul_I]; simp [γ],
      Complex.norm_exp_ofReal_mul_I]
  have hang : ∀ (z' : Circle) (v : ℂ), ‖v‖ = 1 → φ (f (z', v)) = v := fun z' v hv => by
    rw [show φ (f (z', v)) = _ from hX.angle_tube z' v (by linarith) (by linarith), hv,
      Complex.ofReal_one, div_one]
  obtain ⟨v₁, hv₁⟩ := exists_mfderiv_eq hd3 (hc₁ z 1) (by simp)
    ((hrad z 1 hw).1.prodMk ((hrad z 1 hw).2.prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (f₁ := fun a => (φ (f (z, ((1 + a : ℝ) : ℂ) * 1))).im) (by
          filter_upwards [Ioo_mem_nhds (show (-(1 / 4) : ℝ) < 0 by norm_num)
            (show (0 : ℝ) < 1 / 4 by norm_num)] with a ⟨h2, h3⟩
          rw [mul_one, show φ (f (z, _)) = _ from hX.angle_tube z _
            (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
            (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)]
          simp [Complex.div_ofReal_im]))))
  obtain ⟨v₂, hv₂⟩ := exists_mfderiv_eq hd3 (hc₂ z 1) (by simp)
    ((halong z 1 hw).1.prodMk ((halong z 1 hw).2.prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (f₁ := fun a => (φ (f (z * Circle.exp a, 1))).im)
        (Eventually.of_forall fun a => by dsimp only; rw [hang _ 1 hw]; simp))))
  obtain ⟨v₃, hv₃⟩ := exists_mfderiv_eq hd3
    (hX.mdifferentiableAt_curve (a := fun _ => z) (γ := γ) mdifferentiableAt_const
      (by simp only [γ]; fun_prop)) (by simp [γ, f])
    (((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun b => E.height (f (z, γ b))) (Eventually.of_forall fun b => by
        dsimp only
        rw [show E.height (f (z, γ b)) = _ from hX.height_tube z _ (by rw [hγn]; norm_num), hγn]
        norm_num)).prodMk
      (((hasDerivAt_const (0 : ℝ) (-2 * (z : ℂ).re)).congr_of_eventuallyEq
        (f₁ := fun b => s (f (z, γ b)))
        (Eventually.of_forall fun b => hsf z _ (by rw [hγn]; norm_num))).prodMk
      ((Real.hasDerivAt_sin 0).congr_of_eventuallyEq (f₁ := fun b => (φ (f (z, γ b))).im)
        (Eventually.of_forall fun b => by
          dsimp only
          rw [hang z _ (hγn b)]; simp [γ, Complex.sin_ofReal_re]))))
  rintro ⟨p, q, r⟩
  refine ⟨(p / 2) • v₁ + (q / (2 * (z : ℂ).im)) • v₂ + r • v₃, ?_⟩
  erw [map_add, map_add, map_smul, map_smul, map_smul, hv₁, hv₂, hv₃]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show p / 2 * 2 + q / (2 * (z : ℂ).im) * 0 + r * 0 = p
    ring
  · show p / 2 * 0 + q / (2 * (z : ℂ).im) * (2 * (z : ℂ).im) + r * 0 = q
    field_simp
    ring
  · show p / 2 * 0 + q / (2 * (z : ℂ).im) * 0 + r * Real.cos 0 = r
    simp

/-- For small widths the signs between that of the exterior and that of the meridians cut to a
transverse family. -/
theorem eventually_exists_signFamily (hX : IsSurfaceExterior F τ E φ) {E₁ : Piece SphereThree}
    (hh : E₁.height = E.height)
    (hsign : ∀ z, ∀ w : ℂ, ‖w‖ < 2 → E₁.sign (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re)
    (hbd : ∀ x, |E₁.sign x| ≤ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), E₁.IsAdmissibleWidth φ ε ∧
      IsConnected {x | 0 ≤ E₁.cutHeight φ ε x} ∧
      ∃ S : ℝ → SphereThree → ℝ,
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × SphereThree => S p.1 p.2) ∧
        S 0 = E.cutSign φ ∧ S 1 = E₁.cutSign φ ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, E₁.cutHeight φ ε x = 0 → S t x = 0 →
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
            (fun y => (E₁.cutHeight φ ε y, S t y)) x) := by
  have hE : ∀ δ, E₁.cutHeight φ δ = E.cutHeight φ δ := fun δ => by
    funext x; simp [Piece.cutHeight, hh]
  have hcs : ∀ x, E.cutSign φ x = Piece.cutGauge φ x * 2 - E.height x * (φ x).im := fun x => by
    simp [Piece.cutSign, hX.sign_eq]
  have hg := Piece.contMDiff_cutGauge hX.isSheet.contMDiff
  have hi : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff
  have hsurj : ∀ δ, 0 < δ → δ < 1 / 10 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, E.cutHeight φ δ x = 0 →
      Piece.cutGauge φ x * ((1 - t) * 2 + t * E₁.sign x) - E.height x * (φ x).im = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (E.cutHeight φ δ y,
        Piece.cutGauge φ y * ((1 - t) * 2 + t * E₁.sign y) - E.height y * (φ y).im)) x) :=
    fun δ h0 h1 t ht x hx hs =>
      hX.surjective_cut (B := 2) (S := fun y => (1 - t) * 2 + t * E₁.sign y) h0 (by linarith)
      (contMDiff_const.add (contMDiff_const.mul E₁.contMDiff_sign))
      (fun y => by
        have h := abs_le.1 (hbd y)
        rw [abs_le]
        constructor <;> nlinarith [ht.1, ht.2])
      (fun z w hw => by simp only [hsign z w hw, hsign z 1 (by norm_num)]) hx hs
  filter_upwards [hX.eventually_exists_firstPiece, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by
    norm_num)] with ε ⟨P₀, hadm, hP, _⟩ hε
  refine ⟨⟨hε.1, fun δ hδ => ⟨hE δ ▸ (hadm.2 δ hδ).1, fun x hx hs => ?_⟩⟩, ?_,
    fun t x => Piece.cutGauge φ x * ((1 - t) * 2 + t * E₁.sign x) - E.height x * (φ x).im,
    ?_, ?_, ?_, fun t ht x hx hs => ?_⟩
  · have h := hsurj δ hδ.1 (hδ.2.trans_lt hε.2) 1 ⟨zero_le_one, le_rfl⟩ x (hE δ ▸ hx)
      (by simpa [Piece.cutSign, hh] using hs)
    have he : E₁.cutSign φ = fun y =>
        Piece.cutGauge φ y * ((1 - (1 : ℝ)) * 2 + 1 * E₁.sign y) - E.height y * (φ y).im := by
      funext y; simp [Piece.cutSign, hh]
    rwa [hE δ, he]
  · rw [hE ε, ← hP]
    exact P₀.isConnected
  · exact ((hg.comp contMDiff_snd).mul
      (((contMDiff_const.sub contMDiff_fst).mul contMDiff_const).add
        (contMDiff_fst.mul (E₁.contMDiff_sign.comp contMDiff_snd)))).sub
      ((E.isCompactSide.contMDiff.comp contMDiff_snd).mul (hi.comp contMDiff_snd))
  · funext x; simp [hcs]
  · funext x; simp [Piece.cutSign, hh]
  · have h := hsurj ε hε.1 hε.2 t ht x (hE ε ▸ hx) hs
    rwa [hE ε]

end IsSurfaceExterior

end Canon.Sutured

end
