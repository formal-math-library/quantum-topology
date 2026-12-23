/-
Smooth families of solutions on a half disc, moved along the edge.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.FixedPoint
import Canon.Lemmas.Analysis.HolomorphicDisc.Quasilinear
import Canon.Lemmas.Analysis.HolomorphicDisc.Slide

/-!
# Smooth families of solutions, moved along the edge

Let `ζ x` be solutions of quasilinear Cauchy-Riemann equations on a half disc, which depend smoothly
on a parameter `x` as maps with differential in `L⁴`.  The solutions, moved by a slide along the
edge, solve moved equations; so they depend smoothly on `x` and on the time of the slide.

## Main definitions

* `HolomorphicDisc.IsSolutionFamily`: smooth families of solutions.

## Main result

* `HolomorphicDisc.IsSolutionFamily.exists_slide_family`: the moved solutions.
-/

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

universe u

variable {X W : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

variable (W) in
/-- The jets that enter the equation, for a linear change of coordinates. -/
def changeJet : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] W) × ℝ × W →L[ℝ] (ℂ →L[ℝ] W) × ℝ :=
  compL ℝ _ _ _ (.inl ℝ (ℂ →L[ℝ] W) ℝ) ∘L
    (compL ℝ ((ℂ →L[ℝ] W) × ℝ × W) (ℂ →L[ℝ] W) (ℂ →L[ℝ] W)).flip (.fst ℝ _ _) ∘L
      (compL ℝ ℂ ℂ W).flip

/-- The coefficients of the equation of the change of a solution under a slide. -/
def slideCoefficient (θ χ : ℂ → ℝ) (c : X × ℂ × W → (ℂ →L[ℝ] W) × ℝ →L[ℝ] W)
    (q : (X × ℝ) × ℂ × W) : (ℂ →L[ℝ] W) × ℝ × W →L[ℝ] W :=
  χ q.2.1 • (c (q.1.1, slide θ q.1.2 q.2.1, q.2.2) ∘L
      (changeJet W (Ring.inverse (slideDeriv θ q.1.2 q.2.1)) +
        .inr ℝ (ℂ →L[ℝ] W) ℝ ∘L .fst ℝ ℝ W ∘L .snd ℝ _ _) -
    .snd ℝ ℝ W ∘L .snd ℝ (ℂ →L[ℝ] W) (ℝ × W))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem slideCoefficient_apply (θ χ : ℂ → ℝ) (c : X × ℂ × W → (ℂ →L[ℝ] W) × ℝ →L[ℝ] W) (x : X)
    (τ : ℝ) (t : ℂ) (w : W) (a : ℂ →L[ℝ] W) (r : ℝ) (f : W) :
    slideCoefficient θ χ c ((x, τ), t, w) (a, r, f) =
      χ t • (c (x, slide θ τ t, w) (a ∘L Ring.inverse (slideDeriv θ τ t), r) - f) := by
  have h : (a ∘L Ring.inverse (slideDeriv θ τ t), (0 : ℝ)) + (0, r) =
      (a ∘L Ring.inverse (slideDeriv θ τ t), r) := by simp
  rw [← h]
  rfl

theorem isUnit_slideDeriv {θ : ℂ → ℝ} {τ : ℝ} {t : ℂ}
    (h : ‖slideDeriv θ τ t - .id ℝ ℂ‖ ≤ 1 / 2) : IsUnit (slideDeriv θ τ t) := by
  have h1 : ‖ContinuousLinearMap.id ℝ ℂ - slideDeriv θ τ t‖ < 1 := by
    rw [norm_sub_rev]
    linarith
  have h2 := isUnit_one_sub_of_norm_lt_one h1
  rwa [← one_def, sub_sub_cancel] at h2

variable {θ χ : ℂ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hχ : ContDiff ℝ ∞ χ)
  {c : X × ℂ × W → (ℂ →L[ℝ] W) × ℝ →L[ℝ] W} {ρ δ : ℝ}
  (hc : ContDiffOn ℝ ∞ c (ball 0 ρ ×ˢ {t | 0 ≤ t.re} ×ˢ ball 0 ρ))
  (hδ : ∀ τ ∈ ball (0 : ℝ) δ, ∀ t, ‖slideDeriv θ τ t - .id ℝ ℂ‖ ≤ 1 / 2)

set_option maxSynthPendingDepth 3 in
include hθ hχ hc hδ in
theorem contDiffOn_slideCoefficient : ContDiffOn ℝ ∞ (slideCoefficient θ χ c)
    ((ball 0 ρ ×ˢ ball 0 δ) ×ˢ {t | 0 ≤ t.re} ×ˢ ball 0 ρ) := by
  have h1 : ContDiff ℝ ∞ fun q : (X × ℝ) × ℂ × W => slide θ q.1.2 q.2.1 := by
    unfold slide
    fun_prop
  have h2 : ContDiff ℝ ∞ fun q : (X × ℝ) × ℂ × W => slideDeriv θ q.1.2 q.2.1 :=
    contDiff_const.add (((smulRightL ℝ ℂ ℂ).flip I).contDiff.comp ((contDiff_snd.comp
      contDiff_fst).smul ((hθ.fderiv_right (m := ∞) (by simp)).comp (contDiff_fst.comp
        contDiff_snd))))
  have h3 : ContDiffOn ℝ ∞ (fun q : (X × ℝ) × ℂ × W => Ring.inverse (slideDeriv θ q.1.2 q.2.1))
      ((ball 0 ρ ×ˢ ball 0 δ) ×ˢ {t | 0 ≤ t.re} ×ˢ ball 0 ρ) := fun q hq => by
    obtain ⟨v, hv⟩ := isUnit_slideDeriv (hδ q.1.2 hq.1.2 q.2.1)
    have h4 : ContDiffAt ℝ ∞ (Ring.inverse : (ℂ →L[ℝ] ℂ) → ℂ →L[ℝ] ℂ)
        (slideDeriv θ q.1.2 q.2.1) := hv ▸ contDiffAt_ringInverse ℝ v
    exact (ContDiffAt.comp (g := Ring.inverse)
      (f := fun q : (X × ℝ) × ℂ × W => slideDeriv θ q.1.2 q.2.1) q h4
        h2.contDiffAt).contDiffWithinAt
  have h4 : ContDiffOn ℝ ∞ (fun q : (X × ℝ) × ℂ × W => c (q.1.1, slide θ q.1.2 q.2.1, q.2.2))
      ((ball 0 ρ ×ˢ ball 0 δ) ×ˢ {t | 0 ≤ t.re} ×ˢ ball 0 ρ) :=
    hc.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (h1.prodMk (contDiff_snd.comp contDiff_snd))).contDiffOn fun q hq =>
        ⟨hq.1.1, (show 0 ≤ q.2.1.re from hq.2.1).trans_eq (slide_re _ _).symm, hq.2.2⟩
  exact (hχ.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.smul ((h4.clm_comp
    (((changeJet W).contDiff.comp_contDiffOn h3).add contDiffOn_const)).sub contDiffOn_const)

/-- The differential of a map, the function one of the half disc and a function, as one map. -/
def packJet (a : Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)) (f : Lp W 4 (volume : Measure ℂ)) :
    Lp ((ℂ →L[ℝ] W) × ℝ × W) 4 (volume : Measure ℂ) :=
  (inl ℝ (ℂ →L[ℝ] W) (ℝ × W)).compLpL 4 volume a +
    ((inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inr ℝ ℝ W).compLpL 4 volume f +
      (inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inl ℝ ℝ W).compLpL 4 volume
        (indicatorConstLp 4 measurableSet_halfDisc volume_halfDisc_ne_top 1))

theorem coeFn_packJet (a : Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ))
    (f : Lp W 4 (volume : Measure ℂ)) :
    ∀ᵐ t, packJet a f t = (a t, halfDisc.indicator (fun _ => 1) t, f t) := by
  let one : Lp ℝ 4 (volume : Measure ℂ) :=
    indicatorConstLp 4 measurableSet_halfDisc volume_halfDisc_ne_top 1
  filter_upwards [Lp.coeFn_add ((inl ℝ (ℂ →L[ℝ] W) (ℝ × W)).compLpL 4 volume a)
      ((inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inr ℝ ℝ W).compLpL 4 volume f +
        (inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inl ℝ ℝ W).compLpL 4 volume one),
    Lp.coeFn_add ((inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inr ℝ ℝ W).compLpL 4 volume f)
      ((inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inl ℝ ℝ W).compLpL 4 volume one),
    coeFn_compLpL (inl ℝ (ℂ →L[ℝ] W) (ℝ × W)) a,
    coeFn_compLpL (inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inr ℝ ℝ W) f,
    coeFn_compLpL (inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inl ℝ ℝ W) one,
    indicatorConstLp_coeFn (p := 4) (hs := measurableSet_halfDisc)
      (hμs := volume_halfDisc_ne_top) (c := (1 : ℝ))] with t h1 h2 h3 h4 h5 h6
  have h7 : packJet a f t = _ := h1
  rw [h7, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, h6]
  simp

variable [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

/-- The left side of the equation of the change of a solution under a slide. -/
def slideMap (σ : W →L[ℝ] W) (θ χ : ℂ → ℝ) (c : X × ℂ × W → (ℂ →L[ℝ] W) × ℝ →L[ℝ] W)
    (ζ : X → ℂ →ᵇ W) (ξ : X → Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ))
    (y : (X × ℝ) × Lp W 4 (volume : Measure ℂ)) : Lp W 4 (volume : Measure ℂ) :=
  y.2 + cut (quasilinearMap (slideCoefficient θ χ c) ((y.1, ζ y.1.1 + halfPotential σ y.2),
    packJet (ξ y.1.1 + halfFDeriv σ y.2) y.2))

include hθ hχ hc hδ in
/-- The equation is smooth. -/
theorem contDiffAt_slideMap (σ : W →L[ℝ] W) {ζ : X → ℂ →ᵇ W}
    {ξ : X → Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)} {y : (X × ℝ) × Lp W 4 (volume : Measure ℂ)}
    (hy : y.1 ∈ ball 0 ρ ×ˢ ball 0 δ) (hζ : ContDiffAt ℝ ∞ ζ y.1.1) (hξ : ContDiffAt ℝ ∞ ξ y.1.1)
    (hyζ : ‖ζ y.1.1 + halfPotential σ y.2‖ < ρ) :
    ContDiffAt ℝ ∞ (slideMap σ θ χ c ζ ξ) y := by
  have h1 := contDiffAt_quasilinearMap (isOpen_ball.prod isOpen_ball)
    (contDiffOn_slideCoefficient hθ hχ hc hδ)
    (x := ((y.1, ζ y.1.1 + halfPotential σ y.2),
      packJet (ξ y.1.1 + halfFDeriv σ y.2) y.2)) ⟨hy, mem_ball_zero_iff.2 hyζ⟩
  have h2 : ContDiffAt ℝ ∞ (fun y : (X × ℝ) × Lp W 4 (volume : Measure ℂ) =>
      ζ y.1.1 + halfPotential σ y.2) y :=
    (hζ.comp (f := fun y : (X × ℝ) × Lp W 4 (volume : Measure ℂ) => y.1.1) y
      (contDiff_fst.comp contDiff_fst).contDiffAt).add
      ((halfPotential σ).contDiff.comp contDiff_snd).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun y : (X × ℝ) × Lp W 4 (volume : Measure ℂ) =>
      ξ y.1.1 + halfFDeriv σ y.2) y :=
    (hξ.comp (f := fun y : (X × ℝ) × Lp W 4 (volume : Measure ℂ) => y.1.1) y
      (contDiff_fst.comp contDiff_fst).contDiffAt).add
      ((halfFDeriv σ).contDiff.comp contDiff_snd).contDiffAt
  have h4 : ContDiffAt ℝ ∞ (fun y : (X × ℝ) × Lp W 4 (volume : Measure ℂ) =>
      packJet (ξ y.1.1 + halfFDeriv σ y.2) y.2) y :=
    (((inl ℝ (ℂ →L[ℝ] W) (ℝ × W)).compLpL 4 volume).contDiff.contDiffAt.comp y h3).add
      ((((inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inr ℝ ℝ W).compLpL 4 volume).contDiff.comp
        contDiff_snd).contDiffAt.add contDiffAt_const)
  have h5 := ContDiffAt.comp (g := quasilinearMap (slideCoefficient θ χ c))
    (f := fun y : (X × ℝ) × Lp W 4 (volume : Measure ℂ) => ((y.1, ζ y.1.1 + halfPotential σ y.2),
      packJet (ξ y.1.1 + halfFDeriv σ y.2) y.2)) y h1
    ((contDiff_fst.contDiffAt.prodMk h2).prodMk h4)
  exact contDiff_snd.contDiffAt.add ((cut (W := W)).contDiff.contDiffAt.comp y h5)

omit [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] in
include hθ hχ hc hδ in
/-- The coefficients depend on the values of the solution as the given ones do. -/
theorem fderiv_slideCoefficient (hρ : 0 < ρ) (hδ0 : 0 < δ) {t : ℂ} (ht : 0 ≤ t.re) (w : W) :
    fderiv ℝ (fun q : (X × ℝ) × W => slideCoefficient θ χ c (q.1, t, q.2)) 0 (0, w) (0, 1, 0) =
      χ t • fderiv ℝ (fun w => c (0, t, w)) 0 w (0, 1) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : (X × ℝ) × W => slideCoefficient θ χ c (q.1, t, q.2))
      ((ball 0 ρ ×ˢ ball 0 δ) ×ˢ ball 0 ρ) := (contDiffOn_slideCoefficient hθ hχ hc hδ).comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn fun q hq =>
      ⟨hq.1, ht, hq.2⟩
  have h2 : ContDiffOn ℝ ∞ (fun w => c (0, t, w)) (ball 0 ρ) := hc.comp
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn fun q hq =>
      ⟨mem_ball_self hρ, ht, hq⟩
  have h3 := ((h1.contDiffAt (((isOpen_ball.prod isOpen_ball).prod isOpen_ball).mem_nhds (x := 0)
    ⟨⟨mem_ball_self hρ, mem_ball_self hδ0⟩, mem_ball_self hρ⟩)).differentiableAt
      (by simp)).hasFDerivAt
  have h4 := ((h2.contDiffAt (ball_mem_nhds 0 hρ)).differentiableAt (by simp)).hasFDerivAt
  have h5 := HasFDerivAt.comp (g := fun q : (X × ℝ) × W => slideCoefficient θ χ c (q.1, t, q.2))
    (f := inr ℝ (X × ℝ) W) 0 (by rwa [map_zero]) (inr ℝ (X × ℝ) W).hasFDerivAt
  have h6 := (apply ℝ W ((0 : ℂ →L[ℝ] W), (1 : ℝ), (0 : W))).hasFDerivAt.comp 0 h5
  have h7 := ((apply ℝ W ((0 : ℂ →L[ℝ] W), (1 : ℝ))).hasFDerivAt.comp 0 h4).const_smul (χ t)
  refine congrArg (fun L : W →L[ℝ] W => L w) (h6.unique (h7.congr_of_eventuallyEq
    (.of_forall fun w => ?_)))
  refine (slideCoefficient_apply θ χ c 0 0 t w 0 1 0).trans ?_
  simp [slide]

include hθ hχ hc hδ in
/-- The linearised equation. -/
theorem coeFn_fderiv_slideMap {σ : W →L[ℝ] W} (hρ : 0 < ρ) (hδ0 : 0 < δ)
    (hc0 : ∀ t ∈ tsupport χ, 0 ≤ t.re → ∀ a, c (0, t, 0) (a, 0) = dbar a) {ζ : X → ℂ →ᵇ W}
    {ξ : X → Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)} (hζ : ContDiffAt ℝ ∞ ζ 0)
    (hξ : ContDiffAt ℝ ∞ ξ 0) (hζ0 : ζ 0 = 0) (hξ0 : ξ 0 = 0) (f : Lp W 4 (volume : Measure ℂ)) :
    ∀ᵐ t, fderiv ℝ (slideMap σ θ χ c ζ ξ) 0 (0, f) t = f t + halfDisc.indicator
      (fun t => χ t • fderiv ℝ (fun w => c (0, t, w)) 0 (halfPotential σ f t) (0, 1)) t := by
  let E := (ℂ →L[ℝ] W) × ℝ × W
  let G : Lp W 4 (volume : Measure ℂ) →L[ℝ] ((X × ℝ) × (ℂ →ᵇ W)) × Lp E 4 (volume : Measure ℂ) :=
    ((0 : _ →L[ℝ] X × ℝ).prod (halfPotential σ)).prod
      ((inl ℝ (ℂ →L[ℝ] W) (ℝ × W)).compLpL 4 volume ∘L halfFDeriv σ +
        (inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inr ℝ ℝ W).compLpL 4 volume)
  let x₀ : ((X × ℝ) × (ℂ →ᵇ W)) × Lp E 4 (volume : Measure ℂ) := (0, packJet 0 0)
  have h1 (f : Lp W 4 (volume : Measure ℂ)) : slideMap σ θ χ c ζ ξ (0, f) =
      f + cut (quasilinearMap (slideCoefficient θ χ c) (G f + x₀)) := by
    have h2 : G f + x₀ = (((0, 0), ζ 0 + halfPotential σ f), packJet (ξ 0 + halfFDeriv σ f) f) := by
      rw [hζ0, hξ0, zero_add, zero_add]
      refine Prod.ext (Prod.ext (add_zero _) (add_zero _)) ?_
      simp [G, x₀, packJet, add_assoc]
    rw [h2]
    rfl
  have hq := contDiffAt_quasilinearMap (isOpen_ball.prod isOpen_ball)
    (contDiffOn_slideCoefficient hθ hχ hc hδ) (x := x₀)
    ⟨⟨mem_ball_self hρ, mem_ball_self hδ0⟩, mem_ball_self hρ⟩
  have h3 : HasFDerivAt (fun f => slideMap σ θ χ c ζ ξ (0, f)) (.id ℝ _ + cut ∘L
      fderiv ℝ (quasilinearMap (slideCoefficient θ χ c)) x₀ ∘L G) 0 := by
    have h4 : HasFDerivAt (fun f => G f + x₀) G 0 := G.hasFDerivAt.add_const x₀
    have h5 : HasFDerivAt (quasilinearMap (slideCoefficient θ χ c))
        (fderiv ℝ (quasilinearMap (slideCoefficient θ χ c)) x₀) (G 0 + x₀) := by
      rw [map_zero, zero_add]
      exact (hq.differentiableAt (by simp)).hasFDerivAt
    have h5 := HasFDerivAt.comp (g := quasilinearMap (slideCoefficient θ χ c))
      (f := fun f => G f + x₀) 0 h5 h4
    exact ((hasFDerivAt_id 0).add ((cut (W := W)).hasFDerivAt.comp 0 h5)).congr_of_eventuallyEq
      (Eventually.of_forall h1)
  have h4 : HasFDerivAt (fun f => slideMap σ θ χ c ζ ξ (0, f))
      (fderiv ℝ (slideMap σ θ χ c ζ ξ) 0 ∘L inr ℝ (X × ℝ) (Lp W 4 (volume : Measure ℂ))) 0 := by
    refine HasFDerivAt.comp (g := slideMap σ θ χ c ζ ξ) 0 ((contDiffAt_slideMap hθ hχ hc hδ σ
      ⟨mem_ball_self hρ, mem_ball_self hδ0⟩ hζ hξ (by simpa [hζ0])).differentiableAt
        (by simp)).hasFDerivAt (inr ℝ (X × ℝ) (Lp W 4 (volume : Measure ℂ))).hasFDerivAt
  have h5 : fderiv ℝ (slideMap σ θ χ c ζ ξ) 0 (0, f) =
      f + cut (fderiv ℝ (quasilinearMap (slideCoefficient θ χ c)) x₀ (G f)) :=
    congrArg (fun L : Lp W 4 (volume : Measure ℂ) →L[ℝ] Lp W 4 (volume : Measure ℂ) => L f)
      (h4.unique h3)
  have h6 : ∀ᵐ t, (G f).2 t = (halfFDeriv σ f t, 0, f t) := by
    filter_upwards [Lp.coeFn_add ((inl ℝ (ℂ →L[ℝ] W) (ℝ × W)).compLpL 4 volume (halfFDeriv σ f))
      ((inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inr ℝ ℝ W).compLpL 4 volume f),
      coeFn_compLpL (inl ℝ (ℂ →L[ℝ] W) (ℝ × W)) (halfFDeriv σ f),
      coeFn_compLpL (inr ℝ (ℂ →L[ℝ] W) (ℝ × W) ∘L inr ℝ ℝ W) f] with t e1 e2 e3
    have e4 : (G f).2 t = _ := e1
    rw [e4, Pi.add_apply, e2, e3]
    simp
  filter_upwards [Lp.coeFn_add f
      (cut (fderiv ℝ (quasilinearMap (slideCoefficient θ χ c)) x₀ (G f))),
    coeFn_cut (fderiv ℝ (quasilinearMap (slideCoefficient θ χ c)) x₀ (G f)),
    coeFn_fderiv_quasilinearMap (isOpen_ball.prod isOpen_ball)
    (contDiffOn_slideCoefficient hθ hχ hc hδ) (x := x₀)
    ⟨⟨mem_ball_self hρ, mem_ball_self hδ0⟩, mem_ball_self hρ⟩ (G f), h6, dbar_halfFDeriv σ f,
    coeFn_packJet (0 : Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)) 0,
    Lp.coeFn_zero (ℂ →L[ℝ] W) 4 (volume : Measure ℂ), Lp.coeFn_zero W 4 (volume : Measure ℂ)]
    with t e1 e2 e3 e4 e5 e6 e7 e8
  rw [h5, e1, Pi.add_apply, e2]
  congr 1
  by_cases ht : t ∈ halfDisc
  · rw [indicator_of_mem ht, indicator_of_mem ht, e3, e4]
    have e9 : x₀.2 t = (0, 1, 0) := by
      have e10 : x₀.2 t = _ := e6
      rw [e10, indicator_of_mem ht, e7, e8]
      rfl
    have e10 : halfRetract t = t :=
      halfRetract_of_mem ((mem_ball_zero_iff.1 ht.1).le.trans (by norm_num)) ht.2
    rw [e9, e10]
    refine (congrArg₂ (· + ·) ?_ (fderiv_slideCoefficient hθ hχ hc hδ hρ hδ0 ht.2
      (halfPotential σ f t))).trans (zero_add _)
    refine (slideCoefficient_apply θ χ c 0 0 t 0 _ 0 _).trans ?_
    have e11 : slide θ 0 t = t := by simp [slide]
    have e12 : Ring.inverse (slideDeriv θ 0 t) = .id ℝ ℂ := by
      rw [show slideDeriv θ 0 t = 1 by simp [slideDeriv, one_def], Ring.inverse_one, one_def]
    rw [e11, e12, comp_id]
    by_cases h7 : χ t = 0
    · rw [h7, zero_smul]
    · rw [hc0 t (subset_tsupport χ h7) ht.2, e5 ht, sub_self, smul_zero]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht]

include hθ hχ hc hδ in
/-- The change of a solution solves the equation. -/
theorem slideMap_eq_zero {σ : W →L[ℝ] W} {ζ : X → ℂ →ᵇ W}
    {ξ : X → Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)} {K : Set ℂ} (hK1 : K ⊆ ball 0 1)
    (hχK : tsupport χ ⊆ K) (hθχ : EqOn χ 1 (tsupport θ)) {x : X} (hx : x ∈ ball 0 ρ) {τ : ℝ}
    (hτ : τ ∈ ball 0 δ) (hτ1 : AntilipschitzWith 2 (slide θ τ)) (hτK : MapsTo (slide θ τ) K K)
    (h : ∀ᵐ t, t ∈ K → 0 ≤ t.re → c (x, t, ζ x t) (ξ x t, 1) = 0)
    {f : Lp W 4 (volume : Measure ℂ)} (hf : ‖ζ x + halfPotential σ f‖ < ρ)
    (h1 : f =ᵐ[volume] {t ∈ K | 0 ≤ t.re}.indicator fun t => dbar ((pull θ τ (ξ x) - ξ x) t))
    (h2 : ∀ t ∈ K, 0 ≤ t.re → halfPotential σ f t = ζ x (slide θ τ t) - ζ x t)
    (h3 : ∀ᵐ t, t ∈ K → 0 ≤ t.re → halfFDeriv σ f t = (pull θ τ (ξ x) - ξ x) t) :
    slideMap σ θ χ c ζ ξ ((x, τ), f) = 0 := by
  have hs : Continuous (slide θ τ) := by
    unfold slide
    have := hθ.continuous
    fun_prop
  have h4 : ∀ᵐ t, slide θ τ t ∈ K → 0 ≤ (slide θ τ t).re →
      c (x, slide θ τ t, ζ x (slide θ τ t)) (ξ x (slide θ τ t), 1) = 0 :=
    ae_of_ae_map hs.aemeasurable (((Measure.absolutelyContinuous_of_le (map_le_of_antilipschitz
      (μ := volume) hτ1 hs.measurable)).trans Measure.smul_absolutelyContinuous).ae_le h)
  let q := (((x, τ), ζ x + halfPotential σ f), packJet (ξ x + halfFDeriv σ f) f)
  have h5 := coeFn_quasilinearMap (isOpen_ball.prod isOpen_ball)
    (contDiffOn_slideCoefficient hθ hχ hc hδ) (x := q) ⟨⟨hx, hτ⟩, mem_ball_zero_iff.2 hf⟩
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add f (cut (quasilinearMap (slideCoefficient θ χ c) q)),
    coeFn_cut (quasilinearMap (slideCoefficient θ χ c) q), h5,
    coeFn_packJet (ξ x + halfFDeriv σ f) f, Lp.coeFn_add (ξ x) (halfFDeriv σ f), h1, h3, h4,
    Lp.coeFn_zero W 4 (volume : Measure ℂ)] with t e1 e2 e3 e4 e5 e6 e7 e8 e9
  have e10 : slideMap σ θ χ c ζ ξ ((x, τ), f) t = _ := e1
  rw [e10, Pi.add_apply, e2, e9, Pi.zero_apply]
  by_cases ht : t ∈ halfDisc
  · have e11 : halfRetract t = t :=
      halfRetract_of_mem ((mem_ball_zero_iff.1 ht.1).le.trans (by norm_num)) ht.2
    have e12 : q.2 t = (ξ x t + halfFDeriv σ f t, 1, f t) := by
      have e13 : q.2 t = _ := e4
      rw [e13, e5, indicator_of_mem ht]
      rfl
    rw [indicator_of_mem ht, e3, e11, e12]
    refine (congrArg (f t + ·) (slideCoefficient_apply θ χ c x τ t _ _ 1 (f t))).trans ?_
    have h6 (h6 : t ∉ tsupport θ) : f t = 0 := by
      rw [e6]
      refine indicator_apply_eq_zero.2 fun _ => ?_
      rw [Pi.sub_apply, pull_of_notMem τ _ h6, sub_self, map_zero]
    by_cases hχt : χ t = 0
    · rw [h6 fun h7 => one_ne_zero ((hθχ h7).symm.trans hχt), hχt, zero_smul, zero_add]
    have htK := hχK (subset_tsupport χ hχt)
    have h7 := hτK htK
    have h8 : q.1.2 t = ζ x (slide θ τ t) :=
      (congrArg (ζ x t + ·) (h2 t htK ht.2)).trans (add_sub_cancel _ _)
    have h9 : (ξ x t + halfFDeriv σ f t) ∘L Ring.inverse (slideDeriv θ τ t) =
        ξ x (slide θ τ t) := by
      rw [e7 htK ht.2, Pi.sub_apply, add_sub_cancel, pull, comp_assoc, ← mul_def,
        Ring.mul_inverse_cancel _ (isUnit_slideDeriv (hδ τ hτ t)), one_def, comp_id]
    rw [h8, h9, e8 h7 (by rw [slide_re]; exact ht.2), zero_sub, smul_neg]
    by_cases h10 : t ∈ tsupport θ
    · rw [show χ t = 1 from hθχ h10, one_smul, add_neg_cancel]
    · rw [h6 h10, smul_zero, neg_zero, add_zero]
  · rw [indicator_of_notMem ht, e6, indicator_of_notMem fun h => ht ⟨hK1 h.1, h.2⟩, add_zero]

include hθ hχ hc hδ in
/-- The linearised equation has exactly one solution if the cut-off lives in a small disc. -/
theorem bijective_fderiv_slideMap {σ : W →L[ℝ] W} (hρ : 0 < ρ) (hδ0 : 0 < δ)
    (hc0 : ∀ t ∈ tsupport χ, 0 ≤ t.re → ∀ a, c (0, t, 0) (a, 0) = dbar a) {ζ : X → ℂ →ᵇ W}
    {ξ : X → Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)} (hζ : ContDiffAt ℝ ∞ ζ 0)
    (hξ : ContDiffAt ℝ ∞ ξ 0) (hζ0 : ζ 0 = 0) (hξ0 : ξ 0 = 0) {t₀ : ℂ} {d C : ℝ}
    (hχ1 : ∀ t, |χ t| ≤ 1) (hχd : tsupport χ ⊆ closedBall t₀ d)
    (hC : ∀ t ∈ closedBall t₀ d, 0 ≤ t.re → ∀ w,
      ‖fderiv ℝ (fun w => c (0, t, w)) 0 w (0, 1)‖ ≤ C * ‖w‖) (hC0 : 0 ≤ C)
    (hd : C * ‖halfPotential σ‖ * volume.real (closedBall t₀ d) ^ (1 / 4 : ℝ) ≤ 1 / 2) :
    Function.Bijective fun f => fderiv ℝ (slideMap σ θ χ c ζ ξ) 0 (0, f) := by
  let L := fderiv ℝ (slideMap σ θ χ c ζ ξ) 0 ∘L inr ℝ (X × ℝ) (Lp W 4 (volume : Measure ℂ))
  let one : Lp ℝ 4 (volume : Measure ℂ) := indicatorConstLp 4 (s := closedBall t₀ d)
    measurableSet_closedBall measure_closedBall_lt_top.ne 1
  have h1 : ‖one‖ = volume.real (closedBall t₀ d) ^ (1 / 4 : ℝ) := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, ENNReal.toReal_ofNat]
  have h2 : ‖1 - L‖ ≤ 1 / 2 := by
    refine opNorm_le_bound _ (by norm_num) fun f => ?_
    have h3 : ‖(1 - L) f‖ ≤ C * (‖halfPotential σ‖ * ‖f‖) * ‖one‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub f (L f), coeFn_fderiv_slideMap hθ hχ hc hδ (σ := σ) hρ hδ0
        hc0 hζ hξ hζ0 hξ0 f, indicatorConstLp_coeFn (p := 4) (s := closedBall t₀ d)
          (hs := measurableSet_closedBall) (hμs := measure_closedBall_lt_top.ne) (c := (1 : ℝ))]
        with t e1 e2 e3
      have e4 : (1 - L) f t = _ := e1
      have e5 : L f t = _ := e2
      rw [e4, Pi.sub_apply, e5, sub_add_cancel_left, norm_neg, e3]
      by_cases ht : t ∈ halfDisc ∧ χ t ≠ 0
      · have htd := hχd (subset_tsupport χ ht.2)
        rw [indicator_of_mem ht.1, indicator_of_mem htd, norm_one, mul_one, norm_smul,
          ← one_mul (C * _)]
        exact mul_le_mul (hχ1 t) ((hC t htd ht.1.2 _).trans (mul_le_mul_of_nonneg_left
          (((halfPotential σ f).norm_coe_le_norm t).trans ((halfPotential σ).le_opNorm f)) hC0))
            (norm_nonneg _) zero_le_one
      · rw [indicator_apply_eq_zero.2 fun h => by
          rw [not_not.1 fun h' => ht ⟨h, h'⟩, zero_smul], norm_zero]
        positivity
    refine h3.trans ?_
    rw [h1, ← mul_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg f)
  have h3 : IsUnit L := by
    have h4 := isUnit_one_sub_of_norm_lt_one (h2.trans_lt (by norm_num))
    rwa [sub_sub_cancel] at h4
  exact ContinuousLinearMap.isUnit_iff_bijective.1 h3

/-- The maps `ζ x`, with the differentials `ξ x`, are solutions on the half plane, within the set
`K`, of the equations with the coefficients `c (x, ·, ·)`.  They depend smoothly on `x`, and for
`x = 0` the map is zero and the equation begins with the Cauchy-Riemann operator. -/
structure IsSolutionFamily (σ : W →L[ℝ] W) (K : Set ℂ) (ρ : ℝ)
    (c : X × ℂ × W → (ℂ →L[ℝ] W) × ℝ →L[ℝ] W) (ζ : X → ℂ →ᵇ W)
    (ξ : X → Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)) : Prop where
  isOpen : IsOpen K
  subset_ball : K ⊆ ball 0 1
  pos : 0 < ρ
  contDiffOn_coefficient : ContDiffOn ℝ ∞ c (ball 0 ρ ×ˢ {t | 0 ≤ t.re} ×ˢ ball 0 ρ)
  coefficient_zero : ∀ t ∈ K, 0 ≤ t.re → ∀ a, c (0, t, 0) (a, 0) = dbar a
  contDiffOn_map : ContDiffOn ℝ ∞ ζ (ball 0 ρ)
  contDiffOn_deriv : ContDiffOn ℝ ∞ ξ (ball 0 ρ)
  map_zero : ζ 0 = 0
  deriv_zero : ξ 0 = 0
  isEdgeMap : ∀ x ∈ ball 0 ρ, IsEdgeMap σ K (ζ x) (ξ x)
  equation : ∀ x ∈ ball 0 ρ, ∀ᵐ t, t ∈ K → 0 ≤ t.re → c (x, t, ζ x t) (ξ x t, 1) = 0

/-- **Smooth families of solutions, moved along the edge.** -/
theorem IsSolutionFamily.exists_slide_family [CompleteSpace X] {σ : W →L[ℝ] W}
    (hσn : ∀ x, ‖σ x‖ = ‖x‖) (hσ : ∀ x, σ (I • x) = -(I • σ x)) {K : Set ℂ} {ζ : X → ℂ →ᵇ W}
    {ξ : X → Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)} (h : IsSolutionFamily σ K ρ c ζ ξ) {t₀ : ℂ}
    (ht₀ : t₀ ∈ K) : ∃ r > 0, ∃ F : X × ℝ → ℂ →ᵇ W, ContDiffOn ℝ ∞ F (ball 0 r) ∧
      ∀ y ∈ ball 0 r, ∀ t ∈ ball t₀ r, 0 ≤ t.re → F y t = ζ y.1 (t + (y.2 : ℂ) * I) := by
  obtain ⟨hK, hK1, hρ, hc, hc0, hζ, hξ, hζ0, hξ0, hE, hc1⟩ := h
  obtain ⟨d, C, hd, hC0, hdK, hC, hdC⟩ : ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ closedBall t₀ d ⊆ K ∧
      (∀ t ∈ closedBall t₀ d, 0 ≤ t.re → ∀ w,
        ‖fderiv ℝ (fun w => c (0, t, w)) 0 w (0, 1)‖ ≤ C * ‖w‖) ∧
        C * ‖halfPotential σ‖ * volume.real (closedBall t₀ d) ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
    let c' (q : ℂ × W) : (ℂ →L[ℝ] W) × ℝ →L[ℝ] W := c (0, square q.1, q.2)
    have hc' : ContDiffOn ℝ ∞ c' (univ ×ˢ ball 0 ρ) := hc.comp (contDiff_const.prodMk
      ((contDiff_square.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn fun q hq =>
        ⟨mem_ball_self hρ, square_re_nonneg _, hq.2⟩
    have hc'' (t : ℂ) : ContDiffAt ℝ ∞ c' (t, 0) := hc'.contDiffAt
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ t, mem_ball_self hρ⟩)
    let E (t : ℂ) : W →L[ℝ] W := apply ℝ W ((0 : ℂ →L[ℝ] W), (1 : ℝ)) ∘L fderiv ℝ c' (root t, 0) ∘L
      inr ℝ ℂ W
    have hE {t : ℂ} (ht : 0 ≤ t.re) (w : W) :
        fderiv ℝ (fun w => c (0, t, w)) 0 w (0, 1) = E t w := by
      have h1 := HasFDerivAt.comp (f := fun w : W => (root t, w)) 0
        ((hc'' (root t)).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right _ _)
      have h2 : (fun w => c (0, t, w)) = c' ∘ fun w : W => (root t, w) := by
        funext w
        simp only [Function.comp_apply, c', square_root ht]
      rw [h2, h1.fderiv]
      rfl
    have h1 : ContinuousAt E t₀ := by
      have h3 : ContinuousAt (fun t : ℂ => fderiv ℝ c' (root t, 0)) t₀ :=
        ContinuousAt.comp (f := fun t : ℂ => (root t, (0 : W)))
          ((hc'' (root t₀)).fderiv_right (m := 0) (by simp)).continuousAt
            (continuous_root.prodMk continuous_const).continuousAt
      exact continuousAt_const.clm_comp (h3.clm_comp continuousAt_const)
    have h2 : Tendsto (fun d => (‖E t₀‖ + 1) * ‖halfPotential σ‖ *
        volume.real (closedBall t₀ d) ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun d : ℝ => (‖E t₀‖ + 1) * ‖halfPotential σ‖ *
          (max d 0 ^ 2 * Real.pi) ^ (1 / 4 : ℝ) := continuous_const.mul
        (((((continuous_id.max continuous_const).pow 2).mul continuous_const)).rpow_const
          fun _ => Or.inr (by norm_num))
      refine ((h3.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).congr fun d => ?_
      rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal']
      rfl
    obtain ⟨d₀, hd₀, h3⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (hK.mem_nhds ht₀)
      (h1.norm.eventually (ge_mem_nhds (lt_add_one ‖E t₀‖))))
    obtain ⟨d, h4, h5⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsGT hd₀)
      (h2.eventually (ge_mem_nhds one_half_pos)))
    have h6 := closedBall_subset_closedBall (x := t₀) h4.2.le
    exact ⟨d, _, h4.1, by positivity, fun t ht => (h3 (h6 ht)).1, fun t ht htre w =>
      hE htre w ▸ (E t).le_of_opNorm_le (h3 (h6 ht)).2 w, h5⟩
  let θ : ContDiffBump t₀ := ⟨d / 4, d / 2, by positivity, by linarith⟩
  let χ : ContDiffBump t₀ := ⟨d / 2, d, by positivity, by linarith⟩
  have hθ : ContDiff ℝ ∞ θ := θ.contDiff
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχK : tsupport χ ⊆ K := χ.tsupport_eq.trans_subset hdK
  have hθχ : EqOn χ 1 (tsupport θ) := fun t ht => χ.one_of_mem_closedBall (θ.tsupport_eq.subset ht)
  have hθK : tsupport θ ⊆ K := θ.tsupport_eq.trans_subset
    ((closedBall_subset_closedBall (by simp only [θ]; linarith)).trans hdK)
  obtain ⟨δ, hδ0, hδ'⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_slide hθ θ.hasCompactSupport hK hθK)
  have hδ : ∀ τ ∈ ball (0 : ℝ) δ, ∀ t, ‖slideDeriv θ τ t - .id ℝ ℂ‖ ≤ 1 / 2 := fun τ hτ =>
    (hδ' τ hτ).2.1
  have hζc := (hζ.contDiffAt (ball_mem_nhds 0 hρ)).continuousAt
  have hξc := (hξ.contDiffAt (ball_mem_nhds 0 hρ)).continuousAt
  set B : ℝ := 5 * ‖(dbar : (ℂ →L[ℝ] W) →L[ℝ] W)‖
  have hex : ∀ᶠ x in 𝓝 (0 : X), ∀ τ ∈ ball (0 : ℝ) δ, ∃ f : Lp W 4 (volume : Measure ℂ),
      ‖f‖ ≤ B * ‖ξ x‖ ∧ slideMap σ θ χ c ζ ξ ((x, τ), f) = 0 ∧
        ∀ t ∈ K, 0 ≤ t.re → halfPotential σ f t = ζ x (slide θ τ t) - ζ x t := by
    have h1 : Tendsto (fun x => ‖ζ x‖ + ‖halfPotential σ‖ * (B * ‖ξ x‖)) (𝓝 0) (𝓝 0) := by
      have h2 : Tendsto (fun x => ‖ζ x‖ + ‖halfPotential σ‖ * (B * ‖ξ x‖)) (𝓝 0)
          (𝓝 (‖ζ 0‖ + ‖halfPotential σ‖ * (B * ‖ξ 0‖))) :=
        hζc.norm.add ((hξc.norm.const_mul B).const_mul _)
      simpa [hζ0, hξ0] using h2
    filter_upwards [ball_mem_nhds 0 hρ, h1.eventually (gt_mem_nhds hρ)] with x hx hx1 τ hτ
    obtain ⟨f, h3, h4, h5, h6⟩ := IsEdgeMap.exists_potential hθ θ.hasCompactSupport hσn hσ hK1 hθK
      hK (hδ' τ hτ).1 (hδ τ hτ) (hδ' τ hτ).2.2 (hE x hx)
    refine ⟨f, h3, slideMap_eq_zero hθ hχ hc hδ hK1 hχK hθχ hx hτ (hδ' τ hτ).1
      (hδ' τ hτ).2.2 (hc1 x hx) ?_ h4 h5 h6, h5⟩
    refine ((norm_add_le _ _).trans (add_le_add_right ?_ _)).trans_lt hx1
    exact ((halfPotential σ).le_opNorm f).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  have h1 : ∀ᶠ y : (X × ℝ) × Lp W 4 (volume : Measure ℂ) in 𝓝 0,
      y.1 ∈ ball 0 ρ ×ˢ ball 0 δ ∧ ‖ζ y.1.1 + halfPotential σ y.2‖ < ρ := by
    have h2 : ContinuousAt (fun y : (X × ℝ) × Lp W 4 (volume : Measure ℂ) =>
        ζ y.1.1 + halfPotential σ y.2) 0 :=
      (ContinuousAt.comp (g := ζ) (f := fun y : (X × ℝ) × Lp W 4 (volume : Measure ℂ) => y.1.1) hζc
        (continuous_fst.comp continuous_fst).continuousAt).add
        ((halfPotential σ).continuous.comp continuous_snd).continuousAt
    refine (continuous_fst.continuousAt.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self hρ, mem_ball_self hδ0⟩)).and (h2.norm.eventually (gt_mem_nhds ?_))
    simpa [hζ0] using hρ
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h2 : ContDiffOn ℝ ∞ (slideMap σ θ χ c ζ ξ) (ball 0 r₁) := fun y hy =>
    (contDiffAt_slideMap hθ hχ hc hδ σ (h1 y hy).1
      (hζ.contDiffAt (isOpen_ball.mem_nhds (h1 y hy).1.1))
      (hξ.contDiffAt (isOpen_ball.mem_nhds (h1 y hy).1.1)) (h1 y hy).2).contDiffWithinAt
  have h3 : slideMap σ θ χ c ζ ξ 0 = 0 := by
    obtain ⟨f, h3, h4, -⟩ := hex.self_of_nhds 0 (mem_ball_self hδ0)
    rw [hξ0, norm_zero, mul_zero, norm_le_zero_iff] at h3
    rwa [h3] at h4
  have h4 := bijective_fderiv_slideMap hθ hχ hc hδ (σ := σ) hρ hδ0
    (fun t ht => hc0 t (hχK ht)) (hζ.contDiffAt (ball_mem_nhds 0 hρ))
    (hξ.contDiffAt (ball_mem_nhds 0 hρ)) hζ0 hξ0
    (fun t => (abs_of_nonneg χ.nonneg).trans_le χ.le_one) χ.tsupport_eq.subset hC hC0 hdC
  obtain ⟨ε, hε, φ, hφ, -, -, hφu⟩ := exists_smooth_solution hr₁ h2 h3 h4
  have h5 : ∀ᶠ x in 𝓝 (0 : X), B * ‖ξ x‖ < ε := by
    have h5 : Tendsto (fun x => B * ‖ξ x‖) (𝓝 0) (𝓝 (B * ‖ξ 0‖)) := hξc.norm.const_mul B
    refine h5.eventually (gt_mem_nhds ?_)
    rwa [hξ0, norm_zero, mul_zero]
  obtain ⟨r, hr, h6⟩ := Metric.eventually_nhds_iff_ball.1 (hex.and h5)
  have hmem {y : X × ℝ} (hy : y ∈ ball 0 (min (min (min ε ρ) (min r δ)) (d / 4))) :
      ‖y‖ < ε ∧ y.1 ∈ ball 0 ρ ∧ y.1 ∈ ball 0 r ∧ y.2 ∈ ball 0 δ := by
    simp only [mem_ball_zero_iff, lt_min_iff] at hy ⊢
    exact ⟨hy.1.1.1, (norm_fst_le y).trans_lt hy.1.1.2, (norm_fst_le y).trans_lt hy.1.2.1,
      (norm_snd_le y).trans_lt hy.1.2.2⟩
  refine ⟨min (min (min ε ρ) (min r δ)) (d / 4), by positivity, fun y =>
    ζ y.1 + halfPotential σ (φ y), ?_, fun y hy t ht htre => ?_⟩
  · refine (hζ.comp contDiffOn_fst fun y hy => (hmem hy).2.1).add
      ((halfPotential σ).contDiff.comp_contDiffOn (hφ.mono fun y hy =>
        mem_ball_zero_iff.2 (hmem hy).1))
  · obtain ⟨h7, h8, h9, h10⟩ := hmem hy
    obtain ⟨f, h11, h12, h13⟩ := (h6 y.1 h9).1 y.2 h10
    have h14 : t ∈ closedBall t₀ (d / 4) :=
      ball_subset_closedBall (ball_subset_ball (min_le_right _ _) ht)
    have h15 : slide θ y.2 t = t + (y.2 : ℂ) * I := by
      rw [slide, θ.one_of_mem_closedBall h14, mul_one, real_smul]
    beta_reduce
    rw [← h15, hφu y f h7 (h11.trans_lt (h6 y.1 h9).2) h12, BoundedContinuousFunction.add_apply,
      h13 t (hdK (closedBall_subset_closedBall (by linarith) h14)) htre, add_sub_cancel]

end HolomorphicDisc
