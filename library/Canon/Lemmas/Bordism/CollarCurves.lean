/-
The collar curves of an embedded Morse surface near its boundary circle.
-/
import Canon.Lemmas.Bordism.MorseSurface
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.Transport

/-!
# The collar curves of an embedded Morse surface

Let the two-dimensional bordism `W`, with the circle as its outgoing end, be embedded in
`ℝ³ × ℝ` by a map `Φ` and a normalised Morse function `f`.  The circles of the out-collar near
the boundary are level curves of `f`; their images under `Φ` are knots, and they are all
isotopic to the image of the boundary circle.

## Main results

* `BordismB.IsMorseEmbedding.deriv_outCollar_ne_zero`,
  `BordismB.IsMorseEmbedding.outCollar_injective`: the collar curves are immersed and injective.
* `BordismB.IsMorseEmbedding.exists_isotopic_outCollar`: the collar curves near the boundary
  circle are isotopic to the boundary knot.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M : ClosedOrientedManifold 1}

/-- A smooth map on a bordism whose outgoing end is the circle, read along the circles of the
out-collar at the levels `ρ u ≥ 0`, is smooth in the level parameter and the angle. -/
theorem contMDiff_comp_outCollar_exp {W : BordismB M circle}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ u, 0 ≤ ρ u) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      fun p : ℝ × ℝ => Φ (W.outCollar (Manifold.halfLineMk (ρ p.1), Circle.exp p.2)) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞
      fun p : ℝ × ℝ => Manifold.halfLineMk (ρ p.1) :=
    Manifold.contMDiff_halfLineMk_comp (hρ.contMDiff.comp contMDiff_fst) fun p => h0 p.1
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ fun p : ℝ × ℝ => Circle.exp p.2 :=
    contMDiff_circleExp.comp contMDiff_snd
  exact hΦ.comp (W.isLocalDiffeomorph_outCollar.contMDiff.comp (h1.prodMk h2))

/-- The circle of the out-collar at a level where the Morse function is the collar coordinate is
mapped by an embedding of the bordism in `ℝ³ × ℝ` to a curve with nowhere vanishing velocity. -/
theorem IsMorseEmbedding.deriv_outCollar_ne_zero {W : BordismB M circle} {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : W.IsMorseEmbedding f Φ) {ε σ : ℝ}
    (hfε : ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < ε →
      f (W.outCollar p) = 1 - p.1.1 0) (hσ0 : 0 ≤ σ) (hσ : σ < ε) (θ : ℝ) :
    deriv (fun θ' : ℝ => Φ (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ'))) θ ≠ 0 := by
  intro hd
  -- the circle of the collar
  obtain ⟨ι, hι⟩ : ∃ ι : ℝ → EuclideanHalfSpace 1 × Circle,
      ι = fun θ' => (Manifold.halfLineMk σ, Circle.exp θ') := ⟨_, rfl⟩
  have hιsm : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ∞ ι := by
    rw [hι]
    exact contMDiff_const.prodMk contMDiff_circleExp
  have hιd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ι θ := hιsm.mdifferentiableAt (by simp)
  have hιinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ι θ) := by
    have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ) :=
      ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) θ).bijective_mfderiv (by simp)).1
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Prod.snd ∘ ι) θ =
        (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡 1) Prod.snd (ι θ)).comp
          (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 1)) ι θ) :=
      mfderiv_comp θ mdifferentiableAt_snd hιd
    have h3 : (Prod.snd ∘ ι : ℝ → Circle) = Circle.exp := by rw [hι]; rfl
    rw [h3] at h2
    rw [h2] at h1
    exact Function.Injective.of_comp h1
  -- the collar and the embedding
  have hcd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar (ι θ) :=
    W.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiableAt (by simp)
  have hcinj : Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar (ι θ)) :=
    ((W.isLocalDiffeomorph_outCollar (ι θ)).bijective_mfderiv (by simp)).1
  have hGsm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞ fun x => (Φ x, f x) :=
    h.contMDiff.prodMk_space h.isMorseOn.contMDiff
  have hGd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (fun x => (Φ x, f x))
      (W.outCollar (ι θ)) := hGsm.mdifferentiableAt (by simp)
  have hcιd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (W.outCollar ∘ ι) θ := hcd.comp θ hιd
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
      ((fun x => (Φ x, f x)) ∘ (W.outCollar ∘ ι)) θ) := by
    rw [mfderiv_comp θ hGd hcιd, mfderiv_comp θ hcd hιd]
    exact (h.injective_mfderiv _).comp (hcinj.comp hιinj)
  -- the composition is the curve, at a constant height
  have hT : ((fun x => (Φ x, f x)) ∘ (W.outCollar ∘ ι)) =
      fun θ' : ℝ => (Φ (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ')), 1 - σ) := by
    funext θ'
    rw [hι]
    have h1 : ((Manifold.halfLineMk σ, Circle.exp θ') : EuclideanHalfSpace 1 × circle.carrier).1.1 0
        = σ := Manifold.halfLineCoord_mk_of_nonneg hσ0
    show (Φ (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ')),
      f (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ'))) = _
    rw [hfε _ (by rw [h1]; exact hσ), h1]
  rw [hT, mfderiv_eq_fderiv] at hinj
  have hcsm : ContDiff ℝ ∞ fun θ' : ℝ => Φ (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ')) :=
    contMDiff_iff_contDiff.1 (h.contMDiff.comp (W.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_circleExp)))
  have hder : HasDerivAt
      (fun θ' : ℝ => (Φ (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ')), 1 - σ))
      ((0 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) θ := by
    have h1 := (hcsm.differentiable (by simp) θ).hasDerivAt
    rw [hd] at h1
    exact h1.prodMk (hasDerivAt_const θ (1 - σ))
  have h0 : fderiv ℝ
      (fun θ' : ℝ => (Φ (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ')), 1 - σ)) θ 1 =
      fderiv ℝ
      (fun θ' : ℝ => (Φ (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ')), 1 - σ)) θ 0 := by
    rw [map_zero, fderiv_apply_one_eq_deriv, hder.deriv]
    rfl
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (hinj h0)

/-- The circle of the out-collar at a level where the Morse function is the collar coordinate is
mapped injectively, up to the period, by an embedding of the bordism in `ℝ³ × ℝ`. -/
theorem IsMorseEmbedding.outCollar_injective {W : BordismB M circle} {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : W.IsMorseEmbedding f Φ) {σ θ θ' : ℝ}
    (hθ : Φ (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ)) =
      Φ (W.outCollar (Manifold.halfLineMk σ, Circle.exp θ'))) (hf : f (W.outCollar
        (Manifold.halfLineMk σ, Circle.exp θ)) = f (W.outCollar
        (Manifold.halfLineMk σ, Circle.exp θ'))) :
    ∃ m : ℤ, θ - θ' = m * (2 * Real.pi) := by
  have h1 : W.outCollar (Manifold.halfLineMk σ, Circle.exp θ) =
      W.outCollar (Manifold.halfLineMk σ, Circle.exp θ') :=
    h.injective (Prod.ext hθ hf)
  have h2 : Circle.exp θ = Circle.exp θ' := (Prod.mk.inj (W.injective_outCollar h1)).2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
  exact ⟨m, by linarith⟩

open Knot in
/-- **The collar curves near the boundary circle are isotopic to the boundary knot.**  Let the
bordism `W`, whose outgoing end is the circle, be embedded in `ℝ³ × ℝ` by `Φ` and `f`, and let
the knot `k` be the boundary circle.  For every small `s ≥ 0`, a knot which parametrises the
circle of the out-collar at the level `s` by the angle is isotopic to `k`. -/
theorem IsMorseEmbedding.exists_isotopic_outCollar {W : BordismB M circle} {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : W.IsMorseEmbedding f Φ)
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hk : ∀ θ : ℝ, Φ (W.outCollar (Manifold.halfLineMk 0, Circle.exp θ)) = k 0 θ) :
    ∃ ε > 0, ∀ s ∈ Ico (0 : ℝ) ε,
      ∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ θ, K 0 θ = Φ (W.outCollar (Manifold.halfLineMk s, Circle.exp θ))) → K.IsotopicB k := by
  obtain ⟨ε, hε, hfε⟩ := h.isMorseOn.outCollar
  refine ⟨ε, hε, fun s hs K hK => ?_⟩
  -- the levels of the family: from `s` down to `0`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, τ = fun u => s * ((1 + Real.cos (Real.pi * u)) / 2) := ⟨_, rfl⟩
  have hτsm : ContDiff ℝ ∞ τ := by
    rw [hτ]
    exact contDiff_const.mul ((contDiff_const.add
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const _)
  have hτ0 : ∀ u, 0 ≤ τ u := fun u => by
    rw [hτ]
    exact mul_nonneg hs.1 (by linarith [Real.neg_one_le_cos (Real.pi * u)])
  have hτs : ∀ u, τ u ≤ s := fun u => by
    rw [hτ]
    have h1 := Real.cos_le_one (Real.pi * u)
    nlinarith [hs.1]
  have hτε : ∀ u, τ u < ε := fun u => (hτs u).trans_lt hs.2
  have hτ_zero : τ 0 = s := by
    rw [hτ]
    simp
  have hτ_one : τ 1 = 0 := by
    rw [hτ]
    simp
  -- the height along a collar curve
  have hlevel : ∀ u θ, f (W.outCollar (Manifold.halfLineMk (τ u), Circle.exp θ)) = 1 - τ u :=
    fun u θ => by
      have h1 : ((Manifold.halfLineMk (τ u), Circle.exp θ) :
          EuclideanHalfSpace 1 × circle.carrier).1.1 0 = τ u :=
        Manifold.halfLineCoord_mk_of_nonneg (hτ0 u)
      rw [hfε _ (by rw [h1]; exact hτε u), h1]
  have hjoint := contMDiff_comp_outCollar_exp (W := W) h.contMDiff hτsm hτ0
  have hsm : ∀ u, ContDiff ℝ ∞
      fun θ : ℝ => Φ (W.outCollar (Manifold.halfLineMk (τ u), Circle.exp θ)) := fun u =>
    contMDiff_iff_contDiff.1 (h.contMDiff.comp (W.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_circleExp)))
  refine ⟨fun u => Link.ofContDiff
    (fun _ θ => Φ (W.outCollar (Manifold.halfLineMk (τ u), Circle.exp θ))) (fun _ => hsm u)
    (fun _ θ => by
      show Φ (W.outCollar (Manifold.halfLineMk (τ u), Circle.exp (θ + 2 * Real.pi))) = _
      rw [Circle.periodic_exp θ])
    (fun _ θ => h.deriv_outCollar_ne_zero hfε (hτ0 u) (hτε u) θ)
    (fun i j a b hab => ⟨Subsingleton.elim i j,
      h.outCollar_injective hab (by rw [hlevel, hlevel])⟩), fun i => hjoint, ?_, ?_⟩
  · refine Link.ext fun i θ => ?_
    rw [Subsingleton.elim i 0, hK θ, ← hτ_zero]
    rfl
  · refine Link.ext fun i θ => ?_
    rw [Subsingleton.elim i 0, ← hk θ, ← hτ_one]
    rfl

end BordismB
