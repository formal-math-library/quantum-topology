/-
Forms on the blown-up two-point space along families of nearby pairs.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth

/-!
# Lifts to nearby pairs

A family of nearby pairs pulls a form on the blown-up two-point space back to its parameters.  The
result depends only on the family of pairs of points underneath, scale zero included.

## Main definitions

* `BVBFV.IsNearbyExtension P x₀ η F`: the extension of `η` in the coordinates of nearby pairs.
* `BVBFV.nearbyPull F C`: its pull-back by a family `C`.

## Main results

* `BVBFV.nearbyPull_eq_of_pos`: at positive scales it is the pull-back by the pairs of points.
* `BVBFV.nearbyPull_unique`: **independence of the lift**, at scale zero.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n q : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The extension of the form `η` to vanishing scales in nearby coordinates at `x₀`. -/
def IsNearbyExtension (P : PolarisedManifold n) (x₀ : P.M) (η : P.PairForm q)
    (F : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ContDiffOn ℝ ∞ F (nearbyPairDomain P x₀) ∧
    ∀ c ∈ nearbyPairDomain P x₀, 0 < c.2.1 → 0 < c.2.2.2.1 →
      F c = (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
        (nearbyPairMap c)).compContinuousLinearMap (fderiv ℝ nearbyPairMap c)

/-- The pull-back of an extension by a family of nearby pairs. -/
def nearbyPull (F : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ) (C : X → NearbyPair n)
    (x : X) : X [⋀^Fin q]→L[ℝ] ℝ :=
  (F (C x)).compContinuousLinearMap (fderiv ℝ C x)

variable {P : PolarisedManifold n} {x₀ : P.M} {η : P.PairForm q}
  {F : NearbyPair n → NearbyPair n [⋀^Fin q]→L[ℝ] ℝ}

/-- The pull-back is natural. -/
theorem nearbyPull_comp (C : X → NearbyPair n) (g : Y → X) {y : Y}
    (hC : DifferentiableAt ℝ C (g y)) (hg : DifferentiableAt ℝ g y) :
    nearbyPull F (C ∘ g) y = (nearbyPull F C (g y)).compContinuousLinearMap (fderiv ℝ g y) := by
  rw [nearbyPull, nearbyPull, fderiv_comp y hC hg]
  rfl

/-- At positive scales the pull-back is the one by the pairs of points. -/
theorem nearbyPull_eq_of_pos (hF : IsNearbyExtension P x₀ η F) {C : X → NearbyPair n} {x : X}
    (hC : DifferentiableAt ℝ C x) (hx : C x ∈ nearbyPairDomain P x₀) (ht : 0 < (C x).2.1)
    (hr : 0 < (C x).2.2.2.1) :
    nearbyPull F C x = (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) η
      (nearbyPairMap (C x))).compContinuousLinearMap (fderiv ℝ (nearbyPairMap ∘ C) x) := by
  rw [nearbyPull, hF.2 _ hx ht hr,
    fderiv_comp x ((contDiff_nearbyPairMap (n := n)).differentiable (by simp) _) hC]
  rfl

/-- The pull-back is continuous where the family stays in the domain. -/
theorem continuousWithinAt_nearbyPull (hF : IsNearbyExtension P x₀ η F) {C : X → NearbyPair n}
    {s : Set X} {x : X} (hC : ContDiffAt ℝ 1 C x) (hs : MapsTo C s (nearbyPairDomain P x₀))
    (hx : C x ∈ nearbyPairDomain P x₀) : ContinuousWithinAt (nearbyPull F C) s x := by
  have h1 : ContinuousWithinAt (F ∘ C) s x :=
    (hF.1.continuousOn (C x) hx).comp hC.continuousAt.continuousWithinAt hs
  have h2 : ContinuousWithinAt (fderiv ℝ C) s x :=
    (hC.continuousAt_fderiv one_ne_zero).continuousWithinAt
  exact Manifold.contDiff_alternating_compContinuousLinearMap.continuous.continuousAt.comp_continuousWithinAt
    (h1.prodMk h2)

/-- **Independence of the lift.** Two families of nearby pairs with the same pairs of points at
positive scales give the same pull-back at scale zero. -/
theorem nearbyPull_unique (hF : IsNearbyExtension P x₀ η F) {C C' : ℝ × X → NearbyPair n}
    {x : X} (hC : ContDiffAt ℝ 1 C (0, x)) (hC' : ContDiffAt ℝ 1 C' (0, x))
    (hx : C (0, x) ∈ nearbyPairDomain P x₀) (hx' : C' (0, x) ∈ nearbyPairDomain P x₀)
    (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (C (t, x) ∈ nearbyPairDomain P x₀ ∧ 0 < (C (t, x)).2.1 ∧ 0 < (C (t, x)).2.2.2.1) ∧
      C' (t, x) ∈ nearbyPairDomain P x₀ ∧ 0 < (C' (t, x)).2.1 ∧ 0 < (C' (t, x)).2.2.2.1)
    (heq : ∀ᶠ y in 𝓝 ((0 : ℝ), x), 0 < y.1 → nearbyPairMap (C y) = nearbyPairMap (C' y)) :
    nearbyPull F C (0, x) = nearbyPull F C' (0, x) := by
  have hl : Tendsto (fun t : ℝ => (t, x)) (𝓝[>] 0) (𝓝 ((0 : ℝ), x)) :=
    ((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
  have hlim : ∀ {D : ℝ × X → NearbyPair n}, ContDiffAt ℝ 1 D (0, x) →
      D (0, x) ∈ nearbyPairDomain P x₀ →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), D (t, x) ∈ nearbyPairDomain P x₀) →
      Tendsto (fun t : ℝ => nearbyPull F D (t, x)) (𝓝[>] 0) (𝓝 (nearbyPull F D (0, x))) :=
    fun {D} hD hD0 hDt => (continuousWithinAt_nearbyPull hF
      (s := D ⁻¹' nearbyPairDomain P x₀) hD (fun _ h => h) hD0).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hl, hDt⟩)
  refine tendsto_nhds_unique (hlim hC hx (hpos.mono fun t h => h.1.1))
    ((hlim hC' hx' (hpos.mono fun t h => h.2.1)).congr' ?_)
  have hd : ∀ {D : ℝ × X → NearbyPair n}, ContDiffAt ℝ 1 D (0, x) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ D (t, x) := fun hD =>
    hl.eventually ((hD.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero)
  filter_upwards [hd hC, hd hC', hpos, hl.eventually heq.eventually_nhds, self_mem_nhdsWithin]
    with t h1 h2 h3 h4 (ht : 0 < t)
  have h5 : nearbyPairMap ∘ C =ᶠ[𝓝 (t, x)] nearbyPairMap ∘ C' := by
    filter_upwards [h4, continuous_fst.tendsto (t, x) |>.eventually (eventually_gt_nhds ht)]
      with y hy hy' using hy hy'
  rw [nearbyPull_eq_of_pos hF h1 h3.1.1 h3.1.2.1 h3.1.2.2,
    nearbyPull_eq_of_pos hF h2 h3.2.1 h3.2.2.1 h3.2.2.2, h5.fderiv_eq,
    show nearbyPairMap (C (t, x)) = nearbyPairMap (C' (t, x)) from h5.self_of_nhds]

end BVBFV
