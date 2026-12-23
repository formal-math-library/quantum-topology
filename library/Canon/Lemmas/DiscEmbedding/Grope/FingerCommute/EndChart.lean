/-
The end of a dragged chart on another disc, moved and straightened.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.ArcClasses
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Chart
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Column
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.SimplyConnectedFour.Position.FingerStraighten

/-!
# The end of the finger

A chart `g` whose point `(1, 0)` is the point `(0, 1)` of a chart `e₁` at another place of the
discs is changed near that place: in coordinates tilted about a good centre the column flow
carries the plane through the end, and the segment is straightened.  The result is a chart in
which the discs are the two planes of the finger model.  Its axis is homotopic to the segment of
`g`, and ends near the second plane where the tilted chart has positive height.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_endChart`.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff
open SimplyConnectedFour.Finger (plane exists_straightening)

noncomputable section

namespace DiscEmbedding

/-- The change of centre of the plane `v = 0` keeping `(0, 1)`. -/
def tilt (u₀ : ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (p.1 + (1 - p.2.re) • u₀, p.2)

theorem tilt_neg (u₀ : ℂ) (p : ℂ × ℂ) : tilt (-u₀) (tilt u₀ p) = p := by
  simp [tilt]

theorem contDiff_tilt (u₀ : ℂ) : ContDiff ℝ ∞ (tilt u₀) :=
  (contDiff_fst.add (((contDiff_const.sub (Complex.reCLM.contDiff.comp contDiff_snd))).smul
    contDiff_const)).prodMk contDiff_snd

theorem isLocalDiffeomorph_tilt (u₀ : ℂ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (tilt u₀) := fun z =>
  ⟨{ toFun := tilt u₀
     invFun := tilt (-u₀)
     source := univ
     target := univ
     map_source' := fun _ _ => mem_univ _
     map_target' := fun _ _ => mem_univ _
     left_inv' := fun p _ => tilt_neg u₀ p
     right_inv' := fun p _ => by simpa using tilt_neg (-u₀) p
     open_source := isOpen_univ
     open_target := isOpen_univ
     contMDiffOn_toFun := (contDiff_tilt u₀).contMDiff.contMDiffOn
     contMDiffOn_invFun := (contDiff_tilt (-u₀)).contMDiff.contMDiffOn },
    mem_univ z, fun _ _ => rfl⟩

/-- The slab of the model between the two planes. -/
def modelSlab : Set (ℂ × ℂ) := {q | 0 < q.1.re ∧ q.1.re < 1}

/-- The axis of the model. -/
def axisPoint (t : ℝ) : ℂ × ℂ := ((t : ℂ), 0)

theorem contDiff_axisPoint : ContDiff ℝ ∞ axisPoint :=
  Complex.ofRealCLM.contDiff.prodMk contDiff_const

theorem hasDerivAt_axisPoint (t : ℝ) : HasDerivAt axisPoint ((1, 0) : ℂ × ℂ) t :=
  (Complex.ofRealCLM.hasDerivAt.prodMk (hasDerivAt_const t (0 : ℂ))).congr_deriv (by simp)

theorem continuous_axisPoint : Continuous axisPoint := contDiff_axisPoint.continuous

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- An injective local diffeomorphism of `ℂ × ℂ` has a smooth inverse on its range. -/
theorem contMDiffAt_invFunOn_univ {e : ℂ × ℂ → M}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ e) (hinj : Injective e) (z : ℂ × ℂ) :
    ContMDiffAt J 𝓘(ℝ, ℂ × ℂ) ∞ (invFunOn e univ) (e z) :=
  (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ z) (he z)).contMDiffAt

omit [TopologicalSpace M] in
/-- The inverse undoes the map. -/
theorem invFunOn_univ_apply {e : ℂ × ℂ → M} (hinj : Injective e) (z : ℂ × ℂ) :
    invFunOn e univ (e z) = z :=
  hinj.injOn.leftInvOn_invFunOn (mem_univ z)

/-- The change of charts from `g` to `e`, near a point of the overlap. -/
theorem contDiffAt_transition {g e : ℂ × ℂ → M} (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ g)
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ e) (hinj : Injective e) {z : ℂ × ℂ}
    (hz : g z ∈ range e) : ContDiffAt ℝ ∞ (fun w => invFunOn e univ (g w)) z := by
  obtain ⟨q, hq⟩ := hz
  have h1 := contMDiffAt_invFunOn_univ he hinj q
  rw [hq] at h1
  exact contMDiffAt_iff_contDiffAt.1 (h1.comp z (hg.contMDiff z))

namespace PlumbedDiscs

variable [T2Space M] {ι : Type*} {D : PlumbedDiscs J M ι} {W T : Set M}

set_option maxHeartbeats 800000 in
/-- **The straightened end.** -/
theorem exists_endChart {g e₁ : ℂ × ℂ → M} (hg : D.IsChartMissing W T g)
    (hgs : ∀ z, g z ∈ D.support ↔ z.1 = 0) (h₁ : D.IsChartMissing W T e₁)
    (he₁ : ∀ z, e₁ z ∈ D.support ↔ z.2 = 0) (htip : g (1, 0) = e₁ (0, 1))
    (hfar : ∀ z, z ∈ closedBall (0 : ℂ × ℂ) (1 / 2) ∨ z.1 = 0 → g z ∉ range e₁) :
    ∃ (u₀ : ℂ) (e : ℂ × ℂ → M) (ax : ℝ → M), D.IsChartMissing W T e ∧
      (∀ z, e z ∈ D.support ↔ z.1 = 0 ∨ z ∈ plane) ∧ e 0 = g 0 ∧
      e (1, 0) = e₁ (tilt u₀ 0) ∧ ContinuousOn ax (Ioo 0 1) ∧ MapsTo ax (Ioo 0 1) (e '' modelSlab) ∧
      (∀ t ∈ Ioc (0 : ℝ) (1 / 4), ax t = g (axisPoint t)) ∧
      ∀ ρ > (0 : ℝ), ∃ (t₁ : ℝ) (q₁ : ℂ × ℂ), 1 / 4 < t₁ ∧ t₁ < 1 ∧ ‖q₁‖ < ρ ∧ 0 < q₁.2.re ∧
        e₁ (tilt u₀ q₁) = ax t₁ ∧
        ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ∀ (P Q B : ↥(W \ D.support)) (σ : Path P B) (α : Path P Q)
          (k : Path Q B) (σ' : Path r 1) (α' : Path r t₁) (k' : Path q₁ ((0 : ℂ), (1 : ℂ))),
          (∀ s, σ' s ∈ Icc r 1) → (∀ s, α' s ∈ Icc r t₁) → (∀ s, 0 < (k' s).2.re) →
          (∀ s, (σ s : M) = g (axisPoint (σ' s))) → (∀ s, (α s : M) = ax (α' s)) →
          (∀ s, (k s : M) = e₁ (tilt u₀ (k' s))) → σ.Homotopic (α.trans k) := by
  have hgo := hg.isOpenEmbedding
  -- the arc in the coordinates of `e₁`
  have hgS : ∀ t : ℝ, t ≠ 0 → g (axisPoint t) ∈ W \ D.support := fun t ht =>
    ⟨(hg.range_subset (mem_range_self _)).1, fun h => ht (by simpa [axisPoint] using (hgs _).1 h)⟩
  set O₁ : Set ℝ := {t | g (axisPoint t) ∈ range e₁}
  have hO₁ : IsOpen O₁ :=
    h₁.isOpenEmbedding.isOpen_range.preimage (hgo.continuous.comp continuous_axisPoint)
  have h1O : (1 : ℝ) ∈ O₁ := ⟨((0 : ℂ), (1 : ℂ)), by simp [axisPoint, htip]⟩
  have hγ₁ : ContDiffOn ℝ ∞ (fun t => invFunOn e₁ univ (g (axisPoint t))) O₁ := fun t ht =>
    ((contDiffAt_transition hg.isLocalDiffeomorph h₁.isLocalDiffeomorph h₁.injective ht).comp t
      contDiff_axisPoint.contDiffAt).contDiffWithinAt
  set γ₁ : ℝ → ℂ × ℂ := fun t => invFunOn e₁ univ (g (axisPoint t))
  have hγ₁d : HasDerivAt γ₁ (deriv γ₁ 1) 1 :=
    ((hγ₁.contDiffAt (hO₁.mem_nhds h1O)).differentiableAt (by simp)).hasDerivAt
  have hd₁ : deriv γ₁ 1 ≠ 0 := fun h0 => by
    -- the chart `g` gives the parameter back
    set L : ℂ × ℂ → ℝ := fun q => (invFunOn g univ (e₁ q)).1.re
    have h10 : γ₁ 1 = ((0 : ℂ), (1 : ℂ)) := by
      show invFunOn e₁ univ (g (((1 : ℝ) : ℂ), 0)) = _
      rw [Complex.ofReal_one, htip, invFunOn_univ_apply h₁.injective]
    have hL : DifferentiableAt ℝ L (γ₁ 1) := by
      rw [h10]
      exact (Complex.reCLM.differentiableAt.comp _ differentiableAt_fst).comp _
        ((contDiffAt_transition h₁.isLocalDiffeomorph hg.isLocalDiffeomorph hg.injective
          ⟨_, htip⟩).differentiableAt (by simp))
    have h2 : HasDerivAt (L ∘ γ₁) 1 1 := by
      refine (hasDerivAt_id (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hO₁.mem_nhds h1O] with t ht
      obtain ⟨q, hq⟩ := ht
      simp [L, γ₁, ← hq, invFunOn_univ_apply h₁.injective]
      rw [hq, invFunOn_univ_apply hg.injective]
      simp [axisPoint]
    have h3 : HasDerivAt (L ∘ γ₁) (fderiv ℝ L (γ₁ 1) (deriv γ₁ 1)) 1 :=
      hL.hasFDerivAt.comp_hasDerivAt 1 hγ₁d
    rw [h0, map_zero] at h3
    exact one_ne_zero (h2.unique h3)
  obtain ⟨u₀, -, hu₀, hside⟩ := exists_centre hO₁ hγ₁ hd₁ one_pos
  -- the tilted chart
  set e' : ℂ × ℂ → M := e₁ ∘ tilt u₀ with he'def
  have he' : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ e' := fun z =>
    IsLocalDiffeomorphAt.comp J M (isLocalDiffeomorph_tilt u₀ z) (h₁.isLocalDiffeomorph _)
  have hinj : Injective e' := h₁.injective.comp (LeftInverse.injective (tilt_neg u₀))
  have hrange : range e' = range e₁ := Surjective.range_comp
    (fun p => ⟨tilt (-u₀) p, by simpa using tilt_neg (-u₀) p⟩) _
  have he's : ∀ z, e' z ∈ D.support ↔ z.2 = 0 := fun z => he₁ _
  have htip' : e' ((0 : ℂ), (1 : ℂ)) = g (1, 0) := by simp [he'def, tilt, htip]
  have hinv : ∀ z, invFunOn e' univ (e' z) = z := invFunOn_univ_apply hinj
  set h : ℂ × ℂ → ℂ × ℂ := fun w => invFunOn e' univ (g w)
  have hh : ∀ w, g w ∈ range e' → e' (h w) = g w := fun w hw => by
    obtain ⟨q, hq⟩ := hw
    simp only [h, ← hq, hinv]
  have h10g : g (1, 0) ∈ range e' := ⟨_, htip'⟩
  have hh10 : h (1, 0) = ((0 : ℂ), (1 : ℂ)) := by simp [h, ← htip', hinv]
  have hhd : ContDiffAt ℝ ∞ h (1, 0) :=
    contDiffAt_transition hg.isLocalDiffeomorph he' hinj h10g
  set γ : ℝ → ℂ × ℂ := fun t => h (axisPoint t)
  have hγ1 : γ 1 = ((0 : ℂ), (1 : ℂ)) := by simp [γ, axisPoint, hh10]
  have hγeq : ∀ t ∈ O₁, γ t = tilt (-u₀) (γ₁ t) := fun t ht => by
    obtain ⟨q, hq⟩ := ht
    have hq' : e' (tilt (-u₀) q) = g (axisPoint t) := by
      rw [← hq]
      exact congrArg e₁ (by simpa using tilt_neg (-u₀) q)
    show invFunOn e' univ (g (axisPoint t)) = tilt (-u₀) (invFunOn e₁ univ (g (axisPoint t)))
    rw [← hq', hinv, hq', ← hq, invFunOn_univ_apply h₁.injective]
  set d : ℂ × ℂ := ((deriv γ₁ 1).1 + (deriv γ₁ 1).2.re • u₀, (deriv γ₁ 1).2)
  have hγd : HasDerivAt γ d 1 := by
    set d₁ := deriv γ₁ 1
    let Λ : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ +
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight u₀).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)
    have h2 : HasDerivAt (fun t => Λ (γ₁ t) + (-u₀, 0)) d 1 :=
      ((Λ.hasFDerivAt.comp_hasDerivAt 1 hγ₁d).congr_deriv (by simp [Λ, d, d₁])).add_const _
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hO₁.mem_nhds h1O] with t ht
    rw [hγeq t ht]
    simp [Λ, tilt, Prod.ext_iff]
    ring
  -- the column
  set Γ : Set (ℂ × ℂ) := e' ⁻¹' ((fun t => g (axisPoint t)) '' Icc (1 / 2) 1) with hΓdef
  have hΓc : IsClosed Γ := ((isCompact_Icc.image
    (hgo.continuous.comp continuous_axisPoint)).isClosed).preimage he'.contMDiff.continuous
  have hΓpt : ∀ q ∈ Γ, ∃ t ∈ Icc (1 / 2 : ℝ) 1, t ∈ O₁ ∧ q = γ t := fun q hq => by
    obtain ⟨t, ht, he⟩ := hq
    replace he : g (axisPoint t) = e' q := he
    have htO : g (axisPoint t) ∈ range e₁ := by
      rw [← hrange, he]
      exact mem_range_self q
    refine ⟨t, ht, htO, ?_⟩
    show q = invFunOn e' univ (g (axisPoint t))
    rw [he, hinv]
  have hΓne : ∀ q ∈ Γ, q ≠ ((0 : ℂ), (1 : ℂ)) → ∃ t ∈ Ico (1 / 2 : ℝ) 1, t ∈ O₁ ∧ q = γ t := by
    intro q hq hne
    obtain ⟨t, ht, htO, rfl⟩ := hΓpt q hq
    exact ⟨t, ⟨ht.1, ht.2.lt_of_ne fun h => hne (h ▸ hγ1)⟩, htO, rfl⟩
  have hplane : ∀ q ∈ Γ, q.2 ≠ 0 := fun q hq h0 => by
    obtain ⟨t, ht, he⟩ := hq
    exact (hgS t (by linarith [ht.1])).2 (by
      rw [show g (axisPoint t) = e' q from he]; exact (he's q).2 h0)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, ((0 : ℂ), (s : ℂ)) ∈ Γ → s = 1 := fun s hs hm => by
    by_contra hne
    obtain ⟨t, -, htO, he⟩ := hΓpt _ hm
    refine hu₀ t htO s ⟨hs.1, hs.2.lt_of_ne hne⟩ ?_
    have := congrArg (tilt u₀) (he.trans (hγeq t htO))
    rw [show tilt u₀ (tilt (-u₀) (γ₁ t)) = γ₁ t by simpa using tilt_neg (-u₀) (γ₁ t)] at this
    simpa [tilt] using this.symm
  obtain ⟨ℓ, hℓd, hℓev⟩ := eventually_above hγd hγ1 hside
  have habove : ∀ᶠ q in 𝓝[Γ] ((0 : ℂ), (1 : ℂ)),
      q ≠ ((0 : ℂ), (1 : ℂ)) → 1 + ℓ (sidewise q) < q.2.re := by
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhdsWithin_iff.1 hℓev
    have hτ : ContinuousAt (fun q => (invFunOn g univ (e' q)).1.re) ((0 : ℂ), (1 : ℂ)) :=
      (Complex.continuous_re.comp continuous_fst).continuousAt.comp
        (contDiffAt_transition he' hg.isLocalDiffeomorph hg.injective
          ⟨_, htip'.symm⟩).continuousAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hτ.preimage_mem_nhds (ball_mem_nhds _ hε)),
      self_mem_nhdsWithin] with q hq hqΓ hne
    obtain ⟨t, ht, htO, rfl⟩ := hΓne q hqΓ hne
    refine hεt ⟨?_, ht.2⟩
    have he : e' (γ t) = g (axisPoint t) := hh _ (hrange.symm ▸ htO)
    have h01 : invFunOn g univ (e' ((0 : ℂ), (1 : ℂ))) = (1, 0) := by
      rw [htip', invFunOn_univ_apply hg.injective]
    simpa [mem_preimage, he, h01, invFunOn_univ_apply hg.injective, axisPoint] using hq
  obtain ⟨C, Θ, hC, -, hΘ, hΘ0, hΘadd, hΘfix, hΘplane, hΘmiss, hΘback⟩ :=
    exists_columnFlow hΓc hplane hseg habove
  have hΘj : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      fun p : ℝ × (ℂ × ℂ) => Θ p.1 p.2 :=
    hΘ.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd)
  have hΘn : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      fun p : ℝ × (ℂ × ℂ) => Θ (-p.1) p.2 :=
    hΘ.comp_contMDiff (contMDiff_fst.neg.prodMk_space contMDiff_snd)
  have hΘinv : ∀ s q, Θ s (Θ (-s) q) = q ∧ Θ (-s) (Θ s q) = q := fun s q => by
    constructor <;> rw [← hΘadd] <;> simp [hΘ0]
  obtain ⟨Ξ, hΞs, hΞ0, hΞq, hΞfix⟩ := Manifold.exists_diffeomorph_family_implant hinj he' hC
    (k := Θ) (l := fun s q => Θ (-s) q) hΘj hΘn (fun s q => (hΘinv s q).1)
    (fun s q => (hΘinv s q).2) hΘ0 hΘfix
  have hΞout : ∀ s x, x ∉ range e' → Ξ s x = x := fun s x hx =>
    hΞfix s x fun h => hx (image_subset_range _ _ h)
  have hΞback : ∀ s x, Ξ s (Ξ (-s) x) = x := fun s x => by
    by_cases hx : x ∈ range e'
    · obtain ⟨q, rfl⟩ := hx
      rw [hΞq, hΞq, (hΘinv s q).1]
    · rw [hΞout _ _ hx, hΞout _ _ hx]
  -- the new chart before straightening
  set g' : ℂ × ℂ → M := fun z => Ξ (-1) (g z) with hg'def
  have hfar' : ∀ z, z ∈ closedBall (0 : ℂ × ℂ) (1 / 2) ∨ z.1 = 0 → g' z = g z := fun z hz =>
    hΞout _ _ (hrange.symm ▸ hfar z hz)
  set S : Set (ℂ × ℂ) := g ⁻¹' (e' '' (Θ 1 '' ({q | q.2 = 0} ∩ C))) with hSdef
  have hΘ1c : Continuous (Θ 1) := hΘ.continuous.comp (continuous_const.prodMk continuous_id)
  have hSc : IsClosed S := ((((hC.inter_left (isClosed_eq continuous_snd continuous_const)).image
    hΘ1c).image he'.contMDiff.continuous).isClosed).preimage hgo.continuous
  have hSmem : ∀ {z : ℂ × ℂ} {q : ℂ × ℂ}, q.2 = 0 → g z = e' (Θ 1 q) → z ∈ S := by
    intro z q hq he
    by_cases hqC : q ∈ C
    · exact ⟨_, ⟨q, ⟨hq, hqC⟩, rfl⟩, he.symm⟩
    · rw [hΘfix 1 q hqC] at he
      exact absurd (he ▸ hrange ▸ mem_range_self q)
        (hfar z (Or.inr ((hgs z).1 (he ▸ (he's q).2 hq))))
  have hg's : ∀ z, g' z ∈ D.support ↔ z.1 = 0 ∨ z ∈ S := fun z => by
    refine ⟨fun hz => ?_, ?_⟩
    · by_cases hr : g' z ∈ range e'
      · obtain ⟨q, hq⟩ := hr
        refine Or.inr (hSmem ((he's q).1 (hq ▸ hz)) ?_)
        rw [← hΞq, hq, hg'def, hΞback]
      · refine Or.inl ((hgs z).1 ?_)
        have h2 := hΞback 1 (g z)
        rw [show Ξ (-1) (g z) = g' z from rfl, hΞout _ _ hr] at h2
        rwa [← h2]
    · rintro (h0 | ⟨_, ⟨q, ⟨hq, -⟩, rfl⟩, he⟩)
      · rw [hfar' z (Or.inr h0)]
        exact (hgs z).2 h0
      · show Ξ (-1) (g z) ∈ D.support
        rw [← he, hΞq, (hΘinv 1 q).2]
        exact (he's q).2 hq
  have hΘ0pt : Θ 1 ((0 : ℂ), (0 : ℂ)) = ((0 : ℂ), (1 : ℂ)) := by
    simpa [show ((0 : ℂ), (0 : ℝ)) = 0 from rfl] using hΘplane.self_of_nhds
  -- the surface at the end
  set F : ℂ → ℂ × ℂ := fun u => Θ 1 (u, 0) with hFdef
  have hF : ContDiff ℝ ∞ F :=
    hΘ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have hF0 : F 0 = ((0 : ℂ), (1 : ℂ)) := hΘ0pt
  set Ψ : ℂ → ℂ × ℂ := fun u => invFunOn g univ (e' (F u))
  set U : Set ℂ := {u | e' (F u) ∈ range g}
  have hU : IsOpen U := hgo.isOpen_range.preimage (he'.contMDiff.continuous.comp hF.continuous)
  have h0U : (0 : ℂ) ∈ U := ⟨(1, 0), by rw [hF0, htip']⟩
  have hgΨ : ∀ u ∈ U, g (Ψ u) = e' (F u) := fun u ⟨z, hz⟩ => by
    simp only [Ψ, ← hz, invFunOn_univ_apply hg.injective]
  have hΨs : ContDiffOn ℝ ∞ Ψ U := fun u hu =>
    ((contDiffAt_transition he' hg.isLocalDiffeomorph hg.injective hu).comp u
      hF.contDiffAt).contDiffWithinAt
  have hΨ0 : Ψ 0 = (1, 0) := by
    simp only [Ψ, hF0, htip', invFunOn_univ_apply hg.injective]
  have hΨd : DifferentiableAt ℝ Ψ 0 :=
    (hΨs.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)
  have hhΨ : h ∘ Ψ =ᶠ[𝓝 0] F := by
    filter_upwards [hU.mem_nhds h0U] with u hu
    show invFunOn e' univ (g (Ψ u)) = F u
    rw [hgΨ u hu, hinv]
  have hcomp : fderiv ℝ F 0 = (fderiv ℝ h (1, 0)).comp (fderiv ℝ Ψ 0) := by
    rw [← hhΨ.fderiv_eq, fderiv_comp 0 (hΨ0.symm ▸ hhd.differentiableAt (by simp)) hΨd, hΨ0]
  let G₀ : ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.id ℝ ℂ).prod
    (Complex.ofRealCLM.comp (ℓ.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)))
  have hFd : fderiv ℝ F 0 = G₀ := by
    refine (((G₀.hasFDerivAt (x := (0 : ℂ))).add_const ((0 : ℂ), (1 : ℂ))).congr_of_eventuallyEq
      ?_).fderiv
    filter_upwards [hΘplane] with u hu
    show Θ 1 (u, 0) = G₀ u + _
    rw [hu]
    simp [G₀, add_comm]
  have hΨinj : Injective (fderiv ℝ Ψ 0) := fun u v huv => by
    have h2 := congrArg (fderiv ℝ h (1, 0)) huv
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp, hFd] at h2
    exact congrArg Prod.fst h2
  have hex : ((1, 0) : ℂ × ℂ) ∉ range (fderiv ℝ Ψ 0) := by
    rintro ⟨u, hu⟩
    have h2 : d = G₀ u := by
      rw [← hFd, hcomp, ContinuousLinearMap.comp_apply, hu]
      have h3 : HasFDerivAt h (fderiv ℝ h (1, 0)) (axisPoint 1) := by
        simpa [axisPoint] using (hhd.differentiableAt (by simp)).hasFDerivAt
      exact hγd.unique (h3.comp_hasDerivAt (1 : ℝ) (hasDerivAt_axisPoint 1))
    refine hℓd ?_
    rw [h2]
    simp [G₀, sidewise_apply]
  have hΨS : Ψ '' U ⊆ S := by
    rintro _ ⟨u, hu, rfl⟩
    exact hSmem (q := (u, 0)) rfl (hgΨ u hu)
  have hnhds : ∀ V ∈ 𝓝 (0 : ℂ), Ψ '' V ∈ 𝓝[S] ((1, 0) : ℂ × ℂ) := fun V hV => by
    have hτ : ContinuousAt (fun z => (Θ (-1) (h z)).1) ((1, 0) : ℂ × ℂ) :=
      (continuous_fst.comp (hΘ.continuous.comp
        (continuous_const.prodMk continuous_id))).continuousAt.comp hhd.continuousAt
    have hτ0 : (Θ (-1) (h (1, 0))).1 = 0 := by rw [hh10, ← hΘ0pt, (hΘinv 1 _).2]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hτ.preimage_mem_nhds (hτ0.symm ▸
      inter_mem hV (hU.mem_nhds h0U))), self_mem_nhdsWithin] with z hz hzS
    obtain ⟨_, ⟨⟨u, v⟩, ⟨(rfl : v = 0), -⟩, rfl⟩, he⟩ := hzS
    have hu : (Θ (-1) (h z)).1 = u := by
      simp [h, ← he, hinv, (hΘinv 1 (u, (0 : ℂ))).2]
    rw [mem_preimage, hu] at hz
    exact ⟨u, hz.1, hg.injective ((hgΨ u hz.2).trans he)⟩
  have hball : ∀ t ∈ Icc (0 : ℝ) (1 / 2), axisPoint t ∈ closedBall (0 : ℂ × ℂ) (1 / 2) :=
    fun t ht => by
      rw [mem_closedBall_zero_iff, axisPoint, Prod.norm_def, Complex.norm_real, norm_zero,
        Real.norm_eq_abs, abs_of_nonneg ht.1, max_eq_left ht.1]
      exact ht.2
  -- before its end the arc is not swept
  have hmiss : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Ξ (-s) (g (axisPoint t)) ∈ W \ D.support := fun t ht s hs => by
    have hW : Ξ (-s) (g (axisPoint t)) ∈ W := by
      by_cases hr : g (axisPoint t) ∈ range e'
      · obtain ⟨q, hq⟩ := hr
        rw [← hq, hΞq]
        exact (h₁.range_subset (mem_range_self _)).1
      · rw [hΞout _ _ hr]
        exact (hgS t ht.1.ne').1
    refine ⟨hW, fun hsupp => ?_⟩
    by_cases hr : Ξ (-s) (g (axisPoint t)) ∈ range e'
    · obtain ⟨⟨u, v⟩, hq⟩ := hr
      obtain rfl : v = 0 := (he's (u, v)).1 (hq ▸ hsupp)
      have he : e' (Θ s (u, 0)) = g (axisPoint t) := by rw [← hΞq, hq, hΞback]
      rcases le_total t (1 / 2) with h2 | h2
      · exact hfar _ (Or.inl (hball t ⟨ht.1.le, h2⟩)) (hrange ▸ he ▸ mem_range_self _)
      · refine hΘmiss s hs u _ ⟨t, ⟨h2, ht.2.le⟩, he.symm⟩ (fun h => ht.2.ne ?_) rfl
        rw [h, htip'] at he
        simpa [axisPoint] using congrArg (fun z : ℂ × ℂ => z.1.re) (hg.injective he).symm
    · have h2 := hΞback s (g (axisPoint t))
      rw [hΞout _ _ hr] at h2
      exact (hgS t ht.1.ne').2 (h2 ▸ hsupp)
  have hS1 : ∀ x ∈ Icc (0 : ℝ) 1, (((x : ℂ), 0) : ℂ × ℂ) ∈ S ↔ x = 1 := fun x hx => by
    refine ⟨fun hm => ?_, ?_⟩
    · by_contra hne
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · obtain ⟨_, -, he⟩ := hm
        exact hfar (axisPoint x) (Or.inl (hball x ⟨hx.1, by linarith⟩))
          (hrange ▸ he ▸ mem_range_self _)
      · refine (hmiss x ⟨h0, hx.2.lt_of_ne hne⟩ 1 (right_mem_Icc.2 zero_le_one)).2 ?_
        exact (hg's (axisPoint x)).2 (Or.inr hm)
    · rintro rfl
      exact hSmem (q := ((0 : ℂ), (0 : ℂ))) rfl (by
        rw [hΘ0pt, Complex.ofReal_one]; exact htip'.symm)
  obtain ⟨G, a, -, -, -, hG, hGinj, hGS, hG1, ha, -, -, ha0, ha1, -, -, hGax, -, -⟩ :=
    exists_straightening hSc hS1 hU h0U hΨs hΨ0 hΨinj hex hΨS hnhds
  set e : ℂ × ℂ → M := g' ∘ G with hedef
  have hg'R : ∀ z, g' z ∈ range e' ∨ g' z = g z := fun z => by
    by_cases hr : g z ∈ range e'
    · obtain ⟨q, hq⟩ := hr
      exact Or.inl ⟨_, show e' (Θ (-1) q) = Ξ (-1) (g z) by rw [← hq, hΞq]⟩
    · exact Or.inr (hΞout _ _ hr)
  set ax : ℝ → M := fun t => g' (axisPoint t)
  have haxc : Continuous ax :=
    (Ξ (-1)).continuous.comp (hgo.continuous.comp continuous_axisPoint)
  have hG0 : G 0 = 0 := by
    show G ((0 : ℂ), (0 : ℂ)) = ((0 : ℂ), (0 : ℂ))
    simpa [ha0] using hGax 0
  have hG10 : G (1, 0) = (1, 0) := by simpa [ha1] using hGax 1
  have hacont : Continuous a :=
    ((Complex.continuous_re.comp continuous_fst).comp
      (hG.contMDiff.continuous.comp continuous_axisPoint)).congr fun x => by
      simp [axisPoint, hGax]
  refine ⟨u₀, e, ax, ⟨fun z => IsLocalDiffeomorphAt.comp J M (hG z)
      (IsLocalDiffeomorphAt.comp J M (hg.isLocalDiffeomorph _) ((Ξ (-1)).isLocalDiffeomorph _)),
      ((Ξ (-1)).injective.comp hg.injective).comp hGinj, ?_, fun j y hy ⟨z, hz⟩ => ?_⟩,
    fun z => ?_, ?_, ?_, haxc.continuousOn, ?_, fun t ht => hfar' _
      (Or.inl (hball t ⟨ht.1.le, by linarith [ht.2]⟩)), ?_⟩
  · rintro _ ⟨z, rfl⟩
    rcases hg'R (G z) with h | h
    · exact h₁.range_subset (hrange ▸ h)
    · show g' (G z) ∈ W \ T
      rw [h]
      exact hg.range_subset (mem_range_self _)
  · replace hz : g' (G z) = D.toFun j (y, 0) := hz
    rcases hg'R (G z) with h | h
    · exact h₁.isSimple j y hy (hrange ▸ hz ▸ h)
    · exact hg.isSimple j y hy ⟨G z, h.symm.trans hz⟩
  · show g' (G z) ∈ D.support ↔ _
    rw [hg's, hG1, show G z ∈ S ↔ z ∈ plane from Set.ext_iff.1 hGS z]
  · show g' (G 0) = _
    rw [hG0, hfar' _ (Or.inr rfl)]
  · show g' (G (1, 0)) = e' 0
    rw [hG10]
    show Ξ (-1) (g (1, 0)) = e' 0
    rw [← htip', hΞq, ← hΘ0pt, (hΘinv 1 _).2]
    rfl
  · intro t ht
    obtain ⟨x, hx, hax⟩ := intermediate_value_Ioo zero_le_one hacont.continuousOn
      (show t ∈ Ioo (a 0) (a 1) by rwa [ha0, ha1])
    refine ⟨axisPoint x, by simpa [modelSlab, axisPoint] using hx, ?_⟩
    show g' (G ((x : ℂ), 0)) = g' (axisPoint t)
    rw [hGax, hax]
    rfl
  -- the join
  intro ρ hρ
  have hγc : ContinuousAt γ 1 := hγd.continuousAt
  have hback : ContinuousAt (fun t => Θ (-1) (γ t)) 1 :=
    (hΘ.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.comp hγc
  have hback1 : Θ (-1) (γ 1) = 0 := by rw [hγ1, ← hΘ0pt, (hΘinv 1 _).2]; rfl
  have hre0 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < (γ t).2.re :=
    ((Complex.continuous_re.comp continuous_snd).continuousAt.comp hγc).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (show (γ 1).2.re ∈ Ioi (0 : ℝ) by simp [hγ1]))
  have hclause : ∀ᶠ t in 𝓝[Icc (1 / 2) 1] (1 : ℝ), t ≠ 1 →
      ∀ s ∈ Icc (0 : ℝ) 1, 0 < (Θ (-s) (γ t)).2.re := by
    have hT : Tendsto γ (𝓝[Icc (1 / 2) 1 ∩ O₁] (1 : ℝ)) (𝓝[Γ] ((0 : ℂ), (1 : ℂ))) :=
      tendsto_nhdsWithin_iff.2 ⟨hγ1 ▸ hγc.mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun t ht =>
          ⟨t, ht.1, (hh _ (hrange.symm ▸ ht.2)).symm⟩⟩
    have heq : 𝓝[Icc (1 / 2) 1 ∩ O₁] (1 : ℝ) = 𝓝[Icc (1 / 2) 1] 1 :=
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hO₁.mem_nhds h1O))
    rw [← heq]
    filter_upwards [hT.eventually hΘback, self_mem_nhdsWithin] with t ht hmem hne
    refine ht fun hq0 => hne ?_
    have h2 := hh _ (hrange.symm ▸ hmem.2 : g (axisPoint t) ∈ range e')
    rw [show h (axisPoint t) = γ t from rfl, hq0, htip'] at h2
    simpa [axisPoint] using congrArg (fun z : ℂ × ℂ => z.1.re) (hg.injective h2).symm
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ t ∈ Icc (1 - δ) (1 : ℝ), t ∈ O₁ ∧ 1 / 2 < t ∧
      0 < (γ t).2.re ∧ ‖Θ (-1) (γ t)‖ < ρ ∧
      (t ≠ 1 → ∀ s ∈ Icc (0 : ℝ) 1, 0 < (Θ (-s) (γ t)).2.re) := by
    have h2 := eventually_nhdsWithin_iff.1 hclause
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (inter_mem
      (hO₁.mem_nhds h1O) (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
      (inter_mem hre0 (hback.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds
        (show ‖Θ (-1) (γ 1)‖ ∈ Iio ρ by simpa [hback1] using hρ))))) h2)
    refine ⟨δ / 2, half_pos hδ, fun t ht => ?_⟩
    have hm := hsub (show t ∈ ball (1 : ℝ) δ by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2.1, hm.1.2.2, hm.2 ⟨hm.1.1.2.le, ht.2⟩⟩
  set t₁ := 1 - δ
  obtain ⟨ht₁O, ht₁h, -, ht₁ρ, ht₁c⟩ := hδt t₁ (left_mem_Icc.2 (by linarith))
  have ht₁1 : t₁ < 1 := by simp only [t₁]; linarith
  have he'γ : ∀ t ∈ O₁, e' (γ t) = g (axisPoint t) := fun t ht => hh _ (hrange.symm ▸ ht)
  refine ⟨t₁, Θ (-1) (γ t₁), by linarith, ht₁1, ht₁ρ,
    ht₁c ht₁1.ne 1 (right_mem_Icc.2 zero_le_one), ?_, ?_⟩
  · show e' (Θ (-1) (γ t₁)) = Ξ (-1) (g (axisPoint t₁))
    rw [← he'γ t₁ ht₁O, hΞq]
  intro r hr hr4 P Q B σ α k σ' α' k' hσ' hα' hk' hσ hα hk
  have hrt : r ≤ t₁ := by linarith
  have hPv : (P : M) = g (axisPoint r) := by simpa using hσ 0
  have hBv : (B : M) = g (axisPoint 1) := by simpa using hσ 1
  have hQv : (Q : M) = ax t₁ := by simpa using hα 1
  have hT1S := hgS t₁ (by linarith : t₁ ≠ 0)
  let T₁ : ↥(W \ D.support) := ⟨_, hT1S⟩
  let lift : ∀ (u v : ℝ), u ∈ Icc r 1 → v ∈ Icc r 1 → (A A' : ↥(W \ D.support)) →
      (A : M) = g (axisPoint u) → (A' : M) = g (axisPoint v) → Path A A' :=
    fun u v hu hv A A' hA hA' =>
    { toFun := fun s => ⟨g (axisPoint (Path.segment u v s)), hgS _ (by
          have := (convex_Icc r 1).segment_subset hu hv
            (Path.range_segment u v ▸ mem_range_self s)
          linarith [this.1])⟩
      continuous_toFun := (hgo.continuous.comp
        (continuous_axisPoint.comp (Path.segment u v).continuous)).subtype_mk _
      source' := Subtype.ext (by simp [hA])
      target' := Subtype.ext (by simp [hA']) }
  let σ₁ := lift r t₁ (left_mem_Icc.2 (by linarith)) ⟨hrt, ht₁1.le⟩ P T₁ hPv rfl
  let σ₂ := lift t₁ 1 ⟨hrt, ht₁1.le⟩ (right_mem_Icc.2 (by linarith)) T₁ B rfl hBv
  have hseg : ∀ {u v lo hi : ℝ}, u ∈ Icc lo hi → v ∈ Icc lo hi → ∀ s,
      Path.segment u v s ∈ Icc lo hi := fun {u v lo hi} hu hv s =>
    (convex_Icc lo hi).segment_subset hu hv (Path.range_segment u v ▸ mem_range_self s)
  let tr : Path T₁ Q :=
    { toFun := fun s => ⟨Ξ (-(s : ℝ)) (g (axisPoint t₁)), hmiss t₁ ⟨by linarith, ht₁1⟩ s s.2⟩
      continuous_toFun := (hΞs.continuous.comp
        ((continuous_subtype_val.neg).prodMk continuous_const)).subtype_mk _
      source' := Subtype.ext (by simp [T₁, hΞ0])
      target' := Subtype.ext (by simp [hQv, ax, g']) }
  have h12 : σ.Homotopic (σ₁.trans σ₂) :=
    homotopic_of_lift (convex_Icc r 1) (fun t => g (axisPoint t))
      (hgo.continuous.comp continuous_axisPoint).continuousOn
      (fun t ht => hgS t (by linarith [ht.1])) σ'
      ((Path.segment r t₁).trans (Path.segment t₁ 1)) hσ' (fun s => by
        simp only [Path.trans_apply]
        split_ifs
        · exact hseg (left_mem_Icc.2 (by linarith)) ⟨hrt, ht₁1.le⟩ _
        · exact hseg ⟨hrt, ht₁1.le⟩ (right_mem_Icc.2 (by linarith)) _)
      σ (σ₁.trans σ₂) hσ
      (fun s => lift_trans (f := fun t => g (axisPoint t)) (fun _ => rfl) (fun _ => rfl) s)
  have hsq : (σ₁.trans tr).Homotopic α := by
    refine Path.Homotopic.trans ?_ ⟨Path.Homotopy.reflTrans α⟩
    refine homotopic_of_lift ((convex_Icc r t₁).prod (convex_Icc (0 : ℝ) 1))
      (fun z : ℝ × ℝ => Ξ (-z.2) (g (axisPoint z.1)))
      (hΞs.continuous.comp ((continuous_snd.neg).prodMk
        (hgo.continuous.comp (continuous_axisPoint.comp continuous_fst)))).continuousOn
      (fun z hz => hmiss z.1 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ z.2 hz.2)
      (((Path.segment r t₁).prod (Path.refl (0 : ℝ))).trans
        ((Path.refl t₁).prod (Path.segment (0 : ℝ) 1)))
      (((Path.refl r).prod (Path.segment (0 : ℝ) 1)).trans (α'.prod (Path.refl (1 : ℝ))))
      (fun s => ?_) (fun s => ?_) _ _ (fun s => lift_trans
        (f := fun z : ℝ × ℝ => Ξ (-z.2) (g (axisPoint z.1))) (fun s => ?_) (fun s => ?_) s)
      (fun s => lift_trans (f := fun z : ℝ × ℝ => Ξ (-z.2) (g (axisPoint z.1))) (fun s => ?_)
        (fun s => ?_) s)
    · simp only [Path.trans_apply]
      split_ifs
      · exact ⟨hseg (left_mem_Icc.2 hrt) (right_mem_Icc.2 hrt) _, left_mem_Icc.2 zero_le_one⟩
      · exact ⟨right_mem_Icc.2 hrt,
          hseg (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) _⟩
    · simp only [Path.trans_apply]
      split_ifs
      · exact ⟨left_mem_Icc.2 hrt,
          hseg (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) _⟩
      · exact ⟨hα' _, right_mem_Icc.2 zero_le_one⟩
    · simp [σ₁, lift, hΞ0]
    · simp [tr, AffineMap.lineMap_apply_ring]
    · show (P : M) = Ξ _ (g (axisPoint r))
      rw [hPv, hΞout _ _ (hrange.symm ▸
        hfar _ (Or.inl (hball r ⟨hr.le, by linarith⟩)))]
    · simpa [ax, g'] using hα s
  have hHc : Convex ℝ {q : ℂ × ℂ | 0 < q.2.re} :=
    (convex_halfSpace_re_gt 0).linear_preimage (LinearMap.snd ℝ ℂ ℂ)
  have hO₂ : ∀ s, Path.segment t₁ 1 s ∈ Icc (1 - δ) 1 :=
    hseg (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  let trLift : Path (γ t₁) (Θ (-1) (γ t₁)) :=
    { toFun := fun s => Θ (-(s : ℝ)) (γ t₁)
      continuous_toFun := hΘ.continuous.comp
        ((continuous_subtype_val.neg).prodMk continuous_const)
      source' := by simp [hΘ0]
      target' := by simp }
  let γLift : Path (γ t₁) ((0 : ℂ), (1 : ℂ)) :=
    { toFun := fun s => γ (Path.segment t₁ 1 s)
      continuous_toFun := continuous_iff_continuousAt.2 fun s =>
        ContinuousAt.comp (((hγ₁ _ (hδt _ (hO₂ s)).1).continuousWithinAt.continuousAt
          (hO₁.mem_nhds (hδt _ (hO₂ s)).1) |>
            ((contDiff_tilt (-u₀)).continuous.continuousAt.comp ·) |>.congr
              (eventually_of_mem (hO₁.mem_nhds (hδt _ (hO₂ s)).1) fun t ht => (hγeq t ht).symm)))
          (Path.segment t₁ 1).continuous.continuousAt
      source' := by simp
      target' := by simp [hγ1] }
  have hk2 : (tr.symm.trans σ₂).Homotopic k := by
    have hH : MapsTo e' {q : ℂ × ℂ | 0 < q.2.re} (W \ D.support) := fun q hq =>
      ⟨(h₁.range_subset (hrange ▸ mem_range_self q)).1, fun h => by
        rw [mem_ofPred_eq, (he's q).1 h] at hq
        simp at hq⟩
    refine homotopic_of_lift hHc e' he'.contMDiff.continuous.continuousOn hH
      (trLift.symm.trans γLift) k' (fun s => ?_) hk' _ _
      (fun s => lift_trans (f := e') (fun s => lift_symm (fun s => ?_) s) (fun s => ?_) s) hk
    · simp only [Path.trans_apply, Path.symm_apply]
      split_ifs
      · exact ht₁c ht₁1.ne _ (unitInterval.symm _).2
      · exact (hδt _ (hO₂ _)).2.2.1
    · show Ξ (-(s : ℝ)) (g (axisPoint t₁)) = e' (Θ (-(s : ℝ)) (γ t₁))
      rw [← he'γ t₁ ht₁O, hΞq]
    · show g (axisPoint (Path.segment t₁ 1 s)) = e' (γ (Path.segment t₁ 1 s))
      rw [he'γ _ (hδt _ (hO₂ s)).1]
  have e1 := Path.Homotopic.Quotient.eq.2 h12
  have e2 := Path.Homotopic.Quotient.eq.2 hsq
  have e3 := Path.Homotopic.Quotient.eq.2 hk2
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [e1, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, ← e2, ← e3]
  rw [Path.Homotopic.Quotient.mk_trans tr.symm σ₂, Path.Homotopic.Quotient.mk_trans σ₁ tr,
    Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk tr) (Path.Homotopic.Quotient.mk tr).symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end PlumbedDiscs

end DiscEmbedding
