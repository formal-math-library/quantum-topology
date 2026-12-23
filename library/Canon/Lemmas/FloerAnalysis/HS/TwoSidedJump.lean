/-
The jump across a curve of the functions with one value on each side in coordinates.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Sides

/-!
# Jumps of two-sided functions

Let coordinates at a point of a closed curve show the curve as the zero set of a continuous
function.  All functions with one value on each of the two sides then have jumps proportional to
the difference of their values, by one factor that depends on the coordinates alone.  So their
jumps are compared without computing an orientation.

## Main results

* `FloerAnalysis.HS.exists_jumpFactor`: the factor.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The factor of the jumps.**  In coordinates `P` at a point of the curve, where the curve is
`ℓ = 0`, one integer turns the difference of the values below and above into the jump. -/
theorem exists_jumpFactor {c : Circle → S} (hinj : Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {θ : ℝ} {P : ℝ × ℝ → S} {q : ℝ × ℝ}
    (hP : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ P q) (hq : P q = c (Circle.exp θ))
    {ℓ : ℝ × ℝ → ℝ} (hℓ : Continuous ℓ) (haxis : ∀ᶠ x in 𝓝 q, P x ∈ range c ↔ ℓ x = 0) :
    ∃ J : ℤ, ∀ (f : S → ℤ) (a b n : ℤ), (∀ᶠ x in 𝓝 q, ℓ x < 0 → f (P x) = a) →
      (∀ᶠ x in 𝓝 q, 0 < ℓ x → f (P x) = b) → HasJump f c θ n → n = (a - b) * J := by
  classical
  obtain ⟨Φ, hqΦ, hΦ⟩ := hP
  set e : OpenPartialHomeomorph (ℝ × ℝ) S := Φ.toOpenPartialHomeomorph with he
  have hqe : q ∈ e.source := hqΦ
  have hPe : ∀ x ∈ e.source, P x = e x := fun x hx => hΦ hx
  have hp : e q = c (Circle.exp θ) := (hPe q hqe).symm.trans hq
  -- nearby points of the surface read in the coordinates
  have hback : ∀ {Q : ℝ × ℝ → Prop}, (∀ᶠ x in 𝓝 q, Q x) →
      ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∈ e.target ∧ Q (e.symm y) := fun {Q} hQ => by
    rw [← hp]
    exact (e.open_target.eventually_mem (e.map_source hqe)).and
      ((e.tendsto_symm hqe).eventually hQ)
  have hsides : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∈ e.target ∧
      (y ∉ range c → ℓ (e.symm y) ≠ 0) := by
    filter_upwards [hback haxis] with y hy
    refine ⟨hy.1, fun hc' h0 => hc' ?_⟩
    have := hy.2.2 h0
    rwa [hPe _ (e.map_target hy.1), e.right_inv hy.1] at this
  set χ : S → ℤ := fun y => if y ∈ e.target ∧ ℓ (e.symm y) < 0 then 1 else 0 with hχ
  have hθ : c (Circle.exp θ) ∈ (chartAt ℂ (c (Circle.exp θ))).source := mem_chart_source ℂ _
  obtain ⟨J, -, hJ⟩ := exists_eventually_hasJump hinj hc hv hθ (f := χ) (by
    filter_upwards [hsides] with y hy' hyc
    obtain ⟨hy, hne⟩ := hy'
    have hcont : ContinuousAt (fun z => ℓ (e.symm z)) y :=
      hℓ.continuousAt.comp (e.continuousAt_symm hy)
    rcases lt_or_gt_of_ne (hne hyc) with h | h
    · filter_upwards [e.open_target.eventually_mem hy, hcont.eventually (eventually_lt_nhds h)]
        with z hz hz'
      simp only [hχ, hz, hz', hy, h, and_self, if_true]
    · filter_upwards [hcont.eventually (eventually_gt_nhds h)] with z hz'
      simp only [hχ]
      rw [if_neg fun e' => (lt_asymm hz') e'.2, if_neg fun e' => (lt_asymm h) e'.2])
  refine ⟨J, fun f a b n ha hb hn => ?_⟩
  -- the rest of the function vanishes next to the point
  set g : S → ℤ := fun y => f y - (b + (a - b) * χ y) with hg
  have hg0 : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∉ range c → g y = 0 := by
    filter_upwards [hsides, hback ha, hback hb] with y hy' hya' hyb' hyc
    obtain ⟨hy, hne⟩ := hy'
    have hya := hya'.2
    have hyb := hyb'.2
    rw [hPe _ (e.map_target hy), e.right_inv hy] at hya hyb
    simp only [hg, hχ]
    rcases lt_or_gt_of_ne (hne hyc) with h | h
    · rw [if_pos ⟨hy, h⟩, hya h]; ring
    · rw [if_neg fun e' => (lt_asymm h) e'.2, hyb h]; ring
  obtain ⟨m, hm, hev⟩ := exists_eventually_hasJump hinj hc hv hθ (f := g) (by
    have hcl : IsClosed (range c) := (isCompact_range
      (isQuotientMap_exp.continuous_iff.2 hc.continuous)).isClosed
    filter_upwards [eventually_eventually_nhds.2 hg0] with y hy hyc
    filter_upwards [hy, hcl.isOpen_compl.eventually_mem hyc] with z hz hzc
    rw [hz hzc, hy.self_of_nhds hyc])
  have hgn : HasJump g c θ (n - (a - b) * J) := by
    filter_upwards [hn, hJ.self_of_nhds.1] with ε h₁ h₂
    simp only [hg]
    rw [← h₁, ← h₂]
    ring
  have h := hev.self_of_nhds.1.unique hgn
  rw [hm hg0] at h
  linarith

end FloerAnalysis.HS

end
