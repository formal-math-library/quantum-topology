/-
Holomorphic strips whose points tend to the curves of two families are continuous up to the edges.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.TotallyRealTorus
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Analysis.Complex.Hadamard

/-!
# Strips that tend to the curves at their edges

A holomorphic strip in the symmetric product of a surface whose points tend to the curves of one
family at each edge, and at one height to each curve, tends to the tori of the two families.  These
are totally real, so the strip has limits at the edges.

## Main result

* `FloerAnalysis.exists_continuousOn_of_tendsto_curves`
-/

open Complex Filter Set Topology HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {a b : Fin g → Circle → S}

/-- At the left edge of a strip whose points tend to the curves there are limits. -/
theorem exists_tendsto_left_edge [CompactSpace S] {c : Fin g → Circle → S} (hc : IsCurveFamily c)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    {v : ℂ → SymmetricProductSpace S g}
    (hv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v (verticalStrip 0 1))
    (h0 : ∀ (t : ℝ) (U : Set S), IsOpen U → Manifold3.circleSet c ⊆ U →
      ∀ᶠ ζ in 𝓝[verticalStrip 0 1] (t * I), ∀ p ∈ points (v ζ), p ∈ U) {t₀ : ℝ}
    (h2 : ∀ (j : Fin g) (U : Set S), IsOpen U → range (c j) ⊆ U →
      ∃ᶠ ζ in 𝓝[verticalStrip 0 1] (t₀ * I), ∃ p ∈ points (v ζ), p ∈ U) (t : ℝ) :
    ∃ x ∈ torus fun j => range (c j), Tendsto v (𝓝[verticalStrip 0 1] (t * I)) (𝓝 x) := by
  have hS : CompactSpace (SymmetricProductSpace S g) := ⟨by
    rw [← mk_surjective.range_eq]
    exact isCompact_range isOpenQuotientMap_mk.continuous⟩
  have hcl (j : Fin g) : IsCompact (range (c j)) := isCompact_range (hc.continuous j)
  have hTc : IsClosed (torus fun j => range (c j)) :=
    ((isCompact_pi_infinite hcl).image (mk (S := S) (d := g)).continuous).isClosed
  have hlim (s : ℝ) := tendsto_nhdsSet_torus (Ω := verticalStrip 0 1) (γ := fun s : ℝ => s * I)
    (fun j => (hcl j).isClosed) hc.disjoint ((convex_Ioo (0 : ℝ) 1).linear_preimage reLm)
    hv.continuousOn (by fun_prop) (fun s => by simp [verticalStrip, closure_preimage_re]) h0 h2 s
  have hnhds (s : ℝ) : 𝓝[verticalStrip 0 1] (s * I) =
      𝓝[{ζ | 0 < ζ.re}] (equivRealProdCLM.symm (0, s)) := by
    rw [show equivRealProdCLM.symm (0, s) = s * I by simp [equivRealProdCLM_symm_apply]]
    refine nhdsWithin_eq_nhdsWithin (s := {ζ : ℂ | ζ.re < 1}) (by simp)
      (isOpen_lt continuous_re continuous_const) ?_
    ext ζ
    simp [verticalStrip]
  have hd : ∀ᶠ ζ in 𝓝[verticalStrip 0 1] (t * I),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v ζ :=
    eventually_mem_nhdsWithin.mono fun ζ hζ =>
      hv.mdifferentiableAt ((isOpen_Ioo.preimage continuous_re).mem_nhds hζ)
  simp only [hnhds] at hlim hd ⊢
  exact (isTotallyRealSet_torus hc hsm).exists_tendsto hTc hd (.of_forall hlim)

/-- **Strips whose points tend to the curves** are continuous up to the edges. -/
theorem exists_continuousOn_of_tendsto_curves [CompactSpace S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b)
    (hab : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => a i (Circle.exp θ)) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    {v : ℂ → SymmetricProductSpace S g}
    (hv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v (verticalStrip 0 1))
    (h0 : ∀ (t : ℝ) (U : Set S), IsOpen U → Manifold3.circleSet b ⊆ U →
      ∀ᶠ ζ in 𝓝[verticalStrip 0 1] (t * I), ∀ p ∈ points (v ζ), p ∈ U)
    (h1 : ∀ (t : ℝ) (U : Set S), IsOpen U → Manifold3.circleSet a ⊆ U →
      ∀ᶠ ζ in 𝓝[verticalStrip 0 1] (1 + t * I), ∀ p ∈ points (v ζ), p ∈ U) {t₀ : ℝ}
    (h2 : ∀ (j : Fin g) (U : Set S), IsOpen U → (range (b j) ⊆ U →
      ∃ᶠ ζ in 𝓝[verticalStrip 0 1] (t₀ * I), ∃ p ∈ points (v ζ), p ∈ U) ∧ (range (a j) ⊆ U →
      ∃ᶠ ζ in 𝓝[verticalStrip 0 1] (1 + t₀ * I), ∃ p ∈ points (v ζ), p ∈ U)) :
    ∃ f : ℝ × ℝ → SymmetricProductSpace S g, ContinuousOn f (Icc 0 1 ×ˢ univ) ∧
      (∀ ζ ∈ verticalStrip 0 1, f (ζ.re, ζ.im) = v ζ) ∧
      (∀ t, f (0, t) ∈ torus fun j => range (b j)) ∧
        ∀ t, f (1, t) ∈ torus fun j => range (a j) := by
  have hS : CompactSpace (SymmetricProductSpace S g) := ⟨by
    rw [← mk_surjective.range_eq]
    exact isCompact_range isOpenQuotientMap_mk.continuous⟩
  have hleft := exists_tendsto_left_edge hb (fun k => (hab k).2) hv h0 fun j U hU => (h2 j U hU).1
  -- the half turn of the strip
  have hmaps : MapsTo (fun ζ : ℂ => 1 - ζ) (verticalStrip 0 1) (verticalStrip 0 1) := fun ζ hζ => by
    simpa [verticalStrip, and_comm] using hζ
  have hturn (z : ℂ) : Tendsto (fun ζ : ℂ => 1 - ζ) (𝓝[verticalStrip 0 1] z)
      (𝓝[verticalStrip 0 1] (1 - z)) :=
    ContinuousWithinAt.tendsto_nhdsWithin (by fun_prop) hmaps
  have hadd (t : ℝ) : 1 + ((-t : ℝ) : ℂ) * I = 1 - t * I := by push_cast; ring
  have hsub (t : ℝ) : 1 - (1 + t * I) = ((-t : ℝ) : ℂ) * I := by push_cast; ring
  have hright (t : ℝ) : ∃ x ∈ torus fun j => range (a j),
      Tendsto v (𝓝[verticalStrip 0 1] (1 + t * I)) (𝓝 x) := by
    obtain ⟨x, hx, h⟩ := exists_tendsto_left_edge ha (fun k => (hab k).1)
      (v := fun ζ => v (1 - ζ)) (t₀ := -t₀)
      (hv.comp (mdifferentiableOn_iff_differentiableOn.2 (by fun_prop)) hmaps)
      (fun s U hU hs => (hturn (s * I)).eventually (hadd s ▸ h1 (-s) U hU hs))
      (fun j U hU hs => hsub t₀ ▸ (hturn (1 + t₀ * I)).frequently
        (p := fun ζ => ∃ p ∈ points (v (1 - ζ)), p ∈ U) (by simpa using (h2 j U hU).2 hs)) (-t)
    refine ⟨x, hx, ?_⟩
    have h3 := Tendsto.comp (hsub t ▸ h) (hturn (1 + t * I))
    simpa [Function.comp_def] using h3
  have hL (z : ℝ × ℝ) : Tendsto equivRealProdCLM.symm (𝓝[Ioo 0 1 ×ˢ univ] z)
      (𝓝[verticalStrip 0 1] (equivRealProdCLM.symm z)) :=
    equivRealProdCLM.symm.continuous.continuousWithinAt.tendsto_nhdsWithin fun q hq => by
      simpa [verticalStrip, equivRealProdCLM_symm_apply] using hq.1
  have hcl : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ closure (Ioo 0 1 ×ˢ univ) := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  have h3 (t : ℝ) : ∃ x ∈ torus fun j => range (b j),
      Tendsto (fun z => v (equivRealProdCLM.symm z)) (𝓝[Ioo 0 1 ×ˢ univ] (0, t)) (𝓝 x) := by
    obtain ⟨x, hx, h⟩ := hleft t
    refine ⟨x, hx, Tendsto.comp (g := v) ?_ (hL (0, t))⟩
    simpa [equivRealProdCLM_symm_apply] using h
  have h4 (t : ℝ) : ∃ x ∈ torus fun j => range (a j),
      Tendsto (fun z => v (equivRealProdCLM.symm z)) (𝓝[Ioo 0 1 ×ˢ univ] (1, t)) (𝓝 x) := by
    obtain ⟨x, hx, h⟩ := hright t
    refine ⟨x, hx, Tendsto.comp (g := v) ?_ (hL (1, t))⟩
    simpa [equivRealProdCLM_symm_apply] using h
  have h5 : ContinuousOn (fun z => v (equivRealProdCLM.symm z)) (Ioo 0 1 ×ˢ univ) :=
    hv.continuousOn.comp equivRealProdCLM.symm.continuous.continuousOn fun z hz => by
      simpa [verticalStrip, equivRealProdCLM_symm_apply] using hz.1
  refine ⟨extendFrom (Ioo 0 1 ×ˢ univ) fun z => v (equivRealProdCLM.symm z),
    continuousOn_extendFrom hcl ?_, fun ζ hζ => ?_, fun t => ?_, fun t => ?_⟩
  · rintro ⟨s, t⟩ ⟨hs, -⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact (h3 t).imp fun x hx => hx.2
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact (h4 t).imp fun x hx => hx.2
    · exact ⟨_, h5 (s, t) ⟨⟨hs0, hs1⟩, trivial⟩⟩
  · rw [extendFrom_extends h5 (ζ.re, ζ.im) ⟨hζ, trivial⟩]
    simp [equivRealProdCLM_symm_apply]
  · obtain ⟨x, hx, h⟩ := h3 t
    rwa [extendFrom_eq (hcl ⟨by simp, trivial⟩) h]
  · obtain ⟨x, hx, h⟩ := h4 t
    rwa [extendFrom_eq (hcl ⟨by simp, trivial⟩) h]

end FloerAnalysis
