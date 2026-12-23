/-
Holomorphic curves over the strip with an end are continuous up to the edges.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.Edges
import Canon.Lemmas.FloerAnalysis.SheetCurves.EndPoints
import Canon.Lemmas.FloerAnalysis.SheetCurves.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.SheetCurves.Walls

/-!
# Curves over the strip as maps to the symmetric product

Let the edges of a holomorphic curve over the strip lie on two families of circles. If it tends to a
tuple of crossings at an end, there is one sheet at each circle, and the curve is the graph of a map
to the symmetric product, up to copies of the surface. This map is continuous up to the edges.

## Main result

* `FloerAnalysis.IsEndOf.exists_continuousOn`
-/

open Complex Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [ConnectedSpace S] {g : ℕ} {a b : Fin g → Circle → S} {N : ℂ → S → ℕ∞}

open Classical in
/-- **Curves over the strip** whose edges lie on the circles are continuous up to the edges, if they
have an end. -/
theorem IsEndOf.exists_continuousOn {l : Filter ℝ} [NeBot l] {x : SymmetricProductSpace S g}
    (hNx : IsEndOf a b N l x)
    (hxt : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b)
    (hab : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => a i (Circle.exp θ)) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    (h : ∀ ζ ∈ verticalStrip 0 1, ∀ p, IsSheetCurveAt N (ζ, p))
    (h0 : ∀ (t : ℝ), ∀ p ∉ circleSet b, IsSheetCurveAt N (t * I, p) ∧
      ∀ᶠ q in 𝓝 ((t * I : ℂ), p), q.1.re < 0 → N q.1 q.2 = 0 ∨ N q.1 q.2 = ⊤)
    (h1 : ∀ (t : ℝ), ∀ p ∉ circleSet a, IsSheetCurveAt N (1 + t * I, p) ∧
      ∀ᶠ q in 𝓝 ((1 + t * I : ℂ), p), 1 < q.1.re → N q.1 q.2 = 0 ∨ N q.1 q.2 = ⊤) :
    ∃ f : ℝ × ℝ → SymmetricProductSpace S g, ContinuousOn f (Icc 0 1 ×ˢ univ) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) (fun ζ => f (ζ.re, ζ.im)) (verticalStrip 0 1) ∧
      (∀ ζ ∈ verticalStrip 0 1, (∃ p, N ζ p ≠ ⊤) → ∀ p,
        ((points (f (ζ.re, ζ.im))).count p : ℕ∞) = N ζ p) ∧
      (∀ t, f (0, t) ∈ torus fun j => range (b j)) ∧
        ∀ t, f (1, t) ∈ torus fun j => range (a j) := by
  obtain ⟨t₁, ht₁⟩ := (hNx.eventually_mem univ univ_mem (1 / 2) one_half_pos).exists
  obtain ⟨w, -, hw⟩ := ht₁ (1 / 2) ⟨le_rfl, by norm_num⟩
  obtain ⟨v, hv, hvN⟩ := exists_mdifferentiableOn_of_eq_count
    (isOpen_Ioo.preimage continuous_re) ((convex_Ioo 0 1).linear_preimage reLm).isPreconnected h
    (add_mul_I_mem_verticalStrip.2 ⟨by norm_num, by norm_num⟩) hw
  have hedge {c : Fin g → Circle → S} {Ω : Set ℂ} (hΩ : IsOpen Ω) {z : ℂ} (hz : z ∈ closure Ω)
      (hz1 : z ∉ verticalStrip 0 1) (hc : ∀ p ∉ circleSet c, IsSheetCurveAt N (z, p) ∧
        ∀ᶠ q in 𝓝 (z, p), q.1 ∈ Ω → N q.1 q.2 = 0 ∨ N q.1 q.2 = ⊤) (U : Set S) (hU : IsOpen U)
      (hs : circleSet c ⊆ U) : ∀ᶠ ζ in 𝓝[verticalStrip 0 1] z, ∀ p ∈ points (v ζ), p ∈ U := by
    filter_upwards [(eventually_eq_zero_of_isSheetCurveAt hΩ hz hU hs hc).filter_mono
      (nhdsWithin_mono z (subset_compl_singleton_iff.2 hz1)), self_mem_nhdsWithin] with ζ h3 hζ
    exact forall_mem_points_of_eq_zero hvN hζ h3
  have hleft (t : ℝ) := hedge (isOpen_lt continuous_re continuous_const) (z := t * I)
    (by simp) (by simp [verticalStrip]) (h0 t)
  have hright (t : ℝ) := hedge (isOpen_lt continuous_const continuous_re) (z := 1 + t * I)
    (by simp) (by simp [verticalStrip]) (h1 t)
  -- the half turn of the strip
  have hmaps : MapsTo (fun ζ : ℂ => 1 - ζ) (verticalStrip 0 1) (verticalStrip 0 1) := fun ζ hζ => by
    simpa [verticalStrip, and_comm] using hζ
  have hturn (z : ℂ) : Tendsto (fun ζ : ℂ => 1 - ζ) (𝓝[verticalStrip 0 1] z)
      (𝓝[verticalStrip 0 1] (1 - z)) :=
    ContinuousWithinAt.tendsto_nhdsWithin (by fun_prop) hmaps
  have hadd (t : ℝ) : 1 + ((-t : ℝ) : ℂ) * I = 1 - t * I := by push_cast; ring
  have h2 := hNx.eventually_frequently_mem hvN hxt.2 hb.continuous hb.disjoint hv.continuousOn hleft
  have h3 := hNx.halfTurn.eventually_frequently_mem (v := fun ζ => v (1 - ζ))
    (fun ζ hζ => hvN _ (hmaps hζ)) hxt.1 ha.continuous ha.disjoint
    (hv.continuousOn.comp (by fun_prop) hmaps) fun t U hU hs =>
      (hturn (t * I)).eventually (hadd t ▸ hright (-t) U hU hs)
  obtain ⟨t₀, h2, h3⟩ := (h2.and (eventually_map.1 h3)).exists
  obtain ⟨f, hf, hfv, hf0, hf1⟩ := exists_continuousOn_of_tendsto_curves ha hb hab hv hleft hright
    (t₀ := t₀) fun j U hU => ⟨h2 j U hU, fun hs => by
      simpa using (hturn _).frequently (p := fun ζ => ∃ p ∈ points (v ζ), p ∈ U) (h3 j U hU hs)⟩
  exact ⟨f, hf, hv.congr hfv, fun ζ hζ hp p => by rw [hfv ζ hζ, hvN ζ hζ hp], hf0, hf1⟩

end FloerAnalysis
