/-
A chart of a space of solutions from a correspondence with zeros of a map of Banach spaces.
-/
import Canon.Lemmas.FloerAnalysis.TR.ModuliCharts

/-!
# Charts from sections

Let a relation `Sec v ξ` read the points `v` of a space `M` near `u` as zeros `ξ` of a smooth map
`F` of Banach spaces: one to one, every zero near `ξ₀` is read, and continuous both ways near
`ξ₀`.  When `ξ₀` is a regular zero with `n`-dimensional kernel, `M` has a chart in `ℝ^n` at `u`.

## Main results

* `FloerAnalysis.exists_chart_of_sections`: the chart.
-/

open Set Filter Topology
open scoped ContDiff

namespace FloerAnalysis

variable {M : Type*} [TopologicalSpace M] {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **Chart from sections.**  See the introduction of the file. -/
theorem exists_chart_of_sections {r : WithTop ℕ∞} (hr : r ≠ 0) {U : Set E} (hU : IsOpen U)
    {F : E → L} (hF : ContDiffOn ℝ r F U) (Sec : M → E → Prop) {u : M} {ξ₀ : E}
    (hu : Sec u ξ₀) (hzero : ∀ v ξ, Sec v ξ → ξ ∈ U ∧ F ξ = 0)
    (huniq : ∀ v ξ η, Sec v ξ → Sec v η → ξ = η) (huniq' : ∀ v w ξ, Sec v ξ → Sec w ξ → v = w)
    {N : Set E} (hN : IsOpen N) (hξ₀ : ξ₀ ∈ N)
    (hdisc : ∀ ξ ∈ N, ξ ∈ U → F ξ = 0 → ∃ v, Sec v ξ)
    (hto : ∀ v ξ, Sec v ξ → ξ ∈ N → ∀ O ∈ 𝓝 ξ, ∀ᶠ w in 𝓝 v, ∃ η ∈ O, Sec w η)
    (hfrom : ∀ v ξ, Sec v ξ → ξ ∈ N → ∀ O ∈ 𝓝 v, ∀ᶠ η in 𝓝 ξ, ∀ w, Sec w η → w ∈ O)
    (hsurj : Function.Surjective (fderiv ℝ F ξ₀)) [FiniteDimensional ℝ (fderiv ℝ F ξ₀).ker]
    {n : ℕ} (hn : Module.finrank ℝ (fderiv ℝ F ξ₀).ker = n) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), u ∈ e.source := by
  classical
  let Z := {z // z ∈ U ∧ F z = 0}
  let z₀ : Z := ⟨ξ₀, hzero u ξ₀ hu⟩
  let f : M → Z := fun v =>
    if h : ∃ ξ, ξ ∈ N ∧ Sec v ξ then ⟨h.choose, hzero v _ h.choose_spec.2⟩ else z₀
  have hf : ∀ v ξ, Sec v ξ → ξ ∈ N → (f v).1 = ξ := fun v ξ hs hξ => by
    have h : ∃ η, η ∈ N ∧ Sec v η := ⟨ξ, hξ, hs⟩
    simp only [f, dif_pos h]
    exact huniq v _ _ h.choose_spec.2 hs
  let g : Z → M := fun z => if h : ∃ v, Sec v z.1 then h.choose else u
  have hg : ∀ v (z : Z), Sec v z.1 → g z = v := fun v z hs => by
    have h : ∃ w, Sec w z.1 := ⟨v, hs⟩
    simp only [g, dif_pos h]
    exact huniq' _ v z.1 h.choose_spec hs
  let θ : OpenPartialHomeomorph M Z :=
    { toFun := f
      invFun := g
      source := {v | ∃ ξ ∈ N, Sec v ξ}
      target := {z : Z | z.1 ∈ N}
      map_source' := fun v ⟨ξ, hξ, hs⟩ => by
        change (f v).1 ∈ N
        rwa [hf v ξ hs hξ]
      map_target' := fun z hz => by
        obtain ⟨v, hv⟩ := hdisc z.1 hz z.2.1 z.2.2
        exact ⟨z.1, hz, by rwa [hg v z hv]⟩
      left_inv' := fun v ⟨ξ, hξ, hs⟩ => hg v (f v) (by rwa [hf v ξ hs hξ])
      right_inv' := fun z hz => by
        obtain ⟨v, hv⟩ := hdisc z.1 hz z.2.1 z.2.2
        exact Subtype.ext (by rw [hg v z hv, hf v z.1 hv hz])
      open_source := isOpen_iff_mem_nhds.2 fun v ⟨ξ, hξ, hs⟩ =>
        (hto v ξ hs hξ N (hN.mem_nhds hξ)).mono fun w ⟨η, hη, hw⟩ => ⟨η, hη, hw⟩
      open_target := hN.preimage continuous_subtype_val
      continuousOn_toFun := fun v ⟨ξ, hξ, hs⟩ => by
        refine ContinuousAt.continuousWithinAt (tendsto_subtype_rng.2 ?_)
        rw [hf v ξ hs hξ]
        intro O hO
        rw [mem_map]
        filter_upwards [hto v ξ hs hξ (O ∩ N) (inter_mem hO (hN.mem_nhds hξ))]
          with w ⟨η, hη, hw⟩
        rw [mem_preimage, hf w η hw hη.2]
        exact hη.1
      continuousOn_invFun := fun z hz => by
        obtain ⟨v, hv⟩ := hdisc z.1 hz z.2.1 z.2.2
        refine ContinuousAt.continuousWithinAt fun O hO => ?_
        rw [hg v z hv] at hO
        rw [mem_map]
        filter_upwards [(continuous_subtype_val.tendsto z).eventually (hfrom v z.1 hv hz O hO),
          (hN.preimage continuous_subtype_val).mem_nhds hz] with z' hz' hz'N
        obtain ⟨w, hw⟩ := hdisc z'.1 hz'N z'.2.1 z'.2.2
        rw [mem_preimage, hg w z' hw]
        exact hz' w hw }
  have hu' : (θ u).1 = ξ₀ := hf u ξ₀ hu hξ₀
  have : FiniteDimensional ℝ (fderiv ℝ F (θ u).1).ker := by rw [hu']; infer_instance
  exact exists_chart_of_zeroSet hr hU hF θ (u := u) ⟨ξ₀, hξ₀, hu⟩ (by rw [hu']; exact hsurj)
    (by rw [hu']; exact hn)

end FloerAnalysis
