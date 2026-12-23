import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Flows that translate a compact set along segments

If a smooth field `w` is constant along the segments `[z, z + w z]` for `z` in a compact set, then
a cut-off of `w` near these segments has a compactly supported flow which moves every such point
along its segment with constant speed. These flows are the ambient isotopies behind the finger
and Whitney moves of immersed discs.
-/

open Set LipschitzFlow
open scoped ContDiff Topology

namespace DiscEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A one-parameter group of diffeomorphisms, supported in a compact subset of a given open set,
which translates each point `z` of a compact set `P` by `t • w z` for `t ∈ [0, 1]` and fixes all
zeros of `w`. -/
theorem exists_translationFlow {w : E → E} (hw : ContDiff ℝ ∞ w) {P : Set E} (hP : IsCompact P)
    {U : Set E} (hU : IsOpen U) (hseg : ∀ z ∈ P, ∀ r ∈ Icc (0 : ℝ) 1, z + r • w z ∈ U)
    (hconst : ∀ z ∈ P, ∀ r ∈ Icc (0 : ℝ) 1, w (z + r • w z) = w z) :
    ∃ (C : Set E) (Θ : ℝ → E → E), IsCompact C ∧ C ⊆ U ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ (∀ t, ∀ x ∉ C, Θ t x = x) ∧
      (∀ z ∈ P, ∀ t ∈ Icc (0 : ℝ) 1, Θ t z = z + t • w z) ∧
      ∀ t z, w z = 0 → Θ t z = z := by
  set K := (fun p : E × ℝ => p.1 + p.2 • w p.1) '' (P ×ˢ Icc (0 : ℝ) 1) with hKdef
  have hwc := hw.continuous
  have hK : IsCompact K := (hP.prod isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact hseg _ hp.1 _ hp.2
  obtain ⟨O, hO, hKO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := RibbonGraphB.exists_contDiff_cutoff hK hO.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKO)
  set v : E → E := fun x => χ x • w x with hv
  have hvs : ContDiff ℝ ∞ v := hχ.smul hw
  have hvO : ∀ x ∉ O, v x = 0 := fun x hx => by simp [hv, (hχ0 x hx).self_of_nhds]
  have hvc : HasCompactSupport v :=
    HasCompactSupport.intro hOc fun x hx => hvO x fun h => hx (subset_closure h)
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hvs hvc
  obtain ⟨L, B, hL, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hvs.of_le (by simp)) hvc
  refine ⟨closure O, Θ, hOc, hOU, hΘ, h0, hadd,
    fun t x hx => hfix t x (hvO x fun h => hx (subset_closure h)), fun z hz t ht => ?_,
    fun t z hz => hfix t z (by simp [hv, hz])⟩
  have hline : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => z + r • w z) (v (z + r • w z)) r := by
    intro r hr
    have h1 : χ (z + r • w z) = 1 := (hχ1 _ ⟨(z, r), ⟨hz, hr⟩, rfl⟩).self_of_nhds
    simpa [hv, h1, hconst z hz r hr] using ((hasDerivAt_id r).smul_const (w z)).const_add z
  exact ODE_solution_unique (v := fun _ => v) (fun _ => hL)
    (f := fun r => Θ r z) (g := fun r => z + r • w z)
    (fun r _ => (hd r z).continuousAt.continuousWithinAt)
    (fun r _ => (hd r z).hasDerivWithinAt)
    (fun r hr => (hline r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hline r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (by simp [h0]) ht

end DiscEmbedding
