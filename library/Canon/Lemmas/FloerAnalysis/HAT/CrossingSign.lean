/-
Alternating sums at a crossing in charts with the complex orientation.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeOrientation

/-!
# Alternating sums and the orientation

The alternating sum of a function on the regions over the quarters at a crossing changes sign with
the orientation of the chart.  So a crossing chart that induces the complex orientation gives the
sum of a positive straightening.

## Main results

* `FloerAnalysis.CodeOrientation.alternatingSum_eq_of_localSign`: the sum.
-/

noncomputable section

open Set Metric Filter Topology HeegaardFloer Manifold3

namespace FloerAnalysis.CodeOrientation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A B : Set X} {n : X → ℤ} {p : X}
  {c : OpenPartialHomeomorph (univ : Set X) ℂ} {Ψ : OpenPartialHomeomorph X ℂ}

/-- **At a crossing the alternating sum in a chart with the complex orientation** is that of a
positive chart. -/
theorem alternatingSum_eq_of_localSign
    (hn : ∀ q ∉ A ∪ B, ∀ q' ∈ connectedComponentIn (A ∪ B)ᶜ q, n q' = n q)
    (hc : IsCrossingChart univ A B p c)
    (hs : Complex.localSign (fun z => chartAt ℂ p (c.symm z : X)) 0 = 1)
    (hΨ : IsStraightening 1 p Ψ)
    (hax : ∀ q ∈ Ψ.source, (q ∈ A ↔ (Ψ q).im = 0) ∧ (q ∈ B ↔ (Ψ q).re = 0)) :
    CornerChart.alternatingSum n c = CornerChart.alternatingSum n (CornerChart.onUniv Ψ) := by
  have hc' := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  obtain ⟨r, e₁, e₂, hr, hr1, h₁, h₂, hT⟩ := CornerChart.exists_signs hc hc'
  set φ := chartAt ℂ p
  set D : ℂ → X := fun z => (c.symm z : X)
  set T : ℂ → ℂ := fun z => Ψ (D z)
  have hsrc : ∀ z ∈ ball (0 : ℂ) r, D z ∈ Ψ.source := fun z hz => by
    simpa [CornerChart.onUniv] using (hT z hz).1
  have hdc : ContinuousOn D (ball 0 1) := by
    rw [← hc.1]
    exact continuous_subtype_val.comp_continuousOn c.continuousOn_symm
  have hdi : InjOn D (ball 0 1) := hc.1 ▸ Subtype.val_injective.comp_injOn c.symm.injOn
  have hTc : ContinuousOn T (ball 0 r) :=
    Ψ.continuousOn.comp (hdc.mono (ball_subset_ball hr1)) hsrc
  have hTi : InjOn T (ball 0 r) := fun z hz z' hz' e =>
    hdi (ball_subset_ball hr1 hz) (ball_subset_ball hr1 hz')
      (Ψ.injOn (hsrc z hz) (hsrc z' hz') e)
  have hT0 : T 0 = 0 := (congrArg Ψ hc.2.1).trans hΨ.map_self
  have hsT := localSign_eq_mul hr hTc hTi hT0 h₁ h₂
    (fun z hz => (hT z hz).2.1) fun z hz => (hT z hz).2.2
  have h1 : Complex.localSign (φ ∘ Ψ.symm) 0 = 1 := by
    refine Complex.localSign_eq_one_of_hasFDerivAt
      ((hΨ.contDiffOn.differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt ?_
      (hΨ.det_pos 0 (mem_ball_self one_pos))
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    exact hΨ.contDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)
  have hinj : InjOn (φ ∘ Ψ.symm) (ball 0 1) := fun z hz z' hz' e => by
    rw [← hΨ.target_eq] at hz hz'
    exact Ψ.symm.injOn hz hz'
      (φ.injOn (hΨ.source_subset (Ψ.map_target hz)) (hΨ.source_subset (Ψ.map_target hz')) e)
  have hcomp := Complex.localSign_comp isOpen_ball hTc hTi isOpen_ball hΨ.contDiffOn.continuousOn
    hinj (mem_ball_self hr) (hT0.symm ▸ mem_ball_self one_pos)
  rw [hT0, h1, one_mul, hsT] at hcomp
  have hsign : Complex.localSign ((φ ∘ Ψ.symm) ∘ T) 0 = 1 := by
    rw [← hs]
    refine Complex.localSign_congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    show φ (Ψ.symm (Ψ _)) = _
    rw [Ψ.left_inv (hsrc z hz)]
  rw [hsign] at hcomp
  have he : e₁ * e₂ = 1 := by exact_mod_cast hcomp.symm
  have hq := CornerChart.apply_quadrantPoint_eq hn hc hc' hr h₁ h₂ hT
  simp only [CornerChart.alternatingSum, hq]
  rw [CornerChart.alternate_quarterFlip h₁ h₂
    fun j => n (quadrantPoint (CornerChart.onUniv Ψ) j), he, one_mul]

end FloerAnalysis.CodeOrientation

end
