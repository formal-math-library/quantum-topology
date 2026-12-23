/-
A killed circle off a complete system bounds a disc in the capped surface.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.LoopCocycle
import Canon.Lemmas.Sutured.Slides.CapReturn

/-!
# Discs of killed circles

An embedded circle of a surface that misses a family of circles and is killed by it is
null-homotopic in the capped surface, so it bounds an embedded disc there.

## Main results

* `Sutured.Slides.Capping.exists_disc_of_detecting`: the same for one detecting cocycle.
* `Sutured.Slides.Capping.exists_disc_of_killed`: a circle of the capped surface with a potential
  of every local cocycle bounds a disc.
* `Sutured.Slides.Capping.exists_disc_of_isKilledBy`: killed circles bound discs.
-/

open Set Filter Topology Function Canon FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides.Capping

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} {γ : Fin n → Circle → X}
  (C : Capping γ)

/-- The capped surface has plane charts. -/
theorem hasPlaneCharts : HasPlaneCharts C.Surface :=
  fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩

/-- For a cocycle that detects null-homotopy, a circle of the capped surface with a potential
bounds a disc. -/
theorem exists_disc_of_detecting {G : Type} [Group G] {ψ : C.Surface → C.Surface → G}
    (hdetect : ∀ F : C(Circle, C.Surface),
      (∃ ν : ℝ → G, IsLocalCocycle.Follows ψ (fun t => F (Circle.exp (2 * Real.pi * t))) ν ∧
        Periodic ν 1) → F.Nullhomotopic)
    {c : C(Circle, C.Surface)} (hi : Injective c) (h : Killed ψ (range c)) :
    ∃ g : ℂ → C.Surface, IsDiscMap g ∧ g '' Metric.sphere 0 1 = range c := by
  obtain ⟨u, hu⟩ := h.exists_follows c.continuous fun z => mem_range_self z
  refine exists_isDiscMap_of_nullhomotopic C.hasPlaneCharts c hi
    (hdetect c ⟨_, hu.comp (f := fun t : ℝ => Circle.exp (2 * Real.pi * t))
      (Circle.exp.continuous.comp (by fun_prop)), fun t => ?_⟩)
  simp [mul_add]

/-- A circle of the capped surface on which every local cocycle has a potential bounds a disc. -/
theorem exists_disc_of_killed {c : C(Circle, C.Surface)} (hi : Injective c)
    (h : ∀ (G : Type) [Group G] (ψ : C.Surface → C.Surface → G), IsLocalCocycle ψ →
      Killed ψ (range c)) :
    ∃ g : ℂ → C.Surface, IsDiscMap g ∧ g '' Metric.sphere 0 1 = range c := by
  obtain ⟨G, _, ψ, hψ, hdetect⟩ := exists_nullDetecting C.hasPlaneCharts
  exact C.exists_disc_of_detecting hdetect hi (h G ψ hψ)

/-- An embedded circle off the circles and killed by them bounds a disc in the capped surface. -/
theorem exists_disc_of_isKilledBy [T2Space X] {c : Circle → X} (hc : IsEmbedding c)
    (hd : range c ⊆ (⋃ i, range (γ i))ᶜ)
    (hk : IsKilledBy (fun i => range (γ i)) (range c)) :
    ∃ g : ℂ → C.Surface, IsDiscMap g ∧ g '' Metric.sphere 0 1 = range (C.incl ∘ c) :=
  C.exists_disc_of_killed
    (c := ⟨C.incl ∘ c, C.contMDiffOn_incl.continuousOn.comp_continuous hc.continuous
      fun z => hd (mem_range_self z)⟩)
    (fun _ _ h => hc.injective (C.injOn_incl (hd (mem_range_self _)) (hd (mem_range_self _)) h))
    fun _ _ ψ hψ => by
      have h := C.killed_image_incl hψ hd hk
      rwa [← range_comp] at h

end Sutured.Slides.Capping

end
