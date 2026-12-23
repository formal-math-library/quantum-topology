/-
Good surfaces from nice ones.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Exists
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.CircleWindow
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.FingerWindow
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Regions

/-!
# Good surfaces from nice ones

A surface with bad curves and reaching curves has a thin window around bad curves after shortening
its fibres: at the circles of an annulus when some bad curve lies in one, and otherwise at a bad
curve in `R₊` or `R₋`.  Removing the bad curves one window at a time turns a nice surface into a
good one with the same decomposition and the same outer classes.

## Main results

* `Sutured.GoodSurface.exists_finger_window`: the window.
* `Sutured.DecomposingSurface.exists_isGood`: good surfaces from nice ones.

Route: Juhász, *Floer homology and surface decompositions*, Lemma 4.5: finger moves across the
sutures at the curves of `S` that miss `R₊` or `R₋`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'}

namespace GoodSurface

/-- **Finger windows:** a surface with reaching curves and some bad curve has a thin window around
bad curves after shortening its fibres. -/
theorem exists_finger_window (hT : γ.tori = ∅) (S : DecomposingSurface γ)
    (hR : HasReachingCurves S) (hbad : (badCurves S).Nonempty) (h : S.IsDecomposition γ') :
    ∃ (S₁ : DecomposingSurface γ) (W : Window S₁),
      ((∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty) →
        ∀ x : S₁.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S₁.Surface).Nonempty) ∧
      (badCurves S₁).ncard ≤ (badCurves S).ncard ∧ HasReachingCurves S₁ ∧
      S₁.IsDecomposition γ' ∧ (∀ s, S₁.IsOuter s ↔ S.IsOuter s) ∧
      W.width ≤ fingerWidth ∧ W.IsAroundBadCurves := by
  by_cases hc : ∃ i, ∃ C ∈ badCurves S, C ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
  · exact exists_finger_window_of_circle S hT hR hc h
  have hpart : ∀ C ∈ badCurves S, ∃ σ : ℤˣ, C ⊆ signedPart γ σ \ γ.annuli := fun C hC => by
    rcases badCurve_position S hT hC with hp | hm | ⟨i, hi, -⟩
    · exact ⟨1, by rwa [signedPart_one]⟩
    · exact ⟨-1, by rwa [signedPart_neg_one]⟩
    · exact absurd ⟨i, C, hC, hi⟩ hc
  have hfree : ∀ i, ∀ C ∈ badCurves S,
      Disjoint C (γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) := fun i C hC => by
    obtain ⟨σ, hσ⟩ := hpart C hC
    refine disjoint_left.2 fun q hq hqi => (hσ hq).2 ?_
    obtain ⟨p, hp, rfl⟩ := hqi
    exact mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩
  obtain ⟨C, hC⟩ := hbad
  obtain ⟨σ, hσ⟩ := hpart C hC
  obtain ⟨S₁, W, hne, hcard, hR₁, hdec, hout, hw, hlev, hW⟩ :=
    exists_finger_window_of_signedPart S hT hfree hR σ ⟨C, hC, hσ⟩ h
  refine ⟨S₁, W, hne, hcard, hR₁, hdec, hout, hw, ?_⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact Or.inl ⟨by simpa using hlev, fun x y hy => by simpa using hW x y hy⟩
  · exact Or.inr (Or.inl ⟨by simpa using hlev, fun x y hy => by simpa using hW x y hy⟩)

end GoodSurface

/-- **Good surfaces from nice ones:** along a nice surface in a balanced sutured manifold there is
a good surface with the same decomposition and the same outer classes. -/
theorem DecomposingSurface.exists_isGood {S : DecomposingSurface γ} (hγ : γ.IsBalanced)
    (hS : S.IsNice) (h : S.IsDecomposition γ') :
    ∃ S' : DecomposingSurface γ, S'.IsGood ∧ S'.IsDecomposition γ' ∧
      ∀ s, S'.IsOuter s ↔ S.IsOuter s :=
  GoodSurface.exists_isGood_of_windows hγ
    (fun S₀ hR hbad h₀ => GoodSurface.exists_finger_window hγ.tori_eq_empty S₀ hR hbad h₀) S hS.1
    (GoodSurface.hasReachingCurves_of_isNice S hγ hS) h

end Sutured
