/-
The Euler characteristic of a curve in the class of two consecutive curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelIndex

/-!
# The Euler characteristic of the glued class

An embedded curve in the sum of the classes of two consecutive embedded curves, with their chords
one list after the other, has a source of the Euler characteristic of theirs glued along the
punctures at which they meet.

## Main results

* `BorderedFloer.Strips.eulerCharacteristic_add`: with the class given off the curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer AlgebraicTopology

noncomputable section

namespace BorderedFloer.Strips

open Adjunction (maslovNumber)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X₁ : Type} [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace 2) X₁]
  {X₂ : Type} [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  {J J' : H.StructureFamily} {x y z : H.Generator}
  {ρs₁ ρs₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {N : Set H.Surface} {V : H.Surface → ℂ}
  {Pm₁ Pp₁ E₁ : Set X₁} {u₁ : X₁ → H.Surface} {v₁ : X₁ → ℂ} {n₁ : H.Surface → ℤ}
  {Pm₂ Pp₂ E₂ : Set X₂} {u₂ : X₂ → H.Surface} {v₂ : X₂ → ℂ} {n₂ : H.Surface → ℤ}
  {Pm Pp E : Set Y} {u : Y → H.Surface} {v : Y → ℂ}

omit [ChartedSpace (EuclideanHalfSpace 2) Y] [TopologicalSpace Y] in
/-- A domain is determined off the curves. -/
theorem isDomain_of_eqOn {n n' : H.Surface → ℤ} (hn : H.IsDomain u n)
    (heq : EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ) : H.IsDomain u n' := by
  obtain ⟨hconst, B, hB, hnB⟩ := hn
  refine ⟨fun a ha b hb => ?_, B, hB, fun a ha => ?_⟩
  · rw [← heq ha, ← heq (connectedComponentIn_subset _ _ hb), hconst a ha b hb]
  · rw [← heq fun h => ha (.inl h), hnB a ha]

/-- **The glued Euler characteristic.** -/
theorem eulerCharacteristic_add (hN : N ∈ 𝓝 H.puncture) (hV : IsAngularField H V)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hJ' : (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (h₁ : H.IsEmbeddedCurve J x z ρs₁ Pm₁ Pp₁ E₁ u₁ v₁)
    (h₂ : H.IsEmbeddedCurve J z y ρs₂ Pm₂ Pp₂ E₂ u₂ v₂)
    (h : H.IsEmbeddedCurve J' x y (ρs₁ ++ ρs₂) Pm Pp E u v) (hn₁ : H.IsDomain u₁ n₁)
    (hn₂ : H.IsDomain u₂ n₂) {n : H.Surface → ℤ} (hn' : H.IsDomain u n)
    (hsum : EqOn n (n₁ + n₂) (H.alphaSet ∪ H.betaSet)ᶜ) :
    eulerCharacteristic Y =
      eulerCharacteristic X₁ + eulerCharacteristic X₂ - H.genus := by
  classical
  have hn := isDomain_of_eqOn hn' hsum
  have hs := isSimpleCurve_of_isCurve h
  have hs₁ := isSimpleCurve_of_isCurve h₁
  have hs₂ := isSimpleCurve_of_isCurve h₂
  obtain ⟨m, hm⟩ := (hs.exists_quadrantSums hJ' hn).2
  obtain ⟨m₁, hm₁⟩ := (hs₁.exists_quadrantSums hJ hn₁).2
  obtain ⟨m₂, hm₂⟩ := (hs₂.exists_quadrantSums hJ hn₂).2
  have e := hs.embeddedIndex_eq_of_adjunction (D := 0) hn hm
    (by simpa using Adjunction.adjunction_of_isCurve h hN hJ' hV hn hm)
  have e₁ := hs₁.embeddedIndex_eq_of_adjunction (D := 0) hn₁ hm₁
    (by simpa using Adjunction.adjunction_of_isCurve h₁ hN hJ hV hn₁ hm₁)
  have e₂ := hs₂.embeddedIndex_eq_of_adjunction (D := 0) hn₂ hm₂
    (by simpa using Adjunction.adjunction_of_isCurve h₂ hN hJ hV hn₂ hm₂)
  have hadd := embeddedIndex_add hN hJ
    (show _ ∈ H.curves J x z n₁ ρs₁ from ⟨X₁, _, _, Pm₁, Pp₁, E₁, u₁, v₁, h₁, hn₁, rfl⟩)
    (show _ ∈ H.curves J z y n₂ ρs₂ from ⟨X₂, _, _, Pm₂, Pp₂, E₂, u₂, v₂, h₂, hn₂, rfl⟩)
  have hM : maslovNumber H V (n₁ + n₂) x y =
      maslovNumber H V n₁ x z + maslovNumber H V n₂ z y := by
    have := maslovNumber_sum hV ![x, z, y] ![n₁, n₂] (n₀ := n₁ + n₂)
      (by simp [Fin.sum_univ_two, EqOn])
    simpa [Fin.sum_univ_two] using this
  rw [hs.eulerCharacteristic_eq, hs₁.eulerCharacteristic_eq, hs₂.eulerCharacteristic_eq]
  rw [hadd, e₁, e₂, eulerMeasure_add, hM, List.length_append] at e
  push_cast at e
  have key : (ramification H Pm₁ Pp₁ v₁ {c | c.re ∈ Ioo (0 : ℝ) 1} : ℚ) +
      ramification H Pm₂ Pp₂ v₂ {c | c.re ∈ Ioo (0 : ℝ) 1} =
      ramification H Pm Pp v {c | c.re ∈ Ioo (0 : ℝ) 1} := by linarith
  have : ramification H Pm₁ Pp₁ v₁ {c | c.re ∈ Ioo (0 : ℝ) 1} +
      ramification H Pm₂ Pp₂ v₂ {c | c.re ∈ Ioo (0 : ℝ) 1} =
      ramification H Pm Pp v {c | c.re ∈ Ioo (0 : ℝ) 1} := by exact_mod_cast key
  omega

end BorderedFloer.Strips
