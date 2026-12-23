/-
Handleslide invariance from quadruples for both directions and invariance under isotopy.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.SlideReduction

/-!
# From quadruples to invariance

When both a slide and its reverse have a quadruple whose pairs are isotopic to the two diagrams
and which has the facts for some paths in any generic sets, invariance under isotopy gives that
the hat complexes are equivalent for generic paths.

## Main results

* `FloerAnalysis.HS.HasSlideQuadruple`: what the construction of a quadruple delivers.
* `FloerAnalysis.HS.areEquivalentForGenericPaths_of_hasSlideQuadruple`: the equivalence.
-/

noncomputable section

open scoped Manifold
open HeegaardFloer Set

namespace FloerAnalysis.HS

/-- A quadruple for the slide from `D` to `D'`: its pairs `(0, 1)` and `(0, 2)` are admissible and
isotopic to the two diagrams away from the marked points, the second is filtered when the first
is, and in any two generic sets of paths of these pairs some paths serve with the facts of a
handleslide. -/
def HasSlideQuadruple (D : PointedDiagram) (z : Finset D.Surface) (D' : PointedDiagram)
    (z' : Finset D'.Surface) : Prop :=
  ∃ (Q : MultiDiagram 4) (Δ : MultiAnalyticData Q) (u : Finset Q.Surface),
    (D.IsIsotopic (z : Set D.Surface) (Q.pair 0 1 (by decide)) (u : Set Q.Surface) ∧
      (Q.pair 0 1 (by decide)).IsAdmissible) ∧
    (D'.IsIsotopic (z' : Set D'.Surface) (Q.pair 0 2 (by decide)) (u : Set Q.Surface) ∧
      (Q.pair 0 2 (by decide)).IsAdmissible) ∧
    ((Q.pair 0 1 (by decide)).VanishesOnPeriodic u →
      (Q.pair 0 2 (by decide)).VanishesOnPeriodic u) ∧
    ∀ P₁ P₂ : (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
        TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop,
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath P₁ →
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath P₂ →
        ∃ J K θ, P₁ (J 0 1) ∧ P₂ (J 0 2) ∧ QuadrupleFacts Q u J K θ

/-- Equivalence for generic paths keeps the filtering. -/
theorem vanishesOnPeriodic_iff_of_areEquivalent {D D' : PointedDiagram} {z : Finset D.Surface}
    {z' : Finset D'.Surface} {data : AnalyticData D} {data' : AnalyticData D'}
    (h : AreHatEquivalentForGenericPaths data z data' z') :
    D.VanishesOnPeriodic z ↔ D'.VanishesOnPeriodic z' := by
  obtain ⟨P, P', hP, hP', he⟩ := h
  obtain ⟨J, -, -, hJ⟩ := data.exists_generic_near_complexStructure hP Filter.univ_mem
  obtain ⟨J', -, -, hJ'⟩ := data'.exists_generic_near_complexStructure hP' Filter.univ_mem
  obtain ⟨-, h₁, h₂⟩ := he _ _ hJ hJ'
  exact ⟨fun hv => (h₁ hv).1, fun hv => (h₂ hv).1⟩

/-- **Quadruples for both directions give equivalence.** -/
theorem areEquivalentForGenericPaths_of_hasSlideQuadruple
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    {D D' : PointedDiagram} {z : Finset D.Surface} {z' : Finset D'.Surface}
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hz' : ∀ p ∈ z', ∀ i, p ∉ range (D'.lower i) ∪ range (D'.upper i))
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) (h : HasSlideQuadruple D z D' z')
    (h' : HasSlideQuadruple D' z' D z) (data : AnalyticData D) (data' : AnalyticData D') :
    AreHatEquivalentForGenericPaths data z data' z' := by
  obtain ⟨Q, Δ, u, ⟨i₁, a₁⟩, ⟨i₂, a₂⟩, hv, hf⟩ := h
  obtain ⟨Q', Δ', u', ⟨i₁', a₁'⟩, ⟨i₂', a₂'⟩, hv', hf'⟩ := h'
  have e₁ := hiso _ _ _ _ hz hD a₁ i₁ data (Δ.pairData 0 1 (by decide))
  have e₂ := hiso _ _ _ _ hz' hD' a₂ i₂ data' (Δ.pairData 0 2 (by decide))
  have e₁' := hiso _ _ _ _ hz' hD' a₁' i₁' data' (Δ'.pairData 0 1 (by decide))
  have e₂' := hiso _ _ _ _ hz hD a₂' i₂' data (Δ'.pairData 0 2 (by decide))
  have g₁ := vanishesOnPeriodic_iff_of_areEquivalent e₁
  have g₂ := vanishesOnPeriodic_iff_of_areEquivalent e₂
  have g₁' := vanishesOnPeriodic_iff_of_areEquivalent e₁'
  have g₂' := vanishesOnPeriodic_iff_of_areEquivalent e₂'
  obtain ⟨S', S, hS', hS, he⟩ := exists_rankLE_of_quadruple Δ' e₁' e₂'
    ⟨hv', fun h => g₁'.1 (g₂.2 (hv (g₁.1 (g₂'.2 h))))⟩ hf'
  exact areEquivalentForGenericPaths_of_rankLE
    (exists_rankLE_of_quadruple Δ e₁ e₂
      ⟨hv, fun h => g₁.1 (g₂'.2 (hv' (g₁'.1 (g₂.2 h))))⟩ hf)
    ⟨S', S, hS', hS, fun J' J h1 h2 => (he J' J h1 h2).1⟩

end FloerAnalysis.HS
