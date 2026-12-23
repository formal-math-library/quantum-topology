/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights

/-!
# The signs of periodic domains in admissible bordered diagrams

A bordered diagram is admissible if every periodic domain other than zero has a positive and a
negative multiplicity, and provincially admissible if this holds for those that vanish next to the
boundary.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.isAdmissible_iff_exists_pos_and_neg`,
  `BorderedFloer.AnalyticBorderedDiagram.isProvinciallyAdmissible_iff_exists_pos_and_neg`.
-/

open Set

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- If the functions of a class with no negative value on a set vanish there, and the class contains
the negatives of its members, then those that do not vanish have values of both signs. -/
theorem forall_eq_zero_iff_exists_pos_and_neg {α : Type*} {P : (α → ℤ) → Prop} {s : Set α}
    (hP : ∀ n, P n → P fun y => -n y) : (∀ n, P n → (∀ y ∈ s, 0 ≤ n y) → ∀ y ∈ s, n y = 0) ↔
      ∀ n, P n → (∃ y ∈ s, n y ≠ 0) → (∃ y ∈ s, 0 < n y) ∧ ∃ y ∈ s, n y < 0 := by
  refine ⟨fun h n hn ⟨y, hy, hne⟩ => ⟨?_, ?_⟩, fun h n hn h₀ y hy => ?_⟩
  · by_contra! hpos
    exact hne (neg_eq_zero.1 (h _ (hP n hn) (fun z hz => neg_nonneg.2 (hpos z hz)) y hy))
  · by_contra! hneg
    exact hne (h n hn hneg y hy)
  · by_contra hne
    obtain ⟨z, hz, hlt⟩ := (h n hn ⟨y, hy, hne⟩).2
    exact hlt.not_ge (h₀ z hz)

/-- **A bordered diagram is admissible** if and only if every periodic domain other than zero has a
positive and a negative multiplicity. -/
theorem isAdmissible_iff_exists_pos_and_neg : H.IsAdmissible ↔
    ∀ n, H.IsPeriodicDomain n → (∃ y ∉ H.alphaSet ∪ H.betaSet, n y ≠ 0) →
      (∃ y ∉ H.alphaSet ∪ H.betaSet, 0 < n y) ∧ ∃ y ∉ H.alphaSet ∪ H.betaSet, n y < 0 :=
  forall_eq_zero_iff_exists_pos_and_neg (s := (H.alphaSet ∪ H.betaSet)ᶜ) fun _ =>
    HeegaardFloer.isPeriodicDomain_neg

/-- **A bordered diagram is provincially admissible** if and only if every periodic domain other
than zero that vanishes next to the boundary has a positive and a negative multiplicity. -/
theorem isProvinciallyAdmissible_iff_exists_pos_and_neg : H.IsProvinciallyAdmissible ↔
    ∀ n, H.IsPeriodicDomain n → (∀ y ∈ H.endChart.source \ H.alphaSet, n y = 0) →
      (∃ y ∉ H.alphaSet ∪ H.betaSet, n y ≠ 0) →
        (∃ y ∉ H.alphaSet ∪ H.betaSet, 0 < n y) ∧ ∃ y ∉ H.alphaSet ∪ H.betaSet, n y < 0 := by
  have h := forall_eq_zero_iff_exists_pos_and_neg (s := (H.alphaSet ∪ H.betaSet)ᶜ)
    (P := fun n => H.IsPeriodicDomain n ∧ ∀ y ∈ H.endChart.source \ H.alphaSet, n y = 0)
    fun n hn => ⟨HeegaardFloer.isPeriodicDomain_neg hn.1, fun y hy => neg_eq_zero.2 (hn.2 y hy)⟩
  simp only [and_imp] at h
  exact h

end BorderedFloer.AnalyticBorderedDiagram
