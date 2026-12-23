/-
Generalized generators of a bordered diagram and its generators.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.GeneratorPoints

/-!
# Generalized generators

A generalized generator of a bordered diagram of genus `g` is a tuple of `g` points, as a generator
is.  It may have several points on one α-arc; if it has not, it is a generator.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.exists_generalizedGenerator_iff`: generalized generators
  are sets of `g` points.
* `BorderedFloer.AnalyticBorderedDiagram.exists_generalized_eq_iff`: which of them are generators.
-/

open Set

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **The generalized generators of a bordered diagram** of genus `g` are the sets of `g` points on
its α-curves with exactly one on each β-circle and exactly one on each α-circle. -/
theorem exists_generalizedGenerator_iff {x : Set H.Surface} :
    (∃ y : H.GeneralizedGenerator, y.1 = x) ↔
      x.encard = H.genus ∧ x ⊆ H.alphaSet \ {H.puncture} ∧
        (∀ j, ∃! a, a ∈ x ∧ a ∈ range (H.beta j)) ∧ ∀ i, ∃! a, a ∈ x ∧ a ∈ range (H.alpha i) := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨h, hβ, hα⟩ := y.2
    exact ⟨inter_eq_left.2 (h.trans inter_subset_right) ▸ encard_inter_betaSet hβ,
      h.trans inter_subset_left, hβ, hα⟩
  · rintro ⟨h, hα, hβ, h'⟩
    have hx : x ∩ H.betaSet = x :=
      ((finite_of_encard_eq_coe h).inter_of_left _).eq_of_subset_of_encard_le inter_subset_left
        (h.trans (encard_inter_betaSet hβ).symm).le
    exact ⟨⟨x, subset_inter hα (inter_eq_left.1 hx), hβ, h'⟩, rfl⟩

/-- **A generalized generator is a generator** exactly when it has at most one point on each
α-arc. -/
theorem exists_generalized_eq_iff {x : H.GeneralizedGenerator} :
    (∃ y : H.Generator, y.generalized = x) ↔ ∀ i, (x.1 ∩ range (H.arc i)).Subsingleton :=
  ⟨fun ⟨y, hy⟩ => hy ▸ y.2.2.2.2, fun h => ⟨⟨x.1, x.2.1, x.2.2.1, x.2.2.2, h⟩, rfl⟩⟩

end BorderedFloer.AnalyticBorderedDiagram
