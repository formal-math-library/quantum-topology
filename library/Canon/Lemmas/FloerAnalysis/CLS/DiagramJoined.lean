/-
Generators of a pointed diagram are joined by classes when the circles span the loops.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.CLS.GeneratorsJoined

/-!
# The generators of a diagram are joined by classes

Let every loop of the surface of a pointed diagram pair with the maps to the circle as an
integral combination of the circles.  Then two generators are joined by a class, and periodic
domains make its multiplicities at all the basepoints equal: zero, with two circles or more in
each family.  With one circle in each family the value at the basepoints is a common constant.

## Main results

* `FloerAnalysis.PointedDiagram.exists_isDomain_of_span`: one multiplicity at all basepoints.
* `FloerAnalysis.PointedDiagram.exists_isWFree_of_span`: multiplicity zero.
-/

open Set Metric Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Real

noncomputable section

namespace FloerAnalysis

namespace PointedDiagram

variable {D : PointedDiagram}

/-- **Generators are joined.**  When every loop pairs with the maps to the circle as a combination
of the circles, two generators are joined by a class with one multiplicity at all basepoints. -/
theorem exists_isDomain_of_span
    (hspan : ∀ c : C(Circle, D.Surface), ∃ n m : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
      Circle.degree (u.comp c) =
        ∑ i, n i * Circle.degree (u.comp ⟨D.lower i, D.isCurveFamily_lower.continuous i⟩) +
          ∑ i, m i * Circle.degree (u.comp ⟨D.upper i, D.isCurveFamily_upper.continuous i⟩))
    (x y : D.Generator) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ) (c : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        ∀ m, f (D.w m) = c := by
  have hd : 2 ≤ D.d ∨ (D.d = 1 ∧ D.genus ≤ 1) := by
    rcases Nat.lt_or_ge D.d 2 with h | h
    · have h1 : D.d = 1 := by have := D.d_pos; omega
      exact Or.inr ⟨h1, D.genus_le_one h1⟩
    · exact Or.inl h
  obtain ⟨φ⟩ := exists_whitneyClass_of_span D.isOfType hd D.isCurveFamily_lower
    D.isCurveFamily_upper hspan x.2 y.2
  rcases hd with hd | ⟨hd, -⟩
  · obtain ⟨ψ, f, hf, hw⟩ := exists_isDomain_apply_w hd φ fun _ => 0
    exact ⟨ψ, f, 0, hf, hw⟩
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨g, hg, hgw⟩ := D.exists_isPeriodicDomain_apply_w fun m => -f (D.w m)
    obtain ⟨χ, c, hχ⟩ := exists_isDomain_add_of_isPeriodicDomain hd y.2 hg
    exact ⟨_, _, c, isDomain_juxtapose x.2 y.2 y.2 hf hχ, fun m => by simp [hgw]⟩

/-- With two circles or more in each family the multiplicities can be made zero. -/
theorem exists_isWFree_of_span (hd : 2 ≤ D.d)
    (hspan : ∀ c : C(Circle, D.Surface), ∃ n m : Fin D.d → ℤ, ∀ u : C(D.Surface, Circle),
      Circle.degree (u.comp c) =
        ∑ i, n i * Circle.degree (u.comp ⟨D.lower i, D.isCurveFamily_lower.continuous i⟩) +
          ∑ i, m i * Circle.degree (u.comp ⟨D.upper i, D.isCurveFamily_upper.continuous i⟩))
    (x y : D.Generator) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ := by
  obtain ⟨φ, f, c, hf, -⟩ := exists_isDomain_of_span hspan x y
  obtain ⟨ψ, g, hg, hw⟩ := exists_isDomain_apply_w hd φ fun _ => 0
  exact ⟨ψ, (hg.isWFree_iff fun m => D.w_notMem m).2 hw⟩

end PointedDiagram

end FloerAnalysis
