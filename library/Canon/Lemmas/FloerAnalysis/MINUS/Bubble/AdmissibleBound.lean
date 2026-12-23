/-
Admissibility bounds the non-negative domains with given multiplicities at the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Finiteness

/-!
# Domains with given multiplicities in an admissible diagram

In an admissible diagram the domains of classes between two generators that have given
multiplicities at all the basepoints and are non-negative at the marked points differ by periodic
domains, so their values at the marked points are finitely many.

## Main result

* `FloerAnalysis.AnalyticData.exists_domain_bound`: the bound.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.AnalyticData

variable {D : PointedDiagram}

/-- **The bound.**  In an admissible diagram the domains that are non-negative at the marked
points and have given values at the basepoints are bounded at the marked points. -/
theorem exists_domain_bound (A : AnalyticData D) (hadm : D.IsAdmissible) (x y : D.Generator)
    (n : Fin D.k → ℤ) :
    ∃ L : ℕ, ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ z ∈ A.marked, 0 ≤ f z) → (∀ i, f (D.w i) = n i) →
        ∀ z ∈ A.marked, f z ≤ (L : ℤ) := by
  obtain ⟨J₀, ⟨hfin, hoff, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have : Finite A.marked := hfin.to_subtype
  have hcirc : Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper =
      ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
    rw [Manifold3.circleSet, Manifold3.circleSet, iUnion_union_distrib]
    rfl
  let κ := {g : A.marked → ℤ // ∃ (φ : WhitneyClass (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1) (f : D.Surface → ℤ),
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ (∀ z ∈ A.marked, 0 ≤ f z) ∧
      (∀ i, f (D.w i) = n i) ∧ g = fun z : A.marked => f z.1}
  choose φ f hf hpos hw hg using fun g : κ => g.2
  have hκ : Finite κ := by
    refine finite_of_nonneg_domain hfin (hcirc ▸ hoff) A.meetsEveryRegion hadm f
      (fun g g' => D.isPeriodicDomain_sub (hf g) (hf g') fun i => (hw g i).trans (hw g' i).symm)
      hpos fun g => ?_
    refine (finite_singleton g).subset fun g' hg' => Subtype.ext ?_
    rw [hg g', hg g]
    exact funext fun z => hg' z.2
  obtain ⟨L, hL⟩ := Finite.exists_le fun q : κ × A.marked => (q.1.1 q.2).toNat
  exact ⟨L, fun ψ h hh hnn hhw z hz => (Int.self_le_toNat _).trans
    (Nat.cast_le.2 (hL (⟨_, ψ, h, hh, hnn, hhw, rfl⟩, ⟨z, hz⟩)))⟩

end FloerAnalysis.AnalyticData
