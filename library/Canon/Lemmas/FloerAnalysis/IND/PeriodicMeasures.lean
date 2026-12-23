/-
The point measures of a periodic domain at the two ends of a class.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.IND.IndexFormula
import Canon.Lemmas.FloerAnalysis.IND.RegionSection

/-!
# Periodic domains and the two ends of a class

The point measures add in the domain.  By the index formula and the additivity of the Maslov
index a periodic domain has the same point measure at two tuples that are joined by a class, so
its Euler measure plus twice the point measure depends only on what the classes join.

## Main results

* `FloerAnalysis.pointMeasure_add`: the point measures add.
* `FloerAnalysis.pointMeasure_eq_of_selfClass`: the ends of a class, for the domain of a class
  from the second end to itself.
* `FloerAnalysis.pointMeasure_eq_of_isPeriodicDomain`: the same for periodic domains.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The point measure at a point adds in the domain. -/
theorem pointMeasureAt_add {S : Type*} [TopologicalSpace S] {d : ℕ} (a b : Fin d → Set S)
    (f g : S → ℤ) (p : S) :
    pointMeasureAt a b (f + g) p = pointMeasureAt a b f p + pointMeasureAt a b g p := by
  unfold pointMeasureAt
  split_ifs with hp
  · simp only [Pi.add_apply, Int.cast_add, Finset.sum_add_distrib, add_div]
  · rw [add_zero]

/-- The point measure at a tuple adds in the domain. -/
theorem pointMeasure_add {S : Type*} [TopologicalSpace S] {d : ℕ} (a b : Fin d → Set S)
    (f g : S → ℤ) (x : SymmetricProductSpace S d) :
    pointMeasure a b (f + g) x = pointMeasure a b f x + pointMeasure a b g x := by
  simp only [pointMeasure, pointMeasureAt_add, Multiset.sum_map_add]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (hab : Crosses a b) (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
  (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
  {x y : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
  (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))

include ha hb hab hsa hsb hx hy in
/-- If a class joins `x` to `y`, the domain of a class from `y` to itself has the same point
measure at `x` and at `y`. -/
theorem pointMeasure_eq_of_selfClass
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y)
    {χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y y} {P : S → ℤ}
    (hP : IsDomain (range ∘ a) (range ∘ b) χ P) :
    pointMeasure (range ∘ a) (range ∘ b) P x = pointMeasure (range ∘ a) (range ∘ b) P y := by
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, -⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab χ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hψ' : ∀ k, Continuous fun t => ψ (b k t) := fun k => hψ.comp (hb.continuous k)
  have h₁ := IND.index_eq_sum_of_section ha hb hab hσ hzero hsgn hσa hψ' hσb hψX hx hy hμ hf
  have h₂ := IND.index_eq_sum_of_section ha hb hab hσ hzero hsgn hσa hψ' hσb hψX hy hy hν hP
  have h₃ := IND.index_eq_sum_of_section ha hb hab hσ hzero hsgn hσa hψ' hσb hψX hx hy
    ((isMaslovIndex_juxtapose ha hb hab hx hy hy hμ hν (μ + ν)).2 rfl)
    (isDomain_juxtapose hx hy hy hf hP)
  simp only [pointMeasure_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, Int.cast_add,
    add_div] at h₃
  linarith

include ha hb hab hsa hsb hx hy in
/-- With two or more circles in each family a periodic domain has the same point measure at the
two ends of every class. -/
theorem pointMeasure_eq_of_isPeriodicDomain [ConnectedSpace S] (hd : 2 ≤ d)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) {O : Set S} {P : S → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) O P) :
    pointMeasure (range ∘ a) (range ∘ b) P x = pointMeasure (range ∘ a) (range ∘ b) P y := by
  obtain ⟨χ, hχ⟩ := exists_isDomain_of_hasCorners ha hb hab hd
    (DomainBoundary.eq_on_regions_of_isPeriodicDomain hP)
    (DomainBoundary.hasCorners_of_isPeriodicDomain ha hb hab hP y) hy hy
  exact pointMeasure_eq_of_selfClass ha hb hab hsa hsb hx hy φ hχ

end FloerAnalysis

end
