/-
The corner conditions of periodic domains.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary

/-!
# The corners of periodic domains

A periodic domain has the corners of a tuple and itself.  With the boundary of a function on the
regions this makes every periodic domain the boundary of paths from a tuple to itself.

## Main results

* `FloerAnalysis.DomainBoundary.hasCorners_of_isPeriodicDomain`: the corners of a periodic domain.
-/

noncomputable section

namespace FloerAnalysis

namespace DomainBoundary

open Set Metric Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {A B O : Set S}
  {g : S → ℤ}

omit [ChartedSpace ℂ S] in
/-- A periodic domain is constant on the regions. -/
theorem eq_on_regions_of_isPeriodicDomain (h : IsPeriodicDomain univ A B O g) :
    ∀ z ∉ A ∪ B, ∀ w ∈ connectedComponentIn (A ∪ B)ᶜ z, g w = g z := fun z hz w hw =>
  h.1 z ⟨mem_univ z, hz⟩ w (by rwa [← compl_eq_univ_sdiff])

omit [ChartedSpace ℂ S] in
/-- The alternating sum of a periodic domain vanishes in every crossing chart. -/
theorem alternatingSum_eq_zero (h : IsPeriodicDomain univ A B O g) {p : S} (hp : p ∈ A ∩ B)
    {c : OpenPartialHomeomorph (univ : Set S) ℂ} (hc : IsCrossingChart univ A B p c) :
    CornerChart.alternatingSum g c = 0 := by
  have hq : ∀ j : ZMod 4, quadrantPoint c j ∈ HeegaardFloer.cornerSet c j := fun j =>
    ⟨_, CornerChart.middle_mem_sector j, rfl⟩
  have hsum := h.2.2 p hp c hc _ hq
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl] at hsum
  simp only [CornerChart.alternatingSum]
  simp [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl, pow_succ,
    Finset.sum_insert, show (0 : ZMod 4) ≠ 2 from by decide,
    show (0 : ZMod 4) ≠ 1 from by decide, show (0 : ZMod 4) ≠ 3 from by decide,
    show (1 : ZMod 4) ≠ 2 from by decide, show (1 : ZMod 4) ≠ 3 from by decide,
    show (2 : ZMod 4) ≠ 3 from by decide] at hsum
  linarith

/-- A periodic domain of two crossing families has the corners of every tuple and itself. -/
theorem hasCorners_of_isPeriodicDomain [RiemannSurface S] {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hg : IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) O g)
    (x : SymmetricProductSpace S d) :
    HasCorners (⋃ k, range (a k)) (⋃ k, range (b k)) g x x := by
  intro p hp
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp.1
  obtain ⟨j, w, hw⟩ := mem_iUnion.1 hp.2
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective w
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff hw.symm (U := univ) Filter.univ_mem
  refine ⟨Ψ, hΨ, hax, ?_⟩
  rw [sub_self]
  exact alternatingSum_eq_zero hg hp
    (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax)

end DomainBoundary

end FloerAnalysis
