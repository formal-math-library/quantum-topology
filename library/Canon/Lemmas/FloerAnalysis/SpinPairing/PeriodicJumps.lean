/-
The jumps of a periodic domain are constant on each circle.
-/
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners

/-!
# The jumps of a periodic domain

A periodic domain of two crossing families has one jump across each circle, wherever on it
(`FloerAnalysis.SpinPairing.exists_jumps`): it has the corners of a tuple and itself, so the
passages across a circle are whole turns.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.SpinPairing

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b : Fin d → Circle → S}

omit [RiemannSurface S] in
/-- Returning paths on the circles of a family make whole turns. -/
theorem exists_turns (ha : IsCurveFamily a) {s t : Fin d → ℝ} {x : SymmetricProductSpace S d}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = x) (k : Fin d) :
    ∃ n : ℤ, ∀ θ, crossCount θ (s k) (t k) = n := by
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (ht.trans hs.symm)
  have h := congrFun hσ k
  simp only [Function.comp_apply] at h
  have hk : σ k = k := by
    by_contra hne
    refine disjoint_left.1 (ha.disjoint hne) ?_ (mem_range_self (Circle.exp (s k)))
    exact ⟨_, h.symm⟩
  rw [hk] at h
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (ha.injective k h.symm)
  refine ⟨n, fun θ => ?_⟩
  rw [crossCount, hn, show (s k + n * (2 * π) - θ) / (2 * π) = (s k - θ) / (2 * π) + n by
    field_simp; ring, Int.floor_add_intCast]
  ring

/-- **One jump on each circle.** -/
theorem exists_jumps (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {O : Set S} {P : S → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) O P) :
    ∃ A B : Fin d → ℤ,
      (∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) → HasJump P (a k) θ (A k)) ∧
      ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) → HasJump P (b k) θ (B k) := by
  obtain ⟨sa, ta, sb, tb, h1, h2, h3, h4, hA, hB⟩ := DomainBoundary.exists_boundary ha hb hab
    (DomainBoundary.eq_on_regions_of_isPeriodicDomain hP)
    (DomainBoundary.hasCorners_of_isPeriodicDomain ha hb hab hP x) hx hx
  choose A hA' using exists_turns ha h1 h2
  choose B hB' using exists_turns hb h3 h4
  refine ⟨A, B, fun k θ hθ => ?_, fun k θ hθ => ?_⟩
  · rw [← hA' k θ]
    exact hA k θ fun h => by obtain ⟨j, hj⟩ := mem_iUnion.1 h; exact hθ j hj
  · rw [← hB' k θ]
    exact hB k θ fun h => by obtain ⟨j, hj⟩ := mem_iUnion.1 h; exact hθ j hj

end FloerAnalysis.SpinPairing
