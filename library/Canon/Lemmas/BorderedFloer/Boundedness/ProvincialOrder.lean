/-
Provincial domains order the generators of a provincially admissible diagram.
-/
import Canon.Lemmas.BorderedFloer.Boundedness.PositiveDomains
import Canon.Lemmas.BorderedFloer.Crossings

/-!
# The order of the generators by provincial domains

In a provincially admissible diagram no positive domain from a generator to itself that vanishes
near the puncture is non-zero.  So the non-zero positive provincial domains order the finitely many
generators strictly, and a height on the generators increases along them.

## Main results

* `BorderedFloer.Boundedness.exists_height`: the height.
-/

open scoped Manifold
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Boundedness

open IndexAdditivity

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- A non-zero positive domain that vanishes near the puncture leads from `x` to `y`. -/
def IsProvincialStep (x y : H.Generator) : Prop :=
  ∃ n, IsPositiveDomain H x y n ∧ (∀ a ∈ H.endChart.source \ H.alphaSet, n a = 0) ∧
    ∃ a ∉ H.alphaSet ∪ H.betaSet, n a ≠ 0

variable {H}

/-- Provincial steps compose. -/
theorem IsProvincialStep.trans {x y w : H.Generator} (h : IsProvincialStep H x y)
    (h' : IsProvincialStep H y w) : IsProvincialStep H x w := by
  obtain ⟨n, hn, h0, a, ha, hne⟩ := h
  obtain ⟨n', hn', h0', -⟩ := h'
  refine ⟨n + n', hn.add hn', fun b hb => by simp [h0 b hb, h0' b hb], a, ha, ?_⟩
  have h1 := hn.nonneg a ha
  have h2 := hn'.nonneg a ha
  simp only [Pi.add_apply]
  omega

/-- In a provincially admissible diagram no step leads back. -/
theorem not_isProvincialStep_self (hadm : H.IsProvinciallyAdmissible) (x : H.Generator) :
    ¬ IsProvincialStep H x x := by
  rintro ⟨n, hn, h0, a, ha, hne⟩
  have hzero : IsPositiveDomain H x x 0 :=
    { eq_on_regions := fun _ _ _ _ => rfl
      nonneg := fun _ _ => le_rfl
      baseRay := fun _ _ => rfl
      corners := fun p hp => by
        obtain ⟨Ψ, hΨ, hax, -⟩ := hn.corners p hp
        exact ⟨Ψ, hΨ, hax, by simp [CornerChart.alternatingSum]⟩ }
  have hper := hzero.isPeriodicDomain_sub hn
  rw [sub_zero] at hper
  exact hne (hadm n hper h0 hn.nonneg a ha)

/-- **A height increasing along provincial steps.** -/
theorem exists_height (hadm : H.IsProvinciallyAdmissible) :
    ∃ r : H.Generator → ℝ, ∀ x y, IsProvincialStep H x y → r x < r y := by
  classical
  have := finite_generators (H := H)
  have := Fintype.ofFinite H.Generator
  refine ⟨fun y => ((Finset.univ.filter fun x => IsProvincialStep H x y).card : ℝ),
    fun x y h => ?_⟩
  refine Nat.cast_lt.2 (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw => ?_).2
    ⟨x, by simp [h], fun hx => not_isProvincialStep_self hadm x (by simpa using hx)⟩))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact hw.trans h

end BorderedFloer.Boundedness
