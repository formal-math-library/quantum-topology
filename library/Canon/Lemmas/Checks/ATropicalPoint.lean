/-
The integral tropical points of the `A`-space are its part in the tropical semifield of the
integers.
-/
import Canon.FockGoncharov.CanonicalA
import Canon.FockGoncharov.ExtendedAtlas
import Canon.Lemmas.Checks.XTropicalPoint

/-!
# The tropical part of the `A`-space

The points `FockGoncharov.ATropicalPoint Γ` are given by their coordinates in the chart of `Γ`, and
their coordinates in the other charts are computed from these by explicit tropical formulas for the
flips and for the rescalings at the holes.  The source takes collections of integer vectors, one for
each chart, which the transition map between any two charts carries into one another.  Here the two
are compared, for the atlas of the charts of the ribbon graphs and their images under the
involutions of the holes.

## Main results

* `Checks.hasTropicalValue_extendedAAtlas`: the formulas compute the tropical values of the
  coordinates of the charts.
* `Checks.bijOn_chart_tropicalPart_extendedAAtlas`: a tropical point is the collection of its
  coordinate vectors, and every collection of the tropical part of the atlas arises.
-/

namespace Checks

open FockGoncharov TrivalentRibbonGraph

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) {n m : E → ℤ}
  {a : E → FractionRing (MvPolynomial E ℤ)}

/-- The tropical flip computes the tropical values of the flipped coordinates. -/
theorem hasTropicalValue_aFlip_tropAFlip (k : E) (ha : ∀ e, HasTropicalValue n (a e) (m e))
    (e : E) : HasTropicalValue n (aFlip Γ k a e) (tropAFlip Γ k m e) := by
  by_cases h : Γ.IsLoop k
  · simp only [aFlip, tropAFlip, if_pos h]
    exact ha e
  · simp only [aFlip, tropAFlip, if_neg h]
    by_cases he : e = k
    · subst he
      rw [Function.update_self, Function.update_self]
      exact (((ha _).mul (ha _)).add ((ha _).mul (ha _))).div (ha e)
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact ha e

/-- The same along a sequence of flips. -/
theorem hasTropicalValue_aChart_tropAChart (w : List E) (ha : ∀ e, HasTropicalValue n (a e) (m e))
    (e : E) : HasTropicalValue n (aChart Γ a w e) (tropAChart Γ m w e) := by
  induction w generalizing Γ a m with
  | nil => exact ha e
  | cons j w ih => exact ih (Γ.flip j) (hasTropicalValue_aFlip_tropAFlip Γ j ha)

variable [Fintype E]

/-- The tropical rescaling at a set of holes computes the tropical values of the coordinates that
are rescaled at these holes. -/
theorem hasTropicalValue_twist_tropTwist (ha : ∀ e, HasTropicalValue n (a e) (m e))
    (σ : Finset Γ.Hole) (e : E) : HasTropicalValue n (twist Γ σ a e) (tropTwist Γ σ m e) := by
  have h (d : E × Bool) :
      HasTropicalValue n (horocycleLength Γ a (Γ.hole d)) (tropHorocycle Γ m d) := by
    rw [horocycleLength, ← Finset.sum_filter]
    simp only [tropHorocycle, sub_sub]
    exact HasTropicalValue.sum _ fun d' _ => (ha _).div ((ha _).mul (ha _))
  exact ((ha e).mul ((h _).ite hasTropicalValue_one)).mul ((h _).ite hasTropicalValue_one)

/-- The chart of a set of holes and a sequence of flips is reached by these flips from the
coordinates rescaled at these holes. -/
theorem extendedAAtlas_apply (c : Finset Γ.Hole × List E) (e : E) :
    extendedAAtlas Γ c e = aChart Γ (twist Γ c.1 coord) c.2 e :=
  (map_aChart Γ (rescaleSubst Γ c.1) coord c.2 e).trans
    (by rw [funext (rescaleSubst_coord Γ c.1)])

/-- The coordinates of a tropical point in a chart are the tropical values, at its coordinates in
the chart of `Γ`, of the coordinates of the chart. -/
theorem hasTropicalValue_extendedAAtlas (n : E → ℤ) (c : Finset Γ.Hole × List E) (e : E) :
    HasTropicalValue n (extendedAAtlas Γ c e) (tropAChart Γ (tropTwist Γ c.1 n) c.2 e) := by
  rw [extendedAAtlas_apply]
  exact hasTropicalValue_aChart_tropAChart Γ c.2
    (hasTropicalValue_twist_tropTwist Γ (fun e => hasTropicalValue_X e) c.1) e

/-- The integral tropical points of the `A`-space of a surface are the points of its part in the
tropical semifield of the integers: sending a point to the collection of its coordinate vectors is a
bijection to the collections that the transition maps between any two charts carry into one
another. -/
theorem bijOn_chart_tropicalPart_extendedAAtlas :
    Set.BijOn (ATropicalPoint.chart (Γ := Γ)) Set.univ (tropicalPart (extendedAAtlas Γ)) := by
  have key (l : ATropicalPoint Γ) (c : Finset Γ.Hole × List E) (e : E) :
      HasTropicalValue l.coord (extendedAAtlas Γ c e) (l.chart c e) := by
    rw [l.chart_eq]
    exact hasTropicalValue_extendedAAtlas Γ l.coord c e
  have hc : extendedAAtlas Γ (∅, []) = coord := funext fun e => by
    rw [extendedAAtlas_apply]
    simp [aChart, twist]
  refine ⟨fun l _ c c' e s hs => ?_, fun l _ l' _ h => ?_, fun p hp => ?_⟩
  · have h := hasTropicalValue_value (key l c) s
    rw [hs] at h
    exact h.unique (key l c' e)
  · have hl (l : ATropicalPoint Γ) : l.coord = l.chart (∅, []) := funext fun e => by
      have h := key l (∅, []) e
      rw [hc] at h
      exact (hasTropicalValue_X e).unique h
    have h1 : l.coord = l'.coord := (hl l).trans ((congrFun h _).trans (hl l').symm)
    cases l
    cases l'
    cases h
    cases h1
    rfl
  · refine ⟨⟨p (∅, []), p, fun c => funext fun e => ?_⟩, trivial, rfl⟩
    obtain ⟨s, hs⟩ := isPositiveIn_iff_exists_value.1
      (isPositiveIn_aChart Γ (isPositiveIn_twist Γ (y := coord) (fun e => .coord e) c.1) c.2 e)
    have h := hasTropicalValue_value (n := p (∅, [])) (x := coord) (fun e => hasTropicalValue_X e) s
    rw [← extendedAAtlas_apply] at hs
    rw [hp (∅, []) c e s (by rw [hc, hs]), hs] at h
    exact h.unique (hasTropicalValue_extendedAAtlas Γ _ c e)

end Checks
