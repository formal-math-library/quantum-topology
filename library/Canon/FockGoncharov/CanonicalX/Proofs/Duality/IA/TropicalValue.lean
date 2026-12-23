import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.Basic
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.Strands
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.GoodPositive
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Twice

/-!
# Charts and tropical values of an `A`-point

The coordinates of a point in the charts reached by flips, the loop weights read in them, the
tropical values of horocycle lengths, and the positivity of the matrices along a path.

## Main results

* `hasTropicalValue_tropHorocycle`: horocycle lengths carry their tropical values.
* `value_mem_closure`: the value of a point is positive in the coordinates.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section TropicalFlip


variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E)

/-- The coordinates in the chart after one more flip are obtained from those in the chart before
by the tropical rule for the flip of the graph that was reached. -/
theorem tropAChart_concat (a : E → ℤ) (w : List E) :
    tropAChart Γ a (w ++ [k]) = tropAFlip (flips Γ w) k (tropAChart Γ a w) := by
  induction w generalizing Γ a with
  | nil => rfl
  | cons j w ih => exact ih (Γ.flip j) (tropAFlip Γ j a)

end TropicalFlip

section TropicalPoint


variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- Rescaling at no hole changes nothing. -/
theorem tropTwist_empty (a : E → ℤ) : tropTwist Γ ∅ a = a := by
  funext e
  simp [tropTwist]

variable (l : ATropicalPoint Γ)

/-- The first chart of the atlas is the chart of `Γ`. -/
theorem chart_empty_nil : l.chart (∅, []) = l.coord := by
  rw [l.chart_eq]
  exact tropTwist_empty l.coord

/-- **The coordinates of a tropical point in two charts that differ by a flip are related by the
tropical flip**, the formula (12.5) of the source, for the graph of the first of the two
charts. -/
theorem chart_concat (σ : Finset Γ.Hole) (w : List E) (k : E) :
    l.chart (σ, w ++ [k]) = tropAFlip (flips Γ w) k (l.chart (σ, w)) := by
  rw [l.chart_eq, l.chart_eq]
  exact tropAChart_concat Γ k _ w

/-- The formula (12.14) of the source with the sign of this file: the tropical horocycle length
of a hole is minus the weight of the loop of the lamination around the hole. For one loop of
weight `w` around a hole the two coordinates at every corner of the hole are `w / 2`, the third
is `0`, and the tropical horocycle length is `- w`. -/
theorem tropHorocycle_eq_neg_loopWeight (d : E × Bool) :
    tropHorocycle Γ l.coord d = - l.loopWeight d := by
  have hne : (Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d).Nonempty := ⟨d, by simp⟩
  have hc : ∀ d', l.coord (Γ.right d').1 - l.coord d'.1 - l.coord (Γ.left d').1 =
      - l.corner d' := by
    intro d'
    unfold ATropicalPoint.corner
    ring
  unfold tropHorocycle ATropicalPoint.loopWeight
  simp only [hc]
  refine le_antisymm (Finset.sup'_le _ _ fun d' hd' => neg_le_neg (Finset.inf'_le _ hd')) ?_
  obtain ⟨d', hd', h⟩ := Finset.exists_mem_eq_inf' hne l.corner
  rw [h]
  exact Finset.le_sup' (fun d' => - l.corner d') hd'

end TropicalPoint

section TropicalLimit


variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E) {n : E → ℤ}
  {a : E → FractionRing (MvPolynomial E ℤ)} {m : E → ℤ}

/-- **The tropical flip is the tropicalization of the flip of the `A`-space.** If the rational
functions `a e` have the tropical values `m e` at a point, then the functions obtained from
them by the flip (12.10) have the tropical values obtained from `m` by the flip (12.5). -/
theorem hasTropicalValue_tropAFlip (ha : ∀ e, HasTropicalValue n (a e) (m e)) (e : E) :
    HasTropicalValue n (aFlip Γ k a e) (tropAFlip Γ k m e) := by
  by_cases h : Γ.IsLoop k
  · rw [aFlip_of_isLoop Γ k h, tropAFlip_of_isLoop Γ k h]
    exact ha e
  · rw [tropAFlip, if_neg h]
    exact hasTropicalValue_aFlip Γ k ha h e

/-- The tropical transition map along a sequence of flips is the tropicalization of the
transition map of the `A`-space along it. -/
theorem hasTropicalValue_tropAChart (ha : ∀ e, HasTropicalValue n (a e) (m e)) (w : List E)
    (e : E) : HasTropicalValue n (aChart Γ a w e) (tropAChart Γ m w e) := by
  induction w generalizing Γ a m with
  | nil => exact ha e
  | cons j w ih => exact ih (Γ.flip j) fun e => hasTropicalValue_tropAFlip Γ j ha e

variable [Fintype E]

/-- The tropical horocycle length of a hole is the tropicalization of its horocycle length. -/
theorem hasTropicalValue_tropHorocycle (ha : ∀ e, HasTropicalValue n (a e) (m e))
    (d : E × Bool) :
    HasTropicalValue n (horocycleLength Γ a (Γ.hole d)) (tropHorocycle Γ m d) := by
  have h := hasTropicalValue_horocycleLength Γ ha (Γ.hole d)
    ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, rfl⟩⟩
  simp only [← sub_sub] at h
  exact h

variable {Γ}

end TropicalLimit

section LoopWeights


variable {E : Type*} [DecidableEq E] [Fintype E] (Γ : TrivalentRibbonGraph E)

/-- The tropical horocycle length of a hole is the same in all the charts joined by flips, as
the horocycle length is the same function in all of them: here `d'` is an oriented edge of the
graph reached by the flips of `w` that has on its left the hole on the left of `d`. -/
theorem tropHorocycle_tropAChart (m : E → ℤ) (w : List E) (d d' : E × Bool)
    (h : flipsHole Γ w (Γ.hole d) = (flips Γ w).hole d') :
    tropHorocycle (flips Γ w) (tropAChart Γ m w) d' = tropHorocycle Γ m d := by
  have h1 := hasTropicalValue_tropHorocycle (flips Γ w) (n := m)
    (fun e => hasTropicalValue_tropAChart Γ (fun e => hasTropicalValue_coord e) w e) d'
  rw [← h, IXFlip.horocycleLength_chart Γ (fun e => IsPositiveIn.coord e) w] at h1
  exact h1.unique (hasTropicalValue_tropHorocycle Γ (fun e => hasTropicalValue_coord e) d)

variable {Γ}

/-- **The weight of the loop around a hole does not depend on the chart**: the lamination with
the coordinates of `l` in the chart reached by the flips of `w`, on the graph of that chart, has
around every hole the loop of the same weight as `l`. -/
theorem loopWeight_chart_flips (l : ATropicalPoint Γ) (w : List E) (d d' : E × Bool)
    (h : flipsHole Γ w (Γ.hole d) = (flips Γ w).hole d') :
    (ATropicalPoint.ofCoord (l.chart (∅, w)) : ATropicalPoint (flips Γ w)).loopWeight d' =
      l.loopWeight d := by
  have hc : l.chart (∅, w) = tropAChart Γ l.coord w := by
    rw [l.chart_eq, tropTwist_empty]
  have h1 := tropHorocycle_eq_neg_loopWeight
    (ATropicalPoint.ofCoord (l.chart (∅, w)) : ATropicalPoint (flips Γ w)) d'
  have h2 := tropHorocycle_eq_neg_loopWeight l d
  rw [coord_ofCoord] at h1
  rw [hc] at h1 ⊢
  rw [tropHorocycle_tropAChart Γ _ w d d' h, h2] at h1
  omega

/-- After one flip the loop around the hole on the left of an oriented edge other than the
flipped one has the same weight. -/
theorem loopWeight_chart_flip (l : ATropicalPoint Γ) (k : E) (d : E × Bool) (hd : d.1 ≠ k) :
    (ATropicalPoint.ofCoord (l.chart (∅, [k])) : ATropicalPoint (Γ.flip k)).loopWeight d =
      l.loopWeight d :=
  loopWeight_chart_flips l [k] d d (flipHole_hole Γ k d hd)

end LoopWeights

section Positivity

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E) {K : Type*} [Field K]

/-- The product of the matrices of the steps of a path has its entries in every semiring that
contains the entries of the matrices of the steps. -/
theorem pathMatrix_mem (S : Subsemiring K) {stepL stepR : E × Bool → Matrix (Fin 2) (Fin 2) K}
    (hL : ∀ d, stepL d ∈ S.matrix) (hR : ∀ d, stepR d ∈ S.matrix) (r : List (E × Bool)) :
    pathMatrix Γ stepL stepR r ∈ S.matrix := by
  induction r with
  | nil => exact one_mem _
  | cons d r ih =>
    cases r with
    | nil => exact one_mem _
    | cons d' r =>
      rw [pathMatrix]
      refine mul_mem ?_ ih
      split_ifs
      · exact hL d
      · exact hR d

omit [DecidableEq E] in
/-- The entries of the matrices of a left turn and of a right turn are `0`, `1` and inverses of
coordinates. -/
theorem xStep_mem (x : E → K) (d : E × Bool) :
    xLeftStep x d ∈ (Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹)).matrix ∧
      xRightStep x d ∈
        (Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹)).matrix := by
  have h : (x d.1)⁻¹ ∈ Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) :=
    Subsemiring.subset_closure (Or.inr ⟨d.1, rfl⟩)
  exact ⟨mem_matrix_of _ (one_mem _) (one_mem _) (zero_mem _) h,
    mem_matrix_of _ (one_mem _) (zero_mem _) h h⟩

variable [Fintype E] (l : ATropicalPoint Γ)

/-- The value of the canonical function of a tropical point is a sum of Laurent monomials in
the coordinates of the point at which it is taken. -/
theorem value_mem_closure (x : E → K) :
    l.value x ∈ Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹) := by
  classical
  refine mul_mem (prod_mem fun e _ => zpow_mem_closure x e _) (prod_mem fun p hp => ?_)
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hp
  have h : loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s ∈
      (Subsemiring.closure (Set.range x ∪ Set.range fun e => (x e)⁻¹)).matrix :=
    pow_mem (pathMatrix_mem Γ _ (fun d => (xStep_mem x d).1) (fun d => (xStep_mem x d).2) _) _
  exact trace_mem _ h

end Positivity

end ConjectureProofs.FGDuality.IA
