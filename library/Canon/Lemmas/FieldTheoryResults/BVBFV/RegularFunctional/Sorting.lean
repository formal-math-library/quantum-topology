/-
Lists of variables with the residual ones in front.
-/
import Canon.FieldTheoryResults.BVBFV.BoundedOrder

/-!
# Sorting the variables of a functional

A list of variables is a permutation of residual coordinates followed by composite fields, so a
functional with the Koszul rule for exchanges is determined by its values on such lists.

## Main results

* `FieldTheoryResults.BVBFV.exists_perm_variableList`: the variables in order.
* `FieldTheoryResults.BVBFV.eq_zero_of_variableList`: a functional that vanishes on the ordered lists of a
  weight vanishes on all lists of this weight.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- **A list of variables is a permutation of residual coordinates followed by composite
fields.** -/
theorem exists_perm_variableList (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    ∃ (r : List ((Bool × ι × ρ) × ℝ)) (k : ℕ) (c : Fin k → WordKind ι) (q : Fin k → ℕ)
      (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      l.Perm (variableList r (fun a => (c a).inDegree (q a)) β) := by
  obtain ⟨r, b, h⟩ : ∃ (r : List ((Bool × ι × ρ) × ℝ))
      (b : List (compositeFields n N ι aPart).Point),
      l.Perm (r.map residualVariable ++ b.map fun x => ⟨Sum.inr x.1, x.2⟩) := by
    induction l with
    | nil => exact ⟨[], [], .nil⟩
    | cons x l ih =>
      obtain ⟨r, b, h⟩ := ih
      rcases x with ⟨i | c, v⟩
      · exact ⟨(i, v) :: r, b, h.cons _⟩
      · exact ⟨r, ⟨c, v⟩ :: b, (h.cons _).trans List.perm_middle.symm⟩
  refine ⟨r, b.length, fun a => ((b.get a).1.1, (b.get a).1.2.1), fun a => (b.get a).1.2.2,
    fun a => (b.get a).2, h.trans (List.Perm.of_eq (congrArg _ ?_))⟩
  conv_lhs => rw [← List.ofFn_get b, List.map_ofFn]
  rfl

/-- **A functional with the Koszul rule is determined by its values on residual coordinates
followed by composite fields**: if it vanishes on these lists of a given weight, then on all lists
of this weight. -/
theorem eq_zero_of_variableList {R : Type} [CommRing R]
    {F : List (compositeSpace n N ι ρ aPart deg).Point → R}
    (hF : ∀ pre post x y, F (pre ++ x :: y :: post) =
      koszulSign R ((compositeSpace n N ι ρ aPart deg).degree x.1)
        ((compositeSpace n N ι ρ aPart deg).degree y.1) * F (pre ++ y :: x :: post))
    {w : ℤ} (h : ∀ r {k : ℕ} (c : Fin k → WordKind ι) (q : Fin k → ℕ)
      (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      listWeight (ρ := ρ) (deg := deg) (variableList r (fun a => (c a).inDegree (q a)) β) = w →
        F (variableList r (fun a => (c a).inDegree (q a)) β) = 0)
    (l : List (compositeSpace n N ι ρ aPart deg).Point) (hl : listWeight l = w) : F l = 0 := by
  obtain ⟨r, k, c, q, β, hp⟩ := exists_perm_variableList l
  have key : ∀ {l₁ l₂ : List (compositeSpace n N ι ρ aPart deg).Point}, l₁.Perm l₂ →
      ∀ pre, F (pre ++ l₂) = 0 → F (pre ++ l₁) = 0 := by
    intro l₁ l₂ h
    induction h with
    | nil => exact fun pre h0 => h0
    | cons x _ ih => exact fun pre h0 => by simpa using ih (pre ++ [x]) (by simpa using h0)
    | swap x y l => exact fun pre h0 => by rw [hF, h0, mul_zero]
    | trans _ _ ih ih' => exact fun pre h0 => ih pre (ih' pre h0)
  exact key hp [] (h r c q β ((hp.map _).sum_eq.symm.trans hl))

end FieldTheoryResults.BVBFV
