/-
The symmetrization of series of open diagrams, by the orders of the legs.
-/
import Canon.Jacobi.ChordSpace
import Canon.Lemmas.Checks.JacobiDiagrams.LegOrders
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Symmetrization of series as an average over the orders of the legs

The book glues the `k` legs of an open diagram to `k` points of a circle in all `k!` ways and takes
the mean of the closed diagrams.  On series of diagrams this is done term by term.  These two
properties determine `Jacobi.completedSymmetrization`.

## Main statements

* `Checks.LegOrders.symmetrizationAt_of_eq_average`: the map at a site is the mean.
* `Checks.LegOrders.eq_completedSymmetrization_iff`: what determines the map of series.

## See more

* S. Chmutov, S. Duzhin and J. Mostovoy, *Introduction to Vassiliev knot invariants*, section 5.7
-/

namespace Checks.LegOrders

open Jacobi TangleSpace GradedCompletion

variable {k : Type*} [Field k] [CharZero k]

/-- The symmetrization map at a site is the mean over the orders of the legs there. -/
theorem symmetrizationAt_of_eq_average {S : Type} [DecidableEq S] {s : S} {κ κ' : S → SiteKind}
    (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle))
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (D : TangleDiagram S) :
    symmetrizationAt k s κ κ' hs hκ (of k κ D) =
      (Fintype.card (Numbering D s) : k)⁻¹ • ∑ e : Numbering D s, of k κ' (attach D s e) := by
  refine (lift_of _ _ _ _ _ _ D).trans ?_
  rw [sum_permutations (D.legs_nodup s),
    Fintype.card_equiv (List.Nodup.getEquiv _ (D.legs_nodup s)), Fintype.card_fin]
  exact congrArg _ (Finset.sum_congr rfl fun e _ => congrArg _ (setLegs_ofFn D s e))

/-- **The symmetrization of series** is the only linear map that applies to every term of a series
and takes an open diagram to the mean of the closed diagrams from all orders of its legs. -/
theorem eq_completedSymmetrization_iff
    {f : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))} :
    f = completedSymmetrization k ↔
      (∀ x d, component _ d (f x) =
        component _ d (f (ofHomogeneous _ d ⟨component _ d x, component_mem d x⟩))) ∧
      ∀ D : TangleDiagram Unit,
        component _ D.degree (f (ofHomogeneous _ D.degree
          ⟨of k _ D, Submodule.subset_span ⟨D, rfl, rfl⟩⟩)) =
        (Fintype.card (Numbering D ()) : k)⁻¹ • ∑ e : Numbering D (), of k _ (attach D () e) := by
  have hval : ∀ x d, component _ d (completedSymmetrization k x) = symmetrizationAt k () _ _
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (component _ d x) := fun x d => component_mapL _ _ d x
  constructor
  · rintro rfl
    refine ⟨fun x d => ?_, fun D => ?_⟩
    · rw [hval, hval, component_ofHomogeneous_self]
    · rw [hval, component_ofHomogeneous_self]
      exact symmetrizationAt_of_eq_average _ _ D
  · rintro ⟨hf, hD⟩
    refine LinearMap.ext fun x => GradedCompletion.ext fun d => ?_
    rw [hf, hval]
    obtain ⟨y, hy⟩ : ∃ y : degreePart k (fun _ : Unit => SiteKind.asterisk) d,
      y = ⟨component _ d x, component_mem d x⟩ := ⟨_, rfl⟩
    rw [← hy, show component _ d x = y.1 from (congrArg Subtype.val hy).symm]
    clear hy
    obtain ⟨y, hy⟩ := y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, rfl, rfl⟩ := hy
      exact (hD D).trans (symmetrizationAt_of_eq_average _ _ D).symm
    | zero => exact (congrArg (fun y => component _ d (f y)) (map_zero _)).trans (by simp)
    | add y z hy hz h h' =>
      refine (congrArg (fun y => component _ d (f y))
        (map_add (ofHomogeneous _ d) ⟨y, hy⟩ ⟨z, hz⟩)).trans ?_
      rw [map_add, map_add, h, h', map_add]
    | smul c y hy h =>
      refine (congrArg (fun y => component _ d (f y))
        (map_smul (ofHomogeneous _ d) c ⟨y, hy⟩)).trans ?_
      rw [map_smul, map_smul, h, map_smul]

end Checks.LegOrders
