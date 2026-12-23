import Canon.Jacobi.SetLegs
import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.Symmetrization
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Permutation

/-!
# The symmetrization map at a site

Free legs of one colour of a Jacobi diagram on a skeleton are placed on a new component of the
skeleton, an oriented interval or an oriented circle, in all possible orders, and the results are
averaged.
-/

noncomputable section

namespace Jacobi

/-- The symmetrization map at the site `s`. It goes from the space of diagrams in which the legs
at `s` are free legs of one colour to the space in which they lie on a component of the skeleton,
the other sites keeping their kinds, and sends a diagram with `n` legs at `s` to the average, over
the `n!` orderings of these legs, of the diagram with the legs placed along the component in that
order. The component is an oriented interval or an oriented circle when the colour carries no link
relations, and an oriented circle when it does.

See more: bar-natan-le-thurston-wheels p.9
See more: bar-natan-le-thurston-wheels p.10
See more: cdm-vassiliev-book p.157

Convention: all n! linear orderings are averaged; on a circle, where orderings that differ by a rotation give the same diagram, this is the average over the cyclic orderings. -/
def symmetrizationAt (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (s : S)
    (κ κ' : S → SiteKind)
    (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle))
    (hκ : ∀ t, t ≠ s → κ' t = κ t) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  TangleSpace.lift
    (fun D => ((D.numLegs s).factorial : k)⁻¹ •
      ((D.legs s).permutations.map fun l => TangleSpace.of k κ' (D.setLegs s l)).sum)
    (TangleSpace.orderingSum_iso_of_placed (fun n => ((n.factorial : k))⁻¹) hs hκ)
    (TangleSpace.orderingSum_swapSlots (fun n => ((n.factorial : k))⁻¹))
    (TangleSpace.orderingSum_ihx (fun n => ((n.factorial : k))⁻¹))
    (TangleSpace.orderingSum_stu_of_placed (fun n => ((n.factorial : k))⁻¹) hs hκ)
    (TangleSpace.orderingSum_link_of_placed (fun n => ((n.factorial : k))⁻¹) hs hκ)

/-- The symmetrization map at a site keeps the degree: it carries the span of the classes of the
diagrams of degree `n` into the span of the classes of the diagrams of degree `n`, so that it can
be applied term by term to the series of the degree completions. -/
theorem symmetrizationAt_mem_degreePart_of_mem {k : Type*} [Field k] [CharZero k] {S : Type}
    [DecidableEq S] {s : S} {κ κ' : S → SiteKind}
    (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle))
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (n : ℕ) (x : TangleSpace k κ)
    (hx : x ∈ TangleSpace.degreePart k κ n) :
    symmetrizationAt k s κ κ' hs hκ x ∈ TangleSpace.degreePart k κ' n := by
  have key : TangleSpace.degreePart k κ n ≤
      (TangleSpace.degreePart k κ' n).comap (symmetrizationAt k s κ κ' hs hκ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    have h : ∀ y, symmetrizationAt k s κ κ' hs hκ (TangleSpace.of k κ D) = y →
        y ∈ TangleSpace.degreePart k κ' n →
        symmetrizationAt k s κ κ' hs hκ (TangleSpace.of k κ D) ∈
          TangleSpace.degreePart k κ' n :=
      fun y hy hy' => hy ▸ hy'
    refine h _ (TangleSpace.lift_of _ _ _ _ _ _ D) ?_
    refine Submodule.smul_mem _ _ (list_sum_mem fun y hy => ?_)
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
    exact Submodule.subset_span ⟨D.setLegs s l, hD, rfl⟩
  exact key hx

end Jacobi

end
