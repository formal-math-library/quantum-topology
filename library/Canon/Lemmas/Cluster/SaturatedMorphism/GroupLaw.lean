import Canon.Cluster.SaturatedMorphism

/-!
# The group law of the saturated cluster modular group

Feed cluster transformations from a feed to itself are multiplied by composing them.

## Main results

* `Cluster.saturatedModularGroup_mul_eq_iff`: the product on transformations.
-/

universe u

open CategoryTheory

namespace Cluster

variable {i : IndexedFeed.{u}}

/-- **The group law on transformations.**  Let the feed cluster transformations `c` and `d` from `i`
to itself represent the inverses of `x` and `y`.  Then `x * y` is the element whose inverse is
represented by `c` followed by `d`. -/
theorem saturatedModularGroup_mul_eq_iff {x y z : saturatedModularGroup i} {c d : Quiver.Path i i}
    (hc : RepresentsInverse c x) (hd : RepresentsInverse d y) :
    x * y = z ↔ RepresentsInverse (c.comp d) z := by
  have h : RepresentsInverse (c.comp d) (x * y) :=
    ((Quotient.functor SaturatedRel.{u}).map_comp c d).trans (congrArg₂ (· ≫ ·) hc hd)
  refine ⟨fun e => e ▸ h, fun hz => inv_injective (a₁ := x * y) (a₂ := z) ?_⟩
  exact Iso.ext (InducedCategory.hom_ext (h.symm.trans hz))

end Cluster
