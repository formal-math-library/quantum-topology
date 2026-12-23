import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# An infinity-category that is not equivalent to its opposite

The natural numbers with their order are not equivalent to their opposite.

## Main results

* `ComplementaryLemmas.not_isEquivalence_op_nat`
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas

/-- An edge of the nerve of the natural numbers goes from a number to one that is not smaller. -/
theorem nerveEquiv_le {x y : (nerve ℕ) _⦋0⦌} (e : Edge x y) : nerveEquiv x ≤ nerveEquiv y := by
  obtain ⟨e, rfl, rfl⟩ := e
  exact leOfHom (ComposableArrows.hom e)

/-- An edge of the opposite of the nerve of the natural numbers goes from a number to one that is
not larger. -/
theorem nerveEquiv_op_le {x y : (nerve ℕ).op _⦋0⦌} (e : Edge x y) :
    nerveEquiv (opObjEquiv y) ≤ nerveEquiv (opObjEquiv x) := by
  obtain ⟨e, rfl, rfl⟩ := e
  exact leOfHom (ComposableArrows.hom (opObjEquiv e))

/-- The edge of the opposite of the nerve of the natural numbers of an inequality. -/
def opEdgeOfLE {n m : ℕ} (h : n ≤ m) : Edge (X := (nerve ℕ).op)
    (opObjEquiv.symm (nerveEquiv.symm m)) (opObjEquiv.symm (nerveEquiv.symm n)) :=
  Edge.mk (opObjEquiv.symm (ComposableArrows.mk₁ (homOfLE h)))
    ((op_δ (nerve ℕ) 1 _).trans (congrArg opObjEquiv.symm (nerveEquiv.injective rfl)))
    ((op_δ (nerve ℕ) 0 _).trans (congrArg opObjEquiv.symm (nerveEquiv.injective rfl)))

/-- **The natural numbers are not equivalent to their opposite.** -/
theorem not_isEquivalence_op_nat (g : (nerve ℕ).op ⟶ nerve ℕ) : ¬ InfinityCat.IsEquivalence g := by
  rintro ⟨-, -, k, hk, -⟩
  let v (n : ℕ) : (nerve ℕ).op _⦋0⦌ := opObjEquiv.symm (nerveEquiv.symm n)
  let φ (n : ℕ) : ℕ := nerveEquiv (g.app _ (v n))
  refine not_strictAnti_of_wellFoundedLT φ fun n m h => lt_of_le_of_ne
    (nerveEquiv_le ((opEdgeOfLE h.le).map g)) fun e => ?_
  have key (n : ℕ) : nerveEquiv (opObjEquiv (k.app _ (g.app _ (v n)))) = n := by
    obtain ⟨a, b, -⟩ := hk.exists_edge (v n)
    exact le_antisymm (nerveEquiv_op_le a) (nerveEquiv_op_le b)
  exact h.ne ((key n).symm.trans ((congrArg (fun x => nerveEquiv (opObjEquiv (k.app _ x)))
    (nerveEquiv.injective e.symm)).trans (key m)))

end ComplementaryLemmas
