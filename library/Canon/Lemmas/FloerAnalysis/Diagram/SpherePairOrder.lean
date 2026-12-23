/-
The order of the two circles of the sphere diagram.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairComplex
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk

/-!
# The sphere diagram with its two circles exchanged

The two great circles of `SpherePair.diagram` bound a bigon that runs from the crossing `1` to the
crossing `-1`, when the real circle is the first of the two.  When the unit circle is the first,
the half turn of the disk makes it run back.  So the relative degree of the two crossings changes
its sign with the order of the circles.

## Main result

* `FloerAnalysis.SpherePair.maslovDifference_swap_eq`: the relative degree in the other order.
-/

open HeegaardFloer

namespace FloerAnalysis.SpherePair

/-- **With the unit circle before the real one** a class of disks from `x` to `y` has index, less
twice its multiplicities at the basepoints, the grading of `y` less that of `x`: the opposite of
the relative degree with the real circle before the unit circle. -/
theorem maslovDifference_swap_eq {x y : diagram.Generator}
    {φ : WhitneyClass (torus (Set.range ∘ diagram.upper)) (torus (Set.range ∘ diagram.lower))
      (x : SymmetricProductSpace diagram.Surface diagram.d) y} {μ : ℤ} {nw : Fin diagram.k → ℤ}
    (hμ : IsMaslovIndex (Set.range ∘ diagram.upper) (Set.range ∘ diagram.lower) φ μ)
    (hw : ∀ i, IsClassMultiplicity (Set.range ∘ diagram.upper) (Set.range ∘ diagram.lower)
      (diagram.w i) φ (nw i)) :
    maslovDifference μ nw = grade y - grade x := by
  obtain ⟨ψ, rfl⟩ := (Duality.classEquiv (Tα := torus (Set.range ∘ diagram.lower))
    (Tβ := torus (Set.range ∘ diagram.upper))).surjective φ
  exact maslovDifference_eq (φ := ψ)
    ((Duality.hasClassMaslovIndex_classEquiv_iff SymmetricProductSpace.mk_eq_mk_iff
      diagram.isCurveFamily_lower diagram.isCurveFamily_upper diagram.crosses ψ μ).1 hμ)
    fun i => (Duality.hasClassMultiplicity_classEquiv_iff ψ (nw i)).1 (hw i)

end FloerAnalysis.SpherePair
