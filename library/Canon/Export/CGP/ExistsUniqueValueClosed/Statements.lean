import Canon.CGP.ZInvariant

/-!
# The invariant of closed decorated cobordisms is well defined

Statement that every decorated cobordism from the empty decorated surface to itself has exactly
one value of the renormalised invariant of Blanchet, Costantino, Geer and Patureau-Mirand.
-/

open QuantumGroup UnrolledSl2

namespace Export

/-- **Closed decorated cobordisms have one invariant.** Let `r ≥ 2` be a level not divisible by
`4`, and `C` a decorated cobordism from the empty decorated surface to itself: a closed oriented
3-manifold with an admissible coloured ribbon graph, a compatible class and a weight.  Then
exactly one number is a value of the renormalised invariant on `C`
(`CGP.DecoratedCobordism.IsValue`).

Convention: the level is at least `2`, as in the source's setting; for `r = 1` there is no value.
Catalogue: qt-thm-w-export-decoratedcobordism-existsunique-iszvalue-of-not-dvd -/
theorem existsUnique_isValue_of_not_dvd (r : ℕ) [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    (C : CGP.DecoratedCobordism (CGP.DecoratedSurface.empty r)
      (CGP.DecoratedSurface.empty r)) : ∃! z : ℂ, C.IsValue z := sorry

end Export
