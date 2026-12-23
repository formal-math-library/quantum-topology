import Canon.Analysis.Convex.Elementary

namespace ConvexElementarySanity

/-- On any interval `I` of the real line (an order-connected subset of `ℝ`, of any kind: open,
closed, half-open, bounded or unbounded), the affine function `x ↦ a x + b` satisfies
`f (t x + (1 - t) y) = t f(x) + (1 - t) f(y)` for `x, y ∈ I` and `t ∈ [0, 1]`, and is convex
on `I`.
See more: Shoup, A Computational Introduction to Number Theory and Algebra, Appendix A8,
unnumbered (convex function), p. 564.
Catalogue: nt-def-convex-function. -/
theorem convexOn_affine_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) (a b : ℝ) :
    (∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        a * (t * x + (1 - t) * y) + b = t * (a * x + b) + (1 - t) * (a * y + b)) ∧
      ConvexOn ℝ I (fun x => a * x + b) := by
  refine ⟨fun x _ y _ t _ => by ring, hI.convex, fun x _ y _ s t _ _ hst => ?_⟩
  simp only [smul_eq_mul]
  exact le_of_eq (by linear_combination (-b) * hst)

end ConvexElementarySanity
