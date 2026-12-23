import Canon.AlgebraicTopology.Quasicategory.Operad.TensK

universe u

open CategoryTheory Limits Simplicial Opposite SimplexCategory

namespace SSet.CutPlanarFiberExample

/-- Outside the regime: the constant map `Δ⁰ → N(Δᵒᵖ)` at `[1]` is not a planar ∞-operad (it has
no object over `[0]`), so it lies off the source's hypothesis.
Catalogue: ht-not-fibers-o-n-and-the-underlying-category-of-a-planar-operad. -/
theorem not_isPlanarInfinityOperad_const :
    ¬ IsPlanarInfinityOperad (const (X := Δ[0]) (deltaOpVertex.{u} 1)) := by
  intro h
  obtain ⟨x, -, hx, -⟩ := h.2.2.2 0 Fin.elim0 fun i => i.elim0
  have h' := congrArg (fun v => (v : deltaOpNerve.{u} _⦋0⦌).down.obj 0) hx
  change op ⦋1⦌ = op ⦋0⦌ at h'
  exact absurd (congrArg (fun a => a.unop.len) h') (by decide)

end SSet.CutPlanarFiberExample
