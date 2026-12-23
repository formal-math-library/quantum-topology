/-
The closures of the idempotents of Aiston and Morton in the skein of the annulus.
-/
import Canon.Homfly.AistonMorton
import Canon.Homfly.AnnulusClosureMap

/-!
# Closed idempotents

The element `e_μ` of Aiston and Morton squares to a multiple `α_μ e_μ` of itself in the skein
algebra of braids.  The closure of `e_μ / α_μ` is the element `Q_μ` of the skein of the annulus.

## Main definition

* `Homfly.Annulus.IsIdempotentClosure x v s μ Q`: `Q` is this element.
-/

noncomputable section

namespace Homfly.Annulus

variable {R : Type*} [CommRing R]

/-- The element `Q` of the skein of the annulus, at `z = s - s⁻¹`, is `Q_μ`, the closure of the
idempotent of Aiston and Morton of the Young diagram `μ`: for some unit `α` the element `e_μ` of
the skein algebra of braids has the square `α e_μ`, and `α Q` is the closure of `e_μ`.

See more: lukac-idempotents-hecke-algebra p.4
See more: morton-manchon-geometrical-relations-plethysms p.11
Convention: stated as a relation, which has a solution only where α can be inverted; the parameter x of Aiston and Morton is kept, 1 in the sources cited. -/
def IsIdempotentClosure (x v s : Rˣ) (μ : YoungDiagram)
    (Q : ClosedSkein region x v ((s : R) - ↑s⁻¹)) : Prop :=
  ∃ α : Rˣ, aistonMortonElement x s μ * aistonMortonElement x s μ =
      (α : R) • aistonMortonElement x s μ ∧
    (α : R) • Q = closure x v _ μ.cells.card (aistonMortonElement x s μ)

end Homfly.Annulus
