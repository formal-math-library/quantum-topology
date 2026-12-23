/-
The Y-filtration of the rational span of a class of Lagrangian cobordisms.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# The Y-filtration of a class of cobordisms

A family of disjoint Y-graphs in a cobordism gives its surgery bracket, the alternating sum of
the surgeries along the subfamilies. The brackets of families of `k` Y-graphs span the step `k`
of the Y-filtration of the rational vector space on a Y-equivalence class.

## Main definitions

* `FiniteTypeFoundations.IsSurgeryBracket M₀ P G x`: `x` is the surgery bracket of the family `G`.
* `FiniteTypeFoundations.yFiltration M₀ k`: the step `F_k`.
* `FiniteTypeFoundations.YGraded M₀ i`: the quotient `F_i / F_{i+1}`.
-/

open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- `x` is the **surgery bracket** of the family `G` of Y-graphs in the interior piece `P` of the
cobordism `M`: with solid tori `κ i` around their framed links in pairwise disjoint neighbourhoods,
it is the sum over the subfamilies `p` of `(-1) ^ |p|` times the class of a result of surgery of
`M` along the members of `p`.

See more: chm-functorial-lmo-invariant p.40 ; ggp-calculus-clovers-finite p.4
Convention: for a family of Y-graphs, into which every clasper splits with the same bracket up to sign; the surgeries are relations, and the results are members of the class. The family is a Y-link with its simple colouring, the case to which the second source reduces its brackets. -/
def IsSurgeryBracket (M₀ : LagrangianClass g f) {M : Cobordism g f}
    (P : Cobordism.InteriorPiece M) {k : ℕ}
    (G : Fin k → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (x : yGraphClass M₀ →₀ ℚ) : Prop :=
  ∃ (U : Fin k → Set P.space.carrier)
    (κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier)
    (R : Finset (Fin k) → Cobordism g f) (W : Finset (Fin k) → yGraphClass M₀),
    (∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i)) ∧
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧
    (∀ p : Finset (Fin k), Quot.mk _ (R p) = (W p).1.1 ∧
      M.IsSurgeryAlong P (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) (R p)) ∧
    x = ∑ p : Finset (Fin k), ((-1 : ℚ) ^ p.card) • Finsupp.single (W p) 1

/-- The surgery brackets of the families of `k` disjoint Y-graphs in the members of a class. -/
def surgeryBrackets (M₀ : LagrangianClass g f) (k : ℕ) : Set (yGraphClass M₀ →₀ ℚ) :=
  {x | ∃ (c : yGraphClass M₀) (M : Cobordism g f) (_ : Quot.mk _ M = c.1.1)
    (P : Cobordism.InteriorPiece M)
    (G : Fin k → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
    IsSurgeryBracket M₀ P G x}

/-- The **Y-filtration** `F_k` of the rational vector space on the Y-equivalence class of `M₀`:
the span of the surgery brackets of the families of `k` disjoint Y-graphs in members of the
class, and everything for `k = 0`.  The brackets of the claspers with `k` nodes have the same span,
by `FurtherTheory.SurgeryBracket.yFiltration_eq_span_isClasperBracket`.

See more: chm-functorial-lmo-invariant p.40 ; ggp-calculus-clovers-finite p.4
Convention: the claspers of internal degree `k` of the source enter through the `k` Y-graphs into which they split, with the same brackets up to sign. These are the Y-links by which the second source defines the filtration, over `ℚ` and inside one class. -/
def yFiltration (M₀ : LagrangianClass g f) : ℕ → Submodule ℚ (yGraphClass M₀ →₀ ℚ)
  | 0 => ⊤
  | k + 1 => Submodule.span ℚ (surgeryBrackets M₀ (k + 1))

/-- The graded piece `G_i = F_i / F_{i+1}` of the Y-filtration.

See more: chm-functorial-lmo-invariant p.40
Convention: one piece at a time; the graded space of the source is the product of these over all `i ≥ 0`. -/
abbrev YGraded (M₀ : LagrangianClass g f) (i : ℕ) : Type 1 :=
  yFiltration M₀ i ⧸ (yFiltration M₀ (i + 1)).submoduleOf (yFiltration M₀ i)

end FiniteTypeFoundations

end
