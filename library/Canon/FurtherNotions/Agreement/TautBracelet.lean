/-
Bracelets as taut loops whose holonomy is a power.
-/
import Canon.MarkedSurface.Skein
import Canon.Skein.Bracelet.Basic
import Canon.Skein.Bracelet.Chain
import Canon.Skein.Diagram.TautDiagram

/-!
# Bracelets as taut loops

Let `L` be a simple loop on a marked surface and `γ` its holonomy, an element of the fundamental
group of the surface without the marked points.  The `k`-th bracelet of `L` is the loop with the
holonomy `γ ^ k` that is drawn tautly, that is, with as few crossings as possible.  The bracelet of
an integer lamination is the product, in the skein algebra at `q = 1`, of the bracelets of its
loops and of the powers of its arcs.  (D. Thurston, *Positive basis for surface skein algebras*,
Section 4.)

The element `MarkedSurface.bracelet` of the skein algebra is given by Chebyshev polynomials in the
classes of the loops instead.  On a compact oriented surface it is the bracelet of the lamination in
the sense of this file (`Links5.isLaminationBracelet_iff`).

## Main definitions

* `FurtherNotions.IsTautBracelet L k D`: the loop `D` is a `k`-th bracelet of the simple loop `L`.
* `FurtherNotions.IsLaminationBracelet μ x`: the element `x` of the skein algebra is the bracelet of the
  integer lamination `μ`.
-/

namespace FurtherNotions

open MarkedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-- The diagram `D` is a *`k`-th bracelet* `Brac_k(L)` of the simple loop `L`, for an integer
`k > 0`: it is a taut loop, and its holonomy is the `k`-th power of the holonomy of `L`.

The holonomy of a loop is its class in the fundamental group of the surface without the marked
points.  It depends on a path from a base point to the loop; here some base point and some paths
will do.

See more: thurston-positive-basis-skein p.4
Convention: the diagrams of the source have no direction, so the holonomy of `D` run backwards may be this power instead; `Brac_0(L) = 2` is no diagram and is left out. -/
def IsTautBracelet (L : CurveDiagram I S P) (k : ℕ) (D : CurveDiagram I S P) : Prop :=
  0 < k ∧ L.IsLoop ∧ L.IsSimple ∧ D.IsLoop ∧ D.IsTautDiagram ∧
    ∃ (i : Fin L.nL) (j : Fin D.nL) (x : ((P : Set S)ᶜ : Set S)) (δ : Path x (L.loopPath i).1)
      (ε : Path x (D.loopPath j).1), D.loopHolonomy j ε = L.loopHolonomy i δ ^ k ∨
        (D.loopHolonomy j ε)⁻¹ = L.loopHolonomy i δ ^ k

/-- The element `x` of the skein algebra is the *bracelet* `Brac(μ)` of the integer lamination `μ`:
the product over its pairs `(a, C)` of the class of an `a`-th bracelet of `C`, if `C` is a loop, and
of the power `⟨C⟩ ^ a`, if `C` is an arc.

See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.4 -/
def IsLaminationBracelet (μ : IntegerLamination I S P) (x : SkeinAlgebra (P : Set S)) : Prop :=
  ∃ y : ℕ+ × CurveDiagram I S P → SkeinAlgebra (P : Set S),
    (∀ p ∈ μ.pairs, (∃ D, IsTautBracelet p.2 p.1 D ∧ y p = SkeinAlgebra.mk P D.support) ∨
      p.2.IsArc ∧ y p = SkeinAlgebra.mk P p.2.support ^ (p.1 : ℕ)) ∧ x = ∏ p ∈ μ.pairs, y p

end FurtherNotions
