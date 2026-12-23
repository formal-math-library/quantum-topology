/-
Graphs of births and saddles, and their polynomials.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Multiset.Bind

/-!
# Graphs of births and saddles

A surface built from births and saddles alone, between circles labelled by `ι` below and by `κ`
above, has a graph: its vertices are the lower circles and the births, each saddle is an edge
between the vertices that it joins, and each upper circle has a vertex.  A polynomial in the upper
circles goes back to one in the lower circles: put each upper variable at its vertex, multiply by
the sum of the ends of each edge, and take the coefficient of the product of all the births.

## Main definitions

* `SaddleGraph`, with `SaddleGraph.comp`, `SaddleGraph.euler` and `SaddleGraph.IsRooted`;
* `SaddleGraph.pullback`: the polynomial below of a polynomial above.
-/

noncomputable section

open MvPolynomial

/-- A graph of births and saddles between the lower vertices `ι` and the upper ones `κ`. -/
structure SaddleGraph (ι κ : Type*) where
  /-- The births. -/
  born : Type
  /-- The births are finitely many. -/
  fintypeBorn : Fintype born
  /-- The saddles, each by the vertices that it joins. -/
  edges : Multiset ((ι ⊕ born) × (ι ⊕ born))
  /-- The vertex of each upper circle. -/
  root : κ → ι ⊕ born

namespace SaddleGraph

variable {ι κ μ : Type*}

instance instFintypeBorn (g : SaddleGraph ι κ) : Fintype g.born :=
  g.fintypeBorn

/-- The graph without births and saddles of a map of the upper circles to the lower ones. -/
def ofMap (e : κ → ι) : SaddleGraph ι κ :=
  ⟨Empty, inferInstance, 0, fun j => .inl (e j)⟩

/-- One graph on top of the other. -/
def comp (g : SaddleGraph ι κ) (g' : SaddleGraph κ μ) : SaddleGraph ι μ :=
  ⟨g.born ⊕ g'.born, inferInstance,
    (g.edges.map fun e => (Sum.map id Sum.inl e.1, Sum.map id Sum.inl e.2)) +
      g'.edges.map fun e => (Sum.elim (Sum.map id Sum.inl ∘ g.root) (Sum.inr ∘ Sum.inr) e.1,
        Sum.elim (Sum.map id Sum.inl ∘ g.root) (Sum.inr ∘ Sum.inr) e.2),
    Sum.elim (Sum.map id Sum.inl ∘ g.root) (Sum.inr ∘ Sum.inr) ∘ g'.root⟩

/-- The number of births less that of saddles. -/
def euler (g : SaddleGraph ι κ) : ℤ :=
  Fintype.card g.born - Multiset.card g.edges

/-- Two vertices are joined by a saddle. -/
def Adj (g : SaddleGraph ι κ) (v w : ι ⊕ g.born) : Prop :=
  (v, w) ∈ g.edges

/-- The connected components of the graph. -/
abbrev Component (g : SaddleGraph ι κ) : Type _ :=
  Quot g.Adj

/-- The component of a vertex. -/
def component (g : SaddleGraph ι κ) (v : ι ⊕ g.born) : g.Component :=
  Quot.mk _ v

/-- Every component has a lower vertex. -/
def IsRooted (g : SaddleGraph ι κ) : Prop :=
  ∀ b : g.born, ∃ i, g.component (.inl i) = g.component (.inr b)

/-- The coefficient of the product of all the variables of `β`. -/
def bornCoeff (ι β : Type*) [Fintype β] (p : MvPolynomial (ι ⊕ β) ℤ) : MvPolynomial ι ℤ :=
  (sumAlgEquiv ℤ β ι (rename Sum.swap p)).coeff (Finsupp.equivFunOnFinite.symm 1)

/-- The product over the saddles of the sums of their two ends. -/
def poly (g : SaddleGraph ι κ) : MvPolynomial (ι ⊕ g.born) ℤ :=
  (g.edges.map fun e => X e.1 + X e.2).prod

/-- The polynomial below of a polynomial above. -/
def pullback (g : SaddleGraph ι κ) (q : MvPolynomial κ ℤ) : MvPolynomial ι ℤ :=
  bornCoeff ι g.born (g.poly * rename g.root q)

end SaddleGraph

end
