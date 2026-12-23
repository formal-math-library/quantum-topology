import Canon.Jacobi.SupportSpace

/-!
# The space of Jacobi diagrams based on a skeleton and a set of asterisks

Bar-Natan, Le and Thurston fix a compact oriented 1-manifold `X`, the skeleton, and a finite set
`Y` of labelled asterisks. A Jacobi diagram based on `X ∪ Y` is a vertex-oriented uni-trivalent
graph each of whose univalent vertices either lies on the skeleton or carries a label in `Y`.
These diagrams span the space `A^f(X ∪ Y)` once the relations AS, IHX and STU are imposed, and
`A(X ∪ Y)` is the completion of this space for the degree.

## Main definitions

* `Jacobi.BasedSpace k closed Y`: the space `A^f(X ∪ Y)` spanned by the diagrams based on
  `X ∪ Y` modulo the relations AS, IHX and STU, whose instances are listed in
  `Jacobi.BasedSpace.relators k closed Y`.
* `Jacobi.BasedSpace.degreePart k closed Y n`: its part of degree `n`.
* `Jacobi.BasedSpace.Completed k closed Y`: the completion `A(X ∪ Y)` for the degree.
-/

noncomputable section

namespace Jacobi

open Finsupp

namespace ListedDiagram

variable {X Y : Type}

/-- Two diagrams based on `X ∪ Y` are identified when bijections of their trivalent and of their
univalent vertices carry the graph of the first to that of the second, keeping the three slots
of every trivalent vertex in place, and carry the univalent vertices on each component of the
skeleton to those on the same component, in the same order on an interval (`closed x = false`)
and in the same cyclic order on a circle (`closed x = true`), and the univalent vertices with a
label to those with the same label, in any order. -/
def BasedIso (closed : X → Bool) (D E : ListedDiagram (X ⊕ Y)) : Prop :=
  ∃ (f : D.V ≃ E.V) (g : D.L ≃ E.L),
    E.graph = D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) ∧
    (∀ x, if closed x then (E.legs (Sum.inl x)).IsRotated ((D.legs (Sum.inl x)).map g)
      else E.legs (Sum.inl x) = (D.legs (Sum.inl x)).map g) ∧
    ∀ y, (E.legs (Sum.inr y)).Perm ((D.legs (Sum.inr y)).map g)

end ListedDiagram

namespace BasedSpace

variable (k : Type*) [CommRing k] {X : Type} (closed : X → Bool) (Y : Type)

/-- The instances of the relations AS, IHX and STU between the Jacobi diagrams based on
`X ∪ Y`: the formal combinations of diagrams that are set to zero in `A^f(X ∪ Y)`. The skeleton
`X` is the oriented 1-manifold whose components are labelled by `X`, the component `x` being a
circle when `closed x` is true and an interval otherwise, and `Y` is the set of the labels of the
asterisks. A diagram is a `Jacobi.ListedDiagram` on `X ⊕ Y`: its univalent vertices listed at
`Sum.inl x` lie on the component `x`, in their order along it, and those listed at `Sum.inr y`
carry the label `y`.

* Identification: `E - D` for two diagrams that differ by a renaming of the vertices, by the
  choice of the point at which the list of the univalent vertices on a circle starts, and by the
  order in which the univalent vertices with one label are listed.
* AS: `D' + D`, where `D'` is `D` with the cyclic order reversed at one trivalent vertex.
* IHX: `I - H + X` for an edge `e` of `I` joining two distinct trivalent vertices, where, for the
  ends `2`, `1` of the other edges at the first vertex and `3`, `4` of those at the second, the
  cyclic orders are `(e, 2, 1)` and `(e, 3, 4)` in `I`, `(e, 1, 3)` and `(e, 4, 2)` in `H`, and
  `(e, 2, 3)` and `(e, 4, 1)` in `X`.
* STU: `S - T + U` for two univalent vertices `p`, `q` that follow each other on a component of
  the skeleton, `p` first, in `T`; in `U` they have exchanged their places, and in `S` they are
  merged at a new trivalent vertex, with cyclic order (the edge to the skeleton, the edge of
  `q`, the edge of `p`). There is no such relation at the univalent vertices with a label. -/
def relators : Set (ListedDiagram (X ⊕ Y) →₀ k) :=
  {r | ∃ D E : ListedDiagram (X ⊕ Y), ListedDiagram.BasedIso closed D E ∧
      r = single E 1 - single D 1} ∪
  {r | ∃ (D : ListedDiagram (X ⊕ Y)) (v : D.V) (i j : Fin 3), i ≠ j ∧
      r = single (D.swapSlots v i j) 1 + single D 1} ∪
  {r | ∃ (D : ListedDiagram (X ⊕ Y)) (v w : D.V), v ≠ w ∧
      D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) ∧
      r = single D 1 - single (D.ihxH v w) 1 + single (D.ihxX v w) 1} ∪
  {r | ∃ (D : ListedDiagram (X ⊕ Y)) (x : X) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      D.legs (Sum.inl x) = l₁ ++ p :: q :: l₂ ∧
      r = single (D.fuse p q hpq) 1 - single D 1 + single (D.permLegs (Equiv.swap p q)) 1}

end BasedSpace

/-- The space `A^f(X ∪ Y)` of Jacobi diagrams based on `X ∪ Y`, over `k`: the formal linear
combinations of the Jacobi diagrams based on `X ∪ Y` modulo the span of all instances of the
relations AS (`D' = -D` when the cyclic order at one trivalent vertex is reversed), IHX
(`I = H - X`) and STU (`S = T - U`, at two neighbouring univalent vertices on the skeleton),
listed in `Jacobi.BasedSpace.relators`, and of the identification of diagrams. The skeleton `X`
is the oriented 1-manifold whose components are labelled by `X`, the component `x` being a circle
when `closed x` is true and an interval otherwise; `Y` is the set of the labels of the
asterisks. The graph of a diagram may have connected components without univalent vertices.

See more: bar-natan-le-thurston-wheels p.8
Convention: a diagram is a `Jacobi.ListedDiagram` on `X ⊕ Y`: the legs listed at `inl x` lie on the component `x`, in order, a circle being cut at a point; those at `inr y` carry the label `y`, in any order; IHX at slots 0, STU is `S = T - U`; any commutative ring and any types `X`, `Y`. -/
def BasedSpace (k : Type*) [CommRing k] {X : Type} (closed : X → Bool) (Y : Type) : Type _ :=
  (ListedDiagram (X ⊕ Y) →₀ k) ⧸ Submodule.span k (BasedSpace.relators k closed Y)
deriving AddCommGroup, Module k

namespace BasedSpace

variable (k : Type*) [CommRing k] {X : Type} (closed : X → Bool) (Y : Type)

/-- The quotient map from the formal combinations of diagrams. -/
def mk : (ListedDiagram (X ⊕ Y) →₀ k) →ₗ[k] BasedSpace k closed Y :=
  Submodule.mkQ _

/-- The class of a diagram based on `X ∪ Y` in the space `A^f(X ∪ Y)`. -/
def of (D : ListedDiagram (X ⊕ Y)) : BasedSpace k closed Y :=
  mk k closed Y (single D 1)

/-- The part of degree `n` of the space `A^f(X ∪ Y)`: the submodule spanned by the classes of the
diagrams of degree `n`, the degree of a diagram being half the number of the vertices, univalent
and trivalent, of its graph. -/
def degreePart (n : ℕ) : Submodule k (BasedSpace k closed Y) :=
  Submodule.span k {a | ∃ D : ListedDiagram (X ⊕ Y), D.degree = n ∧ a = of k closed Y D}

/-- The space `A(X ∪ Y)` of Jacobi diagrams based on `X ∪ Y`, over `k`: the completion of the
space `A^f(X ∪ Y)` of Jacobi diagrams based on `X ∪ Y` modulo the relations AS, IHX and STU,
`Jacobi.BasedSpace k closed Y`, for the grading by the degree of diagrams. Here `X` is the
skeleton, an oriented 1-manifold whose components are labelled by `X`, the component `x` being a
circle when `closed x` is true and an interval otherwise, and `Y` is the set of the labels of the
asterisks. An element is a sequence `(a₀, a₁, a₂, …)` in which `a_n` lies in the part of degree
`n` of `A^f(X ∪ Y)`, that is, a formal infinite sum `a₀ + a₁ + a₂ + ⋯`; the sequences are added
and multiplied by scalars term by term.

See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.8
Convention: the completion is the product of the parts of each degree, kept as the sequences of homogeneous terms; components of the skeleton and asterisks are labelled by any types `X` and `Y`, where the source has a compact 1-manifold and a finite set; `k` is any commutative ring. -/
def Completed : Submodule k (ℕ → BasedSpace k closed Y) :=
  GradedCompletion.space (degreePart k closed Y)

end BasedSpace

end Jacobi
