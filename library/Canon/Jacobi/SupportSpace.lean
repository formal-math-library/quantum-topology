import Canon.Jacobi.SupportDiagram
import Canon.Jacobi.TangleSpace
import Canon.RingTheory.GradedCompletion

/-!
# Chord diagrams with support a 1-manifold: the relations AS, IHX, STU and the completed space

The chord diagrams of Le, Murakami and Ohtsuki with support a compact oriented 1-manifold, in the
presentations `Jacobi.ListedDiagram X`, span a space `A(X)` once the presentations of one
diagram are identified and the relations AS, IHX and STU are imposed. The dashed graph of such a
diagram may have connected components without univalent vertices.

## Main definitions

* `Jacobi.SupportSpace k closed`: the space `A(X)` spanned by the chord diagrams modulo the
  relations AS, IHX and STU, whose instances are listed in `Jacobi.SupportSpace.relators k closed`.
* `Jacobi.SupportSpace.degreePart k closed n`: its part of degree `n`.
* `Jacobi.SupportSpace.Completed k closed`: the completion `Â(X)` for the degree.
-/

noncomputable section

namespace Jacobi

open Finsupp

namespace ListedDiagram

variable {X : Type}

/-- The diagram in which a permutation `g` of the half-edges has acted on the dashed graph: the
half-edge `g a` is joined to `g b` when `a` was joined to `b`. For a transposition, two
half-edges exchange their partners. The vertices keep their places on the support. -/
abbrev conj (D : ListedDiagram X) (g : Equiv.Perm (HalfEdge D.V D.L)) : ListedDiagram X :=
  .ofNames D.names (D.graph.conj g) D.legs D.legs_nodup D.legs_disjoint D.legs_cover

/-- The diagram in which the half-edges in the slots `i` and `j` of the trivalent vertex `v` have
exchanged their partners: for `i ≠ j` the cyclic order at `v` is reversed. -/
abbrev swapSlots (D : ListedDiagram X) (v : D.V) (i j : Fin 3) : ListedDiagram X :=
  D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))

/-- The diagram `H` of an IHX relation whose diagram `I` is `D`, for an edge `e` of `D` that
joins slot `0` of `v` to slot `0` of `w`. Call `2`, `1` the ends of the edges in the slots `1`,
`2` of `v`, and `3`, `4` those of the edges in the slots `1`, `2` of `w`, so that the cyclic
orders in `D` are `(e, 2, 1)` at `v` and `(e, 3, 4)` at `w`. In `H` they are `(e, 4, 2)` at `v`
and `(e, 1, 3)` at `w`: the slots `2` of `v` and `w` exchange their partners, and then the cyclic
orders at `v` and at `w` are reversed. -/
def ihxH (D : ListedDiagram X) (v w : D.V) : ListedDiagram X :=
  ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).swapSlots v 1 2).swapSlots w 1 2

/-- The diagram `X` of an IHX relation whose diagram `I` is `D`, for an edge `e` of `D` that
joins slot `0` of `v` to slot `0` of `w`. With the ends named as for `ihxH`, the cyclic orders in
it are `(e, 2, 3)` at `v` and `(e, 4, 1)` at `w`: slot `2` of `v` and slot `1` of `w` exchange
their partners, and then the cyclic order at `w` is reversed. -/
def ihxX (D : ListedDiagram X) (v w : D.V) : ListedDiagram X :=
  (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).swapSlots w 1 2

/-- The diagram in which the univalent vertices are renamed by a permutation `σ`, so that `σ l`
takes the place of `l` on the support, while the dashed graph is unchanged. For a transposition,
two univalent vertices exchange their places. -/
def permLegs (D : ListedDiagram X) (σ : Equiv.Perm D.L) : ListedDiagram X :=
  .ofNames D.names (graph := D.graph) (legs := fun x => (D.legs x).map σ)
    (legs_nodup := fun x => (D.legs_nodup x).map σ.injective)
    (legs_disjoint := fun x y hxy => by
      intro a ha hb
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp ha
      obtain ⟨c, hc, hbc⟩ := List.mem_map.mp hb
      rw [σ.injective hbc] at hc
      exact D.legs_disjoint x y hxy hb' hc)
    (legs_cover := fun l => by
      obtain ⟨x, hx⟩ := D.legs_cover (σ.symm l)
      exact ⟨x, List.mem_map.mpr ⟨_, hx, by simp⟩⟩)

/-- The diagram in which two distinct univalent vertices `p` and `q` are merged into one at the
place of `p`: a new trivalent vertex `none` is added, its slot `0` is joined to that univalent
vertex, its slot `1` to the former partner of `q`, and its slot `2` to the former partner of
`p`. -/
def fuse (D : ListedDiagram X) (p q : D.L) (hpq : p ≠ q) : ListedDiagram X :=
  .mk (V := Option D.V) (L := {l : D.L // l ≠ q})
    (graph := Diagram.ofPerm (Diagram.fuseEquiv p q hpq)
      (Equiv.sumCongr D.graph.pair (Equiv.swap 0 1))
      (fun a => by rcases a with a | a <;> simp)
      (fun a => by
        rcases a with a | a
        · simp [D.graph.pair_ne]
        · fin_cases a <;> simp))
    (legs := fun x => (D.legs x).filterMap fun l => if h : l ≠ q then some ⟨l, h⟩ else none)
    (legs_nodup := fun x => by
      refine (D.legs_nodup x).filterMap ?_
      intro a a' b hb hb'
      by_cases ha : a ≠ q <;> by_cases ha' : a' ≠ q <;> simp_all
      · rw [← hb'] at hb; exact congrArg Subtype.val hb)
    (legs_disjoint := fun x y hxy => by
      intro a ha hb
      obtain ⟨b, hb', hba⟩ := List.mem_filterMap.mp ha
      obtain ⟨c, hc, hca⟩ := List.mem_filterMap.mp hb
      by_cases h : b ≠ q <;> by_cases h' : c ≠ q <;> simp_all
      · rw [← hca] at hba
        have : b = c := congrArg Subtype.val hba
        subst this
        exact D.legs_disjoint x y hxy hb' hc)
    (legs_cover := fun l => by
      obtain ⟨x, hx⟩ := D.legs_cover l.1
      exact ⟨x, List.mem_filterMap.mpr ⟨l.1, hx, by simp [l.2]⟩⟩)

/-- Two chord diagrams with the same support are identified when bijections of their trivalent
and of their univalent vertices carry the dashed graph of the first to that of the second,
keeping the three slots of every trivalent vertex in place, and carry the univalent vertices on
each component of the support to those on the same component, in the same order on an interval
(`closed x = false`) and in the same cyclic order on a circle (`closed x = true`). -/
def Iso (closed : X → Bool) (D E : ListedDiagram X) : Prop :=
  ∃ (f : D.V ≃ E.V) (g : D.L ≃ E.L),
    E.graph = D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) ∧
    ∀ x, if closed x then (E.legs x).IsRotated ((D.legs x).map g)
      else E.legs x = (D.legs x).map g

end ListedDiagram

namespace SupportSpace

variable (k : Type*) [CommRing k] {X : Type} (closed : X → Bool)

/-- The instances of the relations AS, IHX and STU between chord diagrams with support the
compact oriented 1-manifold whose components are labelled by `X`, the component `x` being a circle
when `closed x` is true and an interval otherwise: the formal combinations of diagrams that are
set to zero in the space `A(X)`.

* Identification: `E - D` for two diagrams that differ by a renaming of the vertices and, on the
  circles, by the choice of the point at which the list of univalent vertices starts.
* AS: `D' + D`, where `D'` is `D` with the cyclic order reversed at one trivalent vertex.
* IHX: `I - H + X` for an edge `e` of `I` joining two distinct trivalent vertices, where, for the
  ends `2`, `1` of the other edges at the first vertex and `3`, `4` of those at the second, the
  cyclic orders are `(e, 2, 1)` and `(e, 3, 4)` in `I`, `(e, 1, 3)` and `(e, 4, 2)` in `H`, and
  `(e, 2, 3)` and `(e, 4, 1)` in `X`.
* STU: `S - T + U` for two univalent vertices `p`, `q` that follow each other on a component of
  the support, `p` first, in `T`; in `U` they have exchanged their places, and in `S` they are
  merged at a new trivalent vertex, with cyclic order (the edge to the support, the edge of `q`,
  the edge of `p`). -/
def relators : Set (ListedDiagram X →₀ k) :=
  {r | ∃ D E : ListedDiagram X, ListedDiagram.Iso closed D E ∧ r = single E 1 - single D 1} ∪
  {r | ∃ (D : ListedDiagram X) (v : D.V) (i j : Fin 3), i ≠ j ∧
      r = single (D.swapSlots v i j) 1 + single D 1} ∪
  {r | ∃ (D : ListedDiagram X) (v w : D.V), v ≠ w ∧
      D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) ∧
      r = single D 1 - single (D.ihxH v w) 1 + single (D.ihxX v w) 1} ∪
  {r | ∃ (D : ListedDiagram X) (x : X) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      D.legs x = l₁ ++ p :: q :: l₂ ∧
      r = single (D.fuse p q hpq) 1 - single D 1 + single (D.permLegs (Equiv.swap p q)) 1}

end SupportSpace

/-- The space `A(X)` of chord diagrams with support the compact oriented 1-manifold whose
components are labelled by `X`, over `k`: the formal linear combinations of chord diagrams modulo
the span of all instances of the relations AS (`D' = -D` when the cyclic order at one trivalent
vertex is reversed), IHX (`I = H - X`) and STU (`S = T - U`), listed in
`Jacobi.SupportSpace.relators`, and of the identification of diagrams. The component `x` is a
circle when `closed x` is true and an interval otherwise.

See more: le-murakami-ohtsuki p.4
See more: le-murakami-ohtsuki p.5
Convention: any commutative ring and any set of components, where the source has ℂ and finitely many; a diagram is written with named vertices and a starting point on each circle, and the identification of diagrams is imposed with the relations; in IHX `e` is in slot 0 at both vertices, else use AS. -/
def SupportSpace (k : Type*) [CommRing k] {X : Type} (closed : X → Bool) : Type _ :=
  (ListedDiagram X →₀ k) ⧸ Submodule.span k (SupportSpace.relators k closed)
deriving AddCommGroup, Module k

namespace SupportSpace

variable (k : Type*) [CommRing k] {X : Type} (closed : X → Bool)

/-- The quotient map from the formal combinations of chord diagrams. -/
def mk : (ListedDiagram X →₀ k) →ₗ[k] SupportSpace k closed :=
  Submodule.mkQ _

/-- The class of a chord diagram in the space `A(X)`. -/
def of (D : ListedDiagram X) : SupportSpace k closed :=
  mk k closed (single D 1)

/-- The part `A(X; R)(d)` of degree `n` of the space `A(X; R)` of Jacobi diagrams on the
oriented 1-manifold `X`: the submodule of `Jacobi.SupportSpace k closed` spanned by the classes of
the diagrams of degree `n`, the degree of a diagram being half the number of the vertices,
univalent and trivalent, of its graph.

See more: ohtsuki-problems-invariants p.26
See more: ohtsuki-problems-invariants p.27
Convention: the module `A(X; R)` of Jacobi diagrams on `X` modulo AS, IHX and STU is `Jacobi.SupportSpace k closed`, where `X` labels the components, circles and intervals, of the 1-manifold; the index is a natural number, no diagram having a negative degree. -/
def degreePart (n : ℕ) : Submodule k (SupportSpace k closed) :=
  Submodule.span k {a | ∃ D : ListedDiagram X, D.degree = n ∧ a = of k closed D}

/-- The completion `Â(X)` of the space `A(X)` of chord diagrams with support the compact oriented
1-manifold whose components are labelled by `X` (the component `x` is a circle when `closed x` is
true and an interval otherwise), for the grading by the degree, half the number of the vertices
of the dashed graph: the sequences `(a₀, a₁, a₂, …)` in which `a_n` lies in the part of degree `n`
of `A(X)`, that is, the formal infinite sums `a₀ + a₁ + a₂ + ⋯`, added and multiplied by scalars
term by term. It is the product of the parts of `A(X)`.

See more: le-murakami-ohtsuki p.4
Convention: the completion is the product of the parts of each degree, the form the page calls equivalent; the identification of diagrams keeps the cyclic orders, as the page's departure asks; any commutative ring and any set of components, where the source has ℂ and finitely many. -/
def Completed : Submodule k (ℕ → SupportSpace k closed) :=
  GradedCompletion.space (degreePart k closed)

end SupportSpace

end Jacobi
