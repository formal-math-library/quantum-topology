import Canon.Jacobi.BasedSpace
import Canon.Jacobi.BoundaryConnectedProjection
import Canon.Lemmas.Jacobi.BasedSpace

/-!
# The boundary-connected part of the completed space of based Jacobi diagrams

A diagram based on a skeleton `X` and a set `Y` of labelled asterisks is boundary-connected when
each component of its graph has a univalent vertex on `X`; a component all of whose univalent
vertices carry labels does not count. In the completed space `A(X ∪ Y)` the boundary-connected
diagrams span the part `A_bc(X ∪ Y)`, whose elements are the formal sums of these diagrams. For
`Y` empty the boundary-connected projection sends `A(X)` onto `A_bc(X)`: in each degree it kills
the diagrams with a component that does not meet `X` and fixes the others.

## Main definitions

* `Jacobi.ListedDiagram.MeetsSkeleton`: every component of the diagram meets the skeleton.
* `Jacobi.BasedSpace.boundaryConnected k closed Y`: the part `A_bc(X ∪ Y)` of `A(X ∪ Y)`.
* `Jacobi.BasedSpace.boundaryConnectedProjection k closed`: the projection `π^bc` of `A(X)` onto
  `A_bc(X)`.
-/

noncomputable section

namespace Jacobi

namespace ListedDiagram

variable {X Y : Type}

/-- Every connected component of a diagram based on `X ∪ Y` meets the skeleton `X`: from every
vertex, trivalent or univalent, a chain of edges leads to a univalent vertex that lies on a
component of `X`. A univalent vertex with a label in `Y` does not lie on `X`. -/
def MeetsSkeleton (D : ListedDiagram (X ⊕ Y)) : Prop :=
  ∀ a : D.V ⊕ D.L, ∃ (x : X) (l : D.L),
    l ∈ D.legs (Sum.inl x) ∧ D.graph.Linked a (Sum.inr l)

/-- With no labels a diagram meets the skeleton in every component exactly when, as a diagram
with support the skeleton, it has no vacuum component. -/
theorem isBoundaryConnected_unbased_iff [IsEmpty Y] (D : ListedDiagram (X ⊕ Y))
    (h : ∀ y, D.legs (Sum.inr y) = []) :
    (D.unbased h).IsBoundaryConnected ↔ D.MeetsSkeleton := by
  have hleg : ∀ l : D.L, ∃ x : X, l ∈ D.legs (Sum.inl x) := fun l => by
    obtain ⟨x | y, hs⟩ := D.legs_cover l
    · exact ⟨x, hs⟩
    · exact isEmptyElim y
  constructor
  · rintro hD (v | l)
    · obtain ⟨l, hl⟩ := hD v
      obtain ⟨x, hx⟩ := hleg l
      exact ⟨x, l, hx, hl⟩
    · obtain ⟨x, hx⟩ := hleg l
      exact ⟨x, l, hx, Diagram.Linked.refl _ _⟩
  · intro hD v
    obtain ⟨x, l, -, hl⟩ := hD (Sum.inl v)
    exact ⟨l, hl⟩

end ListedDiagram

namespace BasedSpace

variable (k : Type*) [CommRing k] {X : Type} (closed : X → Bool) (Y : Type)

/-- The term of degree `n` of `A_bc(X ∪ Y)`: the span, in the space of finite combinations, of
the classes of the diagrams of degree `n` each of whose components meets the skeleton. -/
def boundaryConnectedTerms (n : ℕ) : Submodule k (BasedSpace k closed Y) :=
  Submodule.span k
    {a | ∃ D : ListedDiagram (X ⊕ Y), D.degree = n ∧ D.MeetsSkeleton ∧ a = of k closed Y D}

/-- The part `A_bc(X ∪ Y)` of the completed space `A(X ∪ Y)` of Jacobi diagrams based on a
skeleton `X` and labelled asterisks `Y`: the subspace spanned by the boundary-connected diagrams,
those in which each connected component meets `X`, so that none is disjoint from `X`. Spanned is
meant in the completed space: an element is a formal sum whose term of each degree is a linear
combination of the classes of boundary-connected diagrams of that degree.

See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.8
Convention: the span is taken degree by degree in the completion, so it holds the infinite sums; a univalent vertex with a label is not on the skeleton; components and labels are indexed by any types, where the source has a compact 1-manifold and a finite set; any commutative ring. -/
def boundaryConnected : Submodule k (Completed k closed Y) :=
  (GradedCompletion.space (boundaryConnectedTerms k closed Y)).comap
    (Completed k closed Y).subtype

/-- The map of the finite combinations of diagrams on a skeleton without labels that keeps the
boundary-connected diagrams and sends the others to zero: the map `SupportSpace.dropVacuum`,
read in `A^f(X)`. -/
def keepBoundaryConnected :
    BasedSpace k closed Empty →ₗ[k] BasedSpace k closed Empty :=
  ofSupport k closed Empty ∘ₗ SupportSpace.dropVacuum k closed ∘ₗ toSupport k closed Empty

open Classical in
/-- The value of `keepBoundaryConnected` on the class of a diagram. -/
theorem keepBoundaryConnected_of (D : ListedDiagram (X ⊕ Empty)) :
    keepBoundaryConnected k closed (of k closed Empty D) =
      if D.MeetsSkeleton then of k closed Empty D else 0 := by
  have h : ∀ y, D.legs (Sum.inr y) = [] := fun y => y.elim
  have hiff := D.isBoundaryConnected_unbased_iff h
  rw [keepBoundaryConnected, LinearMap.comp_apply, LinearMap.comp_apply, toSupport_of D h,
    SupportSpace.dropVacuum_of]
  by_cases hD : D.MeetsSkeleton
  · rw [if_pos hD, if_pos (hiff.mpr hD), ofSupport_of, ListedDiagram.based_unbased]
  · rw [if_neg hD, if_neg fun h' => hD (hiff.mp h'), map_zero]

/-- In each degree `keepBoundaryConnected` takes its values in the term of `A_bc(X)`. -/
theorem keepBoundaryConnected_mem {n : ℕ} {a : BasedSpace k closed Empty}
    (ha : a ∈ degreePart k closed Empty n) :
    keepBoundaryConnected k closed a ∈ boundaryConnectedTerms k closed Empty n := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨D, hD, rfl⟩ := ha
    classical
    rw [keepBoundaryConnected_of]
    split_ifs with h
    · exact Submodule.subset_span ⟨D, hD, h, rfl⟩
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The terms of `A_bc(X ∪ Y)` are homogeneous. -/
theorem boundaryConnectedTerms_le (n : ℕ) :
    boundaryConnectedTerms k closed Y n ≤ degreePart k closed Y n :=
  Submodule.span_mono fun _ ⟨D, hD, _, ha⟩ => ⟨D, hD, ha⟩

/-- The boundary-connected projection `π^bc : A(X) → A_bc(X)` on the completed space of Jacobi
diagrams based on a skeleton `X`, with no asterisks: the linear map that, applied to each term of
a series, sends a diagram with a vacuum component, a connected component not meeting `X`, to
zero and a diagram without one to itself. When `X` is one circle it is the projection
`π^bc : A → A_bc`, multiplicative for the connected sum.

See more: bar-natan-le-thurston-wheels p.24
See more: bar-natan-le-thurston-wheels p.8
See more: bar-natan-le-thurston-wheels p.24
See more: bar-natan-le-thurston-wheels p.8
Convention: `A(X)` is `A(X ∪ Y)` for `Y` empty, the diagram spaces named by the source; the map acts degree by degree on the completion; any commutative ring and any type of components. -/
def boundaryConnectedProjection :
    Completed k closed Empty →ₗ[k] boundaryConnected k closed Empty where
  toFun a := ⟨⟨fun n => keepBoundaryConnected k closed (a.1 n),
      fun n => boundaryConnectedTerms_le k closed Empty n
        (keepBoundaryConnected_mem k closed (a.2 n))⟩,
    fun n => keepBoundaryConnected_mem k closed (a.2 n)⟩
  map_add' a b := Subtype.ext <| Subtype.ext <| funext fun n =>
    (keepBoundaryConnected k closed).map_add (a.1 n) (b.1 n)
  map_smul' r a := Subtype.ext <| Subtype.ext <| funext fun n =>
    (keepBoundaryConnected k closed).map_smul r (a.1 n)

end BasedSpace

end Jacobi

end
