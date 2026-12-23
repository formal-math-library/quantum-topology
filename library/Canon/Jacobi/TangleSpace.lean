import Canon.Jacobi.TangleDiagram
import Canon.Jacobi.Sum
import Canon.Lemmas.Jacobi.Linked
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Spaces of Jacobi diagrams on a skeleton

The space of formal combinations of Jacobi diagrams with legs on given sites, modulo the
antisymmetry, IHX, STU and link relations. The space `B` of open diagrams and the space `C` of
closed diagrams on the Wilson loop are the cases of one free colour and of one circle.
-/

noncomputable section

namespace Jacobi

open Finsupp

namespace Diagram

variable {V L : Type*} [DecidableEq L]

/-- The bijection used to merge the legs `p` and `q`: the old half-edges and two new ones become
the half-edges of a graph with one more trivalent vertex `none` and without the leg `q`. The
half-edge of `q` becomes slot `1` of the new vertex, that of `p` becomes slot `2`, the first new
half-edge becomes slot `0` and the second one the half-edge of the leg that keeps the name `p`. -/
def fuseEquiv (p q : L) (hpq : p ≠ q) :
    HalfEdge V L ⊕ Fin 2 ≃ HalfEdge (Option V) {l : L // l ≠ q} where
  toFun
    | Sum.inl (Sum.inl (v, i)) => Sum.inl (some v, i)
    | Sum.inl (Sum.inr l) =>
      if h : l = q then Sum.inl (none, 1) else if l = p then Sum.inl (none, 2) else Sum.inr ⟨l, h⟩
    | Sum.inr i => if i = 0 then Sum.inl (none, 0) else Sum.inr ⟨p, hpq⟩
  invFun
    | Sum.inl (some v, i) => Sum.inl (Sum.inl (v, i))
    | Sum.inl (none, i) =>
      if i = 0 then Sum.inr 0 else if i = 1 then Sum.inl (Sum.inr q) else Sum.inl (Sum.inr p)
    | Sum.inr l => if l.1 = p then Sum.inr 1 else Sum.inl (Sum.inr l.1)
  left_inv x := by
    rcases x with (⟨v, i⟩ | l) | i
    · rfl
    · by_cases h : l = q
      · subst h; simp
      · by_cases h' : l = p
        · subst h'; simp [h]
        · simp [h, h']
    · fin_cases i <;> simp
  right_inv x := by
    rcases x with ⟨_ | v, i⟩ | ⟨l, hl⟩
    · fin_cases i <;> simp [hpq]
    · rfl
    · by_cases h' : l = p
      · subst h'; simp
      · simp [h', hl]

/-- After two legs are merged at a new vertex, every trivalent vertex is still joined to a leg. -/
theorem fuse_linked_leg [Finite V] [Finite L] (G : Diagram V L) (p q : L) (hpq : p ≠ q)
    (hp : ∀ a, Equiv.sumCongr G.pair (Equiv.swap (0 : Fin 2) 1)
      (Equiv.sumCongr G.pair (Equiv.swap (0 : Fin 2) 1) a) = a)
    (hp' : ∀ a, Equiv.sumCongr G.pair (Equiv.swap (0 : Fin 2) 1) a ≠ a)
    (hleg : ∀ v : V, ∃ l : L, G.Linked (Sum.inl v) (Sum.inr l)) (u : Option V) :
    ∃ l : {l : L // l ≠ q},
      (ofPerm (fuseEquiv p q hpq) (Equiv.sumCongr G.pair (Equiv.swap 0 1)) hp hp').Linked
        (Sum.inl u) (Sum.inr l) := by
  set E := ofPerm (fuseEquiv (V := V) p q hpq) (Equiv.sumCongr G.pair (Equiv.swap 0 1)) hp hp'
  have hnone : E.Linked (Sum.inl none) (Sum.inr ⟨p, hpq⟩) := by
    have h := E.linked_pair (Sum.inl (none, 0))
    have e : E.pair (Sum.inl (none, 0)) = Sum.inr ⟨p, hpq⟩ := by
      simp [E, ofPerm, fuseEquiv]
    rwa [e] at h
  rcases u with _ | v
  · exact ⟨_, hnone⟩
  · obtain ⟨l, hl⟩ := hleg v
    have key := Linked.map (E := E) (fun x => fuseEquiv p q hpq (Sum.inl x))
      (fun x => by simp [E, ofPerm])
      (fun x y hxy => by
        rcases x with ⟨v, i⟩ | l <;> rcases y with ⟨w, j⟩ | m <;>
          simp only [vertexOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hxy
        · subst hxy; exact Linked.refl _ _
        · subst hxy; exact Linked.refl _ _)
      hl (Sum.inl (v, 0)) (Sum.inr l) rfl rfl
    by_cases h : l = q
    · refine ⟨_, Linked.trans ?_ hnone⟩
      have : vertexOf (fuseEquiv (V := V) p q hpq (Sum.inl (Sum.inr l))) = Sum.inl none := by
        simp [fuseEquiv, h, vertexOf]
      rw [this] at key
      exact key
    · by_cases h' : l = p
      · refine ⟨_, Linked.trans ?_ hnone⟩
        have : vertexOf (fuseEquiv (V := V) p q hpq (Sum.inl (Sum.inr l))) = Sum.inl none := by
          subst h'
          simp [fuseEquiv, h, vertexOf]
        rw [this] at key
        exact key
      · refine ⟨⟨l, h⟩, ?_⟩
        have : vertexOf (fuseEquiv (V := V) p q hpq (Sum.inl (Sum.inr l))) = Sum.inr ⟨l, h⟩ := by
          simp [fuseEquiv, h, h', vertexOf]
        rw [this] at key
        exact key

end Diagram

/-- The kinds of places where the legs of a Jacobi diagram can sit: on an oriented interval or on
an oriented circle of the skeleton, or hanging free with a colour. Free colours come in two sorts:
plain ones (`asterisk`, the starred labels of the book) and those on which link relations are
imposed (`circledAsterisk`, its labels); the names are those of Bar-Natan–Le–Thurston.

See more: cdm-vassiliev-book p.157, cdm-vassiliev-book p.155

Convention: a kind is a label; the space of diagrams reads it: the legs are kept in order on an interval and in cyclic order on a circle, with STU relations at both, and are unordered at the two kinds of free colours, with link relations at a circled asterisk. -/
inductive SiteKind
  | interval
  | circle
  | asterisk
  | circledAsterisk
deriving DecidableEq

/-- Two lists of legs place the legs in the same way at a site of the given kind: on an interval
when they are equal, on a circle when they differ by a rotation, and at a free colour of either
sort when they differ by any reordering. -/
def SiteKind.SameLegs {α : Type*} (c : SiteKind) (l l' : List α) : Prop :=
  match c with
  | SiteKind.interval => l = l'
  | SiteKind.circle => l.IsRotated l'
  | _ => l.Perm l'

namespace TangleDiagram

variable {S : Type}

/-- The diagram in which the half-edges in slots `i` and `j` of the trivalent vertex `v` have
exchanged their partners: for `i ≠ j` the cyclic order at `v` is reversed. -/
def swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) : TangleDiagram S :=
  { D with
    graph := D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))
    linked_leg := fun u =>
      (D.linked_leg u).imp fun _ h => Diagram.Linked.conj_swap_slots v i j h }

/-- For an edge that joins slot `0` of `v` to slot `0` of `w`: the diagram in which slot `2` of
`v` and slot `j` of `w` (`j = 1` or `2`) have exchanged their partners. -/
def ihxSwap (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) : TangleDiagram S :=
  { D with
    graph := D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))
    linked_leg := fun u =>
      (D.linked_leg u).imp fun _ h =>
        Diagram.Linked.conj_swap_ihx hD (by decide) hj h }

/-- The diagram in which the legs are renamed by a permutation `σ`, so that `σ l` takes the place
of `l` in every list, while the graph is unchanged. For a transposition, two legs exchange their
places. -/
def permLegs (D : TangleDiagram S) (σ : Equiv.Perm D.L) : TangleDiagram S :=
  { D with
    legs := fun s => (D.legs s).map σ
    legs_nodup := fun s => (D.legs_nodup s).map σ.injective
    legs_disjoint := fun s t hst => by
      intro a ha hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hb
      rw [σ.injective hxy] at hy
      exact D.legs_disjoint s t hst hx hy
    legs_cover := fun l => by
      obtain ⟨s, hs⟩ := D.legs_cover (σ.symm l)
      exact ⟨s, List.mem_map.mpr ⟨_, hs, by simp⟩⟩ }

/-- The diagram in which two distinct legs `p` and `q` are merged into one leg at the place of
`p`: a new trivalent vertex `none` is added, its slot `0` is joined to that leg, its slot `1` to
the former partner of `q`, and its slot `2` to the former partner of `p`. -/
def fuse (D : TangleDiagram S) (p q : D.L) (hpq : p ≠ q) : TangleDiagram S where
  V := Option D.V
  L := {l : D.L // l ≠ q}
  graph := Diagram.ofPerm (Diagram.fuseEquiv p q hpq)
    (Equiv.sumCongr D.graph.pair (Equiv.swap 0 1))
    (fun a => by rcases a with a | a <;> simp)
    (fun a => by
      rcases a with a | a
      · simp [D.graph.pair_ne]
      · fin_cases a <;> simp)
  legs := fun s => (D.legs s).filterMap fun l => if h : l ≠ q then some ⟨l, h⟩ else none
  legs_nodup := fun s => by
    refine (D.legs_nodup s).filterMap ?_
    intro a a' b hb hb'
    by_cases ha : a ≠ q <;> by_cases ha' : a' ≠ q <;> simp_all
    · rw [← hb'] at hb; exact congrArg Subtype.val hb
  legs_disjoint := fun s t hst => by
    intro a ha hb
    obtain ⟨x, hx, hxa⟩ := List.mem_filterMap.mp ha
    obtain ⟨y, hy, hya⟩ := List.mem_filterMap.mp hb
    by_cases h : x ≠ q <;> by_cases h' : y ≠ q <;> simp_all
    · rw [← hya] at hxa
      have : x = y := congrArg Subtype.val hxa
      subst this
      exact D.legs_disjoint s t hst hx hy
  legs_cover := fun l => by
    obtain ⟨s, hs⟩ := D.legs_cover l.1
    exact ⟨s, List.mem_filterMap.mpr ⟨l.1, hs, by simp [l.2]⟩⟩
  linked_leg := Diagram.fuse_linked_leg D.graph p q hpq _ _ D.linked_leg

/-- Two diagrams on the same sites are identified, for the kinds `κ` of the sites, when
bijections of their trivalent vertices and of their legs carry the graph of the first to the graph
of the second and, at each site, the list of legs of the first to a list that places the legs as
the list of the second does. The three slots of every trivalent vertex are kept in place. -/
def Iso (κ : S → SiteKind) (D E : TangleDiagram S) : Prop :=
  ∃ (f : D.V ≃ E.V) (g : D.L ≃ E.L),
    E.graph = D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g) ∧
    ∀ s, (κ s).SameLegs (E.legs s) ((D.legs s).map g)

end TangleDiagram

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The relations imposed on formal combinations of diagrams on the sites `S` of kinds `κ`.

* Identified diagrams are equal.
* AS: reversing the cyclic order at a trivalent vertex changes the sign.
* IHX, for an edge joining slot `0` of `v` to slot `0` of another vertex `w`: the diagram equals
  the sum of the two diagrams in which slot `2` of `v` has exchanged partners with slot `1`,
  respectively slot `2`, of `w`.
* STU, for two legs `p`, `q` that follow each other on a skeleton component (`p` first): the
  diagram with `p` and `q` merged, minus the diagram itself, plus the diagram with `p` and `q`
  exchanged, is zero (`S = T - U`).
* Link relations, for a free leg `ℓ` of the diagram, of any colour `t`, and a colour `s` of kind
  `circledAsterisk`: the sum, over the legs `v` of colour `s` other than `ℓ`, of the diagrams in
  which `ℓ` is attached to the edge at `v`, is zero. -/
def relators : Set (TangleDiagram S →₀ k) :=
  {x | ∃ D E : TangleDiagram S, TangleDiagram.Iso κ D E ∧ x = single E 1 - single D 1} ∪
  {x | ∃ (D : TangleDiagram S) (v : D.V) (i j : Fin 3), i ≠ j ∧
      x = single (D.swapSlots v i j) 1 + single D 1} ∪
  {x | ∃ (D : TangleDiagram S) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w ∧
      x = single D 1 - single (D.ihxSwap v w 1 hD (by decide)) 1
        - single (D.ihxSwap v w 2 hD (by decide)) 1} ∪
  {x | ∃ (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      (κ s = SiteKind.interval ∨ κ s = SiteKind.circle) ∧ D.legs s = l₁ ++ p :: q :: l₂ ∧
      x = single (D.fuse p q hpq) 1 - single D 1 + single (D.permLegs (Equiv.swap p q)) 1} ∪
  {x | ∃ (D : TangleDiagram S) (s t : S) (ℓ : D.L), κ s = SiteKind.circledAsterisk ∧
      (κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) ∧ ℓ ∈ D.legs t ∧
      x = ∑ v : {v : D.L // v ≠ ℓ},
        if v.1 ∈ D.legs s then single (D.fuse v.1 ℓ v.2) (1 : k) else 0}

end TangleSpace

/-- The space of mixed Jacobi diagrams with legs on the sites `S` of kinds `κ`, over `k`: formal
linear combinations of diagrams modulo the antisymmetry (AS), IHX and STU relations, and the link
relations on the colours of kind `circledAsterisk`. The sites of kind `interval` and `circle` are
the components of the skeleton, the other sites are the colours of the free legs. Diagrams that
differ by a renaming of vertices and legs are equal in it; the legs on an interval keep their
order, those on a circle their cyclic order, and free legs of one colour are unordered. A link
relation is given by a free leg of the diagram, of any colour, and a colour `y` of kind
`circledAsterisk`: the sum of the diagrams in which the chosen leg is attached to the edge at a leg
of colour `y`, over all the legs of colour `y` other than the chosen one, is zero. Every connected
component of a diagram has a leg, as in the book; Bar-Natan–Le–Thurston also admit components
without legs, which are left out here, so with no sites the space is `k`.

See more: cdm-vassiliev-book p.157, cdm-vassiliev-book p.156

Convention: asterisk colours carry no link relations (starred in the book); the chosen leg of a link relation has any label (the same relations as with label y); every component has a leg (no sites: the ground ring); STU is S = T - U, p before q in T, new vertex order (skeleton, q, p) in S; IHX is I = H + X. -/
def TangleSpace (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) : Type _ :=
  (TangleDiagram S →₀ k) ⧸ Submodule.span k (TangleSpace.relators k κ)
deriving AddCommGroup, Module k

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The quotient map from formal combinations of diagrams. -/
def mk : (TangleDiagram S →₀ k) →ₗ[k] TangleSpace k κ :=
  Submodule.mkQ _

/-- The class of a diagram in the space of diagrams. -/
def of (D : TangleDiagram S) : TangleSpace k κ :=
  mk k κ (single D 1)

/-- The part of degree `n` of the space of diagrams: the span of the diagrams of degree `n`.

See more: cdm-vassiliev-book p.155, cdm-vassiliev-book p.128, cdm-vassiliev-book p.142 -/
def degreePart (n : ℕ) : Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ D : TangleDiagram S, D.degree = n ∧ x = of k κ D}

end TangleSpace

/-- The space `B` of open Jacobi diagrams over `k`: formal combinations of uni-trivalent graphs
with a cyclic order at each trivalent vertex and a leg in each component, modulo AS and IHX.

See more: cdm-vassiliev-book p.142

Convention: every connected component of a diagram has a leg, as in Chmutov–Duzhin–Mostovoy; Bar-Natan–Le–Thurston also admit components without legs, which are left out here. -/
abbrev OpenSpace (k : Type*) [CommRing k] : Type _ :=
  TangleSpace k (fun _ : Unit => SiteKind.asterisk)

/-- The space `C` of closed Jacobi diagrams over `k`: formal combinations of diagrams whose legs
lie on one oriented circle, the Wilson loop, modulo STU, AS and IHX.

See more: cdm-vassiliev-book p.128

Convention: every connected component of a diagram meets the Wilson loop, as in Chmutov–Duzhin–Mostovoy: this is the boundary-connected part of the space of Bar-Natan–Le–Thurston. AS and IHX are imposed together with STU, from which they follow (Lemmas 5.2.5, 5.2.6 of the book). -/
abbrev ClosedSpace (k : Type*) [CommRing k] : Type _ :=
  TangleSpace k (fun _ : Unit => SiteKind.circle)

/-- The class of a formal combination of diagrams in the space of open diagrams. -/
def OpenSpace.mk (k : Type*) [CommRing k] (x : TangleDiagram Unit →₀ k) : OpenSpace k :=
  TangleSpace.mk k _ x

/-- The class of a formal combination of diagrams on the Wilson loop in the space of closed
diagrams. -/
def ClosedSpace.mk (k : Type*) [CommRing k] (x : TangleDiagram Unit →₀ k) : ClosedSpace k :=
  TangleSpace.mk k _ x

end Jacobi
