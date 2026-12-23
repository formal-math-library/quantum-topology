/-
Colourings of G-graphs by a crossed category.
-/
import Canon.AlgebraicTopology.HQFT.HomotopyXManifold
import Canon.FurtherTheory.GraphHQFT.RibbonGraph
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.TensorCat.GRibbon

/-!
# Coloured `G`-graphs

A `G`-graph is a ribbon graph with a homotopy class of maps from its complement to a pointed space
whose fundamental group is `G`.  It is coloured by a crossed category: an arc has a colour for every
homotopy class of paths, off the graph, from a base point to its parallel copy, and so has a coupon.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph`: `G`-graphs, with their detours and tracks.
* `FurtherTheory.GraphHQFT.Precolouring`: precolourings, the colours of the arcs.
* `FurtherTheory.GraphHQFT.Colouring`: colourings, with the colours of the coupons.
* `FurtherTheory.GraphHQFT.ColouredXGraph`: coloured `G`-graphs.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- Maps that are homotopic relative to a set carry paths between its points to homotopic paths. -/
theorem map_eq_of_homotopicRel {Y : Type*} [TopologicalSpace Y] {X : Type*} [TopologicalSpace X]
    {x : X} {A : Set Y} {f g : HQFT.BasedMap X x Y A} (h : f.1.HomotopicRel g.1 A) {p q : Y}
    (hp : p ∈ A) (hq : q ∈ A) (β : Path.Homotopic.Quotient p q) :
    (β.map f.1).cast (f.2 p hp).symm (f.2 q hq).symm =
      (β.map g.1).cast (g.2 p hp).symm (g.2 q hq).symm := by
  obtain ⟨H⟩ := h
  obtain ⟨β, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
  refine Path.Homotopic.Quotient.eq.2 ⟨⟨⟨⟨fun a => H (a.1, β a.2), by fun_prop⟩, fun s => ?_,
    fun s => ?_⟩, fun t s hs => ?_⟩⟩
  · simp
  · simp
  · rcases hs with rfl | rfl
    · simpa using (H.eq_fst t hp).trans (f.2 p hp)
    · simpa using (H.eq_fst t hq).trans (f.2 q hq)

/-- A **`G`-graph** over the pointed space `(X, x)`: a ribbon graph in a compact oriented 3-manifold
with pointed boundary, one base point off the graph in each closed component of the manifold that
meets the graph, and a homotopy class of maps from the complement of the graph to `X` that send all
base points to `x`. Along a track of a coupon the product of the elements `μ` of the arcs on the
bottom base, with their signs, is that of the arcs on the top base
(`FurtherTheory.GraphHQFT.GGraph.prod_degree_leg`). Every ribbon graph can be pointed in this way,
so it is the graph of a `G`-graph (`FurtherTheory.GraphHQFT.GGraph.surjective_graph`).

See more: turaev-virelizier-3-dimensional-homotopy p.12
See more: turaev-virelizier-3-dimensional-homotopy p.11
Convention: any pointed space in place of a `K(G, 1)`; the manifold is given as a cobordism, whose boundary comes in two parts, one of which may be empty. -/
structure GGraph (X : Type v') [TopologicalSpace X] (x : X) where
  /-- The manifold with its pointed boundary. -/
  space : HQFT.Cobordism.{0} 2
  /-- The ribbon graph. -/
  graph : RibbonGraph space
  /-- The base points of the closed components that meet the graph. -/
  points : Set space.W
  point_mem : ∀ p ∈ points, p ∉ graph.support ∧
    Disjoint (connectedComponent p) ((𝓡∂ (2 + 1)).boundary space.W) ∧
      (connectedComponent p ∩ graph.support).Nonempty
  existsUnique_point : ∀ w ∈ graph.support,
    Disjoint (connectedComponent w) ((𝓡∂ (2 + 1)).boundary space.W) →
      ∃! p, p ∈ points ∧ p ∈ connectedComponent w
  /-- The class of maps `g : W ∖ Γ → X` with `g p = x` for all base points `p`. -/
  mapClass : HQFT.BasedMap.HomotopyClass X x ↥graph.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints space ∪ points))

namespace GGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : GGraph X x)

/-- The base points. -/
abbrev Point : Type :=
  {p : ↥P.graph.supportᶜ // (p : P.space.W) ∈ boundaryPoints P.space ∪ P.points}

/-- A detour: a homotopy class of paths off the graph between base points. -/
abbrev Detour (p q : P.Point) : Type :=
  Path.Homotopic.Quotient p.1 q.1

/-- A track of a stratum: a homotopy class of paths off the graph from a base point to the
parallel copy of the stratum. -/
abbrev Track (p : P.Point) (e : P.graph.Stratum) : Type :=
  Path.Homotopic.Quotient p.1 (P.graph.copy e)

variable {P}

/-- The track of the `i`-th arc on a base of a coupon given by a track of the coupon. -/
def leg {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (top : Bool)
    (i : Fin (P.graph.legs c top).length) : P.Track p (.inl ((P.graph.legs c top).get i).1) :=
  γ.trans (.mk (P.graph.legPath c top i))

theorem trans_leg {p q : P.Point} {c : Fin P.graph.coupons} (β : P.Detour p q)
    (γ : P.Track q (.inr c)) (top : Bool) (i : Fin (P.graph.legs c top).length) :
    β.trans (leg γ top i) = leg (p := p) (β.trans γ) top i :=
  (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element of `G` of a detour, given by its image under any map in the homotopy class. -/
def elem {p q : P.Point} (β : P.Detour p q) : G :=
  Quotient.lift (fun f => φ (.op (FundamentalGroup.fromPath
    ((β.map f.1).cast (f.2 p.1 p.2).symm (f.2 q.1 q.2).symm))))
    (fun _ _ h => congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ)))
      (map_eq_of_homotopicRel (A := Subtype.val ⁻¹' _) h p.2 q.2 β)) P.mapClass

/-- The element `μ_γ` of `G` of a track `γ` of an arc: the track, a meridian, and the track back. -/
def degree {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) : G :=
  elem φ (p := p) (q := p) ((γ.trans (.mk (P.graph.meridian r))).trans γ.symm)

end GGraph

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of a finite family of objects. -/
def tensorObj : {n : ℕ} → (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | _ + 1, X => X 0 ⊗ tensorObj fun i => X i.succ

/-- The isomorphism `X₁ ⊗ … ⊗ Xₙ ≅ F (Y₁ ⊗ … ⊗ Yₙ)` given by isomorphisms `Xᵢ ≅ F Yᵢ`. -/
def tensorIso (F : C ⥤ C) [F.Monoidal] : {m n : ℕ} → {X : Fin m → C} → {Y : Fin n → C} →
    (h : m = n) → (∀ i, X i ≅ F.obj (Y (i.cast h))) → (tensorObj X ≅ F.obj (tensorObj Y))
  | 0, 0, _, _, _, _ => Functor.Monoidal.εIso F
  | _ + 1, _ + 1, _, Y, h, f =>
    (f 0 ⊗ᵢ tensorIso F (Nat.succ.inj h) fun i => f i.succ) ≪≫ Functor.Monoidal.μIso F (Y 0) _

variable [RightRigidCategory C]

/-- The object `X` for the sign `true` and its dual for the sign `false`. -/
def signed : Bool → C → C
  | true, X => X
  | false, X => Xᘁ

/-- The isomorphism `X ≅ F Y` for the sign `true` and the one of the duals, `Xᘁ ≅ F (Yᘁ)`, for the
sign `false`. -/
def signedIso (F : C ⥤ C) [F.Monoidal] {X Y : C} (f : X ≅ F.obj Y) :
    ∀ {ε ε' : Bool}, ε = ε' → (signed ε X ≅ F.obj (signed ε' Y))
  | true, true, _ => f
  | false, false, _ =>
    letI := Functor.Monoidal.mapExactPairing F Y (Yᘁ : C)
    rightDualIso (Y₁ := (Xᘁ : C)) (Y₂ := F.obj (Yᘁ : C)) inferInstance (exactPairingCongrLeft f)

end Tensor

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A **precolouring** `u` of the `G`-graph `P` by the crossed category `S`: for every track `γ` of
an arc an object `u_γ` of degree `μ_γ`, and for every detour `β`, with element `b`, that ends where
`γ` begins an isomorphism `u_{β, γ} : u_{β γ} ≅ T_b u_γ`, such that constant detours give the unit
of the action of `G` and composite detours its multiplication. It is determined up to a unique
isomorphism by the colour of one track for every arc, by
`FurtherTheory.GraphHQFT.ColouringSanity.existsUnique_iso`. The precolourings of the source, by a
crossed category in its own conventions, are those by the monoidal opposite:
`FurtherTheory.GraphHQFT.bijective_reversedPrecolouring`.

See more: turaev-virelizier-3-dimensional-homotopy p.12
Convention: an arc runs from its end `true`, at `t = 1`, to its end `false`; braided crossed categories with `X ⊗ Y ≅ T_g Y ⊗ X`, which are those of the source with reversed products and inverted degrees, `T_g = φ_{g⁻¹}`; so meridians have linking number `+1`, where p.11 has `-1`. -/
structure Precolouring (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)
    (P : GGraph X x) where
  /-- The colour `u_γ` of a track `γ` of an arc. -/
  colour {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) : C
  colour_mem {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) :
    S.grading.component (GGraph.degree φ γ) (colour γ)
  /-- The isomorphism `u_{β, γ}` for a detour `β`, with element `a`, and a track `γ`, where `γ'` is
  the track `β γ`. -/
  iso {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q) (γ : P.Track q (.inl r))
    (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') (a : G) (ha : GGraph.elem φ β = a) :
    colour γ' ≅ (S.action.F a).obj (colour γ)
  iso_refl {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hγ ha) :
    iso (.refl p.1) γ γ hγ 1 ha = (S.action.unitIso.app (colour γ)).symm
  iso_trans {p q q' : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q)
    (δ : P.Detour q q') (γ : P.Track q' (.inl r)) (γ' : P.Track q (.inl r))
    (γ'' : P.Track p (.inl r)) (a b : G) (hβ hδ hβδ ha hb hab) :
    iso (β.trans δ) γ γ'' hβδ (a * b) hab =
      iso β γ' γ'' hβ a ha ≪≫ (S.action.F a).mapIso (iso δ γ γ' hδ b hb) ≪≫
        (S.action.γ a b).app (colour γ)

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x}
  [RightRigidCategory C]

namespace Precolouring

variable (u : Precolouring S φ P)

/-- The object of a base of a coupon along a track: the product of the colours of its arcs, with
the sign `+` where an arc runs out of the coupon on the bottom or into it on the top base. -/
def base {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (top : Bool) : C :=
  tensorObj fun i => signed (((P.graph.legs c top).get i).2 != top) (u.colour (GGraph.leg γ top i))

/-- The isomorphism between the objects of a base of a coupon along the tracks `β γ` and `γ`. -/
def baseIso {p q : P.Point} {c : Fin P.graph.coupons} (β : P.Detour p q) (γ : P.Track q (.inr c))
    (γ' : P.Track p (.inr c)) (hγ : β.trans γ = γ') (a : G) (ha : GGraph.elem φ β = a)
    (top : Bool) : u.base γ' top ≅ (S.action.F a).obj (u.base γ top) :=
  tensorIso _ rfl fun i => signedIso _ (u.iso β (GGraph.leg γ top i) (GGraph.leg γ' top i)
    (by rw [← hγ, GGraph.trans_leg]) a ha) rfl

end Precolouring

variable (S φ P) in
/-- A **colouring** `(u, v)` of the `G`-graph `P` by the crossed category `S`: a precolouring `u`
and, for every track `γ` of a coupon, a morphism `v_γ` from the product of the colours of the inputs
to that of the outputs, with their signs, such that `v_{β γ}` is `T_b v_γ` up to the isomorphisms
`u_{β, ρ}` for every detour `β` with element `b`. With a given precolouring it amounts to one
morphism for every coupon, by `FurtherTheory.GraphHQFT.ColouringSanity.nonempty_colouring_equiv`.
The colourings of the source, by a crossed category in its own conventions that acts by pivotal
functors, are those by the monoidal opposite.

See more: turaev-virelizier-3-dimensional-homotopy p.12
See more: turaev-virelizier-3-dimensional-homotopy p.13
Convention: an arc runs from its end `true` to its end `false`; the products run from left to right, being those of the source reversed (see `Precolouring`), which numbers the arcs from right to left (see `RibbonGraph`); the dual is the right dual. -/
structure Colouring extends Precolouring S φ P where
  /-- The morphism `v_γ` of a track `γ` of a coupon. -/
  hom {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) :
    toPrecolouring.base γ false ⟶ toPrecolouring.base γ true
  hom_natural {p q : P.Point} {c : Fin P.graph.coupons} (β : P.Detour p q)
    (γ : P.Track q (.inr c)) (γ' : P.Track p (.inr c)) (hγ : β.trans γ = γ') (a : G)
    (ha : GGraph.elem φ β = a) :
    hom γ' ≫ (toPrecolouring.baseIso β γ γ' hγ a ha true).hom =
      (toPrecolouring.baseIso β γ γ' hγ a ha false).hom ≫ (S.action.F a).map (hom γ)

variable (S φ) in
/-- A **coloured `G`-graph**: a `G`-graph endowed with a colouring `(u, v)` by the crossed category
`S`. It is given by an object of the right degree for one track of every arc and a morphism for one
track of every coupon, which are arbitrary
(`FurtherTheory.GraphHQFT.ColouringSanity.exists_toXGraph_eq`). The coloured `G`-graphs of the
source, by a crossed category in its own conventions that acts by pivotal functors, are those by the
monoidal opposite.

See more: turaev-virelizier-3-dimensional-homotopy p.13
Convention: the crossed category is braided, as the relative centre of a graded category is; its braiding does not enter a colouring. -/
structure ColouredXGraph extends toXGraph : GGraph X x where
  /-- The colouring. -/
  colouring : Colouring S φ toXGraph

end FurtherTheory.GraphHQFT
