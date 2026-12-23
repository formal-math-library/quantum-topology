/-
Coloured G-cobordisms that represent the same morphism.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism
import Canon.FurtherTheory.GraphHQFT.Gluing.Conjugation
import Canon.FurtherTheory.GraphHQFT.Gluing.Stabilisation

/-!
# Equivalence of coloured `G`-cobordisms

Two coloured `G`-cobordisms represent the same morphism if they are related by isomorphisms,
stabilisations and conjugations.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.SameMorphism`: the equivalence relation.
-/

open Set CategoryTheory MonoidalCategory TensorCat TopologicalSpace
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : ColouredSurface S φ}

/-- The identification of the boundary of `Q` is that of `P`, followed by the map `j` and by
isomorphisms `f : u_τ ≅ u_τ'` of the colours of arcs that have the property `w`. -/
def CarriesEnds (P Q : ColouredCobordism M N) (j : P.space.W → Q.space.W)
    (w : ∀ (p : P.Point) (q : Q.Point) (b : Fin P.graph.arcs) (b' : Fin Q.graph.arcs)
      (τ : P.Track p (.inl b)) (τ' : Q.Track q (.inl b')),
        (P.colouring.colour τ ≅ Q.colouring.colour τ') → Prop) : Prop :=
  P.source.Carries Q.source (.refl M rfl) j w ∧ P.target.Carries Q.target (.refl N rfl) j w

/-- Two coloured `G`-cobordisms **represent the same morphism** if one can pass from one to the
other in finitely many steps.  A step, forwards or backwards, is one of the following.

* An isomorphism `f` of coloured `G`-graphs.  The identification `h` of the boundary becomes `f h`.
* The stabilisation of an arc.  The identification is kept, as the ends of arcs keep their colours.
* The conjugation of a closed component that meets the graph.  The identification is kept, as the
  boundary lies in other components.

See more: turaev-virelizier-3-dimensional-homotopy p.21
Convention: any pointed space in place of a `K(G, 1)`. -/
def SameMorphism : ColouredCobordism M N → ColouredCobordism M N → Prop :=
  Relation.EqvGen fun P Q =>
    (∃ f : P.toColouredXGraph.Iso Q.toColouredXGraph,
      P.CarriesEnds Q f.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h) ∨
    (∃ (Γ : RibbonGraph P.space) (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support), ∃ s t,
      Q = ⟨P.toColouredXGraph.stabilise J h, s, t⟩ ∧
        P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
          fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) ∨
    ∃ (κ : G) (D : Clopens P.space.W), ∃ s t,
      (∃ w ∈ P.graph.support, D = connectedComponent w) ∧
      Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W) ∧
      Q = ⟨P.toColouredXGraph.conjugateOn κ D, s, t⟩ ∧
        P.CarriesEnds ⟨P.toColouredXGraph.conjugateOn κ D, s, t⟩ id
          fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e

namespace SameMorphism

variable {P Q : ColouredCobordism M N}

theorem isomorphism (f : P.toColouredXGraph.Iso Q.toColouredXGraph)
    (h : P.CarriesEnds Q f.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h) :
    P.SameMorphism Q :=
  .rel _ _ (.inl ⟨f, h⟩)

theorem stabilisation {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ)
    (h : Disjoint P.points Γ.support) (s t)
    (h' : P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) :
    P.SameMorphism ⟨P.toColouredXGraph.stabilise J h, s, t⟩ :=
  .rel _ _ (.inr (.inl ⟨Γ, J, h, s, t, rfl, h'⟩))

theorem conjugation (κ : G) (D : Clopens P.space.W) (s t)
    (hD : ∃ w ∈ P.graph.support, D = connectedComponent w)
    (h : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W))
    (h' : P.CarriesEnds ⟨P.toColouredXGraph.conjugateOn κ D, s, t⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) :
    P.SameMorphism ⟨P.toColouredXGraph.conjugateOn κ D, s, t⟩ :=
  .rel _ _ (.inr (.inr ⟨κ, D, s, t, hD, h, rfl, h'⟩))

end SameMorphism

end FurtherTheory.GraphHQFT.ColouredCobordism
