/-
Coloured graphs on the sphere as combinatorial maps, and functions with the local laws of their
evaluation.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Coloured graphs on the sphere, by darts

An oriented graph on the sphere is given here by its half-edges, called darts, with the involution
that exchanges the two darts of an edge and the permutation that turns the darts at each vertex.
Its edges are coloured by objects of a left rigid monoidal category and its vertices by morphisms
out of the unit object.

The evaluation of a coloured graph is only a datum with laws here.  The evaluation that the planar
calculus of a spherical fusion category gives is
`CategoryTheory.PivotalCategoryB.reshetikhinTuraev`, for graphs with arcs
`CategoryTheory.PivotalCategoryB.reshetikhinTuraevWithArcs`; these are the notions to use.  The ones
below stay for the files that are written over them,
`Canon.Topology.ThreeManifold.TuraevViro.Extended` and
`Canon.AlgebraicTopology.TQFT.Defect.GradedTuraevViro.StateSum`.

## Main definitions

* `SphericalGraph`: an oriented graph on the sphere, without isolated vertices.
* `SphericalGraph.Coloring`, `SphericalGraph.Coupons`: the colours of the edges and the morphisms at
  the vertices.
* `CategoryTheory.MonoidalCategory.RTEvaluation`: a function on coloured graphs with the local laws
  of the Reshetikhin–Turaev evaluation.
* `CategoryTheory.MonoidalCategory.SphericalGraphWithArcs`: a graph that arcs with colours in the
  Drinfeld centre cross.
* `CategoryTheory.MonoidalCategory.SphericalGraphWithArcs.eval`: its value under such a function.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

/-- The number of orbits of a group of permutations, `0` if there are infinitely many. -/
def SphericalGraph.orbitCount {H : Type*} (G : Subgroup (Equiv.Perm H)) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient G H)

/-- An **oriented graph on the sphere** with the finite type `H` of darts: an edge has two darts,
one at either end, and the darts at a vertex are in cyclic order.  The orbits of `rotation` are the
vertices, those of `rotation * edgeInv` the faces, and `euler` says that every component has Euler
characteristic `2`, so lies on a sphere.

This is narrower than the source in one respect: a vertex without edges has no dart, so a graph with
isolated vertices is none of these.  Nor does it record in which faces of one another several
components lie. -/
structure SphericalGraph (H : Type) [Finite H] where
  /-- The other dart of the same edge. -/
  edgeInv : Equiv.Perm H
  /-- The other dart of the other dart is the dart itself. -/
  edgeInv_edgeInv : ∀ h : H, edgeInv (edgeInv h) = h
  /-- The two darts of an edge are different. -/
  edgeInv_ne : ∀ h : H, edgeInv h ≠ h
  /-- The next dart at the same vertex, clockwise. -/
  rotation : Equiv.Perm H
  /-- True for the dart at which the edge leaves its vertex, false where it enters one. -/
  isOut : H → Bool
  /-- Every edge leaves at one end and enters at the other. -/
  isOut_edgeInv : ∀ h : H, isOut (edgeInv h) = !isOut h
  /-- Euler's formula `2 (V + F) = 2 E + 4 K` for the numbers of vertices, faces, edges and
  components; `2 E` is the number of darts. -/
  euler : 2 * (SphericalGraph.orbitCount (Subgroup.zpowers rotation) +
      SphericalGraph.orbitCount (Subgroup.zpowers (rotation * edgeInv))) =
    Nat.card H + 4 * SphericalGraph.orbitCount (Subgroup.closure {edgeInv, rotation})

namespace SphericalGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The object at a dart whose edge has the colour `X`: `X` itself when the edge leaves the vertex
(`true`), the left dual `ᘁX` when it enters (`false`). -/
def signedObj (X : C) : Bool → C
  | true => X
  | false => ᘁX

variable (p : ∀ X : C, X ≅ ᘁ(ᘁX : C))

/-- The **cup** `𝟙 ⟶ X ⊗ ᘁX` (`true`) or `𝟙 ⟶ ᘁX ⊗ X` (`false`).  The first one uses the
isomorphism `p X` of `X` with its double dual.

For a pivotal structure `p` this is the cup of the graphical calculus.  No law of a pivotal
structure is asked of `p` here: it may be any family of isomorphisms. -/
def legCup (X : C) : (b : Bool) → (𝟙_ C ⟶ signedObj X b ⊗ signedObj X (!b))
  | true => η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ≫ (p X).inv ▷ (ᘁX : C)
  | false => η_ (ᘁX : C) X

/-- The **cap** `X ⊗ ᘁX ⟶ 𝟙` (`true`) or `ᘁX ⊗ X ⟶ 𝟙` (`false`).  The second one uses the
isomorphism `p X` of `X` with its double dual.

For a pivotal structure `p` this is the cap of the graphical calculus.  No law of a pivotal
structure is asked of `p` here: it may be any family of isomorphisms. -/
def legCap (X : C) : (b : Bool) → (signedObj X b ⊗ signedObj X (!b) ⟶ 𝟙_ C)
  | true => ε_ (ᘁX : C) X
  | false => (ᘁX : C) ◁ (p X).hom ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)

variable {H : Type} [Finite H] (Γ : SphericalGraph H)

/-- The colour of the edge of the dart `h`: the value of `color` at the dart where the edge leaves
its vertex. -/
def edgeColor (color : H → C) (h : H) : C := cond (Γ.isOut h) (color h) (color (Γ.edgeInv h))

/-- The objects at the darts of the vertex of `h`, clockwise from `h` on: the colour of the edge
where it leaves the vertex, its left dual where it enters. -/
def signedColors (color : H → C) (h : H) : List C :=
  (List.range (Function.minimalPeriod Γ.rotation h)).map fun n =>
    signedObj (Γ.edgeColor color ((Γ.rotation ^ n) h)) (Γ.isOut ((Γ.rotation ^ n) h))

variable (C) in
/-- The **colours of the edges** of a graph, and a first dart at each vertex, from which its edges
are listed.

In the source a colouring consists of these colours and of a morphism at each vertex; the morphisms
are `SphericalGraph.Coupons` here.  Only the colours at the darts where edges leave are used, so two
colourings that differ elsewhere colour the edges alike. -/
structure Coloring where
  /-- The colour of an edge, at the dart where it leaves its vertex. -/
  color : H → C
  /-- True for the first dart of a vertex. -/
  isStart : H → Bool
  /-- Every vertex has a first dart. -/
  exists_start : ∀ h : H, ∃ s : H, isStart s ∧ Γ.rotation.SameCycle h s
  /-- No vertex has two first darts. -/
  start_unique : ∀ s t : H, isStart s → isStart t → Γ.rotation.SameCycle s t → s = t

/-- The **morphisms at the vertices** of a coloured graph: at each vertex a morphism from the unit
object to the tensor product of the objects at its darts, clockwise from the first dart on. -/
abbrev Coupons (c : Γ.Coloring C) : Type v :=
  ∀ h, c.isStart h = true → MultiplicitySpace (Γ.signedColors c.color h)

open scoped Classical in
/-- The dart after `x` once the edge of `a` is contracted, or removed if it is a loop whose darts
are neighbours: the darts of this edge are passed over. -/
def skip (a x : H) : H :=
  if Γ.rotation x = a then
    (if Γ.rotation (Γ.edgeInv a) = Γ.edgeInv a then Γ.rotation a else Γ.rotation (Γ.edgeInv a))
  else if Γ.rotation x = Γ.edgeInv a then
    (if Γ.rotation a = a then Γ.rotation (Γ.edgeInv a) else Γ.rotation a)
  else Γ.rotation x

/-- The coloured graph `Γ'` comes from `Γ` by contracting the edge of the dart `a`, or by removing
it if it is a loop whose darts are neighbours: `i` embeds the darts of `Γ'` as those of the other
edges, with their colours, and the first darts and morphisms agree at the vertices that the edge
does not meet.  Nothing is said of the morphism at the new vertex. -/
def IsEdgeRemoval {H' : Type} [Finite H'] (Γ' : SphericalGraph H') (i : H' → H) (a : H)
    {c : Γ.Coloring C} {c' : Γ'.Coloring C} (φ : Γ.Coupons c) (φ' : Γ'.Coupons c') : Prop :=
  Function.Injective i ∧ Set.range i = {a, Γ.edgeInv a}ᶜ ∧ c'.color = c.color ∘ i ∧
  ∀ h : H', i (Γ'.edgeInv h) = Γ.edgeInv (i h) ∧ Γ'.isOut h = Γ.isOut (i h) ∧
    i (Γ'.rotation h) = Γ.skip a (i h) ∧
    (¬ Γ.rotation.SameCycle (i h) a → ¬ Γ.rotation.SameCycle (i h) (Γ.edgeInv a) →
      c'.isStart h = c.isStart (i h) ∧
      ∀ (hs' : c'.isStart h = true) (hs : c.isStart (i h) = true)
        (e : Γ'.signedColors c'.color h = Γ.signedColors c.color (i h)),
        φ' h hs' ≫ eqToHom (congrArg tensorList e) = φ (i h) hs)

end SphericalGraph

namespace CategoryTheory.MonoidalCategory

open SphericalGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The multiplicity space `⟨Y, V₁, …, Vₙ⟩` of an object `Y` of the Drinfeld centre and objects
`V₁, …, Vₙ`: the morphisms from the unit object to their tensor product. -/
abbrev TwistedMultiplicitySpace (Y : Center C) (l : List C) : Type v := MultiplicitySpace (Y.1 :: l)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The functor that takes the objects `V₁, …, Vₙ` to the vector space `⟨Y, V₁, …, Vₙ⟩`. -/
def twistedMultiplicityFunctor (Y : Center C) (n : ℕ) : (Fin n → C) ⥤ ModuleCat.{v} k :=
  Functor.pi' (Fin.cons (α := fun _ => (Fin n → C) ⥤ C) ((Functor.const _).obj Y.1)
    (fun i => Pi.eval (fun _ => C) i)) ⋙ multiplicityFunctor C k (n + 1)

variable [LeftRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The map `⟨Y, V₁, …, Vₙ, B⟩ → ⟨Y, B, V₁, …, Vₙ⟩` that turns the last object to the front and
moves it past `Y` by the inverse half-braiding.  The isomorphism `p` of `B` with its double dual may
be any one; for a pivotal structure this is the rotation of the source. -/
def twistedMultiplicityRotation (Y : Center C) (l : List C) (B : C) (p : B ≅ ᘁ(ᘁB : C)) :
    TwistedMultiplicitySpace Y (l ++ [B]) →ₗ[k] TwistedMultiplicitySpace Y (B :: l) where
  toFun φ := rotateMultiplicity k (Y.1 :: l) B p φ ≫ B ◁ (tensorListAppendIso [Y.1] l).hom ≫
    (α_ B Y.1 (tensorList l)).inv ≫ (Y.2.β B).inv ▷ tensorList l ≫
    (α_ Y.1 B (tensorList l)).hom ≫ Y.1 ◁ (tensorListAppendIso [B] l).inv
  map_add' := by intros; simp only [map_add, Preadditive.add_comp]
  map_smul' := by intros; simp only [map_smul, Linear.smul_comp, RingHom.id_apply]

variable (p : ∀ X : C, X ≅ ᘁ(ᘁX : C))

open scoped Classical in
variable (C) in
/-- A function on coloured graphs on the sphere, with values in the endomorphisms of the unit
object, that obeys the **local laws of the Reshetikhin–Turaev evaluation**: it does not depend on
the first darts, an edge may be contracted, a loop around nothing may be closed by the cap, and the
value of a disjoint loop or segment is a factor.

This is not the evaluation of the source, which the graphical calculus of a spherical fusion
category gives: that one is `CategoryTheory.PivotalCategoryB.reshetikhinTuraev`.  Here the function
is a datum, and neither that there is one nor that there is only one is proved for a general
category; the tests build it for some small ones.  The category need not be fusion, and no law of a
pivotal structure is asked of the isomorphisms `p` with the double duals. -/
structure RTEvaluation where
  /-- The value of a graph with colours and morphisms. -/
  eval : ∀ {H : Type} [Finite H] (Γ : SphericalGraph H) (c : Γ.Coloring C), Γ.Coupons c →
    (𝟙_ C ⟶ 𝟙_ C)
  /-- The value of the empty graph is the identity. -/
  eval_empty : ∀ {H : Type} [Finite H] [IsEmpty H] (Γ : SphericalGraph H) c φ,
    eval Γ c φ = 𝟙 (𝟙_ C)
  /-- The value does not change when the dart before the first one of a vertex becomes the first and
  the morphism is turned accordingly. -/
  eval_rotate : ∀ {H : Type} [Finite H] (Γ : SphericalGraph H) (c c' : Γ.Coloring C)
    φ φ' s l B hs hs' (e : Γ.signedColors c.color s = l ++ [B])
    (e' : Γ.signedColors c'.color (Γ.rotation.symm s) = B :: l),
    c'.color = c.color →
    (∀ h, ¬ Γ.rotation.SameCycle h s → c'.isStart h = c.isStart h ∧ ∀ hs' hs
      (e : Γ.signedColors c'.color h = Γ.signedColors c.color h),
      φ' h hs' ≫ eqToHom (congrArg tensorList e) = φ h hs) →
    φ' _ hs' ≫ eqToHom (congrArg tensorList e') =
      rotateMultiplicity k l B (p B) (φ s hs ≫ eqToHom (congrArg tensorList e)) →
    eval Γ c' φ' = eval Γ c φ
  /-- The value does not change when an edge between two vertices is contracted and their morphisms
  are composed along it. -/
  eval_contract : ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H)
    (Γ' : SphericalGraph H') i a c c' φ φ' s' V W X hu hv hs'
    (eu : Γ.signedColors c.color (Γ.rotation a) = V ++ [X])
    (ev : Γ.signedColors c.color (Γ.edgeInv a) = (ᘁX : C) :: W)
    (e' : Γ'.signedColors c'.color s' = V ++ W),
    Γ.IsEdgeRemoval Γ' i a φ φ' → Γ.isOut a → ¬ Γ.rotation.SameCycle a (Γ.edgeInv a) →
    i s' = (if Γ.rotation a = a then Γ.rotation (Γ.edgeInv a) else Γ.rotation a) →
    φ' s' hs' ≫ eqToHom (congrArg tensorList e') = compositionMap k V W X
      (φ _ hu ≫ eqToHom (congrArg tensorList eu)) (φ _ hv ≫ eqToHom (congrArg tensorList ev)) →
    eval Γ' c' φ' = eval Γ c φ
  /-- The value does not change when a loop whose darts are neighbours is removed and the morphism
  is followed by the cap at its two darts. -/
  eval_loop : ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H)
    (Γ' : SphericalGraph H') i a c c' φ φ' s' V hs hs'
    (e : Γ.signedColors c.color (Γ.rotation (Γ.edgeInv a)) =
      V ++ [signedObj (Γ.edgeColor c.color a) (Γ.isOut a),
        signedObj (Γ.edgeColor c.color a) !(Γ.isOut a)])
    (e' : Γ'.signedColors c'.color s' = V),
    Γ.IsEdgeRemoval Γ' i a φ φ' → Γ.rotation a = Γ.edgeInv a → Γ.rotation (Γ.edgeInv a) ≠ a →
    i s' = Γ.rotation (Γ.edgeInv a) →
    φ' s' hs' ≫ eqToHom (congrArg tensorList e') = φ _ hs ≫ eqToHom (congrArg tensorList e) ≫
      (tensorListAppendIso V _).hom ≫ tensorList V ◁ legCap p _ _ ≫ (ρ_ _).hom →
    eval Γ' c' φ' = eval Γ c φ
  /-- A component that is one vertex with one loop contributes the cap of its morphism as a
  factor. -/
  eval_flower : ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H)
    (Γ' : SphericalGraph H') i a c c' φ φ' hs (e : Γ.signedColors c.color a =
      [signedObj (Γ.edgeColor c.color a) (Γ.isOut a),
        signedObj (Γ.edgeColor c.color a) !(Γ.isOut a)]),
    Γ.IsEdgeRemoval Γ' i a φ φ' → Γ.rotation a = Γ.edgeInv a → Γ.rotation (Γ.edgeInv a) = a →
    eval Γ c φ = (φ a hs ≫ eqToHom (congrArg tensorList e) ≫ legCap p _ _) ≫ eval Γ' c' φ'
  /-- A component that is one edge between two vertices contributes the composite of its two
  morphisms as a factor. -/
  eval_segment : ∀ {H H' : Type} [Finite H] [Finite H'] (Γ : SphericalGraph H)
    (Γ' : SphericalGraph H') i a c c' φ φ' X hu hv (eu : Γ.signedColors c.color a = [X])
    (ev : Γ.signedColors c.color (Γ.edgeInv a) = [(ᘁX : C)]),
    Γ.IsEdgeRemoval Γ' i a φ φ' → Γ.isOut a → Γ.rotation a = a →
    Γ.rotation (Γ.edgeInv a) = Γ.edgeInv a →
    eval Γ c φ = compositionMap k [] [] X (φ a hu ≫ eqToHom (congrArg tensorList eu))
      (φ _ hv ≫ eqToHom (congrArg tensorList ev)) ≫ eval Γ' c' φ'

/-- The morphism at a crossing of an arc with the colour `Y` under an edge with the colour `X`: the
inverse half-braiding of `Y`, read as a vector for the four darts, the arc entering, the edge, the
arc leaving and the edge again. -/
def crossingCoupon (Y : Center C) (X : C) (b : Bool) :
    MultiplicitySpace [(ᘁY.1 : C), signedObj X b, Y.1, signedObj X (!b)] :=
  η_ (ᘁY.1 : C) Y.1 ≫ (ᘁY.1 : C) ◁ ((λ_ Y.1).inv ≫ legCup p X b ▷ Y.1 ≫
    (α_ _ _ _).hom ≫ signedObj X b ◁ (Y.2.β (signedObj X (!b))).inv)

variable (C) in
/-- A **coloured graph on the sphere with arcs**.  The arcs have colours in the Drinfeld centre and
may cross the edges; every crossing is a vertex of `graph` with four darts, alternately of the arc
and of the edge.  All other vertices carry morphisms.

As for `SphericalGraph`, there are no isolated vertices. -/
structure SphericalGraphWithArcs (H : Type) [Finite H] where
  /-- The graph of all pieces of edges and arcs, cut at the crossings. -/
  graph : SphericalGraph H
  /-- The colours and the first darts. -/
  coloring : graph.Coloring C
  /-- True for the darts of arcs. -/
  isArc : H → Bool
  /-- The two darts of a piece both belong to an arc or both to an edge. -/
  isArc_edgeInv : ∀ h : H, isArc (graph.edgeInv h) = isArc h
  /-- The colour of an arc, at the darts where its pieces leave. -/
  arcColor : H → Center C
  /-- The colour of a piece of an arc is the object under the colour of the arc. -/
  arcColor_fst : ∀ h : H, isArc h → graph.isOut h → (arcColor h).1 = coloring.color h
  /-- True for the darts at crossings. -/
  isCrossing : H → Bool
  /-- All darts of a vertex are at a crossing, or none is. -/
  isCrossing_rotation : ∀ h : H, isCrossing (graph.rotation h) = isCrossing h
  /-- At a crossing the darts of the arc and of the edge alternate. -/
  isArc_rotation : ∀ h : H, isCrossing h → isArc (graph.rotation h) = !isArc h
  /-- What enters a crossing leaves it on the other side. -/
  isOut_through : ∀ h : H, isCrossing h →
    graph.isOut (graph.rotation (graph.rotation h)) = !graph.isOut h
  /-- The first dart of a crossing is the one where the arc enters. -/
  isStart_iff : ∀ h : H, isCrossing h → (coloring.isStart h ↔ isArc h ∧ graph.isOut h = false)
  /-- An arc keeps its colour at a crossing. -/
  arcColor_through : ∀ h : H, isCrossing h → isArc h → graph.isOut h = false →
    arcColor (graph.rotation (graph.rotation h)) =
      arcColor (graph.edgeInv h)
  /-- An edge keeps its colour at a crossing. -/
  edgeColor_through : ∀ h : H, isCrossing h → isArc h = false →
    graph.edgeColor coloring.color (graph.rotation (graph.rotation h)) =
      graph.edgeColor coloring.color h
  /-- The objects at the four darts of a crossing are those of `crossingCoupon`. -/
  signedColors_crossing : ∀ h : H, isCrossing h → coloring.isStart h →
    graph.signedColors coloring.color h = [(ᘁ(arcColor (graph.edgeInv h)).1 : C),
      signedObj (graph.edgeColor coloring.color (graph.rotation h))
        (graph.isOut (graph.rotation h)),
      (arcColor (graph.edgeInv h)).1,
      signedObj (graph.edgeColor coloring.color (graph.rotation h))
        !(graph.isOut (graph.rotation h))]
  /-- Every edge and every arc, followed through its crossings, ends at a vertex that is none: none
  is closed. -/
  strand_ends : ∀ h : H, ∃ n : ℕ, isCrossing
    ((fun x => graph.edgeInv (graph.rotation (graph.rotation x)))^[n] (graph.edgeInv h)) = false
  /-- The morphisms at the vertices that are no crossings. -/
  coupon : ∀ h, coloring.isStart h → isCrossing h = false →
    MultiplicitySpace (graph.signedColors coloring.color h)

variable {k p} in
/-- The **value of a graph with arcs** under the function `E` on coloured graphs: the morphism at
every crossing is `crossingCoupon`.

This is not the evaluation of the source unless `E` is the Reshetikhin–Turaev evaluation, which is
not asked: `E` is any function with the laws of `RTEvaluation`.  The evaluation that the graphical
calculus gives is `CategoryTheory.PivotalCategoryB.reshetikhinTuraevWithArcs`. -/
def SphericalGraphWithArcs.eval (E : RTEvaluation C k p) {H : Type} [Finite H]
    (G : SphericalGraphWithArcs C H) : 𝟙_ C ⟶ 𝟙_ C :=
  E.eval G.graph G.coloring fun h hs =>
    if hc : G.isCrossing h then
      crossingCoupon p (G.arcColor (G.graph.edgeInv h))
          (G.graph.edgeColor G.coloring.color (G.graph.rotation h))
          (G.graph.isOut (G.graph.rotation h)) ≫
        eqToHom (congrArg tensorList (G.signedColors_crossing h hc hs)).symm
    else G.coupon h hs (Bool.eq_false_iff.mpr hc)

end CategoryTheory.MonoidalCategory
