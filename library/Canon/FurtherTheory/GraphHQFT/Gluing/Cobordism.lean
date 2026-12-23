/-
Coloured G-graphs as cobordisms between coloured G-surfaces.
-/
import Canon.FurtherTheory.GraphHQFT.Filling
import Canon.FurtherTheory.GraphHQFT.Gluing.IsoOnto
import Canon.FurtherTheory.GraphHQFT.Gluing.Isomorphism
import Canon.Lemmas.HQFT.StateSum.Homeomorphs

/-!
# Coloured `G`-cobordisms

The boundary of a coloured `G`-graph is a coloured `G`-surface: its marked points are the ends of
arcs on the boundary, and a track of such a point in the surface gives one of the arc.  A coloured
`G`-cobordism is a coloured `G`-graph with isomorphisms from two coloured surfaces onto the incoming
and the outgoing part of its boundary.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso`: isomorphisms of coloured surfaces onto an end of
  a coloured `G`-graph.
* `FurtherTheory.GraphHQFT.ColouredCobordism`: cobordisms with coloured `G`-graphs.
* `FurtherTheory.GraphHQFT.ColouredCobordism.ofXCobordism`: an X-cobordism without graph.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The incoming surface of a cobordism for `false`, the outgoing one for `true`. -/
def endSurface (W : HQFT.Cobordism.{0} 2) : Bool → PointedClosedManifold.{0} 2
  | false => W.base₀
  | true => W.base₁

/-- The inclusion of the incoming or the outgoing surface. -/
def endIncl (W : HQFT.Cobordism.{0} 2) : (o : Bool) → (endSurface W o).M → W.W
  | false => W.incl₀
  | true => W.incl₁

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MarkedSurface

variable {M : MarkedSurface X x} {P : GGraph X x} (i : M.M → P.space.W) {p : M.Point} {q : P.Point}

/-- The class `β'` of loops is the image of the class `β` under the map `i` of the surface. -/
def MapsLoop (β : M.Loop p) (β' : P.Detour q q) : Prop :=
  ∃ (δ : Path p.1 p.1) (δ' : Path q.1 q.1), .mk δ = β ∧ .mk δ' = β' ∧
    ∀ s, (δ' s : P.space.W) = i (δ s)

/-- `τ` is the track of the arc `r` that the track `γ` of a marked point determines through the map
`i` of the surface: it runs along the image of `γ` until that is close above the arc, and both stay
above the arc from then on. -/
def MapsTrack {a : M.marks} {r : Fin P.graph.arcs} (γ : M.Track p a) (τ : P.Track q (.inl r)) :
    Prop :=
  ∃ (δ : M.Arrival p a) (δ' : Path q.1 (P.graph.copy (.inl r))), ∃ t₀ < 1,
    Quot.mk _ δ = γ ∧ .mk δ' = τ ∧ (∀ t ≤ t₀, (δ' t : P.space.W) = i (δ.1 t)) ∧
    ∀ t ≥ t₀, (δ' t : P.space.W) ∈ P.graph.above (.inl r) ∧
      (t < 1 → i (δ.1 t) ∈ P.graph.above (.inl r))

end MarkedSurface

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface

/-- An **isomorphism** `(f, F)` of the coloured `G`-surface `M` onto the outgoing (`o = true`) or
the incoming end of the boundary of the coloured `G`-graph `P`. This end is itself a coloured
`G`-surface, `ColouredXGraph.boundary`, and these are the isomorphisms of coloured `G`-surfaces onto
it, by `FurtherTheory.GraphHQFT.ColouredXGraph.bijective_comp_boundaryIso`.

* The marked points of the boundary are the ends of arcs on it, with the direction of the framing
  and the sign `+` if the arc is directed inwards.  The incoming end has the opposite orientation
  and the opposite signs.
* A track of such a point has the colour of the track of the adjacent arc that it determines, with
  the isomorphisms of these colours for loops.

See more: turaev-virelizier-3-dimensional-homotopy p.19
See more: turaev-virelizier-3-dimensional-homotopy p.20 -/
structure EndIso (M : ColouredSurface S φ) (P : ColouredXGraph S φ) (o : Bool) where
  /-- The diffeomorphism `f`. -/
  toDiffeomorph : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (endSurface P.space o).M
  isPreserving : M.orientation.IsPreserving (endSurface P.space o).orientation toDiffeomorph
  image_basepoints : toDiffeomorph '' M.basepoints = (endSurface P.space o).basepoints
  mem_marks : ∀ m, endIncl P.space o (toDiffeomorph m) ∈ P.graph.support ↔ m ∈ M.marks
  /-- The end of an arc at a marked point: the arc, and whether it begins there. -/
  tip : M.marks → Fin P.graph.arcs × Bool
  apply_mark : ∀ a : M.marks, endIncl P.space o (toDiffeomorph a) =
    P.graph.rise (.inl (tip a).1) (1 / 2, level (tip a).2) 0
  direction_eq : ∀ a : M.marks, SameRay ℝ
    (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun m => endIncl P.space o (toDiffeomorph m)) (a : M.M)
      (M.direction a).someVector)
    (velocity (P.graph.rise (.inl (tip a).1) (1 / 2, level (tip a).2)))
  sign_eq : ∀ a, M.sign a = ((tip a).2 == o)
  /-- The class of maps on the surface is the restriction of that on the complement of the graph. -/
  mapClass_eq : ∃ (g : M.mapClass.Rep) (h : P.mapClass.Rep), ∀ (m : ↥M.marksᶜ)
    (w : ↥P.graph.supportᶜ), (w : P.space.W) = endIncl P.space o (toDiffeomorph m) →
      g.1.1 m = h.1.1 w
  /-- The isomorphism `F_γ`, where `τ` is the track of the adjacent arc. -/
  colourIso {p : M.Point} {q : P.Point} {a : M.marks} (γ : M.Track p a)
    (τ : P.Track q (.inl (tip a).1))
    (h : MarkedSurface.MapsTrack (fun m => endIncl P.space o (toDiffeomorph m)) γ τ) :
    M.colour γ ≅ P.colouring.colour τ
  colourIso_comp {p : M.Point} {q : P.Point} {a : M.marks} (β : M.Loop p) (β' : P.Detour q q)
    (hβ : MarkedSurface.MapsLoop (fun m => endIncl P.space o (toDiffeomorph m)) β β')
    (γ γ' : M.Track p a) (τ τ' : P.Track q (.inl (tip a).1)) (hγ : γ.comp β = γ')
    (hτ : β'.trans τ = τ') (h h') (b : G) (hb : MarkedSurface.elem φ β = b)
    (hb' : GGraph.elem φ β' = b) :
    colourIso γ' τ' h' ≪≫ P.colouring.iso β' τ τ' hτ b hb' =
      M.iso β γ γ' hγ b hb ≪≫ (S.action.F b).mapIso (colourIso γ τ h)

/-- The map to the manifold. -/
def EndIso.toFun {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o)
    (m : M.M) : P.space.W :=
  endIncl P.space o (f.toDiffeomorph m)

/-- The isomorphism `s` of `N` onto an end of `Q` is on the surface `M`, which `e` carries onto the
part `U` of `N`, the isomorphism `r` of `M` onto an end of `P`, followed by the map `j` and by
isomorphisms `f : u_τ ≅ u_τ'` of the colours of arcs that have the property `w`. -/
def EndIso.Carries {M N : ColouredSurface S φ} {P Q : ColouredXGraph S φ} {o : Bool}
    (r : M.EndIso P o) (s : N.EndIso Q o) {U : Set N.M} (e : M.IsoOnto N U)
    (j : P.space.W → Q.space.W)
    (w : ∀ (p : P.Point) (q : Q.Point) (b : Fin P.graph.arcs) (b' : Fin Q.graph.arcs)
      (τ : P.Track p (.inl b)) (τ' : Q.Track q (.inl b')),
        (P.colouring.colour τ ≅ Q.colouring.colour τ') → Prop) : Prop :=
  (∀ m, s.toFun (e.toFun m) = j (r.toFun m)) ∧
  ∀ {m : M.Point} {a : M.marks} (γ : M.Track m a) {p : P.Point} {q : Q.Point}
    (τ : P.Track p (.inl (r.tip a).1)) (h : MarkedSurface.MapsTrack r.toFun γ τ)
    (τ' : Q.Track q (.inl (s.tip (e.mark a)).1))
    (h' : MarkedSurface.MapsTrack s.toFun (e.track γ) τ') f, w p q _ _ τ τ' f →
      e.colourIso γ _ rfl ≪≫ s.colourIso _ τ' h' = r.colourIso γ τ h ≪≫ f

end ColouredSurface

/-- A **coloured `G`-cobordism** `(W, Ω, h)` from the coloured surface `M` to `N`: a coloured
`G`-graph `Ω` in a manifold `W` and an isomorphism `h` of coloured surfaces from the union of `M`,
with opposite orientation and signs, and `N` onto the boundary of `W`. The two parts of `h` are the
isomorphisms of coloured surfaces onto the incoming and the outgoing part of the boundary
(`FurtherTheory.GraphHQFT.ColouredCobordism.bijective_mk_boundaryIso`), and every coloured surface
has a cylinder (`FurtherTheory.GraphHQFT.ColouredSurface.exists_cylinder_unique`).

See more: turaev-virelizier-3-dimensional-homotopy p.20 -/
structure ColouredCobordism (M N : ColouredSurface S φ) extends ColouredXGraph S φ where
  /-- The isomorphism from `M` onto the incoming end. -/
  source : M.EndIso toColouredXGraph false
  /-- The isomorphism from `N` onto the outgoing end. -/
  target : N.EndIso toColouredXGraph true

variable (S φ)

/-- A surface without marked points that is identified with a base of an X-cobordism is an end of
the coloured `G`-graph without strata. -/
def ColouredSurface.EndIso.ofXCobordism (W : XCobordism.{0} X x 2) (o : Bool)
    (M : XManifold.{0} X x 2) (f : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (endSurface W.toCobordism o).M)
    (hf : M.orientation.IsPreserving (endSurface W.toCobordism o).orientation f)
    (hp : f '' M.basepoints = (endSurface W.toCobordism o).basepoints)
    (hm : ∀ m, W.charMap (endIncl W.toCobordism o (f m)) = M.charMap m) :
    (ColouredSurface.ofXManifold S φ M).EndIso (.ofXCobordism S φ W) o where
  toDiffeomorph := f
  isPreserving := hf
  image_basepoints := hp
  mem_marks m := by
    change _ ∈ (RibbonGraph.empty W.toCobordism).support ↔ m ∈ (∅ : Set M.M)
    rw [RibbonGraph.support_empty]
    rfl
  tip a := a.2.elim
  apply_mark a := a.2.elim
  direction_eq a := a.2.elim
  sign_eq a := a.2.elim
  mapClass_eq := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, fun m w h =>
    (hm m.1).symm.trans (congrArg W.charMap h.symm)⟩
  colourIso {_ _ a} := a.2.elim
  colourIso_comp {_ _ a} := a.2.elim

/-- An X-cobordism as a coloured `G`-cobordism without strata, between surfaces `M` and `N` that are
identified with its bases. -/
def ColouredCobordism.ofXCobordism (W : XCobordism.{0} X x 2) {M N : XManifold.{0} X x 2}
    (f : M.XHomeomorph W.xBase₀) (e : N.XHomeomorph W.xBase₁) :
    ColouredCobordism (.ofXManifold S φ M) (.ofXManifold S φ N) where
  toColouredXGraph := .ofXCobordism S φ W
  source := .ofXCobordism S φ W false M f.toDiffeomorph f.isPreserving f.image_basepoints
    f.charMap_comp
  target := .ofXCobordism S φ W true N e.toDiffeomorph e.isPreserving e.image_basepoints
    e.charMap_comp

end FurtherTheory.GraphHQFT
