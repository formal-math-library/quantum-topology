/-
Isomorphisms of coloured G-graphs.
-/
import Canon.FurtherTheory.GraphHQFT.Colouring

/-!
# Isomorphisms of coloured `G`-graphs

An isomorphism of `G`-graphs is a diffeomorphism that preserves the ribbon graph with its framing.
It carries tracks to tracks, and an isomorphism of coloured `G`-graphs has besides isomorphisms of
the colours of these tracks.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.Iso`: isomorphisms of `G`-graphs.
* `FurtherTheory.GraphHQFT.ColouredXGraph.Iso`: isomorphisms of coloured `G`-graphs.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- The velocity with which a curve in a cobordism passes its point at `0`. -/
def velocity {W : HQFT.Cobordism.{0} 2} (c : ℝ → W.W) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0 1

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The places of the points of a stratum in its box: the middle line for an arc, the square for a
coupon. -/
def face : Γ.Stratum → Set (ℝ × ℝ) :=
  Sum.elim (fun _ => {1 / 2} ×ˢ Icc 0 1) fun _ => Icc 0 1 ×ˢ Icc 0 1

/-- The line along the framing through the place `p` of a stratum. -/
def rise (e : Γ.Stratum) (p : ℝ × ℝ) (z : ℝ) : W.W :=
  Γ.thick e (p.1, p.2, z)

/-- The part of the box of a stratum above the stratum. -/
def above (e : Γ.Stratum) : Set W.W :=
  Γ.thick e '' {p ∈ box | 0 < p.2.2}

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- An **isomorphism** of the `G`-graphs `P` and `Q`: an orientation preserving diffeomorphism that
carries the base points of the boundary and those of the graph onto such base points, the strata
onto strata, with the orientation and the framing, and the homotopy class of the maps to `X` to that
of `Q`.

See more: turaev-virelizier-3-dimensional-homotopy p.15 -/
structure GGraph.Iso (P Q : GGraph X x) where
  /-- The diffeomorphism `f`. -/
  toDiffeomorph : P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q.space.W
  isPreserving : P.space.orientation.IsPreserving Q.space.orientation toDiffeomorph
  image_boundaryPoints : toDiffeomorph '' boundaryPoints P.space = boundaryPoints Q.space
  image_points : toDiffeomorph '' P.points = Q.points
  /-- The image of an arc. -/
  arc : Fin P.graph.arcs ≃ Fin Q.graph.arcs
  /-- The image of a coupon. -/
  coupon : Fin P.graph.coupons ≃ Fin Q.graph.coupons
  legs_eq : ∀ c top, Q.graph.legs (coupon c) top = (P.graph.legs c top).map (Prod.map arc id)
  image_face : ∀ e, toDiffeomorph '' ((P.graph.rise e · 0) '' P.graph.face e) =
    (Q.graph.rise (e.map arc coupon) · 0) '' Q.graph.face (e.map arc coupon)
  /-- Ends of arcs and bases of coupons are kept, and so is the direction of the framing. -/
  framing_eq : ∀ e, ∀ p ∈ P.graph.face e, ∀ q ∈ Q.graph.face (e.map arc coupon),
    toDiffeomorph (P.graph.rise e p 0) = Q.graph.rise (e.map arc coupon) q 0 →
      (∀ b, p.2 = level b ↔ q.2 = level b) ∧
      SameRay ℝ (velocity fun z => toDiffeomorph (P.graph.rise e p z))
        (velocity (Q.graph.rise (e.map arc coupon) q))
  mapClass_eq : ∃ (g : P.mapClass.Rep) (h : Q.mapClass.Rep),
    ∀ (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ), (w' : Q.space.W) = toDiffeomorph w →
      h.1.1 w' = g.1.1 w

namespace GGraph.Iso

variable {P Q : GGraph X x} (f : P.Iso Q)

/-- `β'` is the detour `f β`. -/
def MapsDetour {p p' : P.Point} {q q' : Q.Point} (β : P.Detour p p') (β' : Q.Detour q q') : Prop :=
  ∃ (δ : Path p.1 p'.1) (δ' : Path q.1 q'.1), .mk δ = β ∧ .mk δ' = β' ∧
    ∀ s, (δ' s : Q.space.W) = f.toDiffeomorph (δ s)

/-- `γ'` is the track `f γ`: if `γ` is a path `δ` to a point close above the stratum, followed by a
path above the stratum, then `γ'` is the image of `δ`, followed by a path above the image of the
stratum.  Close means that all points from there down to the stratum have their images above the
image of the stratum; the point is taken above the one that `f` carries to the middle. -/
def MapsTrack {p : P.Point} {q : Q.Point} {e : P.graph.Stratum} {e' : Q.graph.Stratum}
    (γ : P.Track p e) (γ' : Q.Track q e') : Prop :=
  ∃ (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ) (δ : Path p.1 w) (δ' : Path q.1 w')
    (ρ : Path w (P.graph.copy e)) (ρ' : Path w' (Q.graph.copy e')),
    .mk (δ.trans ρ) = γ ∧ .mk (δ'.trans ρ') = γ' ∧
    (∀ s, (δ' s : Q.space.W) = f.toDiffeomorph (δ s)) ∧
    (∀ s, (ρ s : P.space.W) ∈ P.graph.above e ∧ (ρ' s : Q.space.W) ∈ Q.graph.above e') ∧
    ∃ a ∈ P.graph.face e, ∃ h ∈ Ioc (0 : ℝ) 1,
      f.toDiffeomorph (P.graph.rise e a 0) = Q.graph.rise e' (1 / 2, 1 / 2) 0 ∧
      (w : P.space.W) = P.graph.rise e a h ∧
        ∀ z ∈ Ioc 0 h, f.toDiffeomorph (P.graph.rise e a z) ∈ Q.graph.above e'

end GGraph.Iso

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

theorem RibbonGraph.length_of_eq_map {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V}
    {Γ' : RibbonGraph W} {c' : Fin Γ'.coupons} {c : Fin Γ.coupons} {top : Bool}
    {f : Fin Γ.arcs → Fin Γ'.arcs}
    (hl : Γ'.legs c' top = (Γ.legs c top).map (Prod.map f id)) :
    (Γ'.legs c' top).length = (Γ.legs c top).length := by
  rw [hl, List.length_map]

theorem RibbonGraph.get_of_eq_map {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V}
    {Γ' : RibbonGraph W} {c' : Fin Γ'.coupons} {c : Fin Γ.coupons} {top : Bool}
    {f : Fin Γ.arcs → Fin Γ'.arcs}
    (hl : Γ'.legs c' top = (Γ.legs c top).map (Prod.map f id))
    (i : Fin (Γ'.legs c' top).length) : (Γ'.legs c' top).get i =
      Prod.map f id ((Γ.legs c top).get (i.cast (length_of_eq_map hl))) := by
  simp [hl]

/-- An **isomorphism** of the coloured `G`-graphs `P` and `Q`: a pair `(f, w)` of an isomorphism `f`
of `G`-graphs and isomorphisms `w_γ : u_γ ≅ u'_fγ` for the tracks `γ` of arcs, such that `w_βγ` and
`w_γ` agree along `u_{β, γ}` and `u'_{fβ, fγ}` for every detour `β`, and the morphism `v_γ` of a
coupon and `v'_fγ` along the isomorphisms of its inputs and outputs.

See more: turaev-virelizier-3-dimensional-homotopy p.15 -/
structure ColouredXGraph.Iso (P Q : ColouredXGraph S φ) extends
    toGraphIso : GGraph.Iso P.toXGraph Q.toXGraph where
  /-- The isomorphism `w_γ`, where `γ'` is the track `f γ`. -/
  colourIso {p : P.Point} {q : Q.Point} {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
    (hr : r' = arc r) (γ : P.Track p (.inl r)) (γ' : Q.Track q (.inl r'))
    (h : toGraphIso.MapsTrack γ γ') : P.colouring.colour γ ≅ Q.colouring.colour γ'
  colourIso_detour {p p' : P.Point} {q q' : Q.Point} {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
    (hr : r' = arc r) (β : P.Detour p' p) (β' : Q.Detour q' q) (hβ : toGraphIso.MapsDetour β β')
    (γ : P.Track p (.inl r)) (γ' : Q.Track q (.inl r')) (h : toGraphIso.MapsTrack γ γ')
    (ρ : P.Track p' (.inl r)) (ρ' : Q.Track q' (.inl r')) (hρ : β.trans γ = ρ)
    (hρ' : β'.trans γ' = ρ') (h' : toGraphIso.MapsTrack ρ ρ') (b : G)
    (hb : GGraph.elem φ β = b) (hb' : GGraph.elem φ β' = b) :
    colourIso hr ρ ρ' h' ≪≫ Q.colouring.iso β' γ' ρ' hρ' b hb' =
      P.colouring.iso β γ ρ hρ b hb ≪≫ (S.action.F b).mapIso (colourIso hr γ γ' h)
  hom_comp {p : P.Point} {q : Q.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c))
    (γ' : Q.Track q (.inr (coupon c))) (hγ : toGraphIso.MapsTrack γ γ')
    (h : ∀ top i, toGraphIso.MapsTrack
      (GGraph.leg γ top (i.cast (RibbonGraph.length_of_eq_map (legs_eq c top))))
      (GGraph.leg γ' top i)) :
    let E (top : Bool) : Q.colouring.base γ' top ≅ P.colouring.base γ top :=
      tensorIso (𝟭 C) (RibbonGraph.length_of_eq_map (legs_eq c top)) fun i => signedIso (𝟭 C)
        (colourIso (congrArg Prod.fst (RibbonGraph.get_of_eq_map (legs_eq c top) i)) _ _
          (h top i)).symm (by rw [RibbonGraph.get_of_eq_map (legs_eq c top) i]; rfl)
    (E false).hom ≫ P.colouring.hom γ = Q.colouring.hom γ' ≫ (E true).hom

end FurtherTheory.GraphHQFT
