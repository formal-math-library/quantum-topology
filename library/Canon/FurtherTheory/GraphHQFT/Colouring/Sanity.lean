import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.FurtherTheory.GraphHQFT.Filling
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponDegree
import Canon.Lemmas.FurtherTheory.GraphHQFT.LeftDual
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedPoint
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem
import Canon.Lemmas.FurtherTheory.GraphHQFT.Outgoing
import Canon.Lemmas.FurtherTheory.GraphHQFT.RoundLoop
import Canon.Lemmas.FurtherTheory.GraphHQFT.TrivialLines
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.PointedSkelRigid

/-!
# Tests for coloured `G`-graphs

* The element of a composite detour is the product of the elements, and the degrees of an arc along
  two tracks are conjugate.  Around a coupon the degrees of the inputs and of the outputs have the
  same product.
* Every `G`-graph is one in a manifold without incoming boundary.
* Every stratum has a track.  A detour runs between points of the boundary or is a loop at the base
  point of a closed component, and the empty graph, which every manifold has, has no such points.
* A vertical arc in the cylinder over a surface is a `G`-graph without base points inside.
* The round loop in the 3-sphere has any given element as its degree.  Without objects of this
  degree it has no precolouring.
* The colours along one track of each arc can be chosen at will in their degrees, and determine the
  precolouring up to a unique isomorphism.
* The morphisms along one track of each coupon can be chosen at will, and determine the colouring:
  over a precolouring there are as many colourings as such morphisms.
* Both bases of a coupon carry objects of one degree: the products of the colours of their arcs,
  with their signs, from left to right.  For one arc on each base the law of a coupon is a
  naturality square.
* The left duals give the same colourings as the right duals.
* An arc has the degree of the loop around its end along a track of this end.
* Every homogeneous object is the colour of an arc in the 3-sphere.  A `G`-graph of another degree
  belongs to no coloured one.
* A `G`-graph is coloured by an object for every arc and a morphism for every coupon: coloured
  graphs may differ in the coupons alone.
-/

namespace FurtherTheory.GraphHQFT.ColouringSanity

open Set CategoryTheory MonoidalCategory TensorCat GGraph
open RibbonGraphB (level)
open scoped Manifold

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element of a composite detour is the product of the elements. -/
theorem elem_trans (P : GGraph X x) {p q r : P.Point} (β : P.Detour p q) (δ : P.Detour q r) :
    elem φ (p := p) (q := r) (β.trans δ) = elem φ β * elem φ δ := by
  obtain ⟨P, rfl⟩ := P.exists_mappedGraph
  let τ := MappedGraph.image (P := P) (.refl r.1)
  refine mul_right_cancel (b := quot φ τ τ) ?_
  rw [mul_assoc, MappedGraph.elem_mul_quot, MappedGraph.elem_mul_quot, MappedGraph.elem_mul_quot,
    Path.Homotopic.Quotient.trans_assoc]

theorem elem_refl (P : GGraph X x) (p : P.Point) : elem φ (p := p) (q := p) (.refl p.1) = 1 := by
  have h := elem_trans φ P (p := p) (q := p) (r := p) (.refl p.1) (.refl p.1)
  rw [Path.Homotopic.Quotient.refl_trans] at h
  exact (mul_eq_left.1 h.symm)

/-- The elements `μ` of the tracks `βγ` and `γ` are conjugate by the element of the detour `β`. -/
theorem degree_trans (P : GGraph X x) {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q)
    (γ : P.Track q (.inl r)) :
    degree φ (p := p) (r := r) (β.trans γ) = elem φ β * degree φ γ * (elem φ β)⁻¹ := by
  obtain ⟨P, rfl⟩ := P.exists_mappedGraph
  have h := MappedGraph.elem_mul_quot φ β γ (MappedGraph.image γ)
  rw [quot_self, mul_one] at h
  rw [MappedGraph.degree_eq φ _ (MappedGraph.image γ),
    MappedGraph.degree_eq φ γ (MappedGraph.image γ), ← h, quot_self]
  simp

/-- Along a track of a coupon the degrees of the arcs on the bottom base, from left to right and
inverted for the arcs that run into the coupon, have the same product as those on the top base,
inverted for the arcs that run out of it. -/
theorem prod_degree_leg (P : GGraph X x) {p : P.Point} {c : Fin P.graph.coupons}
    (γ : P.Track p (.inr c)) :
    (List.ofFn fun i => if ((P.graph.legs c false).get i).2 = false then
      (degree φ (leg γ false i))⁻¹ else degree φ (leg γ false i)).prod =
    (List.ofFn fun i => if ((P.graph.legs c true).get i).2 = true then
      (degree φ (leg γ true i))⁻¹ else degree φ (leg γ true i)).prod :=
  GGraph.prod_degree_leg φ γ

/-- **Comparison.**  It is immaterial which part of the boundary is incoming: every `G`-graph is one
in a manifold without incoming boundary, with the same points, base points and class of maps. -/
theorem exists_outgoing (P : GGraph X x) :
    ∃ (Q : GGraph X x) (h : Q.space.W ≃ₜ P.space.W), IsEmpty Q.space.base₀.M ∧
      h '' Q.graph.support = P.graph.support ∧
      h '' boundaryPoints Q.space = boundaryPoints P.space ∧ h '' Q.points = P.points ∧
      ∃ (hs : MapsTo h Q.graph.supportᶜ P.graph.supportᶜ) (hp : _),
        Q.mapClass = P.mapClass.comap ⟨hs.restrict, h.continuous.restrict hs⟩ hp :=
  ⟨P.allOutgoing, .refl _, isEmpty_base₀_outgoing _, image_id _,
    (image_id _).trans (boundaryPoints_outgoing _), image_id _, fun _ hw => hw, _, rfl⟩

/-- Every stratum has a track. -/
theorem exists_track (P : GGraph X x) (e : P.graph.Stratum) : ∃ p, Nonempty (P.Track p e) :=
  P.exists_track e

/-- The ends of a detour both lie on the boundary, or it is a loop at a base point of the graph. -/
theorem ends_of_detour (P : GGraph X x) {p q : P.Point} (β : P.Detour p q) :
    ((p : P.space.W) ∈ boundaryPoints P.space ∧ (q : P.space.W) ∈ boundaryPoints P.space) ∨
      p = q ∧ (p : P.space.W) ∈ P.points := by
  obtain ⟨β, -⟩ := Path.Homotopic.Quotient.mk_surjective β
  have hb : ∀ {w}, w ∈ boundaryPoints P.space → w ∈ (𝓡∂ (2 + 1)).boundary P.space.W :=
    fun {w} hw => by
      rw [← P.space.range_union]
      exact hw.imp (fun ⟨m, _, h⟩ => ⟨m, h⟩) fun ⟨m, _, h⟩ => ⟨m, h⟩
  have hc : (q : P.space.W) ∈ connectedComponent (p : P.space.W) :=
    (isPreconnected_range (β.map continuous_subtype_val).continuous).subset_connectedComponent
      ⟨0, by simp⟩ ⟨1, by simp⟩
  have hc' := connectedComponent_eq hc
  obtain ⟨⟨p, hp'⟩, hp⟩ := p
  obtain ⟨⟨q, hq'⟩, hq⟩ := q
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact .inl ⟨hp, hq⟩
  · exact (disjoint_left.1 (P.point_mem q hq).2.1 (hc' ▸ mem_connectedComponent) (hb hp)).elim
  · exact (disjoint_left.1 (P.point_mem p hp).2.1 hc (hb hq)).elim
  · obtain ⟨-, hd, w, hw, hwS⟩ := P.point_mem p hp
    obtain ⟨r, -, hr⟩ := P.existsUnique_point w hwS (connectedComponent_eq hw ▸ hd)
    rw [← connectedComponent_eq hw] at hr
    obtain rfl : p = q := (hr p ⟨hp, mem_connectedComponent⟩).trans (hr q ⟨hq, hc⟩).symm
    exact .inr ⟨rfl, hp⟩

/-- **Example.**  A closed component may miss the graph: every manifold with a map to `X` is a
`G`-graph with the empty graph. -/
theorem exists_support_eq_empty (W : HQFT.XCobordism.{0} X x 2) :
    ∃ P : GGraph X x, P.space = W.toCobordism ∧ P.graph.support = ∅ :=
  ⟨.ofXCobordism W, rfl, RibbonGraph.support_empty _⟩

/-- The empty graph has no base points. -/
theorem points_eq_empty (P : GGraph X x) (h : P.graph.support = ∅) : P.points = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have := (P.point_mem p hp).2.2
  rw [h, inter_empty] at this
  exact not_nonempty_empty this

/-- **Example.**  In the cylinder over a surface the vertical arc over a point is a `G`-graph.  As
all components have boundary, there are no base points inside. -/
theorem exists_vertical_arc (M : HQFT.XManifold.{0} X x 2) {a : M.M} (ha : a ∉ M.basepoints) :
    ∃ P : GGraph X x, P.space = M.cylinderCobordism.toCobordism ∧ P.graph.arcs = 1 ∧
      P.points = ∅ := by
  obtain ⟨f, hf, h, -⟩ := exists_column M a Filter.univ_mem
  refine ⟨⟨_, column hf fun e => h (level e) ▸ slice_notMem_boundaryPoints M ha _, ∅,
    fun _ h => h.elim, fun w _ hd => ?_, .mk ⟨M.cylinderCobordism.charMap.restrict _, ?_⟩⟩,
      rfl, rfl, rfl⟩
  · let d := M.cylinderData.toDiffeomorph
    obtain ⟨⟨m, t⟩, rfl⟩ := d.surjective w
    have hc : Continuous fun t => d (m, t) := d.continuous.comp (by fun_prop)
    exact (disjoint_left.1 hd ((isPreconnected_range hc).subset_connectedComponent ⟨t, rfl⟩
      ⟨⊥, rfl⟩) (M.cylinderCobordism.range_union.subset (.inl ⟨m, rfl⟩))).elim
  · rintro ⟨_, hp⟩ ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | h)
    exacts [M.charMap_basepoint m hm, M.charMap_basepoint m hm, h.elim]

/-- The round loop through one coupon in the 3-sphere, with the map that carries the loop around
its arc to `p`. -/
noncomputable def loopGraph (p : Path x x) : GGraph X x where
  space := FieldTheoryResults.SurgeryHQFT.sphereBare.toCobordism
  graph := roundLoop
  points := roundLoop.points
  point_mem := roundLoop.point_mem
  existsUnique_point w _ _ := roundLoop.existsUnique_point w
  mapClass := .mk ⟨roundLoop.toTarget p, roundLoop.toTarget_eq p⟩

/-- **Example.**  The arc of the round loop has the degree `φ p` along the track that stays at its
parallel copy. -/
theorem degree_loopGraph (p : Path x x) : degree φ (P := loopGraph p)
    (p := ⟨roundLoop.copy (.inl roundLoop.arc), .inr rfl⟩) (r := roundLoop.arc) (.refl _) =
      φ (FundamentalGroup.Concat.mk p) := by
  have h : ∀ {Y : Type} [TopologicalSpace Y] {y : Y} (m : Path.Homotopic.Quotient y y),
      ((Path.Homotopic.Quotient.refl y).trans m).trans (Path.Homotopic.Quotient.refl y).symm = m :=
    fun m => by
      rw [Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_refl,
        ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl]
  refine (congrArg (elem φ (P := loopGraph p)) (h _)).trans ?_
  exact congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ))) (roundLoop.map_meridian p)

/-- **The ends.**  Along a track `γ` of its end `e`, pushed along the framing, an arc has the degree
of the loop `m` around this end. -/
theorem degree_end (P : GGraph X x) {p : P.Point} {r : Fin P.graph.arcs} {e : Bool}
    (γ : Path p.1 (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace e)))
    (m : Path (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace e))
      (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace e)))
    (hm : ∀ s : unitInterval, (m s : P.space.W) = P.graph.arc r
      (1 / 2 - Real.sin (2 * Real.pi * s) / 2, level e, Real.cos (2 * Real.pi * s))) :
    degree φ (p := p) (r := r) (.mk (γ.trans (P.graph.copyPath _ _ RibbonGraph.centre))) =
      elem φ (p := p) (q := p) (.mk ((γ.trans m).trans γ.symm)) :=
  degree_of_end φ γ m hm

section Precolouring

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ} {P : GGraph X x}

/-- **Example.**  Along one track of every arc the colours can be chosen at will. -/
theorem exists_precolouring {p : Fin P.graph.arcs → P.Point} (t : ∀ r, P.Track (p r) (.inl r))
    (U : Fin P.graph.arcs → C) (hU : ∀ r, S.grading.component (degree φ (t r)) (U r)) :
    ∃ u : Precolouring S φ P, ∀ r, Nonempty (u.colour (t r) ≅ U r) := by
  obtain ⟨P, rfl⟩ := P.exists_mappedGraph
  refine ⟨.ofSystem φ S (fun r => MappedGraph.image (t r)) U fun r => ?_, fun r => ⟨?_⟩⟩
  · have h := MappedGraph.degree_eq φ (t r) (MappedGraph.image (t r))
    rw [quot_self, one_mul, inv_one, mul_one] at h
    exact h ▸ hU r
  · exact (S.action.congrIso (quot_self φ _)).app _ ≪≫ S.action.unitIso.app _

/-- The colour of the round loop has the degree of the loop around it. -/
theorem colour_mem_loopGraph {p : Path x x} (u : Precolouring S φ (loopGraph p)) :
    S.grading.component (φ (FundamentalGroup.Concat.mk p))
      (u.colour (p := ⟨roundLoop.copy (.inl roundLoop.arc), .inr rfl⟩) (r := roundLoop.arc)
        (.refl _)) :=
  degree_loopGraph φ p ▸ u.colour_mem _

/-- **Non-example.**  If no object has the degree of the loop around it, the round loop has no
precolouring. -/
theorem isEmpty_precolouring {p : Path x x}
    (h : ∀ V, ¬ S.grading.component (φ (FundamentalGroup.Concat.mk p)) V) :
    IsEmpty (Precolouring S φ (loopGraph p)) :=
  ⟨fun u => h _ (colour_mem_loopGraph u)⟩

/-- The isomorphisms `θ` of the colours of all tracks agree for detours. -/
def IsNatural {u u' : Precolouring S φ P}
    (θ : ∀ (p : P.Point) (r : Fin P.graph.arcs) (γ : P.Track p (.inl r)),
      u.colour γ ≅ u'.colour γ) : Prop :=
  ∀ (p q : P.Point) (r : Fin P.graph.arcs) (β : P.Detour p q) (γ : P.Track q (.inl r))
    (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') (a : G) (ha : elem φ β = a),
    (u.iso β γ γ' hγ a ha).hom ≫ (S.action.F a).map (θ _ _ γ).hom =
      (θ _ _ γ').hom ≫ (u'.iso β γ γ' hγ a ha).hom

/-- They determine the precolouring up to a unique isomorphism. -/
theorem existsUnique_iso (u u' : Precolouring S φ P) {p : Fin P.graph.arcs → P.Point}
    (t : ∀ r, P.Track (p r) (.inl r)) (κ : ∀ r, u.colour (t r) ≅ u'.colour (t r)) :
    ∃! θ : ∀ (p : P.Point) (r : Fin P.graph.arcs) (γ : P.Track p (.inl r)),
      u.colour γ ≅ u'.colour γ, (∀ r, θ _ _ (t r) = κ r) ∧ IsNatural θ := by
  obtain ⟨P, rfl⟩ := P.exists_mappedGraph
  have key : ∀ {p : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p p) (hβ : β = .refl p.1)
      (γ : P.Track p (.inl r)) (hγ a ha) (κ : u.colour γ ≅ u'.colour γ),
      (u.iso β γ γ hγ a ha).hom ≫ (S.action.F a).map κ.hom =
        κ.hom ≫ (u'.iso β γ γ hγ a ha).hom := by
    rintro p r _ rfl γ hγ a ha κ
    obtain rfl : 1 = a := (elem_refl φ _ p).symm.trans ha
    rw [u.iso_refl γ hγ ha, u'.iso_refl γ hγ ha]
    exact (S.action.unitIso.inv.naturality κ.hom).symm
  let f := u.frameOfTracks t
  let f' := u'.frameOfTracks t
  have hβ : ∀ (p q : P.Point) (r : Fin P.graph.arcs) (γ : P.Track p (.inl r))
      (δ : P.Track q (.inl r)), (show P.Detour p q from γ.trans δ.symm).trans δ = γ :=
    fun p q r γ δ => MappedGraph.trans_symm_trans γ δ
  refine ⟨fun p r γ => f.iso γ _ rfl ≪≫ (S.action.F _).mapIso (κ r) ≪≫ (f'.iso γ _ rfl).symm,
    ⟨fun r => ?_, fun p q r β γ γ' hγ a ha => ?_⟩, fun θ hθ => ?_⟩
  · ext
    have h : (f.iso (t r) _ rfl).hom ≫ (S.action.F _).map (κ r).hom =
        (κ r).hom ≫ (f'.iso (t r) _ rfl).hom :=
      key ((t r).trans (t r).symm) (Path.Homotopic.Quotient.trans_symm _) (t r)
        (hβ _ _ _ _ _) _ (MappedGraph.elem_trans_symm φ _ _) (κ r)
    simpa [← Category.assoc, Iso.comp_inv_eq] using h
  · have h : a * quot φ (MappedGraph.image γ) (MappedGraph.image (t r)) =
        quot φ (MappedGraph.image γ') (MappedGraph.image (t r)) := by
      rw [← ha, MappedGraph.elem_mul_quot, hγ]
    refine (S.action.comp_hom_eq h (f := u.iso β γ γ' hγ a ha) (f' := u'.iso β γ γ' hγ a ha)
      (g := f.iso γ _ rfl) (g' := f'.iso γ _ rfl) (m := (κ r).hom) (by simp) ?_).symm
    rw [f.compIso_iso _ _ _ hγ _ _ _ ha rfl rfl h, f'.compIso_iso _ _ _ hγ _ _ _ ha rfl rfl h]
    simp
  · funext p r γ
    ext
    have h : (f.iso γ _ rfl).hom ≫ (S.action.F _).map (θ _ _ (t r)).hom =
        (θ _ _ γ).hom ≫ (f'.iso γ _ rfl).hom :=
      hθ.2 _ _ _ _ (t r) γ (hβ _ _ _ _ _) _ (MappedGraph.elem_trans_symm φ _ _)
    rw [hθ.1] at h
    simpa [← Category.assoc, Iso.eq_comp_inv] using h.symm

variable [RightRigidCategory C]

/-- Both bases of a coupon carry objects of one degree. -/
theorem exists_base_mem [MonoidalPreadditive C] (v : Colouring S φ P) {p : P.Point}
    {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) :
    ∃ g, ∀ top, S.grading.component g (v.base γ top) :=
  v.toPrecolouring.exists_base_mem (fun _ _ h => S.grading.of_exactPairing_right _ _ h) γ

/-- A base with one arc carries its colour, or the dual if the arc runs into the coupon on the
bottom or out of it on the top base. -/
theorem base_of_leg_eq (v : Colouring S φ P) {q : P.Point} {c : Fin P.graph.coupons}
    (γ : P.Track q (.inr c)) {top e : Bool} {r : Fin P.graph.arcs}
    (h : P.graph.legs c top = [(r, e)]) : ∃ ρ : P.Track q (.inl r),
      Nonempty (v.base γ top ≅ if e = top then ((v.colour ρ)ᘁ : C) else v.colour ρ) := by
  have key : ∀ (l : List (Fin P.graph.arcs × Bool)) (hl : l = [(r, e)])
      (ρ : ∀ i : Fin l.length, P.Track q (.inl (l.get i).1)), ∃ δ : P.Track q (.inl r), Nonempty
        (tensorObj (fun i => signed ((l.get i).2 != top) (v.colour (ρ i))) ≅
          if e = top then ((v.colour δ)ᘁ : C) else v.colour δ) := by
    rintro _ rfl ρ
    exact ⟨ρ (0 : Fin 1), ⟨ρ_ _ ≪≫ eqToIso (by cases e <;> cases top <;> rfl)⟩⟩
  exact key _ h _

/-- A base with two arcs carries the product of their objects from left to right. -/
theorem base_of_legs_eq (v : Colouring S φ P) {q : P.Point} {c : Fin P.graph.coupons}
    (γ : P.Track q (.inr c)) {top e e' : Bool} {r r' : Fin P.graph.arcs}
    (h : P.graph.legs c top = [(r, e), (r', e')]) :
    ∃ (ρ : P.Track q (.inl r)) (ρ' : P.Track q (.inl r')), Nonempty (v.base γ top ≅
      (if e = top then ((v.colour ρ)ᘁ : C) else v.colour ρ) ⊗
        if e' = top then ((v.colour ρ')ᘁ : C) else v.colour ρ') := by
  have key : ∀ (l : List (Fin P.graph.arcs × Bool)) (hl : l = [(r, e), (r', e')])
      (ρ : ∀ i : Fin l.length, P.Track q (.inl (l.get i).1)),
      ∃ (δ : P.Track q (.inl r)) (δ' : P.Track q (.inl r')), Nonempty
        (tensorObj (fun i => signed ((l.get i).2 != top) (v.colour (ρ i))) ≅
          (if e = top then ((v.colour δ)ᘁ : C) else v.colour δ) ⊗
            if e' = top then ((v.colour δ')ᘁ : C) else v.colour δ') := by
    rintro _ rfl ρ
    refine ⟨ρ (0 : Fin 2), ρ (1 : Fin 2), ⟨whiskerLeftIso _ (ρ_ _) ≪≫ eqToIso ?_⟩⟩
    cases e <;> cases e' <;> cases top <;> rfl
  exact key _ h _

/-- **The order of the arcs.**  A base with two arcs carries the object of the left arc times that
of the right one, both along the tracks through the parallel copy of the coupon. -/
theorem base_of_length_eq_two (u : Precolouring S φ P) {q : P.Point} {c : Fin P.graph.coupons}
    (γ : P.Track q (.inr c)) {top : Bool} (h : (P.graph.legs c top).length = 2)
    {i j : Fin (P.graph.legs c top).length} (hij : i < j) : Nonempty (u.base γ top ≅
      (if ((P.graph.legs c top).get i).2 = top then ((u.colour (leg γ top i))ᘁ : C) else
        u.colour (leg γ top i)) ⊗
      if ((P.graph.legs c top).get j).2 = top then ((u.colour (leg γ top j))ᘁ : C) else
        u.colour (leg γ top j)) := by
  have key : ∀ {n : ℕ} (_ : n = 2) {i j : Fin n} (_ : i < j) (Y : Fin n → C),
      Nonempty (tensorObj Y ≅ Y i ⊗ Y j) := by
    rintro _ rfl i j hij Y
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact ⟨whiskerLeftIso _ (ρ_ _)⟩
  have hs : ∀ (e : Bool) (Y : C), signed (e != top) Y = if e = top then (Yᘁ : C) else Y :=
    fun e Y => by cases e <;> cases top <;> rfl
  rw [← hs, ← hs]
  exact key h hij _

/-- The law of the morphisms `m` of coupons for detours, with left duals for right duals. -/
def IsLeftNatural [PivotalCategoryB C] (u : Precolouring S φ P)
    (m : ∀ {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)),
      u.base γ false ⟶ u.base γ true) : Prop :=
  ∀ {p q : P.Point} {c : Fin P.graph.coupons} (β : P.Detour p q) (γ : P.Track q (.inr c))
    (γ' : P.Track p (.inr c)) (hγ : β.trans γ = γ') (a : G) (ha : elem φ β = a)
    (w : ∀ top i, signed (((P.graph.legs c top).get i).2 != top) (u.colour (leg γ' top i)) ≅
      (S.action.F a).obj (signed (((P.graph.legs c top).get i).2 != top) (u.colour (leg γ top i)))),
    (∀ top i, IsLeftSigned (S.action.F a) (u.iso β (leg γ top i) (leg γ' top i)
      (hγ ▸ trans_leg β γ top i) a ha) (w top i)) →
    m γ' ≫ (tensorIso _ rfl (w true)).hom =
      (tensorIso _ rfl (w false)).hom ≫ (S.action.F a).map (m γ)

/-- **The choice of the duals.**  If `G` acts by pivotal functors, the left duals, which are those
of the source in the reversed products, give the same colourings as the right duals. -/
theorem exists_colouring_iff_left [PivotalCategoryB C]
    (hS : ∀ g, IsPivotalFunctor (S.action.F g)) (u : Precolouring S φ P)
    (m : ∀ {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)),
      u.base γ false ⟶ u.base γ true) :
    (∃ v : Colouring S φ P, v.toPrecolouring = u ∧
        ∀ {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)), HEq (v.hom γ) (m γ)) ↔
      IsLeftNatural u m := by
  constructor
  · rintro ⟨v, rfl, hv⟩ p q c β γ γ' hγ a ha w hw
    obtain rfl : w = fun top i => signedIso _ (v.iso β (leg γ top i) (leg γ' top i)
        (hγ ▸ trans_leg β γ top i) a ha) rfl :=
      funext fun top => funext fun i => (isLeftSigned_iff _ (hS a) _ _).1 (hw top i)
    show m γ' ≫ _ = _ ≫ (S.action.F a).map (m γ)
    rw [← eq_of_heq (hv γ), ← eq_of_heq (hv γ')]
    exact v.hom_natural β γ γ' hγ a ha
  · intro h
    exact ⟨⟨u, m, fun β γ γ' hγ a ha => h β γ γ' hγ a ha _ fun top i =>
      (isLeftSigned_iff _ (hS a) _ _).2 rfl⟩, rfl, fun γ => HEq.rfl⟩

/-- **Example.**  A precolouring extends to a colouring, with any morphism along one track of every
coupon, and these morphisms determine it. -/
theorem existsUnique_colouring (u : Precolouring S φ P) {q : Fin P.graph.coupons → P.Point}
    (σ : ∀ c, P.Track (q c) (.inr c)) (m : ∀ c, u.base (σ c) false ⟶ u.base (σ c) true) :
    ∃! v : Colouring S φ P, v.toPrecolouring = u ∧ ∀ c, HEq (v.hom (σ c)) (m c) := by
  obtain ⟨P, rfl⟩ := P.exists_mappedGraph
  have hβ : ∀ {p q : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c))
      (δ : P.Track q (.inr c)), (show P.Detour p q from γ.trans δ.symm).trans δ = γ :=
    fun γ δ => MappedGraph.trans_symm_trans γ δ
  refine existsUnique_of_exists_of_unique ?_ ?_
  · choose p t using fun r => P.exists_track (.inl r)
    let f := u.frameOfTracks fun r => (t r).some
    let b : ∀ c top, _ := fun c top =>
      f.baseIso (MappedGraph.image (σ c)) (σ c) 1 (quot_self φ _) top
    let m' : ∀ c, _ := fun c => S.action.unitIso.inv.app _ ≫ (b c false).inv ≫ m c ≫
      (b c true).hom ≫ S.action.unitIso.hom.app _
    refine ⟨⟨u, fun {_ c} γ => (f.baseIso (MappedGraph.image (σ c)) γ _ rfl false).hom ≫
      (S.action.F _).map (m' c) ≫ (f.baseIso (MappedGraph.image (σ c)) γ _ rfl true).inv,
        fun β γ γ' hγ a ha => ?_⟩, rfl, fun c => heq_of_eq ?_⟩
    · have h : a * quot φ (MappedGraph.image γ) (MappedGraph.image (σ _)) =
          quot φ (MappedGraph.image γ') (MappedGraph.image (σ _)) := by
        rw [← ha, MappedGraph.elem_mul_quot, hγ]
      have hb := f.compIso_baseIso (MappedGraph.image (σ _)) β γ γ' hγ ha rfl rfl h
      refine S.action.comp_hom_eq h (g := f.baseIso (MappedGraph.image (σ _)) γ _ rfl false)
        (g' := f.baseIso (MappedGraph.image (σ _)) γ _ rfl true) (m := m' _) (by simp) ?_
      rw [hb, hb]
      simp
    · have key : ∀ a (ha : quot φ (MappedGraph.image (σ c)) (MappedGraph.image (σ c)) = a),
          (f.baseIso (MappedGraph.image (σ c)) (σ c) a ha false).hom ≫ (S.action.F a).map (m' c) ≫
            (f.baseIso (MappedGraph.image (σ c)) (σ c) a ha true).inv = m c := by
        rintro a ha
        obtain rfl : 1 = a := (quot_self φ _).symm.trans ha
        rw [← Category.assoc, Iso.comp_inv_eq]
        exact (S.action.comp_hom_one (b c false) (b c true) (m c)).symm
      exact key _ rfl
  · rintro ⟨u₁, f₁, h₁⟩ ⟨u₂, f₂, h₂⟩ ⟨e₁ : u₁ = u, h⟩ ⟨e₂ : u₂ = u, h'⟩
    subst e₁ e₂
    obtain rfl : @f₁ = @f₂ := by
      funext p c γ
      have n₁ := h₁ _ (σ c) γ (hβ γ (σ c)) _ rfl
      have n₂ := h₂ _ (σ c) γ (hβ γ (σ c)) _ rfl
      rw [show f₁ (σ c) = f₂ (σ c) from eq_of_heq ((h c).trans (h' c).symm)] at n₁
      exact (cancel_mono _).1 (n₁.trans n₂.symm)
    rfl

/-- **The morphisms of the coupons.**  The colourings with a given precolouring are given by a
morphism for every coupon, from the bottom to the top base. -/
theorem nonempty_colouring_equiv (u : Precolouring S φ P) {q : Fin P.graph.coupons → P.Point}
    (σ : ∀ c, P.Track (q c) (.inr c)) : Nonempty ({v : Colouring S φ P // v.toPrecolouring = u} ≃
      ∀ c, (u.base (σ c) false ⟶ u.base (σ c) true)) := by
  have hu : ∀ v : {v : Colouring S φ P // v.toPrecolouring = u}, ∀ c,
      (v.1.base (σ c) false ⟶ v.1.base (σ c) true) =
        (u.base (σ c) false ⟶ u.base (σ c) true) := fun v c => by rw [v.2]
  refine ⟨.ofBijective (fun v c => cast (hu v c) (v.1.hom (σ c)))
    ((Function.bijective_iff_existsUnique _).2 fun m => ?_)⟩
  obtain ⟨v, ⟨hv, hm⟩, h⟩ := existsUnique_colouring u σ m
  refine ⟨⟨v, hv⟩, funext fun c => eq_of_heq ((cast_heq _ _).trans (hm c)), ?_⟩
  rintro ⟨v', hv'⟩ rfl
  exact Subtype.ext (h v' ⟨hv', fun c => (cast_heq _ _).symm⟩)

/-- **Example.**  The arc of the round loop runs out of the coupon on the bottom and into it on the
top base, so that the object of both bases is its colour. -/
theorem base_loopGraph {p : Path x x} (u : Precolouring S φ (loopGraph p)) {q : (loopGraph p).Point}
    (γ : (loopGraph p).Track q (.inr (0 : Fin 1))) (top : Bool) :
    ∃ γ' : (loopGraph p).Track q (.inl roundLoop.arc), Nonempty (u.base γ top ≅ u.colour γ') := by
  cases top with
  | false => exact ⟨leg γ false (0 : Fin 1), ⟨ρ_ _⟩⟩
  | true => exact ⟨leg γ true (0 : Fin 1), ⟨ρ_ _⟩⟩

section Loop

variable {p : Path x x} (v : Colouring S φ (loopGraph p)) {q q' : (loopGraph p).Point}
  (β : (loopGraph p).Detour q q') (γ : (loopGraph p).Track q' (.inr (0 : Fin 1)))
  (γ' : (loopGraph p).Track q (.inr (0 : Fin 1))) (hγ : β.trans γ = γ') (a : G)
  (ha : elem φ β = a)

/-- The morphism of the coupon of the round loop, as one between the colours of its arc. -/
noncomputable def loopHom :
    v.colour (leg γ false (0 : Fin 1)) ⟶ v.colour (leg γ true (0 : Fin 1)) :=
  (ρ_ _).inv ≫ v.hom γ ≫ (ρ_ _).hom

/-- The isomorphism of the colours of the arc next to a base of the coupon. -/
noncomputable def loopIso (top : Bool)
    (i : Fin ((loopGraph p).graph.legs (0 : Fin 1) top).length) :
    v.colour (leg γ' top i) ≅ (S.action.F a).obj (v.colour (leg γ top i)) :=
  v.iso β (leg γ top i) (leg γ' top i) (hγ ▸ trans_leg β γ top i) a ha

/-- **Example.**  For the round loop the law of a coupon is the naturality square of the
isomorphisms of the colours of its arc. -/
theorem hom_natural_loopGraph :
    loopHom v γ' ≫ (loopIso v β γ γ' hγ a ha true (0 : Fin 1)).hom =
      (loopIso v β γ γ' hγ a ha false (0 : Fin 1)).hom ≫ (S.action.F a).map (loopHom v γ) :=
  conj_naturality (S.action.F a) (ρ_ _) (ρ_ _) (ρ_ _) (ρ_ _) (v.hom_natural β γ γ' hγ a ha)
    (tensorIso_one (S.action.F a) fun _ => loopIso v β γ γ' hγ a ha false (0 : Fin 1))
    (tensorIso_one (S.action.F a) fun _ => loopIso v β γ γ' hγ a ha true (0 : Fin 1))

end Loop

theorem exists_colouring_loopGraph {p : Path x x} {V : C}
    (hV : S.grading.component (φ (FundamentalGroup.Concat.mk p)) V) :
    ∃ (v : Colouring S φ (loopGraph p)) (q : (loopGraph p).Point)
      (γ : (loopGraph p).Track q (.inl roundLoop.arc)), Nonempty (v.colour γ ≅ V) := by
  let q : (loopGraph p).Point := ⟨roundLoop.copy (.inl roundLoop.arc), .inr rfl⟩
  have hr : ∀ r : Fin (loopGraph p).graph.arcs, r = roundLoop.arc := fun r =>
    Subsingleton.elim (α := Fin 1) _ _
  let t : ∀ r, (loopGraph p).Track q (.inl r) := fun r => hr r ▸ .refl _
  obtain ⟨u, hu⟩ := exists_precolouring (S := S) (φ := φ) t (fun _ => V) fun r => by
    obtain rfl := hr r
    exact degree_loopGraph φ p ▸ hV
  choose s σ using fun c => (loopGraph p).exists_track (.inr c)
  obtain ⟨v, ⟨rfl, -⟩, -⟩ := existsUnique_colouring u (fun c => (σ c).some) fun _ => 0
  exact ⟨v, q, t _, hu _⟩

/-- **Example.**  Every homogeneous object is the colour of an arc of a coloured graph in the
3-sphere. -/
theorem exists_colouredXGraph {g : G} {V : C} (hV : S.grading.component g V) :
    ∃ (Q : ColouredXGraph S φ) (r : Fin Q.graph.arcs) (q : Q.Point) (γ : Q.Track q (.inl r)),
      Q.space = FieldTheoryResults.SurgeryHQFT.sphereBare.toCobordism ∧
        Nonempty (Q.colouring.colour γ ≅ V) := by
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, φ (FundamentalGroup.Concat.mk p) = g := by
    obtain ⟨α, rfl⟩ := φ.surjective g
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath α.unop)
    exact ⟨p, congrArg (fun q => φ (.op (FundamentalGroup.fromPath q))) hp⟩
  obtain ⟨v, q, γ, h⟩ := exists_colouring_loopGraph hV
  exact ⟨⟨loopGraph p, v⟩, roundLoop.arc, q, γ, rfl, h⟩

/-- **The coupons are coloured too**: over the round loop there are two coloured `G`-graphs with the
same colours of the arc and the same isomorphisms between them. -/
theorem exists_ne_of_colour_eq :
    ∃ Q Q' : ColouredXGraph (lines (1 : Multiplicative ℤ →* PUnit.{1})) pointEquiv,
      Q ≠ Q' ∧ Q.toXGraph = Q'.toXGraph ∧
      HEq (fun (q : Q.Point) (r : Fin Q.graph.arcs) (γ : Q.Track q (.inl r)) =>
          Q.colouring.colour γ)
        (fun (q : Q'.Point) (r : Fin Q'.graph.arcs) (γ : Q'.Track q (.inl r)) =>
          Q'.colouring.colour γ) ∧
      HEq (fun (p q : Q.Point) (r : Fin Q.graph.arcs) (β : Q.Detour p q)
          (γ : Q.Track q (.inl r)) => Q.colouring.iso β γ _ rfl _ rfl)
        (fun (p q : Q'.Point) (r : Fin Q'.graph.arcs) (β : Q'.Detour p q)
          (γ : Q'.Track q (.inl r)) => Q'.colouring.iso β γ _ rfl _ rfl) := by
  let P : GGraph PUnit.{1} PUnit.unit := loopGraph (.refl _)
  let u : Precolouring (lines (1 : Multiplicative ℤ →* PUnit.{1})) pointEquiv P :=
    { colour := fun _ => ⟨1⟩
      colour_mem := fun _ => rfl
      iso := fun _ _ _ _ _ _ => PointedSkel.scalarIso rfl 1
      iso_refl := fun _ _ _ => by
        ext
        exact PointedSkel.hom_ext (lines_unitIso_inv_val _ _).symm
      iso_trans := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
        ext
        exact PointedSkel.hom_ext (show (1 : ℚ) = 1 * (1 * 1) by norm_num) }
  choose q σ using fun c => P.exists_track (.inr c)
  have h := fun a : ℚ => (existsUnique_colouring u (fun c => (σ c).some) fun c =>
    (PointedSkel.ofScalar (by
      obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl) a)).exists
  obtain ⟨v, hv, h0⟩ := h 0
  obtain ⟨v', hv', h1⟩ := h 1
  refine ⟨⟨P, v⟩, ⟨P, v'⟩, fun e => ?_, rfl, ?_, ?_⟩
  · obtain rfl : v = v' := eq_of_heq (ColouredXGraph.mk.inj e).2
    have := (h0 (0 : Fin 1)).symm.trans (h1 (0 : Fin 1))
    exact zero_ne_one (congrArg Subtype.val (eq_of_heq this))
  · show HEq (fun q r γ => v.toPrecolouring.colour γ) fun q r γ => v'.toPrecolouring.colour γ
    rw [hv, hv']
  · show HEq (fun p q r β γ => v.toPrecolouring.iso β γ _ rfl _ rfl)
      fun p q r β γ => v'.toPrecolouring.iso β γ _ rfl _ rfl
    rw [hv, hv']

/-- **The colouring is part of the graph**: a `G`-graph may belong to different coloured ones. -/
theorem exists_ne_of_toXGraph_eq :
    ∃ Q Q' : ColouredXGraph (lines (1 : Multiplicative ℤ →* PUnit.{1})) pointEquiv,
      Q ≠ Q' ∧ Q.toXGraph = Q'.toXGraph :=
  let ⟨Q, Q', h, h', _⟩ := exists_ne_of_colour_eq
  ⟨Q, Q', h, h'⟩

/-- **Example and non-example.**  The round loop belongs to a coloured `G`-graph exactly when some
object has the degree of the loop around it. -/
theorem exists_toXGraph_eq_loopGraph_iff {p : Path x x} :
    (∃ Q : ColouredXGraph S φ, Q.toXGraph = loopGraph p) ↔
      ∃ V, S.grading.component (φ (FundamentalGroup.Concat.mk p)) V := by
  constructor
  · rintro ⟨⟨_, v⟩, rfl⟩
    exact ⟨_, colour_mem_loopGraph v.toPrecolouring⟩
  · rintro ⟨V, hV⟩
    obtain ⟨v, -⟩ := exists_colouring_loopGraph hV
    exact ⟨⟨_, v⟩, rfl⟩

/-- **Example.**  A `G`-graph is coloured by an object of the right degree for one track of every
arc and, for one track of every coupon, a morphism of the products of the colours. -/
theorem exists_toXGraph_eq {p : Fin P.graph.arcs → P.Point} (t : ∀ r, P.Track (p r) (.inl r))
    (U : Fin P.graph.arcs → C) (hU : ∀ r, S.grading.component (degree φ (t r)) (U r)) :
    ∃ u : Precolouring S φ P, (∀ r, Nonempty (u.colour (t r) ≅ U r)) ∧
      ∀ {q : Fin P.graph.coupons → P.Point} (σ : ∀ c, P.Track (q c) (.inr c))
        (m : ∀ c, u.base (σ c) false ⟶ u.base (σ c) true),
        ∃! Q : ColouredXGraph S φ, ∃ h : Q.toXGraph = P,
          (h ▸ Q.colouring).toPrecolouring = u ∧ ∀ c, HEq ((h ▸ Q.colouring).hom (σ c)) (m c) := by
  obtain ⟨u, hu⟩ := exists_precolouring t U hU
  refine ⟨u, hu, fun σ m => ?_⟩
  obtain ⟨v, hv, hv'⟩ := existsUnique_colouring u σ m
  refine ⟨⟨P, v⟩, ⟨rfl, hv⟩, ?_⟩
  rintro ⟨_, w⟩ ⟨rfl, hw⟩
  exact congrArg (ColouredXGraph.mk _) (hv' w hw)

end Precolouring

end FurtherTheory.GraphHQFT.ColouringSanity
