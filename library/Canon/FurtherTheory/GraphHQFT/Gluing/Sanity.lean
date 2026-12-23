import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.FurtherTheory.GraphHQFT.Gluing.Closed
import Canon.FurtherTheory.GraphHQFT.Gluing.BasedCoupon
import Canon.FurtherTheory.GraphHQFT.Gluing.BasePoints
import Canon.Lemmas.FurtherTheory.GraphHQFT.BeadedComposite
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConsistsOf
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingOfSystem
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingCobordism
import Canon.Lemmas.FurtherTheory.GraphHQFT.GluingCount
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedPlace
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedTorus
import Canon.Lemmas.FurtherTheory.GraphHQFT.PartColours
import Canon.Lemmas.FurtherTheory.GraphHQFT.RisingArcs
import Canon.Lemmas.FurtherTheory.GraphHQFT.ScalarCoupon
import Canon.Lemmas.FurtherTheory.GraphHQFT.StrandUnion
import Canon.Lemmas.FurtherTheory.GraphHQFT.WithoutGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.WoundJunction
import Canon.Lemmas.HQFT.StateSum.Cylinder.Union
import Canon.Lemmas.HQFT.TwoCopies
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Unique
import Canon.Lemmas.Supplements.GraphHQFT.GluedSupport
import Canon.Lemmas.Supplements.GraphHQFT.Identity.CylinderComposites
import Canon.Lemmas.Supplements.GraphHQFT.Union.Assoc
import Canon.Lemmas.Supplements.GraphHQFT.Union.Unit
import Canon.Lemmas.Supplements.GraphHQFT.MovedLines

/-!
# Tests for composites and disjoint unions of coloured `G`-cobordisms

* Every coloured graph is a part of itself.  A part keeps the elements of paths and, up to
  isomorphism, the colours; arcs of different colours are no parts of each other.  A part is
  embedded smoothly, and it keeps the orientation.  A component of its boundary stays on the
  boundary, with its base point, or becomes inner as a whole.  Coloured graphs that form one graph
  are parts of it if it has the colours of the source, which are made from chosen tracks, and such
  colours are determined up to isomorphism.
* The maps of two cobordisms fit together to that of their composite.
* A composite has the arcs and coupons of both cobordisms and a coupon for every marked point of the
  surface between them, in this point; a disjoint union has those of both, and their base points.
  The points of their graphs are those of both graphs and of the inserted coupons.
* Composites of all coloured cobordisms exist, and over a `K(G, 1)` those of the same cobordisms
  represent the same morphism.
* Cylinders are identities: composites with them represent the same morphism.
* Disjoint unions of all coloured cobordisms exist, and those of the same cobordisms represent the
  same morphism.  They are commutative and associative, and the empty cobordism is their unit.
* Without a graph, composites and disjoint unions are those of X-cobordisms.  Graphs that fill
  surfaces have composites and disjoint unions.  A graph in a closed manifold, with its base points,
  is composed of an empty cobordism and itself.
* The cylinder with a coupon between two vertical arcs is composed of two cylinders with one arc.
  Over a point the coupon has the colour that the identifications of the marked surface give, and no
  other one; if the arcs run up it has the inverse.  A coupon that is turned a full turn about its
  middle line does not join them.
* The disjoint union of a cylinder with an arc and the empty manifold, in any order, is this
  cylinder, with the same identification of the surface with its end.
* Over the circle the group moves the colours: a part has the same colours if its tracks first run
  around the circle and the colours are moved by the element of this loop.
-/

namespace FurtherTheory.GraphHQFT.GluingSanity

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open DefectTQFT.SurfaceModel (cylGluing torusX)
open scoped Manifold ContDiff

universe w w' v' v u

section

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N L' M' L'' M'' : ColouredSurface S φ} {P : ColouredCobordism L M}

/-- **Example.**  Every coloured graph is a part of itself, by the identity. -/
theorem nonempty_part_id (P : ColouredXGraph S φ) (h : P.mapClass.Rep) : Nonempty (P.Part P h id) :=
  ⟨.refl P h⟩

variable (S φ) in
/-- **Non-example.**  Two copies of a cylinder are no part of themselves by the map that lays both
on the second copy. -/
theorem isEmpty_part_fold (M : XManifold.{0} X x 2) [Nonempty M.M] (h) :
    IsEmpty ((ColouredXGraph.ofXCobordism S φ M.double.cylinderCobordism).Part
      (.ofXCobordism S φ M.double.cylinderCobordism) h
        (XManifold.cylinderProdMap (M := M.double) (L := M.double)
          (Sum.elim Sum.inr Sum.inr))) := by
  refine ⟨fun F => ?_⟩
  let m : M.M := Classical.arbitrary _
  exact Sum.inl_ne_inr (M.double.injective_slice ⊥ (F.isClosedEmbedding.injective
    (rfl : XManifold.cylinderProdMap _ (M.double.slice ⊥ (Sum.inl m)) =
      XManifold.cylinderProdMap _ (M.double.slice ⊥ (Sum.inr m)))))

variable (S φ) in
/-- **Non-example.**  A cobordism with its orientation reversed is no part of itself. -/
theorem isEmpty_part_reverse (W : XCobordism.{0} X x 2) [Nonempty W.W] (h) :
    IsEmpty ((ColouredXGraph.ofXCobordism S φ W.reverse).Part (.ofXCobordism S φ W) h id) :=
  ⟨fun F => W.orientation.not_isPreserving_reverse _ W.orientation.isPreserving_id
    (Classical.arbitrary W.W) F.isPreserving⟩

/-- **Smoothness.**  A map `(m, t) ↦ (m, ψ t)` of a cylinder makes it a part of itself only if `ψ`
is smooth. -/
theorem contMDiff_of_part {M : XManifold.{0} X x 2} [Nonempty M.M] {h}
    {ψ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
    (F : (ColouredXGraph.ofXCobordism S φ M.cylinderCobordism).Part
      (.ofXCobordism S φ M.cylinderCobordism) h
        (M.cylinderData.toDiffeomorph ∘ Prod.map id ψ ∘ M.cylinderData.toDiffeomorph.symm)) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ ψ := by
  let m : M.M := Classical.arbitrary _
  have h := M.cylinderData.toDiffeomorph.symm.contMDiff.comp
    (F.contMDiff.comp M.cylinderData.toDiffeomorph.contMDiff)
  exact (contMDiff_snd.comp (h.comp
    ((contMDiff_const (c := m)).prodMk contMDiff_id))).congr fun _ => rfl

/-- A part keeps the elements of the paths between its base points. -/
theorem elem_eq_of_part {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
    (F : P.Part Q h j) {p q : P.Point} {p' q' : Q.Point} {δ : Path p.1 q.1} {ε : Path p'.1 q'.1}
    (hε : ∀ s, (ε s : Q.space.W) = j (δ s)) :
    GGraph.elem φ (p := p') (q := q') (.mk ε) = GGraph.elem φ (p := p) (q := q) (.mk δ) :=
  F.isPart.elem_eq hε

/-- The map `j` carries tracks of arcs to tracks with isomorphic colours. -/
def KeepsColours (P Q : ColouredXGraph S φ) (j : P.space.W → Q.space.W) : Prop :=
  ∀ {p : P.Point} {q : Q.Point} {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
    {δ : Path p.1 (P.graph.copy (.inl r))} {ε : Path q.1 (Q.graph.copy (.inl r'))},
    (∀ s, (ε s : Q.space.W) = j (δ s)) →
      Nonempty (Q.colouring.colour (.mk ε) ≅ P.colouring.colour (.mk δ))

/-- The map `j` carries tracks of coupons to tracks with isomorphic morphisms. -/
def KeepsMorphisms (P Q : ColouredXGraph S φ) (j : P.space.W → Q.space.W) : Prop :=
  ∀ {p : P.Point} {q : Q.Point} {c : Fin P.graph.coupons} {c' : Fin Q.graph.coupons}
    {δ : Path p.1 (P.graph.copy (.inr c))} {ε : Path q.1 (Q.graph.copy (.inr c'))},
    (∀ s, (ε s : Q.space.W) = j (δ s)) →
      Nonempty (Arrow.mk (Q.colouring.hom (.mk ε)) ≅ Arrow.mk (P.colouring.hom (.mk δ)))

/-- A part keeps the colours of its arcs, up to isomorphism. -/
theorem keepsColours_of_part {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep}
    {j : P.space.W → Q.space.W} (F : P.Part Q h j) : KeepsColours P Q j := fun hε =>
  F.isPart.nonempty_iso ⟨F.colourIso, F.colourIso_detour, F.colourIso_detour', F.hom_eq⟩ hε

/-- A part keeps the morphisms of its coupons, up to isomorphism. -/
theorem keepsMorphisms_of_part {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep}
    {j : P.space.W → Q.space.W} (F : P.Part Q h j) : KeepsMorphisms P Q j := fun hε =>
  F.isPart.nonempty_arrow_iso ⟨F.colourIso, F.colourIso_detour, F.colourIso_detour', F.hom_eq⟩ hε

section

variable {ι : Type*} {Q : MappedGraph X x} {P : ι → ColouredMappedGraph S φ}
  {j : ∀ i, (P i).space.W → Q.space.W} (F : ∀ i, (P i).toMappedGraph.Embedding Q (j i))

/-- The graph `Q` consists of the images of the graphs `P i`: each of its arcs and coupons is the
image of one of theirs, the components of their boundaries stay on the boundary, with their base
points, or become inner, and the other base points are kept. -/
def IsMadeOf : Prop :=
  (Function.Bijective fun e : Σ i, (P i).graph.Stratum => (F e.1).stratum e.2) ∧
    ∀ i, KeepsBoundary (j i) ∧ MapsTo (j i) (P i).points Q.points

/-- The colouring `u` has the object `T_a u_t` along every track of an arc that differs from the
image of the chosen track `t` by `a`. -/
def IsMovedColouring (t : ∀ i e, (p : (P i).Point) × (P i).Track p e)
    (u : Colouring S φ Q.toGGraph) : Prop :=
  ∀ i r {q : Q.Point} (γ : Q.Track q (.inl ((F i).arc r))) a,
    MappedGraph.DiffersBy φ γ (t i (.inl r)).2 a →
      u.colour γ = (S.action.F a).obj ((P i).colouring.colour (t i (.inl r)).2)

/-- **The colours of the source.**  Let the `G`-graph `Q` consist of the images of coloured
`G`-graphs `P i`, and let tracks `t` of their strata be chosen.  Then `Q` has the colouring that is
made from these tracks, and the graphs `P i` are parts of it. -/
theorem exists_part_of_tracks (hF : IsMadeOf F)
    (t : ∀ i e, (p : (P i).Point) × (P i).Track p e) : ∃ u, IsMovedColouring F t u ∧
      ∀ i, Nonempty ((P i).toColouredXGraph.Part ⟨Q.toGGraph, u⟩ Q.rep (j i)) :=
  let ⟨u, hu, hE⟩ := Q.exists_colouring_of_tracks P j F hF.1 fun i e => (t i e).2
  ⟨u, hu, fun i => ⟨(hE i).choose.part (hF.2 i).1 (hF.2 i).2⟩⟩

end

/-- **Parts determine the colours.**  Two coloured graphs that are the disjoint unions of the same
parts are isomorphic, with their colours. -/
theorem nonempty_iso_of_parts {ι : Type*} {P : ι → ColouredXGraph S φ} {Q Q' : ColouredXGraph S φ}
    {h : Q.mapClass.Rep} {h' : Q'.mapClass.Rep} {j : ∀ i, (P i).space.W → Q.space.W}
    {j' : ∀ i, (P i).space.W → Q'.space.W} {F : ∀ i, (P i).Part Q h (j i)}
    {F' : ∀ i, (P i).Part Q' h' (j' i)} (K : Supplements.GraphHQFT.IsUnion F)
    (K' : Supplements.GraphHQFT.IsUnion F') : Nonempty (Q.Iso Q') :=
  ⟨(K.exists_iso K').choose⟩

variable (S φ) in
/-- **Values.**  Without a graph a manifold is a part of itself with another map to `X` if and only
if the maps are homotopic relative to the base points. -/
theorem exists_part_ofXCobordism_iff (W : XCobordism.{0} X x 2) (u : C(W.W, X)) (h₀) (h₁) :
    (∃ h, Nonempty ((ColouredXGraph.ofXCobordism S φ W).Part
      (.ofXCobordism S φ ⟨W.toCobordism, u, h₀, h₁⟩) h id)) ↔
        u.HomotopicRel W.charMap (boundaryPoints W.toCobordism) := by
  constructor
  · rintro ⟨h, ⟨F⟩⟩
    have e : F.map.1 = h.1 :=
      Subtype.ext (ContinuousMap.ext fun w => (F.isPart.2.2.2 w w rfl).symm)
    let i : C(W.W, ↥(RibbonGraph.empty W.toCobordism).supportᶜ) :=
      ⟨fun w => ⟨w, by simp [RibbonGraph.support_empty]⟩, by fun_prop⟩
    exact (Quotient.exact (h.2.symm.trans ((congrArg _ e.symm).trans F.map.2))).map fun H =>
      ⟨H.toHomotopy.compContinuousMap i, fun t p hp => H.eq_fst t (.inl hp)⟩
  · intro hu
    exact ⟨⟨_, rfl⟩, ⟨{ isClosedEmbedding := .id
                        contMDiff := contMDiff_id
                        isPreserving := W.orientation.isPreserving_id
                        keepsBoundary := .of_mapsTo (mapsTo_id _) fun _ => .rfl
                        mapsTo_points := mapsTo_id _
                        map := ColouredCobordism.repOfXCobordism S φ u hu
                        arc := fun r => r.elim0
                        coupon := fun c => c.elim0
                        isPart := ⟨fun c => c.elim0, fun c => c.elim0, fun r => r.elim0,
                          fun w w' hw => congrArg u hw⟩
                        colourIso := fun {_ r'} => r'.elim0
                        colourIso_detour := fun {_ _ r'} => r'.elim0
                        colourIso_detour' := fun {_ r'} => r'.elim0
                        hom_eq := fun {_ _ c} => c.elim0 }⟩⟩

variable (S φ) in
/-- **Base points.**  The cylinder over a surface is a part, by the identity, of the cylinder over
the same surface with the base points `B` if and only if these are its own. -/
theorem exists_part_rebase_iff (M : XManifold.{0} X x 2) (B : Set M.M) (hB) (hx) :
    (∃ h, Nonempty ((ColouredXGraph.ofXCobordism S φ M.cylinderCobordism).Part
      (.ofXCobordism S φ (rebase M B hB hx).cylinderCobordism) h id)) ↔ B = M.basepoints := by
  refine ⟨fun ⟨h, ⟨F⟩⟩ => ?_, ?_⟩
  · ext m
    exact (incl₀_mem_boundaryPoints_iff
      (W := (rebase M B hB hx).cylinderCobordism.toCobordism)).symm |>.trans <|
        (F.keepsBoundary (M.slice ⊥ m)
          (M.cylinderCobordism.range_union.le (.inl ⟨m, rfl⟩))).2.trans incl₀_mem_boundaryPoints_iff
  · rintro rfl
    exact ⟨_, nonempty_part_id _ ⟨_, rfl⟩⟩

/-- The map `(m, t) ↦ (m, ψ (m, t))` of the cylinder over `M`. -/
noncomputable def vertical (M : XManifold.{0} X x 2) (ψ : M.M × unitInterval → unitInterval) :
    M.cylinderCobordism.W → M.cylinderCobordism.W :=
  M.cylinderData.toDiffeomorph ∘ (fun p => (p.1, ψ p)) ∘ M.cylinderData.toDiffeomorph.symm

/-- **The boundary stays or becomes inner.**  Let the cylinder over a connected surface be a part of
the cylinder over the same surface with the base points `B`, by a map `(m, t) ↦ (m, ψ (m, t))`.  If
one point of the bottom stays there, then the whole bottom does, and its base points are `B`. -/
theorem eq_bot_of_part_rebase {M : XManifold.{0} X x 2} [PreconnectedSpace M.M] {B : Set M.M} {hB}
    {hx} {h} {ψ : M.M × unitInterval → unitInterval}
    (F : (ColouredXGraph.ofXCobordism S φ M.cylinderCobordism).Part
      (.ofXCobordism S φ (rebase M B hB hx).cylinderCobordism) h (vertical M ψ))
    {m : M.M} (hm : ψ (m, ⊥) = ⊥) : (∀ m, ψ (m, ⊥) = ⊥) ∧ B = M.basepoints := by
  have hs : ∀ n, M.slice ⊥ n ∈ (𝓡∂ (2 + 1)).boundary M.cylinderCobordism.W := fun n =>
    M.cylinderCobordism.range_union.le (.inl ⟨n, rfl⟩)
  have hF := fun n => (F.keepsBoundary (M.slice ⊥ m)
    (mem_of_eq_of_mem (congrArg (fun t => M.slice t m) hm) (hs m))).1
      ((isPreconnected_range (M.continuous_slice ⊥)).subset_connectedComponentIn ⟨m, rfl⟩
        (range_subset_iff.2 hs) ⟨n, rfl⟩)
  have h : ∀ n, ψ (n, ⊥) ∈ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)) := fun n =>
    ((rebase M B hB hx).cylinderCobordism.range_union.ge (hF n)).imp
      (fun ⟨_, e⟩ => (congrArg (fun w => (M.cylinderData.toDiffeomorph.symm w).2) e).symm)
      fun ⟨_, e⟩ => (congrArg (fun w => (M.cylinderData.toDiffeomorph.symm w).2) e).symm
  have hc : Continuous fun n => ψ (n, ⊥) :=
    (continuous_snd.comp ((M.cylinderData.toDiffeomorph.symm.continuous.comp
      (F.isClosedEmbedding.continuous.comp M.cylinderData.toDiffeomorph.continuous)).comp
        (continuous_id.prodMk (continuous_const (y := ⊥))))).congr fun _ => rfl
  have h' : ∀ n, ψ (n, ⊥) = ⊥ := fun n => (isPreconnected_univ.constant_of_mapsTo
    (toFinite _).isDiscrete hc.continuousOn (fun n _ => h n) (mem_univ n) (mem_univ m)).trans hm
  refine ⟨h', ext fun n => ?_⟩
  refine ((incl₀_mem_boundaryPoints_iff
    (W := (rebase M B hB hx).cylinderCobordism.toCobordism)).symm.trans ?_).trans
      ((F.keepsBoundary _ (hF n)).2.trans incl₀_mem_boundaryPoints_iff)
  exact iff_of_eq (congrArg (fun t => M.slice t n ∈ boundaryPoints
    (rebase M B hB hx).cylinderCobordism.toCobordism) (h' n)).symm

/-- **Base points of closed components.**  The sphere with a coupon and the base point `p` is a
part, by the identity, of the one with the base point `q` if and only if the points are equal. -/
theorem exists_part_basedCoupon_iff (p q : ↥sphereCoupon.supportᶜ) :
    (∃ h, Nonempty ((basedCoupon S φ p).Part (basedCoupon S φ q) h id)) ↔ p = q := by
  refine ⟨fun ⟨h, ⟨F⟩⟩ => Subtype.ext ?_, ?_⟩
  · exact F.mapsTo_points (show p.1 ∈ (basedCoupon S φ p).points from rfl)
  · rintro rfl
    exact ⟨_, nonempty_part_id _ ⟨_, rfl⟩⟩

/-- **Values.**  A coupon without arcs in the sphere, coloured by a scalar, is a part of the one
with another scalar only if the scalars are equal. -/
theorem nonempty_part_scalarCoupon_iff (hC : 𝟙 (𝟙_ C) ≠ 0) (c d : k)
    (h : (scalarCoupon S φ d).mapClass.Rep) :
    Nonempty ((scalarCoupon S φ c).Part (scalarCoupon S φ d) h id) ↔ c = d := by
  refine ⟨fun ⟨F⟩ => ?_, by rintro rfl; exact ⟨.refl _ h⟩⟩
  obtain ⟨q, ⟨γ'⟩⟩ := (scalarCoupon S φ d).exists_track (.inr (F.coupon (0 : Fin 1)))
  obtain ⟨p, ⟨γ⟩⟩ := (scalarCoupon S φ c).exists_track (.inr (0 : Fin 1))
  have h := F.hom_eq γ' γ _ ⟨(F.isPart.2.2.2 _ _ (congrArg (fun i : Fin 1 =>
    ((scalarCoupon S φ d).graph.copy (.inr i) : (scalarCoupon S φ d).space.W))
      (Subsingleton.elim _ _))).symm, rfl⟩
  extract_lets E at h
  let e : 𝟙_ C ≅ (S.action.F _).obj (𝟙_ C) := E true
  have h : (d • 𝟙 (𝟙_ C)) ≫ e.hom = e.hom ≫ (S.action.F _).map (c • 𝟙 (𝟙_ C)) := h
  rw [← smul_id_comp_action, cancel_mono, ← sub_eq_zero, ← sub_smul] at h
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right hC)).symm

/-- A composite has the arcs of both cobordisms. -/
theorem composite_arcs {R : ColouredCobordism M N} {Q : ColouredCobordism L N}
    (F : P.Composite R Q) : Q.graph.arcs = P.graph.arcs + R.graph.arcs :=
  F.arcs_eq

/-- A composite has the coupons of both cobordisms and one more for every marked point of the
surface between them. -/
theorem composite_coupons {R : ColouredCobordism M N} {Q : ColouredCobordism L N}
    (F : P.Composite R Q) :
    Q.graph.coupons = M.marks.ncard + (P.graph.coupons + R.graph.coupons) :=
  F.coupons_eq

/-- The coupon inserted at a marked point lies there: its middle is this point. -/
theorem junction_mid {R : ColouredCobordism M N} {Q : ColouredCobordism L N}
    (F : P.Composite R Q) (a : M.marks) :
    Q.graph.coupon (F.junction a).coupon (1 / 2, 1 / 2, 0) = F.j₀ (P.target.toFun a) :=
  F.coupon_mid a

/-- The points of the inserted coupons. -/
def inserted {R : ColouredCobordism M N} {Q : ColouredCobordism L N} (F : P.Composite R Q) :
    Set Q.space.W :=
  ⋃ a, Q.graph.coupon (F.junction a).coupon '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})

/-- **The points of a composite** are those of both graphs and of the inserted coupons: these cover
what is cut off from the arcs. -/
theorem support_composite {R : ColouredCobordism M N} {Q : ColouredCobordism L N}
    (F : P.Composite R Q) :
    Q.graph.support = F.j₀ '' P.graph.support ∪ F.j₁ '' R.graph.support ∪ inserted F :=
  Supplements.GraphHQFT.support_composite F

/-- **Composites exist** of all coloured cobordisms that fit together. -/
theorem exists_composition (P : ColouredCobordism L M) (R : ColouredCobordism M N) :
    ∃ Q, Nonempty (P.Composite R Q) :=
  let ⟨Q, F, _⟩ := Supplements.GraphHQFT.exists_colouredComposite P R
  ⟨Q, ⟨F⟩⟩

/-- **Composites are unique**: over a `K(G, 1)` any two composites represent the same morphism,
whatever base points of the surface between both parts they take up and whatever small coupons they
have there. -/
theorem sameMorphism_of_composites {n : ℕ} [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (hX : IsEilenbergMacLaneOneB G X)
    {R : ColouredCobordism M N} {Q Q' : ColouredCobordism L N} (F : P.Composite R Q)
    (F' : P.Composite R Q') : Q.SameMorphism Q' :=
  Supplements.GraphHQFT.colouredComposite_unique hX
    (Supplements.GraphHQFT.hasPushes (n := n) hX) F F'

/-- **Cylinders are identities**: a composite with a cylinder over the incoming surface represents
the same morphism. -/
theorem exists_cylinder_composite (P : ColouredCobordism L M) :
    ∃ (P' : ColouredCobordism L M) (W : ColouredCobordism L L) (Q : ColouredCobordism L M),
      P.SameMorphism P' ∧ Nonempty W.Cylinder ∧ Nonempty (W.Composite P' Q) ∧ P'.SameMorphism Q :=
  P.exists_cylinder_composite

/-- A composite with a cylinder over the outgoing surface represents the same morphism. -/
theorem exists_composite_cylinder (P : ColouredCobordism L M) :
    ∃ (P' : ColouredCobordism L M) (W : ColouredCobordism M M) (Q : ColouredCobordism L M),
      P.SameMorphism P' ∧ Nonempty W.Cylinder ∧ Nonempty (P'.Composite W Q) ∧ P'.SameMorphism Q :=
  P.exists_composite_cylinder

/-- The coloured graph `Q` is glued from `P` and `R`, but none of its coupons joins them. -/
def HasNoJunction (P : ColouredCobordism L M) (R : ColouredCobordism M N) {Q : ColouredXGraph S φ}
    (h : Q.mapClass.Rep) (g : XCobordism.Gluing P.bare R.bare Q.bare
      ⟨P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph,
        ColouredCobordism.isPreserving_seam P R, ColouredCobordism.image_basepoints_seam P R,
        fun _ => rfl⟩) : Prop :=
  Nonempty (P.Part Q h g.j₀) ∧ Nonempty (R.Part Q h g.j₁) ∧
    ∀ (F₀ : P.Part Q h g.j₀) (F₁ : R.Part Q h g.j₁) a, IsEmpty (P.Junction R g F₀ F₁ a)

/-- The map `f` off both graphs restricts to the maps of both cobordisms and to the map of the
composite. -/
def IsGlued {R : ColouredCobordism M N} {Q : ColouredCobordism L N} (F : P.Composite R Q)
    (f : C(↥(F.j₀ '' P.graph.support ∪ F.j₁ '' R.graph.support)ᶜ, X)) : Prop :=
  (∀ w h h', f ⟨F.j₀ w, h⟩ = F.part₀.map.1.1 ⟨w, h'⟩) ∧
    (∀ w h h', f ⟨F.j₁ w, h⟩ = F.part₁.map.1.1 ⟨w, h'⟩) ∧
      ∀ w h h', f ⟨w, h⟩ = F.gluedMap.1.1 ⟨w, h'⟩

/-- The maps of both cobordisms fit together to one map off both graphs, and the map of the
composite is its restriction. -/
theorem exists_glued_map {R : ColouredCobordism M N} {Q : ColouredCobordism L N}
    (F : P.Composite R Q) : ∃ f, IsGlued F f := by
  let U := (F.j₀ '' P.graph.support ∪ F.j₁ '' R.graph.support)ᶜ
  have h₀ : ∀ w, F.j₀ w ∈ U → w ∈ P.graph.supportᶜ := fun w h hw => h (.inl ⟨w, hw, rfl⟩)
  have h₁ : ∀ w, F.j₁ w ∈ U → w ∈ R.graph.supportᶜ := fun w h hw => h (.inr ⟨w, hw, rfl⟩)
  let p : C(F.j₀ ⁻¹' U ⊕ F.j₁ ⁻¹' U, U) := ⟨Sum.elim (U.restrictPreimage _) (U.restrictPreimage _),
    F.isClosedEmbedding₀.continuous.restrictPreimage.sumElim
      F.isClosedEmbedding₁.continuous.restrictPreimage⟩
  have hp : IsQuotientMap p := ((F.isClosedEmbedding₀.isClosedMap.restrictPreimage U).sumElim
    (F.isClosedEmbedding₁.isClosedMap.restrictPreimage U)).isQuotientMap p.continuous
      fun ⟨y, hy⟩ => by
        obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := F.range_union.ge (mem_univ y)
        exacts [⟨.inl ⟨w, hy⟩, rfl⟩, ⟨.inr ⟨w, hy⟩, rfl⟩]
  let g : C(F.j₀ ⁻¹' U ⊕ F.j₁ ⁻¹' U, X) :=
    ⟨Sum.elim (fun w => F.part₀.map.1.1 ⟨w.1, h₀ w.1 w.2⟩)
      fun w => F.part₁.map.1.1 ⟨w.1, h₁ w.1 w.2⟩, by fun_prop⟩
  have hg : Function.FactorsThrough g p := by
    rintro (a | a) (b | b) e
    · exact congrArg F.part₀.map.1.1
        (Subtype.ext (F.isClosedEmbedding₀.injective (congrArg Subtype.val e)))
    · exact F.map_eq _ _ (congrArg Subtype.val e)
    · exact (F.map_eq ⟨b.1, h₀ b.1 b.2⟩ ⟨a.1, h₁ a.1 a.2⟩ (congrArg Subtype.val e).symm).symm
    · exact congrArg F.part₁.map.1.1
        (Subtype.ext (F.isClosedEmbedding₁.injective (congrArg Subtype.val e)))
  have hf : ∀ a, hp.lift g hg (p a) = g a := fun a => congr($(hp.lift_comp g hg) a)
  refine ⟨hp.lift g hg, fun w h _ => hf (.inl ⟨w, h⟩), fun w h _ => hf (.inr ⟨w, h⟩),
    fun w h h' => ?_⟩
  obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := F.range_union.ge (mem_univ w)
  · exact (hf (.inl ⟨w, h⟩)).trans (F.part₀.isPart.2.2.2 ⟨w, h₀ w h⟩ ⟨_, h'⟩ rfl).symm
  · exact (hf (.inr ⟨w, h⟩)).trans (F.part₁.isPart.2.2.2 ⟨w, h₁ w h⟩ ⟨_, h'⟩ rfl).symm

/-- A disjoint union has the arcs of both cobordisms. -/
theorem disjointUnion_arcs {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''}
    {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''}
    (D : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :
    Q.graph.arcs = P.graph.arcs + P'.graph.arcs :=
  D.arcs_eq

/-- A disjoint union has the coupons of both cobordisms. -/
theorem disjointUnion_coupons {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''}
    {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''}
    (D : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :
    Q.graph.coupons = P.graph.coupons + P'.graph.coupons :=
  D.coupons_eq

/-- **The points of a disjoint union** are those of both graphs. -/
theorem support_disjointUnion {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''}
    {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''}
    (D : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :
    Q.graph.support = D.i '' P.graph.support ∪ D.j '' P'.graph.support :=
  Supplements.GraphHQFT.support_disjointUnion D

/-- The base points of a disjoint union in the images of both cobordisms are those of these. -/
theorem disjointUnion_points {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''}
    {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''}
    (D : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :
    D.i ⁻¹' Q.points = P.points ∧ D.j ⁻¹' Q.points = P'.points := by
  have h := disjoint_left.1 D.isCompl_range.disjoint
  refine ⟨ext fun w => ⟨fun hw => ?_, fun hw => D.points_eq.ge (.inl ⟨w, hw, rfl⟩)⟩,
    ext fun w => ⟨fun hw => ?_, fun hw => D.points_eq.ge (.inr ⟨w, hw, rfl⟩)⟩⟩
  · obtain ⟨v, hv, e⟩ | ⟨v, -, e⟩ := D.points_eq.le hw
    exacts [D.injective_i e ▸ hv, (h ⟨w, rfl⟩ ⟨v, e⟩).elim]
  · obtain ⟨v, -, e⟩ | ⟨v, hv, e⟩ := D.points_eq.le hw
    exacts [(h ⟨v, e⟩ ⟨w, rfl⟩).elim, D.injective_j e ▸ hv]

variable (S φ) in
/-- **Comparison.**  A gluing of X-cobordisms is a composite of coloured cobordisms without
graph. -/
theorem nonempty_composite {W₀ W₁ W : XCobordism.{0} X x 2} {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}
    (g : XCobordism.Gluing W₀ W₁ W f) : Nonempty (ColouredCobordism.Composite
      (.ofXCobordism S φ W₀ (.refl _) (.refl _)) (.ofXCobordism S φ W₁ f (.refl _))
      (.ofXCobordism S φ W g.base₀ g.base₁)) :=
  ⟨ColouredCobordism.compositeOfXCobordism S φ g _ _ _ _ (fun _ => rfl) _ _ (fun _ => rfl)
    fun _ => rfl⟩

variable (S φ) in
/-- **Comparison.**  A disjoint union of X-cobordisms is one of coloured cobordisms without
graph. -/
theorem nonempty_disjointUnion {W W' V : XCobordism.{0} X x 2} (E : W.DisjointUnion W' V) :
    Nonempty (ColouredCobordism.DisjointUnion (.ofXManifold E.base₀) (.ofXManifold E.base₁)
      (.ofXCobordism S φ W (.refl _) (.refl _)) (.ofXCobordism S φ W' (.refl _) (.refl _))
      (.ofXCobordism S φ V (.refl _) (.refl _))) :=
  ⟨ColouredCobordism.disjointUnionOfXCobordism S φ E _ _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun _ => rfl⟩

variable (S φ) in
/-- **Non-example.**  Two cylinders over two copies of a surface are not composed to the cylinder
whose incoming end is identified with the copies exchanged. -/
theorem isEmpty_composite_exchange (M : XManifold.{0} X x 2) [Nonempty M.M] :
    IsEmpty (ColouredCobordism.Composite
      (.ofXCobordism S φ M.double.cylinderCobordism (.refl _) (.refl _))
      (.ofXCobordism S φ M.double.cylinderCobordism (.refl _) (.refl _))
      (.ofXCobordism S φ M.double.cylinderCobordism M.exchange (.refl _))) := by
  refine ⟨fun F => ?_⟩
  let m : M.M := Classical.arbitrary _
  have key (f : Icc (0 : ℝ) 1 × (M.M ⊕ M.M) → Icc (0 : ℝ) 1 × (M.M ⊕ M.M)) (hf : Continuous f) :
      (f (⊥, .inl m)).2.isLeft = (f (⊤, .inl m)).2.isLeft :=
    PreconnectedSpace.constant inferInstance (f := fun t => (f (t, .inl m)).2.isLeft)
      (continuous_isLeft.comp (by fun_prop))
  have h₀ := (congrArg (·.2.isLeft) (F.source_eq.1 (.inl m))).trans
    (key F.j₀ F.isClosedEmbedding₀.continuous)
  have h₁ := (key F.j₁ F.isClosedEmbedding₁.continuous).trans
    (congrArg (·.2.isLeft) (F.target_eq.1 (.inl m))).symm
  have h : false = true := h₀.trans ((congrArg (·.2.isLeft) (F.glue (.inl m))).trans h₁)
  exact Bool.noConfusion h

variable (S φ) in
/-- **Non-example.**  The cylinder over two copies of a surface and the empty manifold, in any
order, do not make up the cylinder whose outgoing end is identified with the copies exchanged. -/
theorem isEmpty_union_exchange (M : XManifold.{0} X x 2) [Nonempty M.M] :
    let D := ColouredSurface.DisjointUnion.ofIsEmpty (.ofXManifold S φ M.double) (.empty S φ)
    let P := ColouredCobordism.ofXCobordism S φ M.double.cylinderCobordism (.refl _) (.refl _)
    let Q := ColouredCobordism.ofXCobordism S φ M.double.cylinderCobordism (.refl _) M.exchange
    IsEmpty (ColouredCobordism.DisjointUnion D D P (emptyColoured S φ) Q) ∧
      IsEmpty (ColouredCobordism.DisjointUnion D.symm D.symm (emptyColoured S φ) P Q) :=
  let m : M.M := Classical.arbitrary _
  ⟨⟨fun F => M.not_exchange F.isLocalDiffeomorph_i.contMDiff.continuous m
    (F.source_i.1 (.inl m)).symm (F.target_i.1 (.inl m)).symm⟩,
    ⟨fun F => M.not_exchange F.isLocalDiffeomorph_j.contMDiff.continuous m
      (F.source_j.1 (.inl m)).symm (F.target_j.1 (.inl m)).symm⟩⟩

/-- **Composites exist**: a graph that fills a surface, as a coloured cobordism from an empty
surface, can be composed with every cobordism without graph. -/
theorem exists_composite {L : XManifold.{0} X x 2} {W : XCobordism.{0} X x 2} (hL : IsEmpty L.M)
    (P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ W.xBase₀))
    (hP : P.graph.IsUpright) :
    ∃ Q, Nonempty (P.Composite (.ofXCobordism S φ W (.refl _) (.refl _)) Q) :=
  let ⟨Q, _, h⟩ := ColouredCobordism.exists_composite hL P hP
  ⟨Q, h⟩

/-- **Disjoint unions exist** of graphs that fill surfaces. -/
theorem exists_disjointUnion {L L' K N N' M : XManifold.{0} X x 2} (hL : IsEmpty L.M)
    (hL' : IsEmpty L'.M) (U₀ : ColouredSurface.DisjointUnion _ _ _) (U : N.DisjointUnion N' M)
    (P : ColouredCobordism (.ofXManifold S φ L) (.ofXManifold S φ N)) (hP : P.graph.IsUpright)
    (P' : ColouredCobordism (.ofXManifold S φ L') (.ofXManifold S φ N'))
    (hP' : P'.graph.IsUpright) :
    ∃ Q : ColouredCobordism (.ofXManifold S φ K) (.ofXManifold S φ M),
      Nonempty (ColouredCobordism.DisjointUnion U₀ (.ofXManifold U) P P' Q) :=
  have hK : IsEmpty K.M := ⟨fun m => (U₀.isCompl_range.sup_eq_top.ge (mem_univ m)).elim
    (fun ⟨l, _⟩ => hL.elim l) fun ⟨l, _⟩ => hL'.elim l⟩
  let ⟨Q, _, h⟩ := ColouredCobordism.exists_disjointUnion hL hL' hK U₀ U P hP P' hP'
  ⟨Q, h⟩

/-- **Example.**  A coloured graph in a closed manifold is its disjoint union with an empty one. -/
theorem exists_disjointUnion_empty (P : ColouredXGraph S φ)
    (hP : (𝓡∂ (2 + 1)).boundary P.space.W = ∅) :
    ∃ (E : ColouredCobordism (.empty S φ) (.empty S φ))
      (D₀ D₁ : ColouredSurface.DisjointUnion _ _ _), IsEmpty E.space.W ∧
        Nonempty (ColouredCobordism.DisjointUnion D₀ D₁ E (P.toCobordism hP)
          (P.toCobordism hP)) := by
  let E : ColouredXGraph S φ := .ofXCobordism S φ (Model.emptyX X x 2).cylinderCobordism
  have hE : IsEmpty E.space.W := inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × PEmpty))
  exact ⟨E.toCobordism (eq_empty_of_isEmpty _), .ofIsEmpty _ _, .ofIsEmpty _ _, hE,
    ⟨ColouredCobordism.unionOfIsEmpty (hE := hE) _ _ _ P _ _ _ _⟩⟩

/-- A disjoint union is one in the other order too. -/
theorem nonempty_disjointUnion_symm {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''}
    {P : ColouredCobordism L M} {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''}
    (D : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :
    Nonempty (ColouredCobordism.DisjointUnion D₀.symm D₁.symm P' P Q) :=
  ⟨{ toManifoldUnion := D.toManifoldUnion.symm
     unionMap := D.unionMap
     part₀ := D.part₁
     part₁ := D.part₀
     bijective_arc := by
      convert D.bijective_arc.comp (Equiv.sumComm _ _).bijective using 1
      ext (r | r) <;> rfl
     bijective_coupon := by
      convert D.bijective_coupon.comp (Equiv.sumComm _ _).bijective using 1
      ext (r | r) <;> rfl
     points_eq := D.points_eq.trans (union_comm _ _)
     source_i := D.source_j
     source_j := D.source_i
     target_i := D.target_j
     target_j := D.target_i }⟩

/-- **Disjoint unions exist** of all coloured cobordisms, along any disjoint unions of their
surfaces. -/
theorem exists_union (D₀ : L.DisjointUnion L' L'') (D₁ : M.DisjointUnion M' M'')
    (P : ColouredCobordism L M) (P' : ColouredCobordism L' M') :
    ∃ Q, Nonempty (ColouredCobordism.DisjointUnion D₀ D₁ P P' Q) :=
  Supplements.GraphHQFT.exists_disjointUnion D₀ D₁ P P'

/-- **Disjoint unions are unique**: those of the same cobordisms represent the same morphism. -/
theorem sameMorphism_of_unions {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''}
    {P' : ColouredCobordism L' M'} {Q Q' : ColouredCobordism L'' M''}
    (D : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q)
    (D' : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q') : Q.SameMorphism Q' :=
  Supplements.GraphHQFT.sameMorphism_of_disjointUnions D D'

/-- The three coloured surfaces are included in the same way in `(L ⊔ L') ⊔ L''` and in
`L ⊔ (L' ⊔ L'')`. -/
def IncludesAlike {A B K : ColouredSurface S φ} (D₁ : L.DisjointUnion L' A)
    (D₂ : A.DisjointUnion L'' K) (D₁' : L'.DisjointUnion L'' B) (D₂' : L.DisjointUnion B K) :
    Prop :=
  ∃ hi hj hk, D₁.i.trans D₂.i hi = D₂'.i ∧ D₁.j.trans D₂.i hj = D₁'.i.trans D₂'.j rfl ∧
    D₂.j = D₁'.j.trans D₂'.j hk

/-- **Disjoint unions are associative**: `(P ⊔ P') ⊔ P''` and `P ⊔ (P' ⊔ P'')` represent the same
morphism, if the three incoming surfaces are included in the same way in both, and so are the
outgoing ones. -/
theorem sameMorphism_union_assoc {A A' B B' K K' : ColouredSurface S φ}
    {D₁ : L.DisjointUnion L' A} {D₂ : A.DisjointUnion L'' K} {D₁' : L'.DisjointUnion L'' B}
    {D₂' : L.DisjointUnion B K} {E₁ : M.DisjointUnion M' A'} {E₂ : A'.DisjointUnion M'' K'}
    {E₁' : M'.DisjointUnion M'' B'} {E₂' : M.DisjointUnion B' K'} {P' : ColouredCobordism L' M'}
    {P'' : ColouredCobordism L'' M''} {Q : ColouredCobordism A A'} {R : ColouredCobordism B B'}
    {T T' : ColouredCobordism K K'} (hD : IncludesAlike D₁ D₂ D₁' D₂')
    (hE : IncludesAlike E₁ E₂ E₁' E₂') (F₁ : ColouredCobordism.DisjointUnion D₁ E₁ P P' Q)
    (F₂ : ColouredCobordism.DisjointUnion D₂ E₂ Q P'' T)
    (F₁' : ColouredCobordism.DisjointUnion D₁' E₁' P' P'' R)
    (F₂' : ColouredCobordism.DisjointUnion D₂' E₂' P R T') : T.SameMorphism T' :=
  let ⟨hi, hj, hk, h₁, h₂, h₃⟩ := hD
  let ⟨ki, kj, kk, k₁, k₂, k₃⟩ := hE
  Supplements.GraphHQFT.sameMorphism_assoc ⟨hi, hj, hk, h₁, h₂, h₃⟩ ⟨ki, kj, kk, k₁, k₂, k₃⟩
    F₁ F₂ F₁' F₂'

/-- **The empty cobordism is a unit**: every coloured cobordism is its disjoint union with it. -/
theorem nonempty_union_empty {D₀ : L.DisjointUnion L' L} {D₁ : M.DisjointUnion M' M} (hL hM)
    (h₀ : D₀.i = .refl L hL) (h₁ : D₁.i = .refl M hM) (P : ColouredCobordism L M)
    (E : ColouredCobordism L' M') (hE : IsEmpty E.space.W) :
    Nonempty (ColouredCobordism.DisjointUnion D₀ D₁ P E P) :=
  Supplements.GraphHQFT.nonempty_union_empty hL h₀ hM h₁ P E hE

/-- **Example.**  A coloured graph in a closed manifold, with the base points of its components, is
composed of an empty cobordism and itself. -/
theorem exists_composite_empty (P : ColouredXGraph S φ)
    (hP : (𝓡∂ (2 + 1)).boundary P.space.W = ∅) :
    ∃ E : ColouredCobordism (.empty S φ) (.empty S φ), IsEmpty E.space.W ∧
      Nonempty (E.Composite (P.toCobordism hP) (P.toCobordism hP)) := by
  let E' : ColouredXGraph S φ := .ofXCobordism S φ (Model.emptyX X x 2).cylinderCobordism
  have hE : IsEmpty E'.space.W := inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × PEmpty))
  let E := E'.toCobordism (eq_empty_of_isEmpty _)
  let Q := P.toCobordism hP
  have hE₀ : IsEmpty E.space.W := hE
  have hE₁ : IsEmpty E.bare.W := hE
  have h₀ : IsEmpty E.bare.base₀.M := ⟨fun m => hE₁.elim (E.bare.incl₀ m)⟩
  have h₁ : IsEmpty E.bare.base₁.M := ⟨fun m => hE₁.elim (E.bare.incl₁ m)⟩
  have h₀' : IsEmpty E.bare.xBase₀.M := h₀
  have h₁' : IsEmpty E.bare.xBase₁.M := h₁
  have q₀ : IsEmpty Q.bare.xBase₀.M := isEmpty_endSurface hP false
  let h : P.mapClass.Rep := ⟨(Quotient.exists_rep P.mapClass).choose,
    (Quotient.exists_rep P.mapClass).choose_spec⟩
  refine ⟨E, hE, ⟨{
    j₀ := isEmptyElim
    j₁ := id
    isClosedEmbedding₀ :=
      ⟨.of_subsingleton _, range_eq_empty (isEmptyElim : E.bare.W → _) ▸ isClosed_empty⟩
    isClosedEmbedding₁ := .id
    contMDiff₀ := fun w => isEmptyElim w
    contMDiff₁ := contMDiff_id
    isPreserving₀ := fun w => isEmptyElim w
    isPreserving₁ := P.space.orientation.isPreserving_id
    glue := fun m => isEmptyElim m
    range_inter := ext fun _ => ⟨fun ⟨⟨w, _⟩, _⟩ => isEmptyElim w, fun ⟨m, _⟩ => isEmptyElim m⟩
    range_union := by simp
    base₀ := ⟨⟨.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim⟩, isEmptyElim, Subsingleton.elim _ _,
      isEmptyElim⟩
    base₁ := ⟨.refl _ _ _, Q.bare.xBase₁.orientation.isPreserving_id, by simp, fun _ => rfl⟩
    incl₀_comp := fun m => isEmptyElim m
    incl₁_comp := fun _ => rfl
    charMap₀ := fun w => isEmptyElim w
    charMap₁ := fun _ => rfl
    gluedMap := h
    part₀ := .ofIsEmpty _ _ _ _
    part₁ := .refl P h
    map_eq := fun w => isEmptyElim w.1
    junction := fun a => isEmptyElim a.1
    bijective_arc := ⟨fun
      | .inl r, _, _ => (E.isEmpty_stratum.false (.inl r)).elim
      | _, .inl r, _ => (E.isEmpty_stratum.false (.inl r)).elim
      | .inr _, .inr _, h => congrArg Sum.inr h, fun r => ⟨.inr r, rfl⟩⟩
    bijective_coupon := ⟨fun
      | .inl a, _, _ => isEmptyElim a.1
      | _, .inl a, _ => isEmptyElim a.1
      | .inr (.inl c), _, _ => (E.isEmpty_stratum.false (.inr c)).elim
      | _, .inr (.inl c), _ => (E.isEmpty_stratum.false (.inr c)).elim
      | .inr (.inr _), .inr (.inr _), h => congrArg (Sum.inr ∘ Sum.inr) h,
        fun c => ⟨.inr (.inr c), rfl⟩⟩
    points_eq := ⟨∅, empty_subset _, ext fun w => ⟨fun hw => .inl (.inr ⟨w, hw, rfl⟩), fun hw => by
      rcases hw with (⟨w, _⟩ | ⟨_, hw, rfl⟩) | hw
      exacts [isEmptyElim w, hw, hw.elim]⟩⟩
    source_eq := ⟨fun m => isEmptyElim m, fun {m} => isEmptyElim m.1.1⟩
    target_eq := ⟨fun m => isEmptyElim m, fun {m} => isEmptyElim m.1.1⟩ }⟩⟩

end

section Cylinder

variable {X : Type*} [TopologicalSpace X] {x : X} {G A : Type} [CommGroup G] [CommGroup A]

/-- **Example.**  Over a torus with one marked point, coloured by a line, the cylinder with a coupon
between two vertical arcs is composed of two cylinders with one vertical arc.  The coupon has the
scalar by which the colours of the torus between them are identified. -/
theorem exists_cylinders (φ : FundamentalGroup.Concat X x ≃* G) (a : A) (s u : ℚˣ) :
    ∃ (i : ℝ × ℝ → (torusX PUnit.unit).M) (hi : IsThick _ univ (upright _ i)) (h : ∀ _, _),
      Nonempty ((strand hi h φ a (.const _ x) (fun _ _ => rfl) s).Composite
        (strand hi h φ a (.const _ x) (fun _ _ => rfl) u)
        (beaded hi h φ a (.const _ x) (fun _ _ => rfl) (s * u : ℚˣ))) := by
  obtain ⟨i, -, -, hi, h⟩ := exists_upright_torus PUnit.unit
  exact ⟨i, hi, h, ⟨beadedComposite hi h φ a _ _ s u⟩⟩

/-- **Values.**  Over a point the coupon in such a composite has this colour and no other one. -/
theorem exists_composite_iff (a : A) : ∃ (i : ℝ × ℝ → (torusX PUnit.unit).M)
    (hi : IsThick _ univ (upright _ i)) (h : ∀ _, _), ∀ (s u : ℚˣ) (c : ℚ),
      Nonempty ((strand hi h pointEquiv a (.const _ PUnit.unit) (fun _ _ => rfl) s).Composite
        (strand hi h pointEquiv a (.const _ PUnit.unit) (fun _ _ => rfl) u)
        (beaded hi h pointEquiv a (.const _ PUnit.unit) (fun _ _ => rfl) c)) ↔ c = s * u := by
  obtain ⟨i, -, -, hi, h⟩ := exists_upright_torus PUnit.unit
  exact ⟨i, hi, h, fun s u c => nonempty_composite_beaded_iff⟩

/-- **Example.**  If the arcs run up, so that the marked point has the sign `-`, the coupon has the
inverse scalar. -/
theorem exists_rising_cylinders (φ : FundamentalGroup.Concat X x ≃* G) (a : A) (s u : ℚˣ) :
    ∃ (i : ℝ × ℝ → (torusX PUnit.unit).M) (hi : IsThick _ univ (upright _ i)) (h : ∀ _, _),
      Nonempty ((rising hi h φ a (.const _ x) (fun _ _ => rfl) s).Composite
        (rising hi h φ a (.const _ x) (fun _ _ => rfl) u)
        (risingBeaded hi h φ a (.const _ x) (fun _ _ => rfl) ((s * u)⁻¹ : ℚˣ))) := by
  obtain ⟨i, -, -, hi, h⟩ := exists_upright_torus PUnit.unit
  exact ⟨i, hi, h, ⟨risingComposite hi h φ a _ _ s u⟩⟩

/-- **Non-example.**  The cylinder with an arc of the colour `a` is no part of the one with an arc
of another colour. -/
theorem exists_part_iff (φ : FundamentalGroup.Concat X x ≃* G) :
    ∃ (i : ℝ × ℝ → (torusX PUnit.unit).M) (hi : IsThick _ univ (upright _ i)) (h : ∀ _, _),
      ∀ a b : A, Nonempty ((strandLine φ a hi h (.const _ x) fun _ _ => rfl).Part
        (strandLine φ b hi h (.const _ x) fun _ _ => rfl) ⟨_, rfl⟩ id) ↔ a = b := by
  obtain ⟨i, -, -, hi, h⟩ := exists_upright_torus PUnit.unit
  refine ⟨i, hi, h, fun a b => ⟨fun ⟨F⟩ => ?_, by rintro rfl; exact ⟨.refl _ _⟩⟩⟩
  obtain ⟨p, ⟨γ⟩⟩ := (strandLine φ a hi h (.const _ x) fun _ _ => rfl).exists_track
    (.inl (0 : Fin 1))
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  obtain ⟨e⟩ := keepsColours_of_part F (q := p) (δ := δ) (ε := δ) fun _ => rfl
  exact (PointedSkel.as_eq_of_iso e).symm

/-- **Non-example.**  Two cylinders with one arc are the halves of the cylinder with two arcs and a
coupon between them, whose lower or upper half is turned a full turn about its middle line.  But
this coupon does not join them: it has not the framing of the arcs. -/
theorem isEmpty_junction_wound (φ : FundamentalGroup.Concat X x ≃* G)
    {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}
    (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
    (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)
    (top : Bool) (a : A) (f : C(M.M, X)) (hf : ∀ m ∈ M.basepoints, f m = x) (s u : ℚˣ) (c : ℚ) :
    HasNoJunction (strand (isThick_core hi) (core_notMem h) φ a f hf s)
      (strand (isThick_core hi) (core_notMem h) φ a f hf u) (Q := woundLine hi h top φ a f hf c)
        ⟨_, rfl⟩ (cylGluing _ M) :=
  ⟨⟨lowerWound hi h top φ a f hf 1 c⟩, ⟨upperWound hi h top φ a f hf 1 c⟩,
    GraphHQFT.isEmpty_junction_wound hi h top⟩

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}
  {hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i)}
  {h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism}
  {a : A} {f : C(M.M, PUnit.{1})} {hf : ∀ m ∈ M.basepoints, f m = PUnit.unit}

/-- **Values.**  The coupon between two cylinders with one arc joins them if and only if it has the
colour that is given by the identifications of the surface with both ends and of the colours of both
arcs. -/
theorem nonempty_junction_iff {s u r t : ℚˣ} {c : ℚ} (b : (pin hi h pointEquiv a f hf).marks) :
    Nonempty (ColouredCobordism.Junction (Q := seamLine pointEquiv a hi h f hf c)
      (strand hi h pointEquiv a f hf s) (strand hi h pointEquiv a f hf u) (cylGluing _ M)
      (lowerPart hi h pointEquiv a f hf r c) (upperPart hi h pointEquiv a f hf t c) b) ↔
        c = r * u / t :=
  GraphHQFT.nonempty_junction_iff b

/-- **Values.**  The disjoint union of a cylinder with an arc and the empty manifold is a cylinder
with this arc and the same identification of the surface with its end. -/
theorem nonempty_union_iff {s u : ℚˣ} :
    Nonempty (ColouredCobordism.DisjointUnion
      (.ofIsEmpty (pin hi h pointEquiv a f hf) (.empty _ _))
      (.ofIsEmpty (pin hi h pointEquiv a f hf) (.empty _ _)) (strand hi h pointEquiv a f hf s)
      (emptyColoured _ _) (strand hi h pointEquiv a f hf u)) ↔ s = u :=
  nonempty_union_strand_iff _ _ _ _ _

/-- **Values.**  So is the disjoint union of the empty manifold and a cylinder with an arc. -/
theorem nonempty_union_symm_iff {s u : ℚˣ} :
    Nonempty (ColouredCobordism.DisjointUnion
      (ColouredSurface.DisjointUnion.ofIsEmpty (pin hi h pointEquiv a f hf) (.empty _ _)).symm
      (ColouredSurface.DisjointUnion.ofIsEmpty (pin hi h pointEquiv a f hf) (.empty _ _)).symm
      (emptyColoured _ _) (strand hi h pointEquiv a f hf s) (strand hi h pointEquiv a f hf u)) ↔
        s = u :=
  .trans ⟨fun ⟨D⟩ => nonempty_disjointUnion_symm D, fun ⟨D⟩ => nonempty_disjointUnion_symm D⟩
    nonempty_union_iff

end Cylinder

open Supplements.GraphHQFT in
/-- **Values.**  The group moves the colours of a part.  Lines are labelled by rational numbers, and
the generator of the group of the circle doubles the labels.  An arc over the circle that has the
label `u` along a track is a part of the one that has the label `v` along the track which first runs
once around the circle if and only if `v = 2 u`. -/
theorem exists_part_moved_iff : ∃ (P : GGraph UnitAddCircle 0) (_ : IsEmpty (Fin P.graph.coupons))
    (hd : ∀ {p : P.Point} {r} (γ : P.Track p (.inl r)), GGraph.degree circleEquiv γ = 1)
    (τ : ∀ r, (p : P.Point) × P.Track p (.inl r)) (β : ∀ r, P.Detour (τ r).1 (τ r).1),
      (∀ r, GGraph.elem circleEquiv (β r) = .ofAdd 1) ∧ ∀ (h : P.mapClass.Rep) (u v : ℚ),
        Nonempty ((alongTracks circleEquiv hd τ u).Part
          (alongTracks circleEquiv hd (fun r => ⟨(τ r).1, (β r).trans (τ r).2⟩) v) h id) ↔
            v = 2 * u := by
  obtain ⟨P, hc, ⟨r, -⟩, hd, hβ⟩ := exists_winding
  let τ : ∀ r, (p : P.Point) × P.Track p (.inl r) := fun r =>
    ⟨_, (P.exists_track (.inl r)).choose_spec.some⟩
  choose β hβ using fun r => hβ (τ r).1
  refine ⟨P, hc, hd, τ, β, hβ, fun h u v => ⟨fun ⟨F⟩ => ?_, fun e => ?_⟩⟩
  · obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (τ r).2
    obtain ⟨e⟩ := keepsColours_of_part F (p := (τ r).1) (q := (τ r).1) (δ := δ) (ε := δ)
      fun _ => rfl
    refine (label_eq_iff circleEquiv τ u r (hβ r) v).1 ?_
    have h : label circleEquiv (fun r => ⟨(τ r).1, (β r).trans (τ r).2⟩) v (.mk δ) =
      label circleEquiv τ u (.mk δ) := PointedSkel.as_eq_of_iso e
    rw [hδ] at h
    exact h.trans (label_self circleEquiv τ u r)
  · have key : ∀ {D D' : Colouring movedLines circleEquiv P}, D = D' →
        Nonempty (ColouredXGraph.Part ⟨P, D⟩ ⟨P, D'⟩ h id) := by
      rintro D _ rfl
      exact ⟨.refl ⟨P, D⟩ h⟩
    exact key (alongTracks_congr circleEquiv hd fun r =>
      (label_eq_iff circleEquiv τ u r (hβ r) v).2 e)

end FurtherTheory.GraphHQFT.GluingSanity
