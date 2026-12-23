/-
Composition and disjoint union of coloured G-cobordisms.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism

/-!
# Gluing of coloured `G`-cobordisms

Two coloured `G`-cobordisms are composed by gluing the outgoing end of the first one to the incoming
end of the second one.  Where arcs meet in a marked point of the surface between them a small coupon
is inserted, whose colour is given by the isomorphisms of this surface onto the two ends.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.Part`: a coloured graph is a part of another one.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Junction`: the coupon inserted at a marked point.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite`: a coloured cobordism is composed of two.
* `FurtherTheory.GraphHQFT.ColouredCobordism.DisjointUnion`: disjoint unions of coloured cobordisms.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- The map `j` of 3-manifolds carries every component of the boundary either to the boundary, where
it keeps its base points, or to the interior. -/
def KeepsBoundary {W V : HQFT.Cobordism.{0} 2} (j : W.W → V.W) : Prop :=
  ∀ w, j w ∈ (𝓡∂ (2 + 1)).boundary V.W →
    MapsTo j (connectedComponentIn ((𝓡∂ (2 + 1)).boundary W.W) w) ((𝓡∂ (2 + 1)).boundary V.W) ∧
      (j w ∈ boundaryPoints V ↔ w ∈ boundaryPoints W)

theorem KeepsBoundary.of_mapsTo {W V : HQFT.Cobordism.{0} 2} {j : W.W → V.W}
    (h : MapsTo j ((𝓡∂ (2 + 1)).boundary W.W) ((𝓡∂ (2 + 1)).boundary V.W))
    (hb : ∀ w, j w ∈ boundaryPoints V ↔ w ∈ boundaryPoints W) : KeepsBoundary j :=
  fun w _ => ⟨h.mono_left (connectedComponentIn_subset _ _), hb w⟩

/-- An end of an arc. -/
def RibbonGraph.tip {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (a : Fin Γ.arcs × Bool) : W.W :=
  Γ.arc a.1 (1 / 2, level a.2, 0)

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace GGraph

variable {P Q : GGraph X x} {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The image of a class of paths from a base point under a map in the homotopy class. -/
def image (g : P.mapClass.Rep) {p : P.Point} {w : ↥P.graph.supportᶜ}
    (γ : Path.Homotopic.Quotient p.1 w) : Path.Homotopic.Quotient x (g.1.1 w) :=
  (γ.map g.1.1).cast (g.1.2 p.1 p.2).symm rfl

/-- The images in the target of the class `γ'` and of the class `γ` end at the same point and
differ by the element `a`. -/
def DiffersBy (h : Q.mapClass.Rep) (g : P.mapClass.Rep) {q : Q.Point} {w' : ↥Q.graph.supportᶜ}
    (γ' : Path.Homotopic.Quotient q.1 w') {p : P.Point} {w : ↥P.graph.supportᶜ}
    (γ : Path.Homotopic.Quotient p.1 w) (a : G) : Prop :=
  ∃ e : g.1.1 w = h.1.1 w', φ (MulOpposite.op (FundamentalGroup.fromPath
    ((image h γ').trans ((image g γ).symm.cast e.symm rfl)))) = a

variable {φ}

omit [Group G] in
theorem image_trans (g : P.mapClass.Rep) {p : P.Point} {w v : ↥P.graph.supportᶜ}
    (γ : Path.Homotopic.Quotient p.1 w) (δ : Path.Homotopic.Quotient w v) :
    image g (γ.trans δ) = (image g γ).trans (δ.map g.1.1) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))
  simp [Path.trans_apply]

theorem DiffersBy.trans_mk {h : Q.mapClass.Rep} {g : P.mapClass.Rep} {q : Q.Point}
    {w' v' : ↥Q.graph.supportᶜ} {γ' : Path.Homotopic.Quotient q.1 w'} {p : P.Point}
    {w v : ↥P.graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 w} {a : G}
    (ha : DiffersBy φ h g γ' γ a) (δ' : Path w' v') (δ : Path w v)
    (hδ : ∀ s, h.1.1 (δ' s) = g.1.1 (δ s)) :
    DiffersBy φ h g (γ'.trans (.mk δ')) (γ.trans (.mk δ)) a := by
  have aux : ∀ {y y' z z' : X} (h : y = y') (α' : Path.Homotopic.Quotient x y')
      (α : Path.Homotopic.Quotient x y) (δ' : Path y' z') (δ : Path y z) (_ : ∀ s, δ' s = δ s)
      (hz : z = z'), (α'.trans (.mk δ')).trans ((α.trans (.mk δ)).symm.cast hz.symm rfl) =
        α'.trans (α.symm.cast h.symm rfl) := by
    rintro y _ z _ rfl α' α δ' δ hδ rfl
    obtain rfl : δ' = δ := Path.ext (funext hδ)
    have hs : (α.trans (.mk δ')).symm = (Path.Homotopic.Quotient.mk δ').symm.trans α.symm := by
      induction α using Path.Homotopic.Quotient.ind with | mk α =>
      exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm α δ')
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl, hs,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (.mk δ'),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨e, rfl⟩ := ha
  have hz : g.1.1 v = h.1.1 v' := by simpa using (hδ 1).symm
  refine ⟨hz, congrArg (fun t => φ (.op (FundamentalGroup.fromPath t))) ?_⟩
  rw [image_trans, image_trans]
  exact aux e _ _ (δ'.map h.1.1.continuous) (δ.map g.1.1.continuous) hδ hz

/-- The map `j`, with the maps `arc` and `coupon` of the strata, carries the `G`-graph `P` into the
`G`-graph `Q`, and the map `g` off `P` to the map `h`.  Arcs are shortened if they end in a part of
the boundary that `j` carries into the interior: on the half next to such an end the points of an
arc are moved along this half. -/
def IsPart (g : P.mapClass.Rep) (h : Q.mapClass.Rep) (j : P.space.W → Q.space.W)
    (arc : Fin P.graph.arcs → Fin Q.graph.arcs)
    (coupon : Fin P.graph.coupons → Fin Q.graph.coupons) : Prop :=
  (∀ c top, Q.graph.legs (coupon c) top = (P.graph.legs c top).map (Prod.map arc id)) ∧
  (∀ c, EqOn (Q.graph.coupon (coupon c)) (j ∘ P.graph.coupon c) box) ∧
  (∀ r, ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1,
    Q.graph.arc (arc r) p = j (P.graph.arc r (p.1, t, p.2.2)) ∧ (t = p.2.1 ∨
      ∃ e, P.graph.tip (r, e) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∧
        j (P.graph.tip (r, e)) ∈ (𝓡∂ (2 + 1)).interior Q.space.W ∧
          |p.2.1 - level e| < 1 / 2 ∧ |t - level e| < 1 / 2)) ∧
  ∀ (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ), (w' : Q.space.W) = j w → h.1.1 w' = g.1.1 w

namespace IsPart

variable {g : P.mapClass.Rep} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  (F : IsPart g h j arc coupon)

include F

theorem legs_eq (c top) :
    Q.graph.legs (coupon c) top = (P.graph.legs c top).map (Prod.map arc id) :=
  F.1 c top

/-- The half of an arc next to a coupon is kept. -/
theorem arc_eq_of_mem {r : Fin P.graph.arcs} {e : Bool} {c : Fin P.graph.coupons} {top : Bool}
    (hr : (r, e) ∈ P.graph.legs c top) {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (he : |p.2.1 - level e| ≤ 1 / 2) : Q.graph.arc (arc r) p = j (P.graph.arc r p) := by
  obtain ⟨t, -, hQ, rfl | ⟨e', hb, -, he', -⟩⟩ := F.2.2.1 r p hp
  · exact hQ
  obtain rfl | rfl : e' = e ∨ e' = !e := by cases e <;> cases e' <;> simp
  · obtain ⟨i, hi⟩ := List.get_of_mem hr
    obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_coupon c
    have h := P.graph.arc_level c top i (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
    rw [hi] at h
    have hj := RibbonGraph.joint_mem i e' top (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
    obtain ⟨_, hF, -⟩ := (H _ ⟨hU hj, by simp [within]⟩).2.1.1 (h ▸ hb)
    exact hF.elim
  · have h₁ := abs_le.1 he
    have h₂ := abs_lt.1 he'
    cases e <;> simp only [level, Bool.not_true, Bool.not_false] at h₁ h₂ <;> norm_num at h₁ h₂ <;>
      linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The path from a coupon to one of its arcs is carried to such a path. -/
theorem legPath_eq (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (Q.graph.legs (coupon c) top).length) (s : I) :
    (Q.graph.legPath (coupon c) top i s : Q.space.W) =
      j (P.graph.legPath c top (i.cast (RibbonGraph.length_of_eq_map (F.legs_eq c top))) s) := by
  have hn := RibbonGraph.length_of_eq_map (F.legs_eq c top)
  have hi := RibbonGraph.get_of_eq_map (F.legs_eq c top) i
  have hs : ∀ (a b : unitSquare) (s : I), AffineMap.lineMap a.1 b.1 (s : ℝ) ∈ unitSquare :=
    fun a b s => ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).lineMap_mem a.2 b.2 s.2
  rw [RibbonGraph.legPath, RibbonGraph.legPath, Path.trans_apply, Path.trans_apply]
  split_ifs
  · have hl : RibbonGraph.legPlace i top = RibbonGraph.legPlace (i.cast hn) top :=
      Subtype.ext (by simp only [RibbonGraph.legPlace, hn, Fin.val_cast])
    rw [hl]
    exact F.2.1 c ⟨(hs _ _ _).1, (hs _ _ _).2, by norm_num⟩
  · refine (congrArg (fun a : Fin Q.graph.arcs × Bool => (Q.graph.copyPath (.inl a.1)
      (RibbonGraph.endPlace a.2) RibbonGraph.centre _ : Q.space.W)) hi).trans ?_
    refine F.arc_eq_of_mem (List.get_mem (P.graph.legs c top) _)
      ⟨(hs _ _ _).1, (hs _ _ _).2, by norm_num⟩ ?_
    have hl : ∀ (e : Bool) (s : I), |(AffineMap.lineMap (RibbonGraph.endPlace e).1
        RibbonGraph.centre.1 (s : ℝ) : ℝ × ℝ).2 - level e| ≤ 1 / 2 := fun e s => by
      have h₀ := s.2.1
      have h₁ := s.2.2
      cases e <;>
        simp only [RibbonGraph.endPlace, RibbonGraph.centre, level, AffineMap.lineMap_apply] <;>
        norm_num [abs_le] <;> constructor <;> linarith
    exact hl _ _

theorem differsBy_leg {q : Q.Point} {p : P.Point} {c : Fin P.graph.coupons}
    {γ' : Q.Track q (.inr (coupon c))} {γ : P.Track p (.inr c)} {a : G}
    (ha : DiffersBy φ h g γ' γ a) (top : Bool)
    (i : Fin (Q.graph.legs (coupon c) top).length) : DiffersBy φ h g (leg γ' top i)
      (leg γ top (i.cast (RibbonGraph.length_of_eq_map (F.legs_eq c top)))) a :=
  ha.trans_mk _ _ fun s => F.2.2.2 _ _ (F.legPath_eq c top i s)

end IsPart

end GGraph

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredXGraph

/-- The coloured `G`-graph `P` is a **part** of the coloured `G`-graph `Q`: the map `j` embeds the
manifold of `P` in that of `Q`, as in a gluing, and carries the graph with its colours there.  Two
coloured cobordisms that can be composed are parts of one, which they cover
(`Supplements.GraphHQFT.exists_parts`).

Convention: what the source says of one of the two graphs `Ω_i` that it glues, with its embedding `j_i`; a glued graph has two such parts, and `Composite` says what else it has, what is glued, that it is all. Up to isomorphism, where the source makes the colouring from chosen systems of tracks; `T_a = φ_{a⁻¹}`.

* Every component of the boundary of `P` is carried to the boundary of `Q`, where it keeps its base
  points, or to the interior, if `Q` is glued there.  The closed components of `P` keep theirs, too.
* The strata of `P` are carried to strata of `Q`, where arcs are shortened if they end in a part of
  the boundary that becomes inner.  Off the graph a map in the class of `P` is carried to `h`.
* A track `γ'` of the image of an arc is the product of a path `α` and the image of a track `γ` of
  this arc.  If `h` gives the element `a` of `G` to `α`, then the colour of `γ'` is `T_a u_γ`.
  These isomorphisms agree with those of the colourings for detours.
* The morphism of a track of the image of a coupon is likewise `T_a v_γ`.

Which other strata `Q` has is left open here; `Composite` and `DisjointUnion` say it. Composites
exist, and all of them represent one morphism, if `X` is a CW complex of type `K(G, 1)`:
`Supplements.GraphHQFT.existsUnique_colouredComposite`.

See more: turaev-virelizier-3-dimensional-homotopy p.21
See more: turaev-virelizier-3-dimensional-homotopy p.22
See more: turaev-virelizier-3-dimensional-homotopy p.23 -/
structure Part (P Q : ColouredXGraph S φ) (h : Q.mapClass.Rep) (j : P.space.W → Q.space.W) where
  isClosedEmbedding : IsClosedEmbedding j
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j
  isPreserving : P.space.orientation.IsPreserving Q.space.orientation j
  keepsBoundary : KeepsBoundary j
  mapsTo_points : MapsTo j P.points Q.points
  /-- The map in the class of `P`. -/
  map : P.mapClass.Rep
  /-- The image of an arc. -/
  arc : Fin P.graph.arcs → Fin Q.graph.arcs
  /-- The image of a coupon. -/
  coupon : Fin P.graph.coupons → Fin Q.graph.coupons
  isPart : GGraph.IsPart map h j arc coupon
  /-- The isomorphism `u_γ' ≅ T_a u_γ`. -/
  colourIso {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r' = arc r) (a : G)
    (ha : GGraph.DiffersBy φ h map γ' γ a) :
    Q.colouring.colour γ' ≅ (S.action.F a).obj (P.colouring.colour γ)
  colourIso_detour {q q' : Q.Point} {r' : Fin Q.graph.arcs} (β : Q.Detour q' q)
    (γ' : Q.Track q (.inl r')) (γ'' : Q.Track q' (.inl r')) (hγ : β.trans γ' = γ'') {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r' = arc r) (a b : G)
    (hb : GGraph.elem φ β = b) (ha hba) :
    colourIso γ'' γ hr (b * a) hba = Q.colouring.iso β γ' γ'' hγ b hb ≪≫
      (S.action.F b).mapIso (colourIso γ' γ hr a ha) ≪≫
        (S.action.γ b a).app (P.colouring.colour γ)
  colourIso_detour' {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r'))
    {p p' : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p' p) (γ : P.Track p (.inl r))
    (γ'' : P.Track p' (.inl r)) (hγ : β.trans γ = γ'') (hr : r' = arc r) (a b : G)
    (hb : GGraph.elem φ β = b) (ha hab) :
    colourIso γ' γ hr (a * b) hab = colourIso γ' γ'' hr a ha ≪≫
      (S.action.F a).mapIso (P.colouring.iso β γ γ'' hγ b hb) ≪≫
        (S.action.γ a b).app (P.colouring.colour γ)
  hom_eq {q : Q.Point} {p : P.Point} {c : Fin P.graph.coupons} (γ' : Q.Track q (.inr (coupon c)))
    (γ : P.Track p (.inr c)) (a : G) (ha : GGraph.DiffersBy φ h map γ' γ a) :
    let E (top : Bool) : Q.colouring.base γ' top ≅
        (S.action.F a).obj (P.colouring.base γ top) :=
      tensorIso _ (RibbonGraph.length_of_eq_map (isPart.legs_eq c top)) fun l => signedIso _
        (colourIso _ _ (congrArg Prod.fst (RibbonGraph.get_of_eq_map (isPart.legs_eq c top) l)) a
          (isPart.differsBy_leg ha top l))
        (by rw [RibbonGraph.get_of_eq_map (isPart.legs_eq c top) l]; rfl)
    Q.colouring.hom γ' ≫ (E true).hom = (E false).hom ≫ (S.action.F a).map (P.colouring.hom γ)

/-- `f` is the isomorphism of the colours of the track `τ` and of a track `τ'` of its image that the
element `1` gives. -/
def Part.Keeps {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
    (F : P.Part Q h j) (p : P.Point) (q : Q.Point) (r : Fin P.graph.arcs) (r' : Fin Q.graph.arcs)
    (τ : P.Track p (.inl r)) (τ' : Q.Track q (.inl r'))
    (f : P.colouring.colour τ ≅ Q.colouring.colour τ') : Prop :=
  ∃ hr ha, F.colourIso τ' τ hr 1 ha ≪≫ S.action.unitIso.app _ = f.symm

end ColouredXGraph

namespace ColouredCobordism

variable {L M N : ColouredSurface S φ} (P : ColouredCobordism L M) (R : ColouredCobordism M N)

/-- The outgoing end of `P` is identified with the incoming end of `R` by an orientation preserving
diffeomorphism. -/
theorem isPreserving_seam : P.bare.xBase₁.orientation.IsPreserving R.bare.xBase₀.orientation
    (P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph) :=
  R.source.isPreserving.comp (P.target.isPreserving.symm (by simp) P.target.toDiffeomorph)
    (R.source.toDiffeomorph.mdifferentiable (by simp))
    (P.target.toDiffeomorph.symm.mdifferentiable (by simp))

theorem image_basepoints_seam : P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph ''
    P.bare.xBase₁.basepoints = R.bare.xBase₀.basepoints := by
  refine (image_comp R.source.toDiffeomorph P.target.toDiffeomorph.symm _).trans
    ((congrArg (R.source.toDiffeomorph '' ·) ?_).trans R.source.image_basepoints)
  refine (congrArg (P.target.toDiffeomorph.symm '' ·) P.target.image_basepoints.symm).trans ?_
  simp [image_image]

/-- The **coupon that is inserted at a marked point** `a` of the surface `M`, along which the
coloured `G`-cobordisms `P` from `L` to `M` and `R` from `M` to `N` are glued.  By the gluing `g`
the manifold of the coloured `G`-graph `Q` is glued from those of both, along the isomorphisms of
`M` onto their ends, and `Q` has the parts `F₀` and `F₁` that are the images of both.

* It is a small coupon with one input and one output, whose middle is the point `a`, and its bottom
  base is on the side of `P`: its middle line runs along the two arcs that meet in this point, with
  their framing.
* It has the isomorphism `Φ` of the colours of its two arcs that is given by the isomorphisms of the
  coloured surface `M` onto both ends, moved by `T_b`, if its sign is `+`, and the inverse dual of
  this if its sign is `-`.

Two cylinders with one arc are joined exactly by the coupon with the colour that their isomorphisms
give (`FurtherTheory.GraphHQFT.nonempty_junction_iff`).

See more: turaev-virelizier-3-dimensional-homotopy p.21
See more: turaev-virelizier-3-dimensional-homotopy p.23 -/
structure Junction {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep}
    (g : XCobordism.Gluing P.bare R.bare Q.bare
      ⟨P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph, isPreserving_seam P R,
        image_basepoints_seam P R, fun _ => rfl⟩)
    (F₀ : P.toColouredXGraph.Part Q h g.j₀) (F₁ : R.toColouredXGraph.Part Q h g.j₁)
    (a : M.marks) where
  /-- The coupon. -/
  coupon : Fin Q.graph.coupons
  coupon_mid : Q.graph.coupon coupon (1 / 2, 1 / 2, 0) = g.j₀ (P.target.toFun a)
  legs_bottom : Q.graph.legs coupon false = [(F₀.arc (P.target.tip a).1, (P.target.tip a).2)]
  legs_top : Q.graph.legs coupon true = [(F₁.arc (R.source.tip a).1, (R.source.tip a).2)]
  bottom_eq : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ t' ∈ Icc (0 : ℝ) 1,
    let c := Q.graph.rise (.inr coupon) (1 / 2, t)
    let d z := g.j₀ (P.graph.rise (.inl (P.target.tip a).1) (1 / 2, t') z)
    c 0 = d 0 ∧ SameRay ℝ (velocity c) (velocity d)
  top_eq : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
    let c := Q.graph.rise (.inr coupon) (1 / 2, t)
    let d z := g.j₁ (R.graph.rise (.inl (R.source.tip a).1) (1 / 2, t') z)
    c 0 = d 0 ∧ SameRay ℝ (velocity c) (velocity d)
  hom_eq {m : M.Point} (γ : M.Track m a) {p : P.Point} (γ₀ : P.Track p (.inl (P.target.tip a).1))
    (h₀ : MarkedSurface.MapsTrack P.target.toFun γ γ₀) {r : R.Point}
    (γ₁ : R.Track r (.inl (R.source.tip a).1))
    (h₁ : MarkedSurface.MapsTrack R.source.toFun γ γ₁) {q : Q.Point} (ρ : Q.Track q (.inr coupon))
    (b : G) (hb₀ : ∀ l, GGraph.DiffersBy φ h F₀.map (GGraph.leg ρ false l) γ₀ b)
    (hb₁ : ∀ l, GGraph.DiffersBy φ h F₁.map (GGraph.leg ρ true l) γ₁ b) :
    let Φ : P.colouring.colour γ₀ ≅ R.colouring.colour γ₁ :=
      (P.target.colourIso γ γ₀ h₀).symm ≪≫ R.source.colourIso γ γ₁ h₁
    let E : Q.colouring.base ρ false ≅ Q.colouring.base ρ true :=
      tensorIso (𝟭 C) (by rw [legs_bottom, legs_top]; rfl) fun l => signedIso (𝟭 C)
        (F₀.colourIso (GGraph.leg ρ false l) γ₀ (by simp [legs_bottom]) b (hb₀ l) ≪≫
          (S.action.F b).mapIso Φ ≪≫
            (F₁.colourIso (GGraph.leg ρ true _) γ₁ (by simp [legs_top]) b (hb₁ _)).symm)
        (by
          have h := (P.target.sign_eq a).symm.trans (R.source.sign_eq a)
          simpa [legs_bottom, legs_top] using h)
    Q.colouring.hom ρ = E.hom

/-- The coloured `G`-cobordism `Q` from `L` to `N` is **composed** of the coloured `G`-cobordisms
`P` from `L` to `M` and `R` from `M` to `N`.  All `P` and `R` have a composite, whose inserted
coupons contain no base point of `M` (`Supplements.GraphHQFT.exists_colouredComposite`), and over
a CW complex of type `K(G, 1)` all composites represent the same morphism
(`Supplements.GraphHQFT.existsUnique_colouredComposite`).

* The manifold with its boundary is glued along the diffeomorphism of the outgoing end of `P` onto
  the incoming end of `R` that is given by the isomorphisms of `M` onto both.
* The coloured ribbon graph is the union of the images of both, where a small coupon is inserted at
  every marked point of `M`.  The arcs that meet in this point are shortened to end on its bases.
* The homotopy class is that of a map which is put together from maps in the classes of both that
  match on `M`.
* The base points are those of both and, in every closed component that meets the surface `M` and
  the graph, a base point `p_C` of `M`.
* The isomorphisms of `L` and `N` onto the ends are those onto the ends of `P` and `R`.

See more: turaev-virelizier-3-dimensional-homotopy p.21
See more: turaev-virelizier-3-dimensional-homotopy p.22
See more: turaev-virelizier-3-dimensional-homotopy p.24
Convention: a relation, as the source determines a composite up to isomorphism, over a `K(G, 1)`; here over any pointed space, where the classes of both maps need not determine that of the glued map. -/
structure Composite (Q : ColouredCobordism L N) extends
    toManifoldGluing : XCobordism.Gluing P.bare R.bare Q.bare
      ⟨P.target.toDiffeomorph.symm.trans R.source.toDiffeomorph, isPreserving_seam P R,
        image_basepoints_seam P R, fun _ => rfl⟩ where
  /-- The map that is put together from maps in the classes of both. -/
  gluedMap : Q.mapClass.Rep
  /-- The image of `P`. -/
  part₀ : P.toColouredXGraph.Part Q.toColouredXGraph gluedMap j₀
  /-- The image of `R`. -/
  part₁ : R.toColouredXGraph.Part Q.toColouredXGraph gluedMap j₁
  map_eq : ∀ (w : ↥P.graph.supportᶜ) (w' : ↥R.graph.supportᶜ),
    j₀ (w : P.space.W) = j₁ (w' : R.space.W) → part₀.map.1.1 w = part₁.map.1.1 w'
  /-- The coupon that is inserted at a marked point. -/
  junction (a : M.marks) : P.Junction R toManifoldGluing part₀ part₁ a
  bijective_arc : Function.Bijective (Sum.elim part₀.arc part₁.arc)
  bijective_coupon : Function.Bijective
    (Sum.elim (fun a => (junction a).coupon) (Sum.elim part₀.coupon part₁.coupon))
  points_eq : ∃ p ⊆ (j₀ ∘ P.target.toFun) '' M.basepoints,
    Q.points = j₀ '' P.points ∪ j₁ '' R.points ∪ p
  source_eq : P.source.Carries Q.source (.refl L rfl) j₀ part₀.Keeps
  target_eq : R.target.Carries Q.target (.refl N rfl) j₁ part₁.Keeps

variable {P R} {L' M' L'' M'' : ColouredSurface S φ}

/-- The coloured `G`-cobordism `Q` is the **disjoint union** of the coloured `G`-cobordisms `P` and
`P'`, with the disjoint unions `D₀` and `D₁` of their incoming and their outgoing surfaces.  All `P`
and `P'` have one, in the disjoint union of their manifolds
(`Supplements.GraphHQFT.exists_disjointUnion_of_bare`), and any two represent the same morphism
(`Supplements.GraphHQFT.sameMorphism_of_disjointUnions`).

See more: turaev-virelizier-3-dimensional-homotopy p.24
See more: turaev-virelizier-3-dimensional-homotopy p.13
Convention: a relation, as disjoint unions are determined up to isomorphism. -/
structure DisjointUnion (D₀ : L.DisjointUnion L' L'') (D₁ : M.DisjointUnion M' M'')
    (P : ColouredCobordism L M) (P' : ColouredCobordism L' M') (Q : ColouredCobordism L'' M'')
    extends toManifoldUnion : XCobordism.DisjointUnion P.bare P'.bare Q.bare where
  /-- The map that is put together from maps in the classes of both. -/
  unionMap : Q.mapClass.Rep
  /-- The image of `P`. -/
  part₀ : P.toColouredXGraph.Part Q.toColouredXGraph unionMap i
  /-- The image of `P'`. -/
  part₁ : P'.toColouredXGraph.Part Q.toColouredXGraph unionMap j
  bijective_arc : Function.Bijective (Sum.elim part₀.arc part₁.arc)
  bijective_coupon : Function.Bijective (Sum.elim part₀.coupon part₁.coupon)
  points_eq : Q.points = i '' P.points ∪ j '' P'.points
  source_i : P.source.Carries Q.source D₀.i i part₀.Keeps
  source_j : P'.source.Carries Q.source D₀.j j part₁.Keeps
  target_i : P.target.Carries Q.target D₁.i i part₀.Keeps
  target_j : P'.target.Carries Q.target D₁.j j part₁.Keeps

end ColouredCobordism

end FurtherTheory.GraphHQFT
