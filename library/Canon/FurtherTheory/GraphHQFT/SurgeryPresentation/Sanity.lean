/-
Tests of the surgery presentations of closed coloured G-graphs.
-/
import Canon.FurtherTheory.GraphHQFT.ClosedBraid.Sanity
import Canon.FurtherTheory.GraphHQFT.GraphFunctor
import Canon.FurtherTheory.GraphHQFT.SurgeryPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.ChangeSimples
import Canon.Lemmas.FurtherTheory.GraphHQFT.ChangeTracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.KinkedLoopTrace
import Canon.Lemmas.FurtherTheory.GraphHQFT.RisingValue
import Canon.Lemmas.FurtherTheory.GraphHQFT.ScalarCouponValue
import Canon.Lemmas.FurtherTheory.GraphHQFT.SphereDrawing
import Canon.Lemmas.FurtherTheory.GraphHQFT.SurgeryMapHomology
import Canon.Lemmas.FurtherTheory.GraphHQFT.TurnedValue
import Canon.Lemmas.FurtherTheory.GraphHQFT.UnknotValue
import Canon.Lemmas.FurtherTheory.GraphHQFT.UprightDrawing
import Canon.Lemmas.FurtherTheory.GraphHQFT.Viewpoint
import Canon.Lemmas.Supplements.GraphHQFT.Diagram.Value
import Canon.Lemmas.Supplements.GraphHQFT.DiagramPicture.PlaneDiagram
import Canon.Lemmas.Supplements.GraphHQFT.NumberedBoxes
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Elbows

/-!
# Tests for surgery presentations of closed `G`-graphs

* A round loop with a coupon in the sphere, any loop of the target being the image of its meridian:
  the degree of its one strand is that of the loop.
* A loop whose arc runs up is drawn on one strand.  Its value is the trace of an endomorphism of the
  dual object.
* A loop with a kink, over any loop of the target, is drawn with one crossing.  Its parallel copy
  winds around it, so the labels above and below its coupon differ by the degree of the loop.
* A coupon without arcs in the sphere, drawn without strands.  Its value is its scalar.
* The sphere is surgery on an unknot with framing `-1`, drawn with one crossing and one coupon.
* A manifold presented by a knot has cyclic first homology, and the framing gives the order.  The
  unknot with framing `0`, drawn as one strand, presents a manifold with infinite first homology.
* The link is a part of the graph `Ω̄`, its framing is that of the drawing, and its longitudes are
  trivial in the target.  The homotopy class of `Ω̄` is the restriction of that of the given graph.
* Seen from above, the link and the graph of a diagram have one crossing for each letter of the
  word.  No three points lie over each other, nothing passes over or under a coupon, and the framing
  is that of the plane.  The position of the link and the graph determines the braid.
* Every end of an arc stands in one slot of the page and lies over it, and a strand that passes the
  page keeps its slot.
* The point `z` lies above the link and the graph, and it is the base point of `Ω̄`.  Paths from the
  base point of the presented graph have the images of paths from `z`, and loops around the strands
  have the same degrees.
* The value of the coloured graph in space is the trace of its colour for a round loop, that of the
  twist and the colour for a loop with a kink, and the dimension of the colour for an unknot with
  framing `0`.  If both ends of a loop are on the upper edge of its coupon, then the arc turns
  beside it, and the value is the colour of the coupon, followed by the evaluation.  No coupon, turn
  or strand of the link brings a factor of its own.
* The diagram and the tracks of the arcs determine the labels of a drawing, and any tracks of the
  arcs can be chosen.
* The value does not depend on the drawing, nor on the choice of isomorphic colours, and it is that
  of the functor of coloured `G`-graphs.
* A manifold with a surgery presentation is connected: the disjoint union of two spheres has none.
-/

namespace FurtherTheory.GraphHQFT.SurgeryPresentationSanity

open CategoryTheory MonoidalCategory TensorCat DefectTQFT Supplements Set
open FieldTheoryResults.HQFTUnique (sumCobordism)
open SurgeryPresentation.Drawing (lowerTurn upperTurn)
open FieldTheoryResults.SurgeryHQFT (sphereSurgery spacePoint spaceSphere LiesAlong portPlace drawnCoupon
  drawnArc)
open RibbonGraphB (level)
open PivotalCategoryB (scalarDim scalarTrace)
open scoped ContDiff unitInterval

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-! ### Loops -/

section Loop

variable (p : Path x x)

/-- **A round loop** with one coupon, the meridian of which has any loop `p` of the target as its
image, is drawn on one strand, which has the degree of `p`. -/
theorem exists_drawing_loop : ∃ (P : GGraph X x) (Q : SurgeryPresentation P) (D : Q.Drawing φ)
    (q : Path x x), P.graph.arcs = 1 ∧ P.graph.coupons = 1 ∧ Q.components = 0 ∧ D.slots = 1 ∧
      q.Homotopic p ∧ ∀ i : Fin D.slots, LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv
        (spacePoint D.slots (slotLoop i s) (Real.pi / 2)))) q ∧
          strandDegree (signedDegree (Q.degree φ D.tracks D.linkTrack)) (D.label i) = φ (.mk p) := by
  obtain ⟨q, hq, h⟩ := roundLoop.exists_path_slotLoop p
  refine ⟨_, _, (roundLoop.plainPresentation p φ).drawing, q, rfl, rfl, rfl, rfl, hq, fun i =>
    ⟨fun s => ?_, ?_⟩⟩
  · rw [Subsingleton.elim (α := Fin 1) i 0]
    exact ⟨roundLoop.slotLoop_notMem s, h s⟩
  · refine Eq.trans ?_ (roundLoop.degree_track p φ (0 : Fin 1))
    change 1 * GGraph.degree φ (roundLoop.track p (.inl (0 : Fin 1))) * 1⁻¹ = _
    simp

/-- **The tracks of the coupons run straight down**: they have the same images in all drawings.  On
a round loop, drawn on one strand, there are others, as a detour around the arc has any given
element. -/
theorem exists_drawing_loop_track : ∃ (P : GGraph X x) (Q : SurgeryPresentation P)
    (D : Q.Drawing φ), P.graph.coupons = 1 ∧ Q.components = 0 ∧ D.slots = 1 ∧
      ∀ c : Fin P.graph.coupons,
        (∃ β : P.Detour (D.tracks (.inr c)).1 (D.tracks (.inr c)).1,
          GGraph.elem φ β = φ (.mk p)) ∧
        ∀ D' : Q.Drawing φ,
          GGraph.elem φ ((D.tracks (.inr c)).2.trans (D'.tracks (.inr c)).2.symm) = 1 :=
  ⟨_, _, (roundLoop.plainPresentation p φ).drawing, rfl, rfl, rfl, fun c =>
    ⟨⟨((roundLoop.track p (.inl (0 : Fin 1))).trans (.mk _)).trans (roundLoop.track p _).symm,
      roundLoop.degree_track p φ (0 : Fin 1)⟩,
      fun D' => Supplements.GraphHQFT.between_eq_one _ D' c⟩⟩

/-- **A loop whose arc runs up**, from the upper edge of its coupon to the lower one, is drawn on one
strand. -/
theorem exists_drawing_rising : ∃ (P : GGraph X x) (Q : SurgeryPresentation P) (D : Q.Drawing φ)
    (c : Fin P.graph.coupons) (r : Fin P.graph.arcs), (∀ top, P.graph.legs c top = [(r, top)]) ∧
      D.slots = 1 ∧ D.boxes = [some (.inl (.inl c))] :=
  ⟨_, _, risingDrawing x φ, risingC x, risingR x, legs_risingGraph x _, rfl, rfl⟩

/-- **A loop with a kink** and one coupon, the meridian of which has any loop `p` of the target as
its image, is drawn with one positive or negative crossing on two strands of the degree of `p`.  The
element of its arc on the lower base of its coupon is neutral, and that on the upper base is the
degree of `p` or its inverse. -/
theorem exists_drawing_kinkedLoop (e : Bool) :
    ∃ (P : GGraph X x) (Q : SurgeryPresentation P) (D : Q.Drawing φ), P.graph.coupons = 1 ∧
      IsEmpty P.graph.Turn ∧ Q.components = 0 ∧
      (⟨D.slots, D.word⟩ : (n : ℕ) × List (Fin (n - 1) × Bool)) = ⟨2, [(0, e)]⟩ ∧
      (∀ i, strandDegree (signedDegree (Q.degree φ D.tracks D.linkTrack)) (D.label i) =
        φ (.mk p)) ∧
      ∀ c top, (GGraph.labels φ D.tracks D.turn (l := Q.components) top (.inl (.inl c))).map
        Prod.fst = [if top then if e then (φ (.mk p))⁻¹ else φ (.mk p) else 1] := by
  let Q := kinkedLoop.plainPresentation e p φ
  refine ⟨_, _, Q.drawing, rfl, Q.isUpright.isEmpty_turn, rfl, rfl, fun i => ?_, fun c top => ?_⟩
  · exact (congrArg (fun d => strandDegree (signedDegree d) (Q.drawing.label i)) Q.degree_eq).trans
      (kinkedLoop.strandDegree_label e p φ (l := 0) i)
  · refine (congrArg _ (GGraph.labels_of_isUpright φ _ Q.isUpright _ top (.inl c))).trans ?_
    refine (congrArg _ (congrArg _ (kinkedLoop.labels_eq e p φ top c))).trans ?_
    cases top <;> cases e <;> rfl

end Loop

/-! ### Boxes -/

/-- A coupon starts after the slots of the coupon before it and a strand in between. -/
theorem slotsBefore_after (w : Bool → ℕ) :
    slotsBefore w [some false, none, some true] false = 0 ∧
      slotsBefore w [some false, none, some true] true = w false + 1 :=
  ⟨rfl, by simp [slotsBefore, leftBoxes]⟩

/-- **An arc stands in its slot**: the middle of the `i`-th place on an edge of a box is over the
`i`-th of its slots. -/
theorem boxEdge_portPlace {κ : Type*} [DecidableEq κ] (w : κ → ℕ) (page : List (Option κ)) (c : κ)
    (i : Fin (w c)) : boxEdge w page c (portPlace (w c) i (1 / 2)) =
      slotsBefore w page c + i := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt i.2)
  have h : (4 * ((r : ℝ) + 1) - 1) ≠ 0 := by
    have := r.cast_nonneg (α := ℝ)
    linarith
  simp only [boxEdge, hr, portPlace]
  push_cast
  field_simp
  ring

/-- **Arcs end in the slots of a coupon**: a strand that starts from the `i`-th slot of a box leaves
its lower edge at the `i`-th place, and one that ends there arrives at the upper edge likewise. -/
theorem drawnBox_portPlace {κ : Type*} [DecidableEq κ] {n : ℕ} (word : List (Fin (n - 1) × Bool))
    (boxes : List (Option κ)) (c : κ) (w : Bool → κ → ℕ) (k : Fin n) (t : ℕ) (top : Bool)
    (i : Fin (w top c)) (s z : ℝ) (h : ((Braid.strandPerm word ^ bif top then t else 0) k : ℕ) =
      slotsBefore (w top) boxes c + i) :
    drawnBox boxes c n w (portPlace (w top c) i s, level top, z) =
      drawnArc word k t (s, level !top, z) := by
  have hc : drawnBox boxes c n w (portPlace (w top c) i s, level top, z) = drawnCoupon n
      (slotsBefore (w top) boxes c) (w top c) (portPlace (w top c) i s, level top, z) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt i.2)
    rw [drawnBox, drawnCoupon]
    congr 4
    cases top
    · simp [level, boxEdge, hr, Real.smoothTransition.zero_of_nonpos]
      ring
    · rw [Real.smoothTransition.one_of_one_le (by norm_num [level])]
      simp [boxEdge, hr]
      ring
  rw [hc]
  cases top
  · simpa [level] using (ShortProofs.SurgeryHQFT.drawnArc_start_eq (w := word) h t s z (t := 0)
      (by norm_num)).symm
  · simpa [level] using (ShortProofs.SurgeryHQFT.drawnArc_end_eq (w := word) h s z (t := 0)
      (by norm_num)).symm

/-- **Boxes without slots stand apart**: two neighbours are as wide as the space between them. -/
theorem boxEdge_neighbours (e : Bool → ℝ → ℝ)
    (he : e = boxEdge (fun _ => 0) [some false, some true]) :
    e true 0 - e false 1 = e false 1 - e false 0 := by
  subst he
  norm_num [boxEdge, slotsBefore, leftBoxes]

/-! ### The picture of the link and the graph -/

section Picture

variable {P : GGraph X x} {Q : SurgeryPresentation P} (D : ClosedBraidDiagram Q)

/-- The link and the graph, as a set of points of space. -/
def inSpace (Q : SurgeryPresentation P) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | Q.ofSphere (Knot.stereoInv p) ∈ Q.stabilised.graph.support}

/-- **The strands** of a diagram are the points of the link and the graph on a ray from the axis. -/
theorem ncard_strands : {r : ℝ | 0 < r ∧ !₂[0, r, 0] ∈ inSpace Q}.ncard = D.slots :=
  DiagramPicture.ncard_ray D

/-- **The letters** of its word are the crossings: the points of the plane over which the link and
the graph pass twice. -/
theorem ncard_crossings : {y : ℝ × ℝ | ∃ p ∈ inSpace Q, ∃ p' ∈ inSpace Q, p ≠ p' ∧
    (p 0, p 1) = y ∧ (p' 0, p' 1) = y}.ncard = D.word.length :=
  DiagramPicture.ncard_crossings D

include D

/-- The crossings are apart: no three points lie over each other. -/
theorem eq_or_eq_of_over {p p' p'' : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ inSpace Q)
    (hp' : p' ∈ inSpace Q) (hp'' : p'' ∈ inSpace Q) (h' : (p 0, p 1) = (p' 0, p' 1))
    (h'' : (p 0, p 1) = (p'' 0, p'' 1)) : p = p' ∨ p = p'' ∨ p' = p'' :=
  DiagramPicture.eq_or_eq_of_shadow_eq D hp hp' hp'' h' h''

/-- **The coupons do not meet the strands** in the plane: nothing passes over or under them. -/
theorem eq_of_over_coupon (c) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    {p p' : EuclideanSpace ℝ (Fin 3)}
    (hp : Q.stabilised.graph.coupon c (s, t, 0) = Q.ofSphere (Knot.stereoInv p))
    (hp' : p' ∈ inSpace Q) (h : (p' 0, p' 1) = (p 0, p 1)) : p' = p :=
  DiagramPicture.eq_of_shadow_eq D c hs ht hp hp' h

/-- **The framing is that of the plane**: arcs and coupons are thickened upwards. -/
theorem exists_thick_eq (e : Q.stabilised.graph.Stratum) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ p : EuclideanSpace ℝ (Fin 3), ∀ z ∈ Icc (-1 : ℝ) 1, Q.stabilised.graph.thick e (1 / 2, t, z) =
      Q.ofSphere (Knot.stereoInv !₂[p 0, p 1, p 2 + z / 8]) :=
  DiagramPicture.exists_thick_eq D e ht

/-- **An arc ends where it stands**: its end in a slot on an edge of the page is the point of this
edge over the slot. -/
theorem arc_level_eq {r : Fin P.graph.arcs ⊕ Fin Q.components} {e top : Bool} {i : ℕ}
    (h : StandsIn Q D.boxes r e top i) : Q.stabilised.graph.arc (Q.arc r) (1 / 2, level e, 0) =
      Q.ofSphere (Knot.stereoInv (spacePoint D.slots i (Real.pi / 4 * (1 - 2 * level top)))) :=
  Supplements.GraphHQFT.arcPoint_level D h

/-- **Every end of an arc stands in one slot**, on one edge of the page. -/
theorem existsUnique_standsIn (r : Fin P.graph.arcs ⊕ Fin Q.components) (e : Bool) :
    ∃! a : Bool × Fin D.slots, StandsIn Q D.boxes r e a.1 a.2 := by
  obtain ⟨top, i, h⟩ := D.exists_standsIn r e
  refine ⟨(top, i), h, fun a ha => ?_⟩
  have := Supplements.GraphHQFT.eq_of_place_edge
    ((arc_level_eq D ha).symm.trans (arc_level_eq D h))
  exact Prod.ext this.2 this.1

/-- **A strand that passes the page** keeps its slot: as many slots are to the left of it on the
lower edge as on the upper one. -/
theorem sum_width_eq {l l' : List (Option (P.Box Q.components))} (h : D.boxes = l ++ none :: l') :
    (l.map fun a => a.elim 1 (boxWidth P false)).sum =
      (l.map fun a => a.elim 1 (boxWidth P true)).sum := by
  have := Supplements.GraphHQFT.slotStart_eq D (q := l.length) (by simp [h])
  simpa [Supplements.GraphHQFT.slotStart, h] using this

/-- The link is projected to a plane diagram. -/
theorem exists_isProjectionOf :
    ∃ E : Diagram.PlaneDiagram Q.components, E.IsProjectionOf Q.link :=
  DiagramPicture.exists_isProjectionOf D

omit D

/-- **The position of the link and the graph determines the braid** of a diagram. -/
theorem word_eq (D D' : ClosedBraidDiagram Q) : D.slots = D'.slots ∧
    D.word.map (fun a => ((a.1 : ℕ), a.2)) = D'.word.map fun a => ((a.1 : ℕ), a.2) :=
  ⟨DiagramPicture.slots_eq D D', DiagramPicture.word_eq D D'⟩

/-- **The arc on a component of the link** starts from the input of its coupon: that of an unknot on
one strand leaves the lower edge of the page and arrives at the upper one. -/
theorem exists_standsIn_link : ∃ (P : GGraph X x) (Q : SurgeryPresentation P)
    (D : ClosedBraidDiagram Q) (i : Fin Q.components),
      ∀ e, StandsIn Q D.boxes (.inr i) e (!e) 0 := by
  let Q := (PlainPresentation.unknot (.refl _) (x := x)).toSurgeryPresentation
  let D := (PlainPresentation.unknot (.refl _) (x := x)).drawing.toClosedBraidDiagram
  refine ⟨_, Q, D, (0 : Fin 1), fun e => ?_⟩
  obtain ⟨top, i, h⟩ := D.exists_standsIn (.inr (0 : Fin 1)) e
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : top = !e := by
    obtain ⟨c | c, j, hj, -⟩ := h
    · exact c.elim0
    · have h := List.mem_of_getElem? hj
      rw [Q.legs_link, List.mem_singleton] at h
      obtain rfl : e = !top := congrArg Prod.snd h
      exact (Bool.not_not top).symm
  exact h

/-- **Two ends on one base** of a coupon stand side by side. -/
theorem exists_standsIn_coupon : ∃ (P : GGraph X x) (Q : SurgeryPresentation P)
    (D : ClosedBraidDiagram Q) (r : Fin P.graph.arcs), P.graph.coupons = 1 ∧ Q.components = 0 ∧
      ∀ e : Bool, StandsIn Q D.boxes (.inl r) e true e.toNat := by
  let D := (turnedDrawing x (.refl _)).toClosedBraidDiagram
  obtain ⟨i, hi⟩ := DiagramPicture.exists_standsIn_turn D (turnedA x)
  have := eq_of_standsIn_turned x hi
  refine ⟨_, _, D, (turnedA x).1.1, rfl, rfl, fun e => ?_⟩
  have h := hi e
  rw [this] at h
  cases e <;> exact h

/-- **An arc that turns** has a diagram: both its ends are on the upper edge of a coupon. -/
theorem exists_diagram_turn : ∃ (P : GGraph X x) (Q : SurgeryPresentation P)
    (_ : ClosedBraidDiagram Q), Nonempty P.graph.Turn :=
  ⟨_, _, (turnedDrawing x (.refl _)).toClosedBraidDiagram, ⟨turnedA x⟩⟩

end Picture

/-! ### Tracks and labels -/

section Drawing

variable {φ} {P : GGraph X x} {Q : SurgeryPresentation P} (D D' : Q.Drawing φ)

/-- **The tracks `γ(i)`** of the coupons on the link are the same in all drawings. -/
theorem linkTrack_eq : D.linkTrack = D'.linkTrack :=
  Supplements.GraphHQFT.linkTrack_unique D D'

/-- **The diagram and the tracks of the arcs determine the labels** of a drawing. -/
theorem drawing_eq (h : D.toClosedBraidDiagram = D'.toClosedBraidDiagram)
    (ht : D.tracks = D'.tracks) : D = D' :=
  Supplements.GraphHQFT.drawing_ext h ht (linkTrack_eq D D')

/-- **Any tracks of the arcs** can be chosen: they belong to a drawing with the same diagram. -/
theorem exists_tracks_eq (t : ∀ r, (p : P.Point) × P.Track p (.inl r)) :
    ∃ D' : Q.Drawing φ, D'.toClosedBraidDiagram = D.toClosedBraidDiagram ∧
      ∀ r, D'.tracks (.inl r) = t r :=
  ⟨D.changeTracks (Sum.rec t fun c => D.tracks (.inr c)) fun c =>
    mul_eq_left.1 (GGraph.elem_trans_symm_mul φ (D.tracks (.inr c)).2 _ _), rfl, fun _ => rfl⟩

end Drawing

/-! ### Links -/

/-- **The sphere as surgery on an unknot**: one component, drawn with one negative crossing on two
strands, which has the framing `-1`.  With its coupon it is a graph with one arc. -/
theorem exists_drawing_kink : ∃ (W : HQFT.XCobordism.{0} X x 2)
    (Q : SurgeryPresentation (GGraph.ofXCobordism W)) (D : Q.Drawing φ),
      Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ W.W) ∧
      D.slots = 2 ∧ (D.word.map fun a => ((a.1 : ℕ), a.2)) = [(0, false)] ∧ Q.components = 1 ∧
        Q.stabilised.graph.arcs = 1 ∧ Q.stabilised.graph.coupons = 1 ∧
          ∀ c, (Q.tube.corePair c).sphereLinkingNumber 0 1 = -1 := by
  let Q := (PlainPresentation.kink φ (x := x)).toSurgeryPresentation
  refine ⟨_, Q, (PlainPresentation.kink φ).drawing, ⟨(Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).toHomeomorph⟩, rfl, rfl, rfl, ?_, ?_,
    sphereLinkingNumber_kink φ⟩
  · exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr Q.arc).symm.trans
      (Fintype.card_sum.trans rfl))
  · exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr Q.coupon).symm.trans
      (Fintype.card_sum.trans rfl))

section Link

variable {P : GGraph X x} (Q : SurgeryPresentation P)

/-- **The first homology of a manifold presented by a knot** is cyclic, and the framing gives its
order. -/
theorem nonempty_abelianization (hQ : Q.components = 1) (c : Fin Q.components) (w : P.space.W) :
    Nonempty (Abelianization (FundamentalGroup P.space.W w) ≃*
      Multiplicative (ZMod ((Q.tube.corePair c).sphereLinkingNumber 0 1).natAbs)) := by
  have h := nonempty_abelianization_of_isSurgeryMap Q.isSurgeryMap hQ c w
  rwa [Pi.zero_apply, Pi.one_apply, zero_add, one_mul] at h

/-- **Every box stands once** on the page of a diagram. -/
theorem exists_boxes_eq (D : ClosedBraidDiagram Q) (c : P.Box Q.components) :
    ∃ l l', D.boxes = l ++ some c :: l' ∧ some c ∉ l ++ l' := by
  obtain ⟨hm, hn⟩ := (existsUnique_getElem?_iff _ _).1 (D.existsUnique_boxes c)
  obtain ⟨l, l', h⟩ := List.append_of_mem hm
  refine ⟨l, l', h, fun hc => hn (List.duplicate_iff_sublist.2 ?_)⟩
  rw [h]
  rcases List.mem_append.1 hc with hc | hc
  · exact (List.singleton_sublist.2 hc).append ((List.nil_sublist _).cons_cons _)
  · exact List.sublist_append_of_sublist_right ((List.singleton_sublist.2 hc).cons_cons _)

/-- **The framing of a component of the link** is that of its drawing: the signed number of its
crossings with itself. -/
theorem sphereLinkingNumber_corePair {φ : FundamentalGroup.Concat X x ≃* G} (D : Q.Drawing φ)
    (hP : P.graph.IsUpright) (i : Fin Q.components) (j : Fin D.slots)
    (hj : (j : ℕ) = slotsBefore (boxWidth P false) D.boxes (.inr i)) :
    (Q.tube.corePair i).sphereLinkingNumber 0 1 = ReshetikhinTuraev.linkingMatrix D.word
      (ReshetikhinTuraev.Component.mk D.word j) (ReshetikhinTuraev.Component.mk D.word j) := by
  rw [D.framing_eq hP i, show D.componentSlot i = j from
    Fin.ext ((D.slotsBefore_eq false (.inr i)).symm.trans hj.symm)]

/-- The link is a part of the graph `Ω̄`. -/
theorem link_mem_support (c : Fin Q.components) (s : ℝ) :
    Q.ofSphere (Knot.stereoInv (Q.link c s)) ∈ Q.stabilised.graph.support :=
  Q.link_mem_support c s

/-- **The longitudes of the link** bound discs in the target. -/
theorem exists_disc (c : Fin Q.components) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : C(Metric.closedBall (0 : ℂ) r, X), ∀ θ : ℝ, ∃ h h',
      F ⟨r * Complex.exp (θ * Complex.I), h⟩ = Q.viewed ⟨Q.surgery (Q.tube c (θ, r)), h'⟩ :=
  Q.exists_disc c

/-- The surgery map leads off the graph `Ω̄` to points off the graph. -/
theorem notMem_support {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : Q.ofSphere p ∉ Q.stabilised.graph.support) : Q.surgery p ∉ P.graph.support :=
  Q.notMem_support hp

/-- **The homotopy class of `Ω̄` is the restriction** of that of the presented graph: a loop off the
graph `Ω̄` has the element of its image under the surgery map, seen from above. -/
theorem elem_stabilised (φ : FundamentalGroup.Concat X x ≃* G) {p : Q.stabilised.Point}
    (c : Path p.1 p.1) {c' : Path x x}
    (h : ∀ s, ∃ h, c' s = Q.viewed ⟨Q.surgery (Q.ofSphere.symm (c s).1), h⟩) :
    GGraph.elem φ (p := p) (q := p) (.mk c) = φ (.mk c') := by
  obtain ⟨g, hg⟩ := Q.mapClass_eq
  rw [GGraph.elem_eq_of_rep g]
  refine congrArg (fun γ => φ (.op (FundamentalGroup.fromPath (.mk γ)))) (?_ :
    (c.map g.1.1.continuous).cast (g.1.2 _ p.2).symm (g.1.2 _ p.2).symm = c')
  refine Path.ext (funext fun s => ?_)
  obtain ⟨h', hs⟩ := h s
  have e : Q.ofSphere (Q.ofSphere.symm (c s).1) = (c s).1 := Q.ofSphere.apply_symm_apply _
  exact (congrArg g.1.1 (Subtype.ext e.symm)).trans
    ((hg _ (by rw [e]; exact (c s).2) h').trans hs.symm)

/-! ### The point `z` -/

/-- **The point `z` lies above the link and the graph.** -/
theorem lt_viewpoint {p : EuclideanSpace ℝ (Fin 3)}
    (h : Q.ofSphere (Knot.stereoInv p) ∈ Q.stabilised.graph.support) : p 2 < Q.viewpoint 2 :=
  (Q.apply_two_lt h).trans_le Q.viewpoint_high

/-- **It is the base point of `Ω̄`**, unless there is neither a link nor a graph. -/
theorem points_eq (h : Q.stabilised.graph.support.Nonempty) :
    Q.stabilised.points = {Q.ofSphere (Knot.stereoInv Q.viewpoint)} :=
  Q.points_eq h

/-- **The map below the graph** is not constant in general: the middle of any loop of the target is
the image of some point there. -/
theorem exists_viewed_eq (p : Path x x) : ∃ (P : GGraph X x) (Q : SurgeryPresentation P)
    (q : EuclideanSpace ℝ (Fin 3)) (h : _), q 2 = -1 ∧
      Q.viewed ⟨Q.surgery (Knot.stereoInv q), h⟩ = p.extend (1 / 2) := by
  let q : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, -1]
  have q₂ : q 2 = -1 := rfl
  have hm : spaceSphere q ∉ roundLoop.support := fun hm => by
    have := FieldTheoryResults.SurgeryHQFT.height_of_mem_support (RibbonGraph.support_ofInputs _ ▸ hm)
    simp [q₂] at this
  have hq : ‖q‖ ^ 2 = 3 := by
    rw [Knot.norm_sq_eq_sum_three, q₂]
    norm_num [q]
  have hπ := Real.pi_pos
  have hc : roundLoop.angle ⟨spaceSphere q, hm⟩ = ((Real.pi / 4 : ℝ) : Real.Angle) := by
    change ((Complex.arg (roundLoop.coord (spaceSphere q)) : ℝ) : Real.Angle) = _
    have e : (⟨3 - 1, -(2 * q 2)⟩ : ℂ) = ((2 * √2 : ℝ) : ℂ) *
        (Complex.cos (Real.pi / 4 : ℝ) + Complex.sin (Real.pi / 4 : ℝ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      apply Complex.ext <;> norm_num [q₂] <;> ring_nf <;> norm_num
    rw [roundLoop.coord_spaceSphere, hq, Complex.arg_real_mul _ (by norm_num), e,
      Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith, by linarith⟩]
  refine ⟨_, (roundLoop.plainPresentation p (MulEquiv.refl _)).toSurgeryPresentation, q, hm, q₂, ?_⟩
  change angleLoop p (roundLoop.angle ⟨spaceSphere q, hm⟩) = _
  rw [hc, angleLoop_coe p ⟨by linarith, by linarith⟩,
    show Real.pi / 4 / (Real.pi / 2) = 1 / 2 by field_simp; norm_num]

/-- **Paths from the base point of the presented graph are paths from `z`**: for every path off the
graph from the base point there is one from `z` with the same end and the same image. -/
theorem exists_homotopic {p : P.Point} {w : ↥P.graph.supportᶜ} (γ : Path p.1 w) :
    ∃ h, ∃ δ : Path (⟨Q.surgery (Knot.stereoInv Q.viewpoint), h⟩ : ↥P.graph.supportᶜ) w,
      ((γ.map Q.map.1.1.continuous).trans (Q.homotopy.evalAt w)).Homotopic
        ((δ.map Q.viewed.continuous).cast
          ((Q.map.1.2 _ p.2).trans (Q.viewed_high _ Q.viewpoint_high h).symm) rfl) :=
  Q.exists_homotopic γ

/-- **The base point of the presented graph sees the same degrees**: some path off the graph leads
from it to the meridian of a slot such that the meridian, after this path, has the degree that the
label of the slot gives. -/
theorem exists_elem_eq {φ : FundamentalGroup.Concat X x ≃* G} (D : Q.Drawing φ) (p : P.Point)
    (i : Fin D.slots) : ∃ (w : ↥P.graph.supportᶜ) (δ : Path p.1 w) (c : Path w w),
      (∀ s : I, (c s : P.space.W) = Q.surgery (Knot.stereoInv
        (spacePoint D.slots (slotLoop i s) (Real.pi / 2)))) ∧
      GGraph.elem φ (p := p) (q := p) (.mk ((δ.trans c).trans δ.symm)) =
        strandDegree (signedDegree (Q.degree φ D.tracks D.linkTrack)) (D.label i) :=
  D.exists_elem_eq p i

/-- **The degree `μ_i` of a component of the link** is that of its meridian, seen from above. -/
theorem exists_meridian {φ : FundamentalGroup.Concat X x ≃* G} (D : Q.Drawing φ)
    (i : Fin Q.components) : ∃ (j : Fin D.slots) (p : Path x x),
      (j : ℕ) = slotsBefore (boxWidth P false) D.boxes (.inr i) ∧
      LiesAlong Q.viewed (fun s => Q.surgery (Knot.stereoInv
        (spacePoint D.slots (slotLoop j s) (Real.pi / 2)))) p ∧
      φ (.mk p) = Q.linkDegree φ D.linkTrack i := by
  obtain ⟨j, hj⟩ := D.exists_slot i
  obtain ⟨p, hp, h⟩ := D.meridian j
  refine ⟨j, p, hj.trans (D.slotsBefore_eq false _).symm, hp, h.trans ?_⟩
  have h := getElem?_firstSlot (l := GGraph.labels φ D.tracks D.turn false) (D.mem_page (.inr i))
    (i := 0) Nat.one_pos
  rw [add_zero, ← hj, D.row_eq, List.getElem?_ofFn, dif_pos j.2] at h
  rw [show D.label j = (1, .inr i, true) from Option.some.inj h]
  exact (congrArg (· * 1⁻¹) (one_mul _)).trans (by simp [signedDegree, SurgeryPresentation.degree])

end Link

/-- **The unknot with framing `0`**, drawn as one strand, presents a manifold with infinite cyclic
first homology. -/
theorem exists_drawing_unknot : ∃ (W : HQFT.XCobordism.{0} X x 2)
    (Q : SurgeryPresentation (GGraph.ofXCobordism W)) (D : Q.Drawing φ), D.slots = 1 ∧
      Q.components = 1 ∧
        ∀ w, Nonempty (Abelianization (FundamentalGroup W.W w) ≃* Multiplicative ℤ) := by
  let Q := (PlainPresentation.unknot φ (x := x)).toSurgeryPresentation
  refine ⟨_, Q, (PlainPresentation.unknot φ).drawing, rfl, rfl, fun w => ?_⟩
  have h := nonempty_abelianization Q rfl (0 : Fin 1) w
  rwa [show (Q.tube.corePair (0 : Fin 1)).sphereLinkingNumber 0 1 = 0 from
    sphereLinkingNumber_unknot φ (0 : Fin 1)] at h

/-! ### The value of the coloured graph in space -/

/-- **A lower turn below an upper one** is a circle: its value is the left or the right dimension
of its colour. -/
theorem lowerTurn_upperTurn {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] (X : C) :
    lowerTurn (𝟭 C) X false ≫ upperTurn (𝟭 C) X false = PivotalCategoryB.leftTrace (𝟙 X) ∧
      lowerTurn (𝟭 C) X true ≫ upperTurn (𝟭 C) X true = PivotalCategoryB.rightTrace (𝟙 X) := by
  have key : ∀ {A B : C} (c : 𝟙_ C ⟶ A ⊗ B) (e : A ⊗ B ⟶ 𝟙_ C),
      (𝟙 (𝟙_ C) ≫ c ≫ 𝟙 _ ≫ A ◁ (ρ_ B).inv) ≫ A ◁ (ρ_ B).hom ≫ 𝟙 _ ≫ e ≫ 𝟙 _ = c ≫ e := by
    simp
  constructor
  · refine (key (PivotalCategoryB.leftDualPairing X).coevaluation' (ε_ X (Xᘁ : C))).trans ?_
    refine (congrArg (· ≫ _) (PivotalCategoryB.leftDualPairing_coevaluation X)).trans ?_
    simp [PivotalCategoryB.leftTrace]
  · refine (key (η_ X (Xᘁ : C)) (PivotalCategoryB.leftDualPairing X).evaluation').trans ?_
    refine (congrArg (_ ≫ ·) (PivotalCategoryB.leftDualPairing_evaluation X)).trans ?_
    simp [PivotalCategoryB.rightTrace]

section Value

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}

section

variable {φ} {P : ColouredXGraph S φ} {Q : SurgeryPresentation P.toXGraph}

/-- The coupon `c` has the colour `f` along its track, up to isomorphisms of the objects on its
bases. -/
def HasColour (D : Q.Drawing φ) (c : Fin P.graph.coupons) {V W : C} (f : V ⟶ W) : Prop :=
  ∃ (a : P.colouring.base (D.tracks (.inr c)).2 false ≅ V)
    (b : P.colouring.base (D.tracks (.inr c)).2 true ≅ W),
    P.colouring.hom (D.tracks (.inr c)).2 = a.hom ≫ f ≫ b.inv

/-- The coloured graph in space has the value `t`, whatever the colours of the link are. -/
def HasValue (hS : S.IsGRibbon) (D : Q.Drawing φ) (t : k) : Prop :=
  ∀ V hV, endScalar k (Q.graphValue D V hS hV) = t

end

variable (hS : S.IsGRibbon)

/-- **The value of a round loop** with one coupon is the trace of the colour of the coupon. -/
theorem exists_hasValue_loop (p : Path x x) {V : C} (hV : S.grading.component (φ (.mk p)) V)
    (f : V ⟶ V) : ∃ (P : ColouredXGraph S φ) (Q : SurgeryPresentation P.toXGraph)
      (D : Q.Drawing φ) (c : Fin P.graph.coupons),
        HasColour D c f ∧ HasValue hS D (scalarTrace k f) := by
  let i (top : Bool) := (roundLoop.isLoop p φ).trackIso S
    (fun r => roundLoop.degree_track p φ r ▸ hV) (0 : Fin 1) top ≪≫ S.action.neutralIso rfl V
  refine ⟨roundLoop.coloured p φ S hV f, _, (roundLoop.plainPresentation p φ).drawing, (0 : Fin 1),
    ⟨i false, i true, ?_⟩, fun U => roundLoop.endScalar_graphValue p φ S hV f U hS⟩
  have key : ∀ {A B W : C} (i : A ≅ W) (j : B ≅ W) (n : W ≅ V),
      i.hom ≫ (n.hom ≫ f ≫ n.inv) ≫ j.inv = (i ≪≫ n).hom ≫ f ≫ (j ≪≫ n).inv := by simp
  refine ((roundLoop.isLoop p φ).hom_colouring S (fun r => roundLoop.degree_track p φ r ▸ hV)
    ((S.action.F 1).map f) (0 : Fin 1)).trans ?_
  rw [S.action.map_eq_neutralIso rfl f]
  exact key _ _ _

/-- **The value of a loop with a kink**, drawn with one crossing, is the trace of the twist of its
colour, followed by the colour `j` of its coupon, which the detour around the strand moves. -/
theorem exists_hasValue_kinkedLoop [IsSpherical C] (p : Path x x) {V : C}
    (hV : S.grading.component (φ (.mk p)) V) (j : (S.action.F (φ (.mk p))).obj V ⟶ V) :
    ∃ (P : ColouredXGraph S φ) (Q : SurgeryPresentation P.toXGraph) (D : Q.Drawing φ)
      (c : Fin P.graph.coupons), D.word.length = 1 ∧
        HasColour D c ((S.action.F (φ (.mk p))⁻¹).map j) ∧
          HasValue hS D (scalarTrace k (S.crossedTwist _ V hV ≫ j)) := by
  have h := kinkedLoop.isLoop true p φ
  have hV' := fun r => kinkedLoop.degree_track true p φ r ▸ hV
  have key : ∀ {A A' B B' V' : C} (a : A ≅ A') (s : A' ≅ V') (f : V' ⟶ B') (b : B ≅ B'),
      a.hom ≫ (s.hom ≫ f) ≫ b.inv = (a ≪≫ s).hom ≫ f ≫ b.inv := by simp
  exact ⟨kinkedLoop.coloured p φ S hV j, _, (kinkedLoop.plainPresentation true p φ).drawing,
    (0 : Fin 1), rfl, ⟨_, _, (h.hom_colouring S hV' (kinkedLoop.couponColour p φ S j) _).trans
      (key _ _ _ _)⟩, fun U => kinkedLoop.endScalar_graphValue p φ S hV j U hS⟩

/-- **The value of a loop whose arc runs up** is the trace of the colour of its coupon, an
endomorphism of the dual of the colour of the arc. -/
theorem exists_graphValue_rising {V : C} (hV : S.grading.component 1 V)
    (f : (Vᘁ : C) ⟶ (Vᘁ : C)) : ∃ (P : ColouredXGraph S φ) (Q : SurgeryPresentation P.toXGraph)
      (D : Q.Drawing φ) (c : Fin P.graph.coupons) (r : Fin P.graph.arcs),
        (∀ top, P.graph.legs c top = [(r, top)]) ∧
          Nonempty (P.colouring.colour (D.tracks (.inl r)).2 ≅ V) ∧ HasColour D c f ∧
            ∀ U hU, Q.graphValue D U hS hU = PivotalCategoryB.leftTrace f :=
  ⟨risingColoured (x := x) φ hV f, _, risingDrawing x φ, risingC x, risingR x,
    legs_risingGraph x _, ⟨.refl V⟩, ⟨ρ_ _, ρ_ _, rfl⟩, fun U => graphValue_rising φ hV f U hS⟩

/-- **The value of a coupon without arcs**, drawn without strands, is the scalar that colours it. -/
theorem exists_graphValue_coupon (t : k) : ∃ (P : ColouredXGraph S φ)
    (Q : SurgeryPresentation P.toXGraph) (D : Q.Drawing φ) (c : Fin P.graph.coupons),
      D.slots = 0 ∧ HasColour D c (t • 𝟙 (𝟙_ C)) ∧
        ∀ V hV, Q.graphValue D V hS hV = t • 𝟙 (𝟙_ C) :=
  ⟨scalarCoupon S φ t, _, sphereCouponDrawing x φ, theSphereCoupon x, rfl,
    ⟨.refl _, .refl _, (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)⟩,
    fun V => graphValue_scalarCoupon φ t V hS⟩

/-- **The value of the unknot with framing `0`**, drawn as one strand, is the dimension of its
colour. -/
theorem exists_graphValue_unknot : ∃ (W : HQFT.XCobordism.{0} X x 2)
    (Q : SurgeryPresentation (ColouredXGraph.ofXCobordism S φ W).toXGraph) (D : Q.Drawing φ)
    (i : Fin Q.components), D.slots = 1 ∧ (Q.tube.corePair i).sphereLinkingNumber 0 1 = 0 ∧
      ∀ V hV, endScalar k (Q.graphValue D V hS hV) = scalarDim k (V i) :=
  ⟨_, _, (PlainPresentation.unknot φ (x := x)).drawing, (0 : Fin 1), rfl,
    sphereLinkingNumber_unknot φ (0 : Fin 1), fun V => endScalar_graphValue_unknot φ V hS⟩

/-- **A turn** is the evaluation without a factor: the trace of any endomorphism of an object of the
neutral degree is the value of a loop that turns, with an arc of the colour of this object. -/
theorem exists_graphValue_turn {V : C} (hV : S.grading.component 1 V) (f : V ⟶ V) :
    ∃ (P : ColouredXGraph S φ) (Q : SurgeryPresentation P.toXGraph) (D : Q.Drawing φ)
      (a : P.graph.Turn), a.1.2 = true ∧
        Nonempty (P.colouring.colour (D.tracks (.inl a.1.1)).2 ≅ V) ∧
          ∀ U hU, Q.graphValue D U hS hU = PivotalCategoryB.rightTrace f := by
  refine ⟨turnedColoured (x := x) φ hV (η_ V (Vᘁ : C) ≫ f ▷ (Vᘁ : C) ≫ V ◁ (ρ_ (Vᘁ : C)).inv), _,
    turnedDrawing x φ, turnedA x, rfl, ⟨Iso.refl V⟩, fun U hU =>
      (graphValue_turned φ hV _ U hS hU).trans ?_⟩
  have key : ∀ {A B : C} (c : 𝟙_ C ⟶ A ⊗ B) (e : A ⊗ B ⟶ 𝟙_ C) (g : A ⟶ A),
      (c ≫ g ▷ B ≫ A ◁ (ρ_ B).inv) ≫ A ◁ (ρ_ B).hom ≫ e = c ≫ g ▷ B ≫ e := by simp
  refine (key _ _ f).trans ((congrArg (_ ≫ _ ≫ ·)
    (PivotalCategoryB.leftDualPairing_evaluation V)).trans ?_)
  simp [PivotalCategoryB.rightTrace]

variable {φ} {P : ColouredXGraph S φ} {Q : SurgeryPresentation P.toXGraph} (D : Q.Drawing φ)

/-- Isomorphic colours of the link give the same value. -/
theorem graphValue_congr {V V' : Fin Q.components → C} (e : ∀ i, V' i ≅ V i) (hV hV') :
    Q.graphValue D V' hS hV' = Q.graphValue D V hS hV :=
  D.graphValue_of_iso e hS hV hV'

/-- Two drawings give the same value for all colours of the link. -/
def SameValue (D D' : Q.Drawing φ) : Prop :=
  ∀ V hV hV', Q.graphValue D V hS hV = Q.graphValue D' V hS hV'

/-- **The value does not depend on the drawing** of the presentation. -/
theorem sameValue (D' : Q.Drawing φ) : SameValue hS D D' :=
  fun V hV hV' => Supplements.GraphHQFT.graphValue_eq D D' V hS hV hV'

/-- **The closed braid of a drawing** as a coloured graph, with the boxes numbered by `e`. -/
noncomputable def numbered (V : Fin Q.components → C)
    (hV : ∀ i, S.grading.component (Q.linkDegree φ D.linkTrack i) (V i)) {m : ℕ}
    (e : P.toXGraph.Box Q.components ≃ Fin m) :=
  closedBraid (D.colour_mem V hS hV) (fun i => D.boxHom V (e.symm i)) (fun _ => 1) D.word
    (D.page.map (Sum.map e id)) (wordRow_numbered D e)

/-- **The functor of coloured `G`-graphs** has the value of the drawing on its closed braid. -/
theorem endScalar_graphFunctor (V : Fin Q.components → C) (hV) {m : ℕ}
    (e : P.toXGraph.Box Q.components ≃ Fin m) :
    endScalar k ((graphFunctor hS).map (GraphCat.homMk (numbered hS D V hV e))) =
      endScalar k (Q.graphValue D V hS hV) :=
  endScalar_numbered D V e hS hV

end Value

/-! ### What has no presentation or no diagram -/

/-- **A presentation without a diagram**: a coupon without arcs that stands far from the page. -/
theorem exists_isEmpty_diagram :
    ∃ (P : GGraph X x) (Q : SurgeryPresentation P), IsEmpty (ClosedBraidDiagram Q) := by
  have ha : (-2 : ℝ) < -(1 / 8) := by norm_num
  refine ⟨_, constantPresentation (Γ := flatCoupon ha) (flatCoupon_low ha)
    sphereCouponViewer_apply_two.ge x (nonempty_support_flatCoupon ha), ⟨fun D => ?_⟩⟩
  have hs : D.slots = 0 := by
    by_contra h
    rcases D.strand_mem ⟨0, Nat.pos_of_ne_zero h⟩ with h | h
    · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, h⟩ := mem_iUnion.1 h
      have h := congrFun (congrArg WithLp.ofLp (FieldTheoryResults.SurgeryHQFT.spaceSphere_injective h)) 0
      simp [flatBox, spacePoint, Braid.ClosedBraid.cyl, Braid.ClosedBraid.pagePos] at h
      have hc : 0 < Real.cos (Real.pi / 4 * (1 - 2 * t)) := by
        have := Real.pi_pos
        obtain ⟨h₀ : 0 ≤ t, h₁ : t ≤ 1⟩ := ht
        exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
      rcases h with h | h
      · linarith [hs.2]
      · exact hc.ne' h
    · exact (mem_iUnion.1 h).choose.elim0
  have h := D.coupon_eq (.inl (0 : Fin 1)) 0 ⟨by norm_num, by norm_num, by norm_num⟩
  have h := congrFun (congrArg WithLp.ofLp (FieldTheoryResults.SurgeryHQFT.spaceSphere_injective h)) 0
  simp [flatBox, drawnBox, boxEdge, spacePoint, Braid.ClosedBraid.cyl, Braid.ClosedBraid.pagePos,
    hs, Real.smoothTransition.zero_of_nonpos] at h
  have key : ∀ a b c : ℕ, (2 : ℝ) ≠ -(a / (4 * b) - 5 / 8) + -c := fun a b c => by
    have h₁ : (0 : ℝ) ≤ a / (4 * b) := by positivity
    have h₂ : (0 : ℝ) ≤ c := c.cast_nonneg
    linarith
  have key' : ∀ c : ℕ, (2 : ℝ) ≠ -(-(3 / 8)) + -c := fun c => by
    have h₂ : (0 : ℝ) ≤ c := c.cast_nonneg
    linarith
  split at h
  exacts [key _ _ _ h, key' _ h]

/-- **A manifold with a surgery presentation** is connected. -/
theorem preconnectedSpace {P : GGraph X x} (Q : SurgeryPresentation P) :
    PreconnectedSpace P.space.W :=
  preconnectedSpace_of_isSurgeryMap Q.isSurgeryMap

/-- **A manifold without a surgery presentation**: the disjoint union of two spheres. -/
theorem isEmpty_presentation_twoSpheres :
    IsEmpty (SurgeryPresentation (GGraph.ofXCobordism
      (sumCobordism (SphereCobordism.xCobordism x) (SphereCobordism.xCobordism x)))) := by
  refine ⟨fun Q => ?_⟩
  have : PreconnectedSpace (SphereCobordism.Sphere ⊕ SphereCobordism.Sphere) := preconnectedSpace Q
  let a : SphereCobordism.Sphere := sphereSurgery ⟨EuclideanSpace.single 0 1, by simp⟩
  have h : range Sum.inl = (univ : Set (SphereCobordism.Sphere ⊕ SphereCobordism.Sphere)) :=
    isClopen_range_inl.eq_univ ⟨_, a, rfl⟩
  obtain ⟨b, hb⟩ := h.symm ▸ mem_univ (Sum.inr a)
  exact Sum.inl_ne_inr hb

end FurtherTheory.GraphHQFT.SurgeryPresentationSanity
