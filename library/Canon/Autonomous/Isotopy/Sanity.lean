/-
Tests for planar isotopy of diagrams.
-/
import Canon.Autonomous.Isotopy
import Canon.Lemmas.Autonomous.BoxCrossing
import Canon.Lemmas.Autonomous.BoxOrder
import Canon.Lemmas.Autonomous.Congruence
import Canon.Lemmas.Autonomous.ExampleWires
import Canon.Lemmas.Autonomous.LegOrder
import Canon.Lemmas.Autonomous.Sweep.Numbers
import Canon.Lemmas.Autonomous.ZigZagLabel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Tests for planar isotopy

* Examples: a straight wire slides upwards, and the two sides of its rectangle move; a wire of
  three edges that turns back twice, a zig-zag, is pulled straight by a motion and is then
  redrawn with one edge; the zig-zag that turns the other way, whose middle edge has the winding
  number `-1`, is pulled straight as well, and so are the zig-zags of a wire with an odd winding
  number, the wire of a dual object; a box slides upwards with its two wires; a box
  without wires slides beside a wire, on its side of it; two boxes on two parallel wires slide
  along their wires and pass each other.
* Properties: planar isotopy is the least equivalence relation that contains the motions and the
  redrawings of one picture; planar isotopic diagrams have the same domain, the same codomain and
  the same morphism variables on their boxes; planar isotopy is compatible with drawing one
  diagram after another and with drawing one diagram above another.
* Winding numbers: a motion is determined by the movement of the points, a number changes only
  when its edge passes through the vertical, a picture that stands still is not relabelled, and
  there is no closed wire whose numbers could be shifted.
* Non-examples: wires with different object variables; a box on a wire and the wire alone, which
  have the same domain and codomain; boxes with different morphism variables; a box without
  wires above a wire and the same box below the wire, which have the same domain, the same
  codomain and the same box: the box does not cross the wire; two boxes `f, g : a → a` on one
  wire in the two orders, which have the same edges, inputs, outputs and morphism variables:
  planar isotopy sees the order of the boxes along a wire; two boxes `f, g : a → a` on two
  parallel wires and the same boxes with their wires exchanged, which have the same edges:
  planar isotopy sees which box lies on which wire; a box `f : a → a` on the upper and on the
  lower input leg of a box `m : a ⊗ a → a ⊗ a`, which have the same edges: planar isotopy sees
  the order of the legs of a box.
-/

namespace Autonomous.IsotopySanity

universe u

/-- A single wire `(a, 0)` running straight from left to right at the height `h`, in the
rectangle between `x = 0` and `x = 1`. -/
def wireAt (S : Signature.{u}) (a : S.Obj) (h : ℝ) : Diagram S where
  left := 0
  right := 1
  bottom := h - 1
  top := h + 1
  edges := [((0, h), (1, h), a, 0)]
  boxes := []
  ins := [(h, a, 0)]
  outs := [(h, a, 0)]
  left_lt_right := by norm_num
  bottom_lt_top := by linarith
  edges_nodup := by simp
  boxes_nodup := by simp
  edge_ne := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    simp [Edge.src, Edge.tgt]
  edge_runs := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    norm_num [Edge.src, Edge.tgt, Edge.num, Runs, Forward]
  edge_mem := by
    intro e he p hp
    simp only [List.mem_singleton] at he
    subst he
    rcases hp with rfl | rfl <;> norm_num [Edge.src, Edge.tgt]
  box_mem := by simp
  planar := by
    intro e he e' he' hne
    simp only [List.mem_singleton] at he he'
    exact absurd (he.trans he'.symm) hne
  box_planar := by simp
  joint_tgt := by
    intro e he h1 h2 _
    simp only [List.mem_singleton] at he
    subst he
    norm_num [Edge.tgt] at h2
  joint_src := by
    intro e he h1 h2 _
    simp only [List.mem_singleton] at he
    subst he
    norm_num [Edge.src] at h1
  tgt_inj := by
    intro e he e' he' _ _
    simp only [List.mem_singleton] at he he'
    exact he.trans he'.symm
  src_inj := by
    intro e he e' he' _ _
    simp only [List.mem_singleton] at he he'
    exact he.trans he'.symm
  joint_mem := by
    intro e he e' he' h
    simp only [List.mem_singleton] at he he'
    subst he he'
    norm_num [Edge.src, Edge.tgt] at h
  ins_sorted := by simp
  outs_sorted := by simp
  ins_edge := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨_, List.mem_singleton_self _, Or.inl rfl, rfl⟩
  outs_edge := by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨_, List.mem_singleton_self _, Or.inr rfl, rfl⟩
  edge_ins := by
    intro e he p hp h
    simp only [List.mem_singleton] at he
    subst he
    rcases hp with rfl | rfl
    · simp [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
    · norm_num [Edge.tgt] at h
  edge_outs := by
    intro e he p hp h
    simp only [List.mem_singleton] at he
    subst he
    rcases hp with rfl | rfl
    · norm_num [Edge.src] at h
    · simp [Edge.src, Edge.tgt, Edge.label, Edge.obj, Edge.num]
  box_side := by simp
  box_dom := by simp
  box_cod := by simp

/-- The wire `(a, 0)` drawn with three edges through the points `(0, 0)`, `(x, 0)`, `(1/2, y)`
and `(1, y)`, for `0 < x < 1` and `0 ≤ y < 1`, with `x < 1/2` when `y = 0`.  For `1/2 < x` the
middle edge runs to the left and has the winding number `1`: the wire turns back twice, a
zig-zag.  For `x ≤ 1/2` all three edges run forward with the number `0`.  The laws of a diagram
are those proved for `Diagram.zigzagWire`, which has the same data. -/
noncomputable def zigzag (S : Signature.{u}) (a : S.Obj) (x y : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 ≤ y) (hy1 : y < 1) (hxy : y = 0 → x < 1 / 2) : Diagram S :=
  { Diagram.zigzagWire S a x y hx hx1 hy hy1 hxy with
    left := 0
    right := 1
    bottom := -1
    top := 1
    edges := [((0, 0), (x, 0), a, 0), ((x, 0), (1 / 2, y), a, if x ≤ 1 / 2 then 0 else 1),
      ((1 / 2, y), (1, y), a, 0)]
    boxes := []
    ins := [(0, a, 0)]
    outs := [(y, a, 0)] }

/-- A box labelled by the morphism variable `f`, with the domain `a` and the codomain `b`, at the
point `(1/2, h)`: the wire `(a, 0)` runs from the left side to the box and the wire `(b, 0)` from
the box to the right side.  The laws of a diagram are those proved for `Diagram.boxWire`, which
has the same data. -/
noncomputable def boxAt (S : Signature.{u}) (f : S.Mor) (a b : S.Obj)
    (hdom : S.dom f = ObjTerm.var a) (hcod : S.cod f = ObjTerm.var b) (h : ℝ) : Diagram S :=
  { Diagram.boxWire S f a b hdom hcod h with
    left := 0
    right := 1
    bottom := h - 1
    top := h + 1
    edges := [((0, h), (1 / 2, h), a, 0), ((1 / 2, h), (1, h), b, 0)]
    boxes := [((1 / 2, h), f)]
    ins := [(h, a, 0)]
    outs := [(h, b, 0)] }

/-- The signature with one object variable `A` and one morphism variable `f : A → A`. -/
def loopSignature : Signature.{0} :=
  ⟨Unit, Unit, fun _ => ObjTerm.var (), fun _ => ObjTerm.var ()⟩

/-- The wire `(a, 0)` running straight from left to right at the height `0`, and beside it a box
labelled by the morphism variable `s`, whose domain and codomain are the unit: a box without
wires, at the point `(1/2, h)` with `h ≠ 0`.  The box is above the wire for `0 < h` and below it
for `h < 0`.  The laws of a diagram are those proved for `Diagram.scalarWire`, which has the same
data. -/
noncomputable def scalarBeside (S : Signature.{u}) (a : S.Obj) (s : S.Mor)
    (hdom : S.dom s = ObjTerm.unit) (hcod : S.cod s = ObjTerm.unit) (h : ℝ) (hh : h ≠ 0) :
    Diagram S :=
  { Diagram.scalarWire S a s hdom hcod h hh with
    left := 0
    right := 1
    bottom := -|h| - 1
    top := |h| + 1
    edges := [((0, 0), (1, 0), a, 0)]
    boxes := [((1 / 2, h), s)]
    ins := [(0, a, 0)]
    outs := [(0, a, 0)] }

/-- The signature with one object variable `A` and one morphism variable `s : I → I`, whose
domain and codomain are the unit. -/
def scalarSignature : Signature.{0} :=
  ⟨Unit, Unit, fun _ => ObjTerm.unit, fun _ => ObjTerm.unit⟩

/-! ### Continuous families of lists -/

/-- The family of empty lists is a continuous family. -/
theorem continuousFamily_nil (X : Type*) [TopologicalSpace X] (β : Type*) :
    ContinuousFamily fun _ : ℝ => ([] : List (X × β)) :=
  ⟨0, fun _ k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun _ _ => rfl⟩

/-- A continuous family stays one when an entry with a continuously moving position and a fixed
label is put in front. -/
theorem continuousFamily_cons {X : Type*} [TopologicalSpace X] {β : Type*} {p : ℝ → X} (b : β)
    {l : ℝ → List (X × β)} (hp : ContinuousOn p (Set.Icc 0 1)) (hl : ContinuousFamily l) :
    ContinuousFamily fun t => (p t, b) :: l t := by
  obtain ⟨n, x, c, hx, hl⟩ := hl
  refine ⟨n + 1, fun t => (Fin.cons (p t) (x t) : Fin (n + 1) → X),
    (Fin.cons b c : Fin (n + 1) → β), fun k => ?_, fun t ht => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) k
    · simpa using hp
    · simpa using hx i
  · beta_reduce
    rw [hl t ht, List.ofFn_succ]
    simp

/-- The labels of a continuous family are the same at the times `0` and `1`. -/
theorem continuousFamily_labels {X : Type*} [TopologicalSpace X] {β : Type*}
    {l : ℝ → List (X × β)} (h : ContinuousFamily l) :
    (l 0).map Prod.snd = (l 1).map Prod.snd := by
  obtain ⟨n, x, b, -, hl⟩ := h
  rw [hl 0 ⟨le_rfl, zero_le_one⟩, hl 1 ⟨zero_le_one, le_rfl⟩]
  simp [List.map_ofFn, Function.comp_def]

/-- A list whose label jumps is not a continuous family. -/
theorem not_continuousFamily_jump :
    ¬ ContinuousFamily fun t : ℝ => [((0 : ℝ), if t < 1 / 2 then false else true)] := by
  intro h
  have := continuousFamily_labels h
  norm_num at this

/-! ### Planar isotopy is the equivalence relation generated by redrawings and motions -/

/-- Diagrams that show the same picture are planar isotopic. -/
theorem planarIsotopic_of_samePicture {S : Signature.{u}} {D D' : Diagram S}
    (h : D.SamePicture D') : D.PlanarIsotopic D' :=
  Relation.EqvGen.rel _ _ (Or.inl h)

/-- The two ends of a motion are planar isotopic. -/
theorem planarIsotopic_of_moves {S : Signature.{u}} {D D' : Diagram S} (h : D.Moves D') :
    D.PlanarIsotopic D' :=
  Relation.EqvGen.rel _ _ (Or.inr h)

/-- Planar isotopy is an equivalence relation. -/
theorem planarIsotopic_equivalence (S : Signature.{u}) :
    Equivalence fun D D' : Diagram S => D.PlanarIsotopic D' :=
  ⟨fun D => Relation.EqvGen.refl D, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

/-- Planar isotopy is the least equivalence relation that contains the redrawings of one picture
and the motions. -/
theorem planarIsotopic_least {S : Signature.{u}} (r : Diagram S → Diagram S → Prop)
    (hr : Equivalence r) (h₁ : ∀ D D' : Diagram S, D.SamePicture D' → r D D')
    (h₂ : ∀ D D' : Diagram S, D.Moves D' → r D D') {D D' : Diagram S}
    (h : D.PlanarIsotopic D') : r D D' := by
  induction h with
  | rel D D' h => exact h.elim (h₁ D D') (h₂ D D')
  | refl D => exact hr.refl D
  | symm D D' _ ih => exact hr.symm ih
  | trans D D' D'' _ _ ih ih' => exact hr.trans ih ih'

/-! ### Invariants -/

/-- Planar isotopic diagrams have the same domain. -/
theorem planarIsotopic_dom {S : Signature.{u}} {D D' : Diagram S} (h : D.PlanarIsotopic D') :
    D.dom = D'.dom := by
  refine planarIsotopic_least (fun D D' => D.dom = D'.dom) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    ?_ ?_ h
  · intro D D' h
    exact congrArg (List.map Prod.snd) h.2.2.1
  · rintro D D' ⟨γ, ⟨-, -, -, -, -, -, hi, -⟩, rfl, rfl⟩
    exact continuousFamily_labels hi

/-- Planar isotopic diagrams have the same codomain. -/
theorem planarIsotopic_cod {S : Signature.{u}} {D D' : Diagram S} (h : D.PlanarIsotopic D') :
    D.cod = D'.cod := by
  refine planarIsotopic_least (fun D D' => D.cod = D'.cod) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    ?_ ?_ h
  · intro D D' h
    exact congrArg (List.map Prod.snd) h.2.2.2.1
  · rintro D D' ⟨γ, ⟨-, -, -, -, -, -, -, ho, -⟩, rfl, rfl⟩
    exact continuousFamily_labels ho

/-- Planar isotopic diagrams carry the same morphism variables on their boxes, each as often
in the one as in the other. -/
theorem planarIsotopic_boxes {S : Signature.{u}} {D D' : Diagram S}
    (h : D.PlanarIsotopic D') : (D.boxes.map Prod.snd).Perm (D'.boxes.map Prod.snd) := by
  refine planarIsotopic_least (fun D D' => (D.boxes.map Prod.snd).Perm (D'.boxes.map Prod.snd))
    ⟨fun _ => List.Perm.refl _, List.Perm.symm, List.Perm.trans⟩ ?_ ?_ h
  · intro D D' h
    exact ((List.perm_ext_iff_of_nodup (List.Nodup.of_map _ D.boxes_nodup)
      (List.Nodup.of_map _ D'.boxes_nodup)).2 h.2.2.2.2.1).map _
  · rintro D D' ⟨γ, ⟨-, -, -, -, -, hb, -, -⟩, rfl, rfl⟩
    exact List.Perm.of_eq (continuousFamily_labels hb)

/-- A motion keeps the number of edges. -/
theorem moves_edges_length {S : Signature.{u}} {D D' : Diagram S} (h : D.Moves D') :
    D.edges.length = D'.edges.length := by
  obtain ⟨γ, ⟨-, -, -, -, he, -⟩, rfl, rfl⟩ := h
  simpa using congrArg List.length (continuousFamily_labels he)

/-! ### A straight wire -/

/-- Sliding a straight wire upwards is a motion. -/
theorem moves_wireAt (S : Signature.{u}) (a : S.Obj) (h h' : ℝ) :
    (wireAt S a h).Moves (wireAt S a h') := by
  refine ⟨fun t => wireAt S a (h + t * (h' - h)),
    Diagram.PointsMove.isMotion ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact continuousOn_const
  · exact continuousOn_const
  · show ContinuousOn (fun t : ℝ => h + t * (h' - h) - 1) _
    fun_prop
  · show ContinuousOn (fun t : ℝ => h + t * (h' - h) + 1) _
    fun_prop
  · refine ⟨1, fun t _ => (((0 : ℝ), h + t * (h' - h)), ((1 : ℝ), h + t * (h' - h))),
      fun _ => a, fun _ => ?_, fun t _ => rfl⟩
    fun_prop
  · exact ⟨0, fun _ k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun t _ => rfl⟩
  · refine ⟨1, fun t _ => h + t * (h' - h), fun _ => (a, 0), fun _ => ?_, fun t _ => rfl⟩
    fun_prop
  · refine ⟨1, fun t _ => h + t * (h' - h), fun _ => (a, 0), fun _ => ?_, fun t _ => rfl⟩
    fun_prop
  · simp
  · simp

/-- Sliding a straight wire upwards is a planar isotopy. -/
theorem planarIsotopic_wireAt (S : Signature.{u}) (a : S.Obj) (h h' : ℝ) :
    (wireAt S a h).PlanarIsotopic (wireAt S a h') :=
  Relation.EqvGen.rel _ _ (Or.inr (moves_wireAt S a h h'))

/-- Straight wires at different heights are planar isotopic by a motion, but they do not show
the same picture. -/
theorem planarIsotopic_not_samePicture_wireAt (S : Signature.{u}) (a : S.Obj) {h h' : ℝ}
    (hne : h ≠ h') :
    (wireAt S a h).PlanarIsotopic (wireAt S a h') ∧
      ¬ (wireAt S a h).SamePicture (wireAt S a h') := by
  refine ⟨planarIsotopic_wireAt S a h h', fun hs => hne ?_⟩
  have h3 : [(h, a, (0 : ℤ))] = [(h', a, (0 : ℤ))] := hs.2.2.1
  simpa using h3

/-- Wires with different object variables are not planar isotopic. -/
theorem not_planarIsotopic_wireAt_of_ne (S : Signature.{u}) (a b : S.Obj) (h h' : ℝ)
    (hab : a ≠ b) : ¬ (wireAt S a h).PlanarIsotopic (wireAt S b h') := by
  intro hi
  have h3 : [(a, (0 : ℤ))] = [(b, (0 : ℤ))] := planarIsotopic_dom hi
  exact hab (by simpa using h3)

/-! ### The zig-zag -/

/-- Any zig-zag wire moves to any other: the two middle vertices slide, and the middle edge may
turn from running to the left, with the number `1`, to running forward, with the number `0`. -/
theorem moves_zigzag (S : Signature.{u}) (a : S.Obj) (x y x' y' : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 ≤ y) (hy1 : y < 1) (hxy : y = 0 → x < 1 / 2) (hx' : 0 < x') (hx1' : x' < 1)
    (hy' : 0 ≤ y') (hy1' : y' < 1) (hxy' : y' = 0 → x' < 1 / 2) :
    (zigzag S a x y hx hx1 hy hy1 hxy).Moves (zigzag S a x' y' hx' hx1' hy' hy1' hxy') := by
  have hX : Continuous fun t : ℝ => x + Diagram.unitClamp t * (x' - x) := by
    unfold Diagram.unitClamp
    fun_prop
  have hY : Continuous fun t : ℝ => y + Diagram.unitClamp t * (y' - y) := by
    unfold Diagram.unitClamp
    fun_prop
  refine ⟨Diagram.zigzagPath S a x y x' y' hx hx1 hy hy1 hxy hx' hx1' hy' hy1' hxy',
    Diagram.PointsMove.isMotion ⟨continuousOn_const, continuousOn_const, continuousOn_const,
      continuousOn_const, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show ContinuousFamily fun t : ℝ =>
      ((((0 : ℝ), (0 : ℝ)), (x + Diagram.unitClamp t * (x' - x), (0 : ℝ))), a) ::
      (((x + Diagram.unitClamp t * (x' - x), (0 : ℝ)),
        ((1 / 2 : ℝ), y + Diagram.unitClamp t * (y' - y))), a) ::
      ((((1 / 2 : ℝ), y + Diagram.unitClamp t * (y' - y)),
        ((1 : ℝ), y + Diagram.unitClamp t * (y' - y))), a) :: []
    refine continuousFamily_cons a (Continuous.continuousOn ?_) (continuousFamily_cons a
      (Continuous.continuousOn ?_) (continuousFamily_cons a (Continuous.continuousOn ?_)
      (continuousFamily_nil _ _)))
    all_goals fun_prop
  · exact continuousFamily_nil _ _
  · exact continuousFamily_cons (a, 0) continuousOn_const (continuousFamily_nil _ _)
  · exact continuousFamily_cons (a, 0) hY.continuousOn (continuousFamily_nil _ _)
  · exact Diagram.zigzagPath_zero S a x y x' y' hx hx1 hy hy1 hxy hx' hx1' hy' hy1' hxy'
  · exact Diagram.zigzagPath_one S a x y x' y' hx hx1 hy hy1 hxy hx' hx1' hy' hy1' hxy'

/-- A zig-zag wire at the height `0` is a straight wire drawn with three edges: it shows the same
picture as the wire drawn with one edge. -/
theorem samePicture_zigzag_wireAt (S : Signature.{u}) (a : S.Obj) (x : ℝ) (hx : 0 < x)
    (hx1 : x < 1) (hy : (0 : ℝ) ≤ 0) (hy1 : (0 : ℝ) < 1) (hxy : (0 : ℝ) = 0 → x < 1 / 2) :
    (zigzag S a x 0 hx hx1 hy hy1 hxy).SamePicture (wireAt S a 0) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl, Diagram.zigzagWire_flat_points S a hx hx1 hy hy1 hxy⟩

/-- The straight wire drawn with three edges and the straight wire drawn with one edge are
planar isotopic, since they show the same picture, but the one does not move to the other: a
motion keeps the number of edges. -/
theorem planarIsotopic_not_moves_zigzag_wireAt (S : Signature.{u}) (a : S.Obj) (x : ℝ)
    (hx : 0 < x) (hx1 : x < 1) (hy : (0 : ℝ) ≤ 0) (hy1 : (0 : ℝ) < 1)
    (hxy : (0 : ℝ) = 0 → x < 1 / 2) :
    (zigzag S a x 0 hx hx1 hy hy1 hxy).PlanarIsotopic (wireAt S a 0) ∧
      ¬ (zigzag S a x 0 hx hx1 hy hy1 hxy).Moves (wireAt S a 0) := by
  refine ⟨planarIsotopic_of_samePicture (samePicture_zigzag_wireAt S a x hx hx1 hy hy1 hxy),
    fun hm => ?_⟩
  have h3 : (3 : ℕ) = 1 := moves_edges_length hm
  norm_num at h3

/-- Every zig-zag wire is planar isotopic to every straight wire: the zig-zag is pulled straight
by a motion, the straight wire with three edges is redrawn with one edge, and this wire slides
to the height `h`. -/
theorem planarIsotopic_zigzag_wireAt (S : Signature.{u}) (a : S.Obj) (x y : ℝ) (hx : 0 < x)
    (hx1 : x < 1) (hy : 0 ≤ y) (hy1 : y < 1) (hxy : y = 0 → x < 1 / 2) (h : ℝ) :
    (zigzag S a x y hx hx1 hy hy1 hxy).PlanarIsotopic (wireAt S a h) := by
  have h1 : (zigzag S a x y hx hx1 hy hy1 hxy).PlanarIsotopic
      (zigzag S a (1 / 4) 0 (by norm_num) (by norm_num) le_rfl one_pos (fun _ => by norm_num)) :=
    planarIsotopic_of_moves (moves_zigzag S a x y (1 / 4) 0 hx hx1 hy hy1 hxy _ _ _ _ _)
  have h2 := planarIsotopic_of_samePicture (samePicture_zigzag_wireAt S a (1 / 4)
    (by norm_num) (by norm_num) le_rfl one_pos (fun _ => by norm_num))
  exact Relation.EqvGen.trans _ _ _ h1
    (Relation.EqvGen.trans _ _ _ h2 (planarIsotopic_wireAt S a 0 h))

/-- The zig-zag through the points `(0, 0)`, `(3/4, 0)`, `(1/2, 1/2)` and `(1, 1/2)`, whose
middle edge runs to the left, is planar isotopic to the straight wire at the height `0`. -/
theorem planarIsotopic_zigzag_three_quarters (S : Signature.{u}) (a : S.Obj) :
    (zigzag S a (3 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).PlanarIsotopic (wireAt S a 0) :=
  planarIsotopic_zigzag_wireAt S a (3 / 4) (1 / 2) _ _ _ _ _ 0

/-! ### A box on a wire -/

/-- A box slides upwards with its two wires. -/
theorem moves_boxAt (S : Signature.{u}) (f : S.Mor) (a b : S.Obj)
    (hdom : S.dom f = ObjTerm.var a) (hcod : S.cod f = ObjTerm.var b) (h h' : ℝ) :
    (boxAt S f a b hdom hcod h).Moves (boxAt S f a b hdom hcod h') := by
  refine ⟨fun t => boxAt S f a b hdom hcod (h + t * (h' - h)),
    Diagram.PointsMove.isMotion
      ⟨continuousOn_const, continuousOn_const, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show ContinuousOn (fun t : ℝ => h + t * (h' - h) - 1) _
    fun_prop
  · show ContinuousOn (fun t : ℝ => h + t * (h' - h) + 1) _
    fun_prop
  · show ContinuousFamily fun t : ℝ =>
      ((((0 : ℝ), h + t * (h' - h)), ((1 / 2 : ℝ), h + t * (h' - h))), a) ::
      ((((1 / 2 : ℝ), h + t * (h' - h)), ((1 : ℝ), h + t * (h' - h))), b) :: []
    refine continuousFamily_cons a ?_ (continuousFamily_cons b ?_ (continuousFamily_nil _ _))
    all_goals fun_prop
  · show ContinuousFamily fun t : ℝ => (((1 / 2 : ℝ), h + t * (h' - h)), f) :: []
    refine continuousFamily_cons f ?_ (continuousFamily_nil _ _)
    fun_prop
  · show ContinuousFamily fun t : ℝ => (h + t * (h' - h), (a, (0 : ℤ))) :: []
    refine continuousFamily_cons (a, 0) ?_ (continuousFamily_nil _ _)
    fun_prop
  · show ContinuousFamily fun t : ℝ => (h + t * (h' - h), (b, (0 : ℤ))) :: []
    refine continuousFamily_cons (b, 0) ?_ (continuousFamily_nil _ _)
    fun_prop
  · simp
  · simp

/-- A box that slides upwards with its two wires stays in its planar isotopy class. -/
theorem planarIsotopic_boxAt (S : Signature.{u}) (f : S.Mor) (a b : S.Obj)
    (hdom : S.dom f = ObjTerm.var a) (hcod : S.cod f = ObjTerm.var b) (h h' : ℝ) :
    (boxAt S f a b hdom hcod h).PlanarIsotopic (boxAt S f a b hdom hcod h') :=
  planarIsotopic_of_moves (moves_boxAt S f a b hdom hcod h h')

/-- Over the signature with one morphism variable `f : A → A`, the box `f` on a wire at one
height is planar isotopic to the box on a wire at another height. -/
theorem planarIsotopic_boxAt_loop (h h' : ℝ) :
    (boxAt loopSignature () () () rfl rfl h).PlanarIsotopic
      (boxAt loopSignature () () () rfl rfl h') :=
  planarIsotopic_boxAt loopSignature () () () rfl rfl h h'

/-- A box `f : a → a` on a wire and the wire `a` alone have the same domain and the same
codomain, but they are not planar isotopic. -/
theorem not_planarIsotopic_boxAt_wireAt (S : Signature.{u}) (f : S.Mor) (a : S.Obj)
    (hdom : S.dom f = ObjTerm.var a) (hcod : S.cod f = ObjTerm.var a) (h h' : ℝ) :
    (boxAt S f a a hdom hcod h).dom = (wireAt S a h').dom ∧
      (boxAt S f a a hdom hcod h).cod = (wireAt S a h').cod ∧
      ¬ (boxAt S f a a hdom hcod h).PlanarIsotopic (wireAt S a h') := by
  refine ⟨rfl, rfl, fun hi => ?_⟩
  have h3 : List.Perm [f] [] := planarIsotopic_boxes hi
  simpa using h3.length_eq

/-- Over the signature with one morphism variable `f : A → A`, the box `f` on a wire is not
planar isotopic to the wire alone. -/
theorem not_planarIsotopic_boxAt_loop (h h' : ℝ) :
    ¬ (boxAt loopSignature () () () rfl rfl h).PlanarIsotopic (wireAt loopSignature () h') :=
  (not_planarIsotopic_boxAt_wireAt loopSignature () () rfl rfl h h').2.2

/-- Boxes with different morphism variables on the same wires are not planar isotopic. -/
theorem not_planarIsotopic_boxAt_of_ne (S : Signature.{u}) (f g : S.Mor) (a b : S.Obj)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var b)
    (hg : S.dom g = ObjTerm.var a) (hg' : S.cod g = ObjTerm.var b) (h h' : ℝ) (hfg : f ≠ g) :
    ¬ (boxAt S f a b hf hf' h).PlanarIsotopic (boxAt S g a b hg hg' h') := by
  intro hi
  have h3 : List.Perm [f] [g] := planarIsotopic_boxes hi
  exact hfg (by simpa using h3)

/-! ### A box beside a wire -/

/-- A box without wires slides beside a wire, from one height to another on the same side of the
wire. -/
theorem moves_scalarBeside (S : Signature.{u}) (a : S.Obj) (s : S.Mor)
    (hdom : S.dom s = ObjTerm.unit) (hcod : S.cod s = ObjTerm.unit) {h h' : ℝ} (hh : h ≠ 0)
    (hh' : h' ≠ 0) (hs : 0 < h * h') :
    (scalarBeside S a s hdom hcod h hh).Moves (scalarBeside S a s hdom hcod h' hh') := by
  have hH : Continuous fun t : ℝ => h + Diagram.unitClamp t * (h' - h) := by
    unfold Diagram.unitClamp
    fun_prop
  refine ⟨Diagram.scalarWirePath S a s hdom hcod h h' hs,
    Diagram.PointsMove.isMotion
      ⟨continuousOn_const, continuousOn_const, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show ContinuousOn (fun t : ℝ => -|h + Diagram.unitClamp t * (h' - h)| - 1) _
    exact ((continuous_abs.comp hH).neg.sub continuous_const).continuousOn
  · show ContinuousOn (fun t : ℝ => |h + Diagram.unitClamp t * (h' - h)| + 1) _
    exact ((continuous_abs.comp hH).add continuous_const).continuousOn
  · show ContinuousFamily fun _ : ℝ => ((((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))), a) :: []
    exact continuousFamily_cons a continuousOn_const (continuousFamily_nil _ _)
  · show ContinuousFamily fun t : ℝ =>
      (((1 / 2 : ℝ), h + Diagram.unitClamp t * (h' - h)), s) :: []
    refine continuousFamily_cons s (Continuous.continuousOn ?_) (continuousFamily_nil _ _)
    fun_prop
  · exact continuousFamily_cons (a, 0) continuousOn_const (continuousFamily_nil _ _)
  · exact continuousFamily_cons (a, 0) continuousOn_const (continuousFamily_nil _ _)
  · exact Diagram.scalarWirePath_zero S a s hdom hcod h h' hs hh
  · exact Diagram.scalarWirePath_one S a s hdom hcod h h' hs hh'

/-- Over the signature with one object variable `A` and one morphism variable `s : I → I`: the
box `s` above the wire `A` and the box `s` below the wire have the same domain, the same
codomain and the same morphism variable on their boxes, but they are not planar isotopic.  The
box does not cross the wire. -/
theorem not_planarIsotopic_scalarBeside :
    (scalarBeside scalarSignature () () rfl rfl 2 two_ne_zero).dom =
        (scalarBeside scalarSignature () () rfl rfl (-2) (neg_ne_zero.2 two_ne_zero)).dom ∧
      (scalarBeside scalarSignature () () rfl rfl 2 two_ne_zero).cod =
        (scalarBeside scalarSignature () () rfl rfl (-2) (neg_ne_zero.2 two_ne_zero)).cod ∧
      (scalarBeside scalarSignature () () rfl rfl 2 two_ne_zero).boxes.map Prod.snd =
        (scalarBeside scalarSignature () () rfl rfl (-2)
          (neg_ne_zero.2 two_ne_zero)).boxes.map Prod.snd ∧
      ¬ (scalarBeside scalarSignature () () rfl rfl 2 two_ne_zero).PlanarIsotopic
        (scalarBeside scalarSignature () () rfl rfl (-2) (neg_ne_zero.2 two_ne_zero)) :=
  ⟨rfl, rfl, rfl,
    Diagram.not_planarIsotopic_scalarWire scalarSignature () () rfl rfl fun _ => rfl⟩

/-- Over the signature with one object variable `A` and one morphism variable `s : I → I`, the
box `s` beside the wire `A` at the height `h` and the box `s` beside the wire at the height `h'`
are planar isotopic exactly when they lie on the same side of the wire. -/
theorem planarIsotopic_scalarBeside_iff {h h' : ℝ} (hh : h ≠ 0) (hh' : h' ≠ 0) :
    (scalarBeside scalarSignature () () rfl rfl h hh).PlanarIsotopic
        (scalarBeside scalarSignature () () rfl rfl h' hh') ↔ 0 < h * h' := by
  have key : ∀ {x y : ℝ} (hx : 0 < x) (hy : y < 0),
      ¬ (scalarBeside scalarSignature () () rfl rfl x hx.ne').PlanarIsotopic
        (scalarBeside scalarSignature () () rfl rfl y hy.ne) := by
    intro x y hx hy hi
    have h1 := planarIsotopic_of_moves (moves_scalarBeside scalarSignature () () rfl rfl
      two_ne_zero hx.ne' (mul_pos two_pos hx))
    have h2 := planarIsotopic_of_moves (moves_scalarBeside scalarSignature () () rfl rfl
      hy.ne (neg_ne_zero.2 two_ne_zero) (by nlinarith))
    exact not_planarIsotopic_scalarBeside.2.2.2
      (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ hi h2))
  constructor
  · intro hi
    by_contra hneg
    have hlt : h * h' < 0 := lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero hh hh')
    rcases mul_neg_iff.1 hlt with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact key hx hy hi
    · exact key hy hx (Relation.EqvGen.symm _ _ hi)
  · intro hs
    exact planarIsotopic_of_moves (moves_scalarBeside scalarSignature () () rfl rfl hh hh' hs)

/-! ### Two boxes on one wire -/

/-- Two boxes on one wire in the two orders are not planar isotopic.  For distinct morphism
variables `f, g : a → a`, the wire `(a, 0)` drawn from `(0, 0)` to `(4, 0)` with the box `f` at
`(1, 0)` and the box `g` at `(3, 0)` is not planar isotopic to the same wire with `g` at
`(1, 0)` and `f` at `(3, 0)`, although the two diagrams have the same edges, the same inputs
and outputs, and the same morphism variables on their boxes. -/
theorem not_planarIsotopic_boxes_swap (S : Signature.{u}) (f g : S.Mor) (a : S.Obj)
    (hfg : f ≠ g) (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hg : S.dom g = ObjTerm.var a) (hg' : S.cod g = ObjTerm.var a) :
    ∃ F F' : Diagram S, ¬ F.PlanarIsotopic F' ∧
      F.boxes = [((1, 0), f), ((3, 0), g)] ∧ F'.boxes = [((1, 0), g), ((3, 0), f)] ∧
      F'.edges = F.edges ∧ F'.ins = F.ins ∧ F'.outs = F.outs ∧
      F.edges = [((0, 0), (1, 0), a, 0), ((1, 0), (2, 0), a, 0), ((2, 0), (3, 0), a, 0),
        ((3, 0), (4, 0), a, 0)] ∧
      F.ins = [(0, a, 0)] ∧ F.outs = [(0, a, 0)] :=
  Diagram.exists_not_planarIsotopic_boxes_swap hfg hf hf' hg hg'

/-- The signature with one object variable `A` and two morphism variables `f, g : A → A`, named
`true` and `false`. -/
def twoLoopSignature : Signature.{0} :=
  ⟨Unit, Bool, fun _ => ObjTerm.var (), fun _ => ObjTerm.var ()⟩

/-- Over the signature with two morphism variables `f, g : A → A`, the diagram of `f` followed
by `g` on one wire and the diagram of `g` followed by `f` have the same domain, the same
codomain and the same morphism variables on their boxes, up to their order, but they are not
planar isotopic: planar isotopy sees the order of the boxes along a wire. -/
theorem exists_not_planarIsotopic_twoLoop :
    ∃ F F' : Diagram twoLoopSignature, F.dom = F'.dom ∧ F.cod = F'.cod ∧
      (F.boxes.map Prod.snd).Perm (F'.boxes.map Prod.snd) ∧ ¬ F.PlanarIsotopic F' := by
  obtain ⟨F, F', hn, hb, hb', -, hi, ho, -⟩ :=
    not_planarIsotopic_boxes_swap twoLoopSignature true false () (fun h => Bool.noConfusion h) rfl
      rfl rfl rfl
  refine ⟨F, F', ?_, ?_, ?_, hn⟩
  · rw [Diagram.dom, Diagram.dom, hi]
  · rw [Diagram.cod, Diagram.cod, ho]
  · rw [hb, hb']
    exact List.Perm.swap _ _ _

/-! ### The zig-zag that turns the other way -/

/-- The zig-zag that turns the other way is pulled straight.  Between the sides `x = 0` and
`x = 1`, let the point `p` lie above the height `0` and the point `q` below it, both less than
one unit away from it, with `q` to the left of `p`.  The wire `(a, 0)` through the points
`(0, 0)`, `p`, `q` and `(1, 0)` turns clockwise at `p` and counterclockwise at `q`: its middle
edge runs to the left with the winding number `-1`, where the middle edge of the zig-zag above
has the number `1`.  This diagram is planar isotopic to the straight wire at the height `0`. -/
theorem planarIsotopic_zagzig_wireAt (S : Signature.{u}) (a : S.Obj) {p q : ℝ × ℝ}
    (hq₀ : 0 < q.1) (hqp : q.1 < p.1) (hp₁ : p.1 < 1) (hp : 0 < p.2) (hp' : p.2 < 1)
    (hq : q.2 < 0) (hq' : -1 < q.2) :
    ∃ Z : Diagram S, Z.left = 0 ∧ Z.right = 1 ∧
      Z.edges = [((0, 0), p, a, 0), (p, q, a, -1), (q, (1, 0), a, 0)] ∧ Z.boxes = [] ∧
      Z.ins = [(0, a, 0)] ∧ Z.outs = [(0, a, 0)] ∧ Z.PlanarIsotopic (wireAt S a 0) := by
  obtain ⟨Z, h1, h2, h3, h4, h5, h6, h7⟩ :=
    Diagram.exists_planarIsotopic_zag a hq₀ hqp hp₁ hp hp' hq hq'
  exact ⟨Z, h1, h2, h3, h4, h5, h6, h7 (wireAt S a 0) rfl rfl rfl rfl rfl rfl⟩

/-! ### Zig-zags of wires of dual objects -/

/-- A zig-zag of a wire of a dual object is pulled straight.  A wire with an odd winding number
`n`, such as the wire `(a, 1)` of a right dual or the wire `(a, -1)` of a left dual, is directed
from the right side to the left side.  Between the sides `x = 0` and `x = 1`, let the point `p`
lie below the height `0` and the point `q` above it, both less than one unit away from it, with
`q` to the left of `p`.  The wire `(a, n)` from `(1, 0)` through `q` and `p` to `(0, 0)` turns
counterclockwise at `q` and clockwise at `p`: its middle edge runs to the right with the winding
number `n + 1`.  There is such a diagram `Z`, and it is planar isotopic to a diagram `W` of the
straight wire `(a, n)` from `(1, 0)` to `(0, 0)`. -/
theorem planarIsotopic_zigzag_odd (S : Signature.{u}) (a : S.Obj) {n : ℤ} (hn : Odd n)
    {p q : ℝ × ℝ} (hq₀ : 0 < q.1) (hqp : q.1 < p.1) (hp₁ : p.1 < 1) (hp : -1 < p.2)
    (hp' : p.2 < 0) (hq : 0 < q.2) (hq' : q.2 < 1) :
    ∃ Z W : Diagram S, Z.PlanarIsotopic W ∧ Z.left = 0 ∧ Z.right = 1 ∧
      Z.edges = [(p, (0, 0), a, n), (q, p, a, n + 1), ((1, 0), q, a, n)] ∧ Z.boxes = [] ∧
      Z.ins = [(0, a, n)] ∧ Z.outs = [(0, a, n)] ∧
      W.left = 0 ∧ W.right = 1 ∧ W.edges = [((1, 0), (0, 0), a, n)] ∧ W.boxes = [] ∧
      W.ins = [(0, a, n)] ∧ W.outs = [(0, a, n)] := by
  obtain ⟨Z, W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    Diagram.exists_planarIsotopic_zz (S := S) (a, n) hq₀ hqp hp₁ hp (by linarith) (by linarith)
      hq' (Or.inl ⟨hp', hq⟩)
  have hn' : ¬ Even n := Int.not_even_iff_odd.2 hn
  have hm : Diagram.zzMid ((a, n) : S.Obj × ℤ) p q = (q, p, a, n + 1) := by
    rw [Diagram.zzMid, if_pos (Or.inl hqp), if_pos (hp'.trans hq)]
    exact mkEdge_of_even _ _ _ hn.add_one
  refine ⟨Z, W, h13, h1, h2, h3.trans ?_, h4, h5, h6, h7, h8, h9.trans ?_, h10, h11, h12⟩
  · rw [hm, mkEdge_of_not_even _ _ _ hn', mkEdge_of_not_even _ _ _ hn']
  · rw [mkEdge_of_not_even _ _ _ hn']

/-- The zig-zag of a wire of a dual object that turns the other way is pulled straight as well.
With the point `p` above the height `0` and the point `q` below it, the wire `(a, n)` with an
odd winding number `n`, from `(1, 0)` through `q` and `p` to `(0, 0)`, turns clockwise at `q` and
counterclockwise at `p`: its middle edge runs to the right with the winding number `n - 1`. -/
theorem planarIsotopic_zagzig_odd (S : Signature.{u}) (a : S.Obj) {n : ℤ} (hn : Odd n)
    {p q : ℝ × ℝ} (hq₀ : 0 < q.1) (hqp : q.1 < p.1) (hp₁ : p.1 < 1) (hp : 0 < p.2)
    (hp' : p.2 < 1) (hq : -1 < q.2) (hq' : q.2 < 0) :
    ∃ Z W : Diagram S, Z.PlanarIsotopic W ∧ Z.left = 0 ∧ Z.right = 1 ∧
      Z.edges = [(p, (0, 0), a, n), (q, p, a, n - 1), ((1, 0), q, a, n)] ∧ Z.boxes = [] ∧
      Z.ins = [(0, a, n)] ∧ Z.outs = [(0, a, n)] ∧
      W.left = 0 ∧ W.right = 1 ∧ W.edges = [((1, 0), (0, 0), a, n)] ∧ W.boxes = [] ∧
      W.ins = [(0, a, n)] ∧ W.outs = [(0, a, n)] := by
  obtain ⟨Z, W, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    Diagram.exists_planarIsotopic_zz (S := S) (a, n) hq₀ hqp hp₁ (by linarith) hp' hq
      (by linarith) (Or.inr ⟨hq', hp⟩)
  have hn' : ¬ Even n := Int.not_even_iff_odd.2 hn
  have hm : Diagram.zzMid ((a, n) : S.Obj × ℤ) p q = (q, p, a, n - 1) := by
    rw [Diagram.zzMid, if_pos (Or.inl hqp), if_neg (not_lt.2 (hq'.trans hp).le),
      ← sub_eq_add_neg]
    exact mkEdge_of_even _ _ _ (Int.even_sub_one.2 hn')
  refine ⟨Z, W, h13, h1, h2, h3.trans ?_, h4, h5, h6, h7, h8, h9.trans ?_, h10, h11, h12⟩
  · rw [hm, mkEdge_of_not_even _ _ _ hn', mkEdge_of_not_even _ _ _ hn']
  · rw [mkEdge_of_not_even _ _ _ hn']

/-! ### Two boxes on two parallel wires -/

/-- The four edges of two parallel wires between the sides `x = 0` and `x = 2`: a wire at the
height `3` with a vertex at `(ξ, 3)`, labelled `(a, 0)` on the left of the vertex and `(a', 0)`
on its right, and a wire at the height `0` with a vertex at `(ξ', 0)`, labelled `(b, 0)` on the
left of the vertex and `(b', 0)` on its right. -/
def parallelEdges {α : Type u} (a a' b b' : α) (ξ ξ' : ℝ) : List (Edge α) :=
  [((0, 3), (ξ, 3), a, 0), ((ξ, 3), (2, 3), a', 0), ((0, 0), (ξ', 0), b, 0),
    ((ξ', 0), (2, 0), b', 0)]

/-- Two boxes on two parallel wires slide along their wires, independently of each other.
Between the sides `x = 0` and `x = 2`, let the box `f : a → a'` lie at the point `(ξ, 3)` of a
wire drawn at the height `3`, and the box `g : b → b'` at the point `(ξ', 0)` of a wire drawn at
the height `0`.  This diagram is planar isotopic, by one motion, to the diagram with the boxes
at `(ζ, 3)` and `(ζ', 0)`, for all abscissas strictly between the sides.  So a box on the left
of the other box may come to lie on its right. -/
theorem planarIsotopic_boxes_parallel (S : Signature.{u}) (f g : S.Mor) (a a' b b' : S.Obj)
    (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a')
    (hg : S.dom g = ObjTerm.var b) (hg' : S.cod g = ObjTerm.var b') {ξ ξ' ζ ζ' : ℝ}
    (h₀ : 0 < ξ) (h₁ : ξ < 2) (h₀' : 0 < ξ') (h₁' : ξ' < 2) (k₀ : 0 < ζ) (k₁ : ζ < 2)
    (k₀' : 0 < ζ') (k₁' : ζ' < 2) :
    ∃ F F' : Diagram S, F.PlanarIsotopic F' ∧ F.Moves F' ∧
      F.edges = parallelEdges a a' b b' ξ ξ' ∧ F.boxes = [((ξ, 3), f), ((ξ', 0), g)] ∧
      F'.edges = parallelEdges a a' b b' ζ ζ' ∧ F'.boxes = [((ζ, 3), f), ((ζ', 0), g)] ∧
      F.ins = [(3, a, 0), (0, b, 0)] ∧ F.outs = [(3, a', 0), (0, b', 0)] ∧
      F'.ins = F.ins ∧ F'.outs = F.outs := by
  obtain ⟨-, -, e, bx, i, o⟩ := Diagram.twoBoxes_data hf hf' hg hg' h₀ h₁ h₀' h₁'
  obtain ⟨-, -, e', bx', i', o'⟩ := Diagram.twoBoxes_data hf hf' hg hg' k₀ k₁ k₀' k₁'
  have hm := Diagram.twoBoxes_moves hf hf' hg hg' h₀ h₁ h₀' h₁' k₀ k₁ k₀' k₁'
  exact ⟨_, _, planarIsotopic_of_moves hm, hm, e, bx, e', bx', i, o, i'.trans i.symm,
    o'.trans o.symm⟩

/-- The interchange of two boxes.  Over the signature with two morphism variables
`f, g : A → A`, the diagram with the box `f` at the point `(1/2, 3)` of the upper wire and the
box `g` at the point `(3/2, 0)` of the lower wire, where `f` is on the left of `g`, is planar
isotopic to the diagram with `f` at `(3/2, 3)` and `g` at `(1/2, 0)`, where `f` is on the right
of `g`. -/
theorem planarIsotopic_boxes_interchange :
    ∃ F F' : Diagram twoLoopSignature, F.PlanarIsotopic F' ∧
      F.boxes = [((1 / 2, 3), true), ((3 / 2, 0), false)] ∧
      F'.boxes = [((3 / 2, 3), true), ((1 / 2, 0), false)] ∧
      F.edges = parallelEdges () () () () (1 / 2) (3 / 2) ∧
      F'.edges = parallelEdges () () () () (3 / 2) (1 / 2) := by
  obtain ⟨F, F', hi, -, e, bx, e', bx', -⟩ :=
    planarIsotopic_boxes_parallel twoLoopSignature true false () () () () rfl rfl rfl rfl
      (ξ := 1 / 2) (ξ' := 3 / 2) (ζ := 3 / 2) (ζ' := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨F, F', hi, bx, bx', e, e'⟩

/-- Two boxes on two parallel wires do not exchange their wires.  For distinct morphism
variables `f, g : a → a`, the diagram with the box `f` at the point `(ξ, 3)` of the upper wire
and the box `g` at the point `(ξ', 0)` of the lower wire is not planar isotopic to the diagram
with `g` at `(ζ, 3)` on the upper wire and `f` at `(ζ', 0)` on the lower wire, wherever the
boxes lie along their wires.  For `ζ = ξ` and `ζ' = ξ'` the two diagrams have the same edges. -/
theorem not_planarIsotopic_boxes_exchange (S : Signature.{u}) (f g : S.Mor) (a : S.Obj)
    (hfg : f ≠ g) (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hg : S.dom g = ObjTerm.var a) (hg' : S.cod g = ObjTerm.var a) {ξ ξ' ζ ζ' : ℝ}
    (h₀ : 0 < ξ) (h₁ : ξ < 2) (h₀' : 0 < ξ') (h₁' : ξ' < 2) (k₀ : 0 < ζ) (k₁ : ζ < 2)
    (k₀' : 0 < ζ') (k₁' : ζ' < 2) :
    ∃ F F' : Diagram S, ¬ F.PlanarIsotopic F' ∧
      F.boxes = [((ξ, 3), f), ((ξ', 0), g)] ∧ F'.boxes = [((ζ, 3), g), ((ζ', 0), f)] ∧
      F.edges = parallelEdges a a a a ξ ξ' ∧ F'.edges = parallelEdges a a a a ζ ζ' ∧
      F.ins = [(3, a, 0), (0, a, 0)] ∧ F.outs = [(3, a, 0), (0, a, 0)] ∧
      F'.ins = F.ins ∧ F'.outs = F.outs := by
  obtain ⟨-, -, e, bx, i, o⟩ := Diagram.twoBoxes_data hf hf' hg hg' h₀ h₁ h₀' h₁'
  obtain ⟨-, -, e', bx', i', o'⟩ := Diagram.twoBoxes_data hg hg' hf hf' k₀ k₁ k₀' k₁'
  exact ⟨_, _, Diagram.not_planarIsotopic_twoBoxes_swap hfg hf hf' hg hg' h₀ h₁ h₀' h₁' k₀ k₁ k₀'
    k₁', bx, bx', e, e', i, o, i'.trans i.symm, o'.trans o.symm⟩

/-- Over the signature with two morphism variables `f, g : A → A`, the diagram with the box `f`
on the upper wire and the box `g` on the lower wire and the diagram with `g` on the upper wire
and `f` on the lower wire have the same edges, the same domain, the same codomain and the same
morphism variables on their boxes, up to their order, but they are not planar isotopic: planar
isotopy sees which box lies on which wire. -/
theorem exists_not_planarIsotopic_twoLoop_parallel :
    ∃ F F' : Diagram twoLoopSignature, F.edges = F'.edges ∧ F.dom = F'.dom ∧ F.cod = F'.cod ∧
      (F.boxes.map Prod.snd).Perm (F'.boxes.map Prod.snd) ∧ ¬ F.PlanarIsotopic F' := by
  obtain ⟨F, F', hn, hb, hb', e, e', -, -, hi, ho⟩ :=
    not_planarIsotopic_boxes_exchange twoLoopSignature true false ()
      (fun h => Bool.noConfusion h) rfl rfl rfl rfl (ξ := 1) (ξ' := 1) (ζ := 1) (ζ' := 1)
      one_pos one_lt_two one_pos one_lt_two one_pos one_lt_two one_pos one_lt_two
  refine ⟨F, F', e.trans e'.symm, ?_, ?_, ?_, hn⟩
  · rw [Diagram.dom, Diagram.dom, hi]
  · rw [Diagram.cod, Diagram.cod, ho]
  · rw [hb, hb']
    exact List.Perm.swap _ _ _

/-! ### A box on a leg of another box -/

/-- The signature with one object variable `A` and two morphism variables, `f : A → A`
(`false`) and `m : A ⊗ A → A ⊗ A` (`true`). -/
def twoLegSignature : Signature.{0} :=
  ⟨Unit, Bool, fun b => if b then .tensor (.var ()) (.var ()) else .var (),
    fun b => if b then .tensor (.var ()) (.var ()) else .var ()⟩

/-- The eight edges of two wires `(a, 0)` that run from the left side `x = 0`, at the heights
`3` and `0`, through the vertices `(1, 3)` and `(2, 3)`, and `(1, 0)` and `(2, 0)`, to the point
`(3, 3/2)`, and of two wires `(a, 0)` that run from this point to the right side `x = 4`, at the
heights `3` and `0`. -/
noncomputable def legEdges {α : Type u} (a : α) : List (Edge α) :=
  [((0, 3), (1, 3), a, 0), ((1, 3), (2, 3), a, 0), ((0, 0), (1, 0), a, 0),
    ((1, 0), (2, 0), a, 0), ((2, 3), (3, 3 / 2), a, 0), ((2, 0), (3, 3 / 2), a, 0),
    ((3, 3 / 2), (4, 3), a, 0), ((3, 3 / 2), (4, 0), a, 0)]

/-- Planar isotopy sees which leg of a box carries another box.  Let `f : a → a` and
`m : a ⊗ a → a ⊗ a` be distinct morphism variables.  Two wires `(a, 0)` run from the left side
`x = 0`, at the heights `3` and `0`, through the vertices `(1, 3)` and `(1, 0)` to the box `m` at
the point `(3, 3/2)`, and two wires run from `m` to the right side `x = 4`.  The diagram with
the box `f` at the vertex `(1, 3)`, on the upper input leg of `m`, is not planar isotopic to the
diagram with `f` at the vertex `(1, 0)`, on the lower input leg.  The two diagrams have the same
edges, inputs and outputs, and the same morphism variables on their boxes. -/
theorem not_planarIsotopic_box_on_leg (S : Signature.{u}) (f m : S.Mor) (a : S.Obj)
    (hfm : f ≠ m) (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a)
    (hm : S.dom m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a))
    (hm' : S.cod m = ObjTerm.tensor (ObjTerm.var a) (ObjTerm.var a)) :
    ∃ F F' : Diagram S, ¬ F.PlanarIsotopic F' ∧
      F.boxes = [((1, 3), f), ((3, 3 / 2), m)] ∧ F'.boxes = [((1, 0), f), ((3, 3 / 2), m)] ∧
      F.edges = legEdges a ∧ F'.edges = legEdges a ∧
      F.ins = [(3, a, 0), (0, a, 0)] ∧ F.outs = [(3, a, 0), (0, a, 0)] ∧
      F'.ins = F.ins ∧ F'.outs = F.outs := by
  obtain ⟨F, F', hn, hb, hb', he, hi, ho, hE, hI, hO⟩ :=
    Diagram.exists_not_planarIsotopic_leg_swap hfm hf hf' hm hm'
  exact ⟨F, F', hn, hb, hb', hE, he.trans hE, hI, hO, hi, ho⟩

/-- Over the signature with the morphism variables `f : A → A` and `m : A ⊗ A → A ⊗ A`, the
diagram with the box `f` on the upper input leg of the box `m` and the diagram with `f` on the
lower input leg of `m` have the same edges, the same domain, the same codomain and the same
morphism variables on their boxes, in the same order, but they are not planar isotopic. -/
theorem exists_not_planarIsotopic_twoLeg :
    ∃ F F' : Diagram twoLegSignature, F.edges = F'.edges ∧ F.dom = F'.dom ∧ F.cod = F'.cod ∧
      F.boxes = [((1, 3), false), ((3, 3 / 2), true)] ∧
      F'.boxes = [((1, 0), false), ((3, 3 / 2), true)] ∧ ¬ F.PlanarIsotopic F' := by
  obtain ⟨F, F', hn, hb, hb', he, he', -, -, hi, ho⟩ :=
    not_planarIsotopic_box_on_leg twoLegSignature false true () (fun h => Bool.noConfusion h)
      rfl rfl rfl rfl
  refine ⟨F, F', he.trans he'.symm, ?_, ?_, hb, hb', hn⟩
  · rw [Diagram.dom, Diagram.dom, hi]
  · rw [Diagram.cod, Diagram.cod, ho]

/-! ### The order in which the boxes are listed -/

/-- The order in which the boxes of a diagram are listed does not matter.  For every list `l`
that lists the boxes of `D` in another order there is a diagram with the list of boxes `l` and
with the rectangle, the edges, the inputs and the outputs of `D`, and it is planar isotopic to
`D`. -/
theorem planarIsotopic_boxes_perm {S : Signature.{u}} (D : Diagram S)
    (l : List ((ℝ × ℝ) × S.Mor)) (h : l.Perm D.boxes) :
    ∃ D' : Diagram S, D'.boxes = l ∧ D'.edges = D.edges ∧ D'.ins = D.ins ∧ D'.outs = D.outs ∧
      D'.left = D.left ∧ D'.right = D.right ∧ D'.bottom = D.bottom ∧ D'.top = D.top ∧
      D.PlanarIsotopic D' :=
  ⟨D.reorderBoxes l h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    planarIsotopic_of_samePicture (D.samePicture_reorderBoxes l h)⟩

/-- Two boxes listed in the two orders.  Between the sides `x = 0` and `x = 2`, let the box
`f : a → a'` lie at the point `(ξ, 3)` of a wire drawn at the height `3`, and the box
`g : b → b'` at the point `(ξ', 0)` of a wire drawn at the height `0`.  The diagram that lists
the box `f` before the box `g` and the diagram with the same rectangle, edges, inputs and
outputs that lists `g` before `f` are planar isotopic: they are one picture. -/
theorem planarIsotopic_boxes_listed_reversed (S : Signature.{u}) (f g : S.Mor)
    (a a' b b' : S.Obj) (hf : S.dom f = ObjTerm.var a) (hf' : S.cod f = ObjTerm.var a')
    (hg : S.dom g = ObjTerm.var b) (hg' : S.cod g = ObjTerm.var b') {ξ ξ' : ℝ}
    (h₀ : 0 < ξ) (h₁ : ξ < 2) (h₀' : 0 < ξ') (h₁' : ξ' < 2) :
    ∃ F F' : Diagram S, F.PlanarIsotopic F' ∧
      F.boxes = [((ξ, 3), f), ((ξ', 0), g)] ∧ F'.boxes = [((ξ', 0), g), ((ξ, 3), f)] ∧
      F.edges = [((0, 3), (ξ, 3), a, 0), ((ξ, 3), (2, 3), a', 0), ((0, 0), (ξ', 0), b, 0),
        ((ξ', 0), (2, 0), b', 0)] ∧
      F'.edges = F.edges ∧ F'.ins = F.ins ∧ F'.outs = F.outs ∧ F'.left = F.left ∧
      F'.right = F.right ∧ F'.bottom = F.bottom ∧ F'.top = F.top := by
  obtain ⟨-, -, e, bx, -, -⟩ := Diagram.twoBoxes_data hf hf' hg hg' h₀ h₁ h₀' h₁'
  obtain ⟨F', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    planarIsotopic_boxes_perm (Diagram.twoBoxes f g a a' b b' ξ ξ')
      [((ξ', 0), g), ((ξ, 3), f)] (by rw [bx]; exact List.Perm.swap _ _ _)
  exact ⟨_, F', h9, bx, h1, e, h2, h3, h4, h5, h6, h7, h8⟩

/-! ### The sides of the rectangle move -/

/-- The two sides of the rectangle may move: the straight wire between the sides `x = 0` and
`x = 1` is planar isotopic to the straight wire between the sides `x = l` and `x = r`, for all
`l < r`. -/
theorem planarIsotopic_wireAt_sides (S : Signature.{u}) (a : S.Obj) {l r : ℝ} (hlr : l < r) :
    ∃ W : Diagram S, W.left = l ∧ W.right = r ∧ W.edges = [((l, 0), (r, 0), a, 0)] ∧
      W.boxes = [] ∧ W.ins = [(0, a, 0)] ∧ W.outs = [(0, a, 0)] ∧
      (wireAt S a 0).PlanarIsotopic W := by
  have he : ∀ u v : ℝ × ℝ, mkEdge ((a, 0) : S.Obj × ℤ) u v = (u, v, a, 0) := fun u v => by
    simp [mkEdge]
  have hpos : ∀ t : ℝ, Diagram.clamp01 t * l < 1 + Diagram.clamp01 t * (r - 1) := by
    intro t
    have := Diagram.lerp_pos (Diagram.clamp01_nonneg t) (Diagram.clamp01_le_one t) one_pos
      (sub_pos.2 hlr)
    linarith
  have hF : Diagram.IsContFamily fun t : ℝ =>
      (Diagram.wire (Diagram.clamp01 t * l) (1 + Diagram.clamp01 t * (r - 1)) (a, 0) 0 0 :
        Diagram S) :=
    Diagram.isContFamily_wire (a, 0) (Diagram.continuous_clamp01.mul continuous_const)
      (continuous_const.add (Diagram.continuous_clamp01.mul continuous_const)) continuous_const
      continuous_const hpos
  have hm := hF.moves id continuous_id
  simp only [id, Diagram.clamp01_zero, Diagram.clamp01_one, zero_mul, one_mul, add_zero,
    add_sub_cancel] at hm
  rw [Diagram.wire_eq zero_lt_one, Diagram.wire_eq hlr] at hm
  refine ⟨Diagram.wireD l r (a, 0) 0 0 hlr, rfl, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · show [mkEdge ((a, 0) : S.Obj × ℤ) (l, 0) (r, 0)] = _
    rw [he]
  · have hs : (wireAt S a 0).SamePicture (Diagram.wireD 0 1 (a, 0) 0 0 zero_lt_one) := by
      refine Diagram.SamePicture.of_mem_iff rfl rfl rfl rfl (fun _ => Iff.rfl) (fun e => ?_)
      show e ∈ [((0, 0), (1, 0), a, 0)] ↔ e ∈ [mkEdge ((a, 0) : S.Obj × ℤ) (0, 0) (1, 0)]
      rw [he]
    exact Relation.EqvGen.trans _ _ _ (planarIsotopic_of_samePicture hs)
      (planarIsotopic_of_moves hm)

/-! ### The winding numbers along a motion -/

open Filter Topology in
/-- When only the points of a family of diagrams are asked to move continuously and the labels of
the sides, boxes and the object variables of the edges to stay, the winding numbers follow the
turns by themselves: the family is a motion. -/
theorem isMotion_iff_points {S : Signature.{u}} (γ : ℝ → Diagram S) :
    Diagram.IsMotion γ ↔
      ContinuousOn (fun t => (γ t).left) (Set.Icc 0 1) ∧
      ContinuousOn (fun t => (γ t).right) (Set.Icc 0 1) ∧
      ContinuousOn (fun t => (γ t).bottom) (Set.Icc 0 1) ∧
      ContinuousOn (fun t => (γ t).top) (Set.Icc 0 1) ∧
      ContinuousFamily (fun t => (γ t).edges.map fun e => ((e.src, e.tgt), e.obj)) ∧
      ContinuousFamily (fun t => (γ t).boxes) ∧
      ContinuousFamily (fun t => (γ t).ins) ∧
      ContinuousFamily (fun t => (γ t).outs) :=
  ⟨fun h => h.pointsMove, Diagram.PointsMove.isMotion⟩

/-- A function on `[0, 1]` that is constant near every time has the same value at `0` and
at `1`. -/
theorem eq_of_eventually_eq {β : Type*} {f : ℝ → β}
    (h : ∀ t₀ ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ t in nhdsWithin t₀ (Set.Icc 0 1), f t = f t₀) :
    f 0 = f 1 := by
  refine isPreconnected_Icc.induction₂ (fun x y => f x = f y) ?_ ?_ ?_
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  · exact fun x hx => (h x hx).mono fun _ => Eq.symm
  · exact fun x y z _ _ _ => Eq.trans
  · exact fun x y _ _ => Eq.symm

/-- A motion does not relabel a picture that stands still: if no end point of an edge moves, the
edges at the end of the motion are those at the start, winding numbers included.  So the numbers
of a wire are not shifted, from `A` to `A**` say, while it stands still. -/
theorem edges_eq_of_standing_still {S : Signature.{u}} {γ : ℝ → Diagram S}
    (hγ : Diagram.IsMotion γ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      List.Forall₂ (fun e₀ e => e₀.src = e.src ∧ e₀.tgt = e.tgt ∧ e₀.obj = e.obj)
        (γ 0).edges (γ t).edges) :
    (γ 0).edges = (γ 1).edges := by
  refine eq_of_eventually_eq (f := fun t => (γ t).edges) fun t₀ ht₀ => ?_
  filter_upwards [hγ.2.2.2.2.2.2.2.2 t₀ ht₀, self_mem_nhdsWithin] with t ht htI
  have h0 := h t₀ ht₀
  have h1 := h t htI
  refine (List.ext_getElem ht.length_eq.symm fun i hi hi' => ?_)
  have g := List.forall₂_iff_get.1 ht
  have g0 := List.forall₂_iff_get.1 h0
  have g1 := List.forall₂_iff_get.1 h1
  have hT := g.2 i hi' hi
  have a0 := g0.2 i (g0.1 ▸ hi') hi'
  have a1 := g1.2 i (g0.1 ▸ hi') hi
  simp only [List.get_eq_getElem] at hT a0 a1
  have hs := a1.1.symm.trans a0.1
  have ht' := a1.2.1.symm.trans a0.2.1
  have ho := a1.2.2.symm.trans a0.2.2
  have hn : ((γ t).edges[i]).num = ((γ t₀).edges[i]).num := by
    rw [hs, ht'] at hT
    rcases hT with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    all_goals simp [cross, mul_comm] at h
  exact Prod.ext hs (Prod.ext ht' (Prod.ext ho hn))

/-- The winding number of an edge changes only when the edge passes through the vertical: if the
edge number `k` runs strictly to the right at every time of a motion, its number is the same at
both ends. -/
theorem num_eq_of_runs_right {S : Signature.{u}} {γ : ℝ → Diagram S}
    (hγ : Diagram.IsMotion γ) (k : ℕ)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ (γ t).edges[k]?, e.src.1 < e.tgt.1) :
    ((γ 0).edges[k]?).map Edge.num = ((γ 1).edges[k]?).map Edge.num := by
  refine eq_of_eventually_eq (f := fun t => ((γ t).edges[k]?).map Edge.num) fun t₀ ht₀ => ?_
  filter_upwards [hγ.2.2.2.2.2.2.2.2 t₀ ht₀, self_mem_nhdsWithin] with t ht htI
  have g := List.forall₂_iff_get.1 ht
  by_cases hk : k < (γ t₀).edges.length
  · have hk' : k < (γ t).edges.length := g.1 ▸ hk
    have hT := g.2 k hk hk'
    simp only [List.get_eq_getElem] at hT
    have key : ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → ∀ hs : k < (γ s).edges.length,
        Even ((γ s).edges[k]).num := fun s hsI hs => by
      have hr := h s hsI _ (List.getElem?_eq_getElem hs)
      rcases (γ s).edge_runs _ (List.getElem_mem hs) with ⟨he, -⟩ | ⟨-, hf⟩
      · exact he
      · rcases hf with hf | ⟨hf, -⟩ <;> simp only [Prod.fst_neg, Prod.fst_sub] at hf <;> linarith
    have e0 := Int.even_iff.1 (key t₀ ht₀ hk)
    have e1 := Int.even_iff.1 (key t htI hk')
    simp only [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.map_some,
      Option.some.injEq]
    rcases hT with h | ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  · have hk' : ¬ k < (γ t).edges.length := g.1 ▸ hk
    simp [List.getElem?_eq_none (not_lt.1 hk), List.getElem?_eq_none (not_lt.1 hk')]

/-- A wire that turns back during a motion: the middle edge of a zig-zag turns through the
vertical, counterclockwise, from the winding number `0` to the winding number `1`. -/
theorem isMotion_zigzag_turn (S : Signature.{u}) (a : S.Obj) :
    ∃ γ : ℝ → Diagram S, Diagram.IsMotion γ ∧
      γ = Diagram.zigzagPath S a (1 / 4) (1 / 2) (3 / 4) (1 / 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ∧
      ((γ 0).edges[1]?).map Edge.num = some 0 ∧ ((γ 1).edges[1]?).map Edge.num = some 1 := by
  have hX : Continuous fun t : ℝ => 1 / 4 + Diagram.unitClamp t * ((3 : ℝ) / 4 - 1 / 4) := by
    unfold Diagram.unitClamp
    fun_prop
  refine ⟨Diagram.zigzagPath S a (1 / 4) (1 / 2) (3 / 4) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    Diagram.PointsMove.isMotion ⟨continuousOn_const, continuousOn_const, continuousOn_const,
      continuousOn_const, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_⟩
  · show ContinuousFamily fun t : ℝ =>
      ((((0 : ℝ), (0 : ℝ)), (1 / 4 + Diagram.unitClamp t * ((3 : ℝ) / 4 - 1 / 4), (0 : ℝ))), a) ::
      (((1 / 4 + Diagram.unitClamp t * ((3 : ℝ) / 4 - 1 / 4), (0 : ℝ)),
        ((1 / 2 : ℝ), 1 / 2 + Diagram.unitClamp t * ((1 : ℝ) / 2 - 1 / 2))), a) ::
      ((((1 / 2 : ℝ), 1 / 2 + Diagram.unitClamp t * ((1 : ℝ) / 2 - 1 / 2)),
        ((1 : ℝ), 1 / 2 + Diagram.unitClamp t * ((1 : ℝ) / 2 - 1 / 2))), a) :: []
    refine continuousFamily_cons a (Continuous.continuousOn ?_) (continuousFamily_cons a
      (Continuous.continuousOn ?_) (continuousFamily_cons a (Continuous.continuousOn ?_)
      (continuousFamily_nil _ _)))
    all_goals (try simp only [sub_self, mul_zero, add_zero])
    all_goals fun_prop
  · exact continuousFamily_nil _ _
  · exact continuousFamily_cons (a, 0) continuousOn_const (continuousFamily_nil _ _)
  · refine continuousFamily_cons (a, 0) ?_ (continuousFamily_nil _ _)
    simp only [sub_self, mul_zero, add_zero]
    exact continuousOn_const
  · norm_num [Diagram.zigzagPath, Diagram.zigzagWire, Diagram.unitClamp, Edge.num]
  · norm_num [Diagram.zigzagPath, Diagram.zigzagWire, Diagram.unitClamp, Edge.num]

/-- The middle edge of the zig-zag turns counterclockwise through the vertical along a motion, so
the zig-zag before the turn is planar isotopic to the one after it. -/
theorem planarIsotopic_zigzag_turn (S : Signature.{u}) (a : S.Obj) :
    let γ := Diagram.zigzagPath S a (1 / 4) (1 / 2) (3 / 4) (1 / 2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num);
      Diagram.IsMotion γ ∧ (γ 0).PlanarIsotopic (γ 1) := by
  obtain ⟨γ, hγ, rfl, -, -⟩ := isMotion_zigzag_turn S a
  intro γ'
  exact ⟨hγ, planarIsotopic_of_moves ⟨_, hγ, rfl, rfl⟩⟩

/-- There is no closed wire to relabel: a diagram without boxes, inputs and outputs has no
edges, as the winding number cannot come back to its value around a closed wire. -/
theorem edges_eq_nil_of_no_ends {S : Signature.{u}} (D : Diagram S) (hb : D.boxes = [])
    (hi : D.ins = []) (ho : D.outs = []) : D.edges = [] := by
  have hv := D.cfg_valid
  have hv' : D.cfg.Valid 0 fun e => e.num + 2 :=
    { hv with
      runs := fun e he => (hv.runs e he).imp (fun h => ⟨h.1.add even_two, h.2⟩)
        fun h => ⟨h.1.add_even even_two, h.2⟩
      joint_tgt := fun e he h1 h2 h3 => by
        obtain ⟨e', he', a, b, c⟩ := hv.joint_tgt e he h1 h2 h3
        refine ⟨e', he', a, b, ?_⟩
        rcases c with c | ⟨c, d⟩ | ⟨c, d⟩
        · exact Or.inl (by rw [c])
        · exact Or.inr (Or.inl ⟨by omega, d⟩)
        · exact Or.inr (Or.inr ⟨by omega, d⟩)
      ins_edge := by simp [Diagram.cfg, hi]
      outs_edge := by simp [Diagram.cfg, ho]
      edge_ins := fun e he p hp h => by simp [Cfg.IsIn, Diagram.cfg, hi] at h
      edge_outs := fun e he p hp h => by simp [Cfg.IsOut, Diagram.cfg, ho] at h
      box_dom := by simp [Diagram.cfg, hb]
      box_cod := by simp [Diagram.cfg, hb] }
  have h := Cfg.Valid.setNum_eq hv hv' ⟨rfl, rfl, rfl, rfl⟩
  refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
  have h1 := List.map_inj_left.1 h e he
  simp [Edge.setNum] at h1


/-! ### Composition and tensor product -/

/-- Planar isotopy is compatible with drawing one diagram after another.  Let the diagram `F` be
`D` followed by `E`: the right side of `D` is the left side of `E`, the outputs of `D` are the
inputs of `E`, at the same heights, and `F` consists of the edges and boxes of both, between the
left side of `D` and the right side of `E`; and let `F'` be `D'` followed by `E'` in the same
way.  If `D` is planar isotopic to `D'` and `E` to `E'`, then `F` is planar isotopic to `F'`. -/
theorem planarIsotopic_comp {S : Signature.{u}} {D D' E E' F F' : Diagram S}
    (hD : D.PlanarIsotopic D') (hE : E.PlanarIsotopic E')
    (hF : D.right = E.left ∧ D.outs = E.ins ∧ F.left = D.left ∧ F.right = E.right ∧
      F.ins = D.ins ∧ F.outs = E.outs ∧ (∀ b, b ∈ F.boxes ↔ b ∈ D.boxes ∨ b ∈ E.boxes) ∧
      ∀ e, e ∈ F.edges ↔ e ∈ D.edges ∨ e ∈ E.edges)
    (hF' : D'.right = E'.left ∧ D'.outs = E'.ins ∧ F'.left = D'.left ∧ F'.right = E'.right ∧
      F'.ins = D'.ins ∧ F'.outs = E'.outs ∧ (∀ b, b ∈ F'.boxes ↔ b ∈ D'.boxes ∨ b ∈ E'.boxes) ∧
      ∀ e, e ∈ F'.edges ↔ e ∈ D'.edges ∨ e ∈ E'.edges) :
    F.PlanarIsotopic F' :=
  Diagram.IsComp.planarIsotopic hF hF' hD hE

/-- Planar isotopy is compatible with drawing one diagram above another.  Let the diagram `F` be
`D` drawn above `E`: the three diagrams have the same left and right sides, the rectangle of `E`
lies below that of `D`, and `F` consists of the edges and boxes of both, its inputs being those
of `D` followed by those of `E`, and likewise its outputs; and let `F'` be `D'` drawn above `E'`
in the same way.  If `D` is planar isotopic to `D'` and `E` to `E'`, then `F` is planar isotopic
to `F'`. -/
theorem planarIsotopic_tensor {S : Signature.{u}} {D D' E E' F F' : Diagram S}
    (hD : D.PlanarIsotopic D') (hE : E.PlanarIsotopic E')
    (hF : D.left = E.left ∧ D.right = E.right ∧ E.top ≤ D.bottom ∧ F.left = D.left ∧
      F.right = D.right ∧ F.ins = D.ins ++ E.ins ∧ F.outs = D.outs ++ E.outs ∧
      (∀ b, b ∈ F.boxes ↔ b ∈ D.boxes ∨ b ∈ E.boxes) ∧
      ∀ e, e ∈ F.edges ↔ e ∈ D.edges ∨ e ∈ E.edges)
    (hF' : D'.left = E'.left ∧ D'.right = E'.right ∧ E'.top ≤ D'.bottom ∧ F'.left = D'.left ∧
      F'.right = D'.right ∧ F'.ins = D'.ins ++ E'.ins ∧ F'.outs = D'.outs ++ E'.outs ∧
      (∀ b, b ∈ F'.boxes ↔ b ∈ D'.boxes ∨ b ∈ E'.boxes) ∧
      ∀ e, e ∈ F'.edges ↔ e ∈ D'.edges ∨ e ∈ E'.edges) :
    F.PlanarIsotopic F' :=
  Diagram.IsTensor.planarIsotopic hF hF' hD hE

end Autonomous.IsotopySanity
