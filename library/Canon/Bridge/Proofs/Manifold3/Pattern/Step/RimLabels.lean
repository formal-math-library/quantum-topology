/-
The labels along the lifted rim of a cut of a stage.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Marking
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.ChildLink
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.Cusps
import Canon.Lemmas.Combinatorics.FinePattern.LastMarked

/-!
# Labels along the lifted rim

The lifted rim of a cut of a stage is subdivided at all its points in places.  A position is
marked when it is in a place or over a new side, and every position takes the value at the last
mark passed: a parent face, or a line, a component of the lifted new sides.  A line is a whole
component of the rim.  A place meets one lifted surface once at most, so a label runs on one
interval of each surface; adjacent parent faces crossing one surface have their link in the rim,
free of marks inside, so their intervals follow each other.

## Main definitions and results

* `Manifold3.Pattern.NewSideLine`, `Manifold3.Pattern.lineAction`: the lines and the group on them.
* `Manifold3.Pattern.LiftedRim`: a lifted rim subdivided at the places.
* `Manifold3.Pattern.LiftedRim.label_spec`: the labels of a cut region.
-/

noncomputable section

open Set Topology Filter TopManifold FinePattern
open scoped Pointwise

namespace Manifold3.Pattern

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F}

/-- The lines: the components of the lifted new sides. -/
def NewSideLine (c : Cut m m') (p : W → X) : Type :=
  {l : Set W // ∃ w, p w ∈ c.newSides ∧ connectedComponentIn (p ⁻¹' c.newSides) w = l}

/-- A group of deck transformations acts on the lines. -/
@[reducible] def lineAction (c : Cut m m') (deck : G ≃* Canon.deckTransformations p) :
    MulAction G (NewSideLine c p) where
  smul g l := ⟨deck g • l.1, by
    obtain ⟨w, hw, e⟩ := l.2
    exact ⟨deck g • w, by rwa [show p (deck g • w) = p w from (deck g).2 w], by
      rw [← e, Canon.deckTransformations.smul_connectedComponentIn _ hw]⟩⟩
  one_smul l := Subtype.ext (show deck 1 • l.1 = l.1 by rw [map_one, one_smul])
  mul_smul g h l := Subtype.ext (show deck (g * h) • l.1 = deck g • deck h • l.1 by
    rw [map_mul, mul_smul])

/-- A lifted rim, subdivided at the places of a stage. -/
structure LiftedRim (c : Cut m m') (st : Stage m p G D) (Pos : Type) where
  /-- The successor along the rim. -/
  next : Equiv.Perm Pos
  /-- The group on the positions. -/
  act : G →* Equiv.Perm Pos
  /-- It commutes with the successor. -/
  act_next : ∀ g y, act g (next y) = next (act g y)
  /-- Finitely many positions up to the group. -/
  finite_pos : ∃ E : Finset Pos, ∀ y, ∃ g, act g y ∈ E
  /-- The point at a position. -/
  pt : Pos → W
  /-- It moves with the group. -/
  pt_act : ∀ g y, pt (act g y) = st.deck g • pt y
  /-- Different positions are different points. -/
  injective : Function.Injective pt
  /-- The closed arc from a position to the next. -/
  arc : Pos → Set W
  /-- It is connected. -/
  isPreconnected_arc : ∀ y, IsPreconnected (arc y)
  /-- It is closed. -/
  isClosed_arc : ∀ y, IsClosed (arc y)
  /-- It is over the rim. -/
  arc_subset : ∀ y, arc y ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X)
  /-- It starts at the position. -/
  pt_mem : ∀ y, pt y ∈ arc y
  /-- It ends at the next. -/
  pt_next_mem : ∀ y, pt (next y) ∈ arc y
  /-- It holds no other position. -/
  eq_or_eq : ∀ x y, pt x ∈ arc y → x = y ∨ x = next y
  /-- Two arcs meet at positions only. -/
  inter_subset : ∀ y y', y ≠ y' → arc y ∩ arc y' ⊆ range pt
  /-- The arcs cover the lifted rim. -/
  cover : p ⁻¹' (c.C.surface ∩ boundary 3 X) ⊆ ⋃ y, arc y
  /-- They are locally finite. -/
  locallyFinite : LocallyFinite arc
  /-- Where a place crosses the lifted surface there is a position. -/
  place_mem : ∀ u, st.place u ∩ p ⁻¹' c.C.surface ⊆ range pt

namespace LiftedRim

variable {c : Cut m m'} {st : Stage m p G D} {Pos : Type} (Q : LiftedRim c st Pos)

/-- The point at a position is over the rim. -/
theorem pt_rim (y : Pos) : p (Q.pt y) ∈ c.C.surface ∩ boundary 3 X :=
  Q.arc_subset y (Q.pt_mem y)

/-- **A connected set in the rim stays in one class of arcs** when it holds no position between
two classes; so does its closure. -/
theorem subset_class {α : Type} (f : Pos → α) {C : Set W} (hC : IsPreconnected C)
    (hCR : C ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X))
    (hf : ∀ x, Q.pt x ∈ C → ∀ y, Q.pt x ∈ Q.arc y → f y = f x) {z : W} (hz : z ∈ C) {y₀ : Pos}
    (hy₀ : z ∈ Q.arc y₀) : closure C ⊆ ⋃ y : {y // f y = f y₀}, Q.arc y := by
  set A := ⋃ y : {y // f y = f y₀}, Q.arc y
  set B := ⋃ y : {y // f y ≠ f y₀}, Q.arc y
  have hA : IsClosed A :=
    (Q.locallyFinite.comp_injective Subtype.val_injective).isClosed_iUnion fun y =>
      Q.isClosed_arc y.1
  have hB : IsClosed B :=
    (Q.locallyFinite.comp_injective Subtype.val_injective).isClosed_iUnion fun y =>
      Q.isClosed_arc y.1
  have hdisj : C ∩ (A ∩ B) = ∅ := eq_empty_iff_forall_notMem.2 fun w ⟨hwC, hwA, hwB⟩ => by
    obtain ⟨⟨y, hy⟩, hwy⟩ := mem_iUnion.1 hwA
    obtain ⟨⟨y', hy'⟩, hwy'⟩ := mem_iUnion.1 hwB
    obtain ⟨x, rfl⟩ := Q.inter_subset y y' (fun e => hy' (e ▸ hy)) ⟨hwy, hwy'⟩
    exact hy' (((hf x hwC y' hwy').trans (hf x hwC y hwy).symm).trans hy)
  have hcov : C ⊆ A ∪ B := fun w hw => by
    obtain ⟨y, hy⟩ := mem_iUnion.1 (Q.cover (hCR hw))
    by_cases h : f y = f y₀
    · exact .inl (mem_iUnion.2 ⟨⟨y, h⟩, hy⟩)
    · exact .inr (mem_iUnion.2 ⟨⟨y, h⟩, hy⟩)
  refine closure_minimal ?_ hA
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hC A B hA hB hcov hdisj).resolve_right
    fun h => ?_
  exact (Set.ext_iff.1 hdisj z).1 ⟨hz, mem_iUnion.2 ⟨⟨y₀, rfl⟩, hy₀⟩, h hz⟩

/-- **Positions in one connected part of the rim are in one orbit of the successor.** -/
theorem sameCycle {C : Set W} (hC : IsPreconnected C)
    (hCR : C ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X)) {y z : Pos} (hy : Q.pt y ∈ C)
    (hz : Q.pt z ∈ C) : Q.next.SameCycle y z := by
  let f : Pos → Quotient (Equiv.Perm.SameCycle.setoid Q.next) := Quotient.mk _
  have hf : ∀ x w, Q.pt x ∈ Q.arc w → f w = f x := fun x w h => Quotient.sound <| by
    rcases Q.eq_or_eq x w h with rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  obtain ⟨⟨w, hw⟩, hzw⟩ := mem_iUnion.1
    (Q.subset_class f hC hCR (fun x _ => hf x) hy (Q.pt_mem y) (subset_closure hz))
  exact (Quotient.exact ((hf z w hzw).symm.trans hw)).symm

/-- A marked position: in a place, or over a new side. -/
def Marked (y : Pos) : Prop := (∃ u, Q.pt y ∈ st.place u) ∨ p (Q.pt y) ∈ c.newSides

/-- Marks move with the group. -/
theorem marked_act (g : G) (y : Pos) (h : Q.Marked y) : Q.Marked (Q.act g y) := by
  rw [Marked, Q.pt_act]
  rcases h with ⟨u, hu⟩ | h
  · exact .inl ⟨g • u, st.place_smul g u ▸ smul_mem_smul_set hu⟩
  · exact .inr (by rwa [show p (st.deck g • Q.pt y) = p (Q.pt y) from (st.deck g).2 _])

variable (hp : Canon.IsUniversalCover p) [T2Space X] (hX : IsTopologicalManifold 3 X)
  (hb : IsClosed (boundary 3 X))

include hp hX hb in
/-- **Every orbit of the successor has a mark.** -/
theorem exists_marked (y : Pos) : ∃ z, Q.next.SameCycle y z ∧ Q.Marked z := by
  obtain ⟨hyS, hyb⟩ := Q.pt_rim y
  by_cases hpat : p (Q.pt y) ∈ m.patterned
  · rcases st.trace_cover _ ⟨c.rim_subset ⟨hyS, hyb⟩, hpat⟩ with ⟨u, hu⟩ | ⟨u, v, h, -, hy⟩
    · exact ⟨y, .refl _ _, .inl ⟨u, hu⟩⟩
    by_cases hend : Q.pt y ∈ st.place u ∪ st.place v
    · exact ⟨y, .refl _ _, .inl (hend.elim (fun h => ⟨u, h⟩) fun h => ⟨v, h⟩)⟩
    have hS := (st.link_side c hp hb h).resolve_right fun hd =>
      disjoint_left.1 hd ⟨hy, hend⟩ hyS
    have hsub : st.link u v ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X) := fun z hz =>
      ⟨((st.link_subset_closure_diff h).trans (closure_minimal hS
        (c.C.isCompact.isClosed.preimage hp.isCoveringMap.continuous))) hz,
        closure_minimal sdiff_subset hb (st.link_subset u v h hz)⟩
    obtain ⟨a, hal, hau⟩ := st.link_meets u v h
    obtain ⟨x, rfl⟩ := Q.place_mem u ⟨hau, (hsub hal).1⟩
    exact ⟨x, Q.sameCycle (st.isPreconnected_link u v h) hsub hy hal, .inl ⟨u, hau⟩⟩
  · have hc : p (Q.pt y) ∈ m.cusp := by_contra fun h => hpat (subset_closure ⟨hyb, h⟩)
    have hyK : Q.pt y ∈ p ⁻¹' (c.C.surface ∩ m.cusp) := ⟨hyS, hc⟩
    rcases c.span W p hp _ hyK with hd | ⟨a, b, hab, -⟩
    · exact ⟨y, .refl _ _, .inr (c.mem_newSides_of_disjoint hp hX hyK hd)⟩
    obtain ⟨ha, has⟩ := hab.ge (mem_insert a {b})
    obtain ⟨u, hu⟩ := st.exists_side a has
    have hau : a ∈ st.place u := hu ▸ mem_connectedComponentIn (F := p ⁻¹' m.sides) has
    have hsub : connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) (Q.pt y) ⊆
        p ⁻¹' (c.C.surface ∩ boundary 3 X) :=
      (connectedComponentIn_subset _ _).trans
        (preimage_mono (inter_subset_inter_right _ c.cusp_subset))
    obtain ⟨x, rfl⟩ := Q.place_mem u ⟨hau, (hsub ha).1⟩
    exact ⟨x, Q.sameCycle isPreconnected_connectedComponentIn hsub (mem_connectedComponentIn hyK)
      ha, .inl ⟨u, hau⟩⟩

include hp hX hb in
/-- Going backwards one meets a mark. -/
theorem exists_back_marked (y : Pos) : ∃ k : ℕ, Q.Marked ((⇑Q.next.symm)^[k] y) := by
  obtain ⟨z, hyz, hz⟩ := Q.exists_marked hp hX hb y
  exact exists_iterate_symm_marked Q.next Q.Marked Q.act Q.act_next Q.marked_act Q.finite_pos
    hyz hz

include hp hX in
/-- **A line is a whole component of the rim.** -/
theorem subset_line {C : Set W} (hC : IsPreconnected C)
    (hCR : C ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X)) {w : W} (hw : w ∈ C)
    (hn : p w ∈ c.newSides) : C ⊆ connectedComponentIn (p ⁻¹' c.newSides) w := by
  have hwK : w ∈ p ⁻¹' (c.C.surface ∩ m.cusp) := hn.1
  have hd : Disjoint (connectedComponentIn (p ⁻¹' (c.C.surface ∩ m.cusp)) w)
      (p ⁻¹' (m.sides ∪ m.patterned)) := by
    rcases c.span W p hp w hwK with h | ⟨a, b, hab, -⟩
    · exact h
    obtain ⟨ha, has⟩ := hab.ge (mem_insert a {b})
    exact absurd has (hn.2.notMem_of_mem_left
      ((isPreconnected_connectedComponentIn.image p
        hp.isCoveringMap.continuous.continuousOn).subset_connectedComponentIn
          ⟨w, mem_connectedComponentIn hwK, rfl⟩
          (image_subset_iff.2 (connectedComponentIn_subset _ _)) ⟨a, ha, rfl⟩))
  refine hC.subset_connectedComponentIn hw fun z hz => ?_
  have hzA := c.component_rim_subset hp hX hwK hd (hC.subset_connectedComponentIn hw hCR hz)
  exact c.mem_newSides_of_disjoint hp hX (connectedComponentIn_subset _ _ hzA)
    (connectedComponentIn_eq hzA ▸ hd)

include hp hX in
/-- Along an arc a line goes on. -/
theorem line_next (y : Pos) :
    (p (Q.pt (Q.next y)) ∈ c.newSides ↔ p (Q.pt y) ∈ c.newSides) ∧
      (p (Q.pt y) ∈ c.newSides → connectedComponentIn (p ⁻¹' c.newSides) (Q.pt (Q.next y)) =
        connectedComponentIn (p ⁻¹' c.newSides) (Q.pt y)) := by
  have key : ∀ {a b}, a ∈ Q.arc y → b ∈ Q.arc y → p a ∈ c.newSides →
      b ∈ connectedComponentIn (p ⁻¹' c.newSides) a := fun ha hb h =>
    subset_line (c := c) hp hX (Q.isPreconnected_arc y) (Q.arc_subset y) ha h hb
  exact ⟨⟨fun h => connectedComponentIn_subset (p ⁻¹' c.newSides) _
      (key (Q.pt_next_mem y) (Q.pt_mem y) h),
    fun h => connectedComponentIn_subset (p ⁻¹' c.newSides) _
      (key (Q.pt_mem y) (Q.pt_next_mem y) h)⟩,
    fun h => (connectedComponentIn_eq (key (Q.pt_mem y) (Q.pt_next_mem y) h)).symm⟩

/-- The last mark passed. -/
def root (y : Pos) : Pos := lastMarked Q.next Q.Marked (Q.exists_back_marked hp hX hb) y

open scoped Classical in
/-- The value at the last mark passed: a parent face or a line. -/
def label (y : Pos) : F ⊕ NewSideLine c p :=
  if h : ∃ u, Q.pt (Q.root hp hX hb y) ∈ st.place u then .inl h.choose
  else .inr ⟨connectedComponentIn (p ⁻¹' c.newSides) (Q.pt (Q.root hp hX hb y)),
    Q.pt (Q.root hp hX hb y),
    (marked_lastMarked Q.next Q.Marked (Q.exists_back_marked hp hX hb) y).resolve_left h, rfl⟩

/-- The label is a face exactly when its place holds the last mark passed. -/
theorem label_eq_inl_iff {y : Pos} {u : F} :
    Q.label hp hX hb y = .inl u ↔ Q.pt (Q.root hp hX hb y) ∈ st.place u := by
  classical
  constructor
  · intro h
    rw [label] at h
    split_ifs at h with he
    exact Sum.inl.inj h ▸ he.choose_spec
  · intro h
    have he : ∃ u, Q.pt (Q.root hp hX hb y) ∈ st.place u := ⟨u, h⟩
    rw [label, dif_pos he]
    exact congrArg Sum.inl (by_contra fun hne =>
      (st.disjoint_place _ _ hne).notMem_of_mem_left he.choose_spec h)

/-- A line as label passes through the position. -/
theorem label_eq_inr {y : Pos} {l : NewSideLine c p} (h : Q.label hp hX hb y = .inr l) :
    p (Q.pt y) ∈ c.newSides ∧ connectedComponentIn (p ⁻¹' c.newSides) (Q.pt y) = l.1 := by
  classical
  rw [label] at h
  split_ifs at h with he
  have hroot :=
    (marked_lastMarked Q.next Q.Marked (Q.exists_back_marked hp hX hb) y).resolve_left he
  have hl := congrArg Subtype.val (Sum.inr.inj h)
  have walk : ∀ {z}, Relation.ReflTransGen
      (fun a b => Q.root hp hX hb b = Q.root hp hX hb a ∧ b = Q.next a) (Q.root hp hX hb y) z →
      p (Q.pt z) ∈ c.newSides ∧ connectedComponentIn (p ⁻¹' c.newSides) (Q.pt z) = l.1 := by
    intro z hz
    induction hz with
    | refl => exact ⟨hroot, hl⟩
    | tail _ hab ih =>
      obtain ⟨-, rfl⟩ := hab
      exact ⟨(Q.line_next hp hX _).1.2 ih.1, ((Q.line_next hp hX _).2 ih.1).trans ih.2⟩
  exact walk (reflTransGen_lastMarked Q.next Q.Marked (Q.exists_back_marked hp hX hb) y)

/-- At a position over a new side the label is its line. -/
theorem label_of_line {y : Pos} (h : p (Q.pt y) ∈ c.newSides) :
    Q.label hp hX hb y =
      .inr ⟨connectedComponentIn (p ⁻¹' c.newSides) (Q.pt y), Q.pt y, h, rfl⟩ := by
  classical
  have hr : Q.root hp hX hb y = y :=
    lastMarked_of_marked Q.next Q.Marked (Q.exists_back_marked hp hX hb) (.inr h)
  have he : ¬ ∃ u, Q.pt (Q.root hp hX hb y) ∈ st.place u := by
    rw [hr]
    exact fun ⟨u, hu⟩ => c.notMem_newSides hp (st.place_subset u hu) h
  rw [label, dif_neg he]
  simp only [hr]

/-- Labels move with the group. -/
theorem label_act (g : G) (y : Pos) :
    letI := lineAction c st.deck
    Q.label hp hX hb (Q.act g y) = Sum.map (g • ·) (g • ·) (Q.label hp hX hb y) := by
  let := lineAction c st.deck
  rcases hl : Q.label hp hX hb y with u | l
  · show _ = Sum.inl (g • u)
    rw [label_eq_inl_iff] at hl ⊢
    rw [root, lastMarked_act Q.next Q.Marked (Q.exists_back_marked hp hX hb) Q.act Q.act_next
      Q.marked_act, Q.pt_act, st.place_smul]
    exact smul_mem_smul_set hl
  · obtain ⟨hy, hyl⟩ := Q.label_eq_inr hp hX hb hl
    have hgy : p (Q.pt (Q.act g y)) ∈ c.newSides := by
      rw [Q.pt_act]
      rwa [show p (st.deck g • Q.pt y) = p (Q.pt y) from (st.deck g).2 _]
    rw [Q.label_of_line hp hX hb hgy]
    refine congrArg Sum.inr (Subtype.ext ?_)
    show connectedComponentIn (p ⁻¹' c.newSides) (Q.pt (Q.act g y)) = st.deck g • l.1
    rw [← hyl, Q.pt_act, Canon.deckTransformations.smul_connectedComponentIn _ hy]

variable [LocallyPathConnectedSpace W] (w₀ : W)

/-- The lifted surface at a position. -/
def piece (y : Pos) : Canon.Piece (p w₀) c.C.surface :=
  hp.pieceAt w₀ c.C.surface (Q.pt y) (Q.pt_rim y).1

omit [T2Space X] [LocallyPathConnectedSpace W] in
/-- The point at a position is on it. -/
theorem pt_mem_pieceSet (y : Pos) : Q.pt y ∈ hp.pieceSet w₀ (Q.piece hp w₀ y) :=
  ⟨(Q.pt_rim y).1, rfl⟩

omit [T2Space X] in
/-- Consecutive positions are on one lifted surface. -/
theorem piece_next (y : Pos) : Q.piece hp w₀ (Q.next y) = Q.piece hp w₀ y := by
  obtain ⟨_, h⟩ := c.C.subset_pieceSet_of_isPreconnected hp w₀ (Q.isPreconnected_arc y)
    ((Q.arc_subset y).trans (preimage_mono inter_subset_left))
    ⟨Q.pt y, Q.pt_mem y, Q.pt_mem_pieceSet hp w₀ y⟩ (Q.pt_next_mem y)
  exact h

/-- The last mark passed is on the same lifted surface. -/
theorem piece_root (y : Pos) : Q.piece hp w₀ (Q.root hp hX hb y) = Q.piece hp w₀ y := by
  have walk : ∀ {z}, Relation.ReflTransGen
      (fun a b => Q.root hp hX hb b = Q.root hp hX hb a ∧ b = Q.next a) (Q.root hp hX hb y) z →
      Q.piece hp w₀ z = Q.piece hp w₀ (Q.root hp hX hb y) := by
    intro z hz
    induction hz with
    | refl => rfl
    | tail _ hab ih =>
      obtain ⟨-, rfl⟩ := hab
      rw [Q.piece_next, ih]
  exact (walk (reflTransGen_lastMarked Q.next Q.Marked (Q.exists_back_marked hp hX hb) y)).symm

include hb in
/-- A face labels one run on each lifted surface. -/
theorem root_eq {y z : Pos} {u : F} (hy : Q.label hp hX hb y = .inl u)
    (hz : Q.label hp hX hb z = .inl u) (hyz : Q.piece hp w₀ y = Q.piece hp w₀ z) :
    Q.root hp hX hb y = Q.root hp hX hb z := by
  rw [label_eq_inl_iff] at hy hz
  refine Q.injective ?_
  have he := Q.pt_mem_pieceSet hp w₀ (Q.root hp hX hb y)
  have he' := Q.pt_mem_pieceSet hp w₀ (Q.root hp hX hb z)
  rw [Q.piece_root] at he he'
  rw [← hyz] at he'
  rcases st.place_cases u with ⟨a, ha⟩ | ⟨a, haS, ha⟩
  · rw [ha, mem_singleton_iff] at hy hz
    rw [hy, hz]
  · rw [ha] at hy hz
    exact c.C.subsingleton_inter_pieceSet hp w₀ c.sides_subset (c.once W p hp)
      (fun w hw => (c.span W p hp w hw).imp_left fun h =>
        h.mono_right (preimage_mono subset_union_left)) a _ ⟨hy, he⟩ ⟨hz, he'⟩

include hb in
/-- **One label on one surface runs on one interval.** -/
theorem connected_label {y z : Pos} (hyz : Q.label hp hX hb y = Q.label hp hX hb z)
    (hP : Q.piece hp w₀ y = Q.piece hp w₀ z) :
    Relation.ReflTransGen (fun a b => Q.label hp hX hb b = Q.label hp hX hb a ∧
      (b = Q.next a ∨ a = Q.next b)) y z := by
  set S := fun a b => Q.label hp hX hb b = Q.label hp hX hb a ∧ (b = Q.next a ∨ a = Q.next b)
  have : Std.Symm S := ⟨fun a b h => ⟨h.1.symm, h.2.symm⟩⟩
  have up : ∀ x, Relation.ReflTransGen S (Q.root hp hX hb x) x := fun x =>
    Relation.ReflTransGen.mono (fun a b h => ⟨by
        classical
        have e : Q.root hp hX hb b = Q.root hp hX hb a := h.1
        simp only [label, e], .inl h.2⟩)
      _ _ (reflTransGen_lastMarked Q.next Q.Marked (Q.exists_back_marked hp hX hb) x)
  rcases hl : Q.label hp hX hb y with u | l
  · refine (Relation.ReflTransGen.stdSymm.symm _ _ (up y)).trans ?_
    rw [Q.root_eq hp hX hb w₀ hl (hyz ▸ hl) hP]
    exact up z
  · obtain ⟨hy, hyl⟩ := Q.label_eq_inr hp hX hb hl
    obtain ⟨hz, hzl⟩ := Q.label_eq_inr hp hX hb (hyz.symm.trans hl)
    obtain ⟨k, rfl⟩ := Q.sameCycle (C := connectedComponentIn (p ⁻¹' c.newSides) (Q.pt y))
      isPreconnected_connectedComponentIn
      ((connectedComponentIn_subset _ _).trans
        (preimage_mono fun x hx => ⟨hx.1.1, c.cusp_subset hx.1.2⟩))
      (mem_connectedComponentIn hy)
      ((hyl.trans hzl.symm) ▸ mem_connectedComponentIn (F := p ⁻¹' c.newSides) hz)
    clear hyz hP hl hzl hz
    have next_line : ∀ a, p (Q.pt a) ∈ c.newSides → S a (Q.next a) := fun a ha => by
      refine ⟨?_, .inl rfl⟩
      rw [Q.label_of_line hp hX hb ((Q.line_next hp hX a).1.2 ha),
        Q.label_of_line hp hX hb ha]
      simp only [(Q.line_next hp hX a).2 ha]
    suffices ∀ k : ℤ, p (Q.pt ((Q.next ^ k) y)) ∈ c.newSides ∧
        Relation.ReflTransGen S y ((Q.next ^ k) y) from (this k).2
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨hy, .refl⟩
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact ⟨(Q.line_next hp hX _).1.2 ih.1, ih.2.tail (next_line _ ih.1)⟩
    | pred n ih =>
      rw [show (Q.next ^ (-(n : ℤ) - 1)) y = Q.next.symm ((Q.next ^ (-(n : ℤ))) y) by
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl]
      set a := (Q.next ^ (-(n : ℤ))) y
      have ha : p (Q.pt (Q.next.symm a)) ∈ c.newSides :=
        (Q.line_next hp hX _).1.1 (by rw [Equiv.apply_symm_apply]; exact ih.1)
      refine ⟨ha, ih.2.tail ?_⟩
      have h := next_line _ ha
      rw [Equiv.apply_symm_apply] at h
      exact Std.Symm.symm _ _ h

omit [LocallyPathConnectedSpace W] in
/-- Every line has a position. -/
theorem exists_line (l : NewSideLine c p) : ∃ y, Q.label hp hX hb y = .inr l := by
  obtain ⟨w, hw, hwl⟩ := l.2
  obtain ⟨y, hy⟩ := mem_iUnion.1 (Q.cover ⟨hw.1.1, c.cusp_subset hw.1.2⟩)
  have hmem : Q.pt y ∈ connectedComponentIn (p ⁻¹' c.newSides) w :=
    subset_line (c := c) hp hX (Q.isPreconnected_arc y) (Q.arc_subset y) hy hw (Q.pt_mem y)
  refine ⟨y, ?_⟩
  rw [Q.label_of_line hp hX hb (connectedComponentIn_subset (p ⁻¹' c.newSides) w hmem)]
  exact congrArg Sum.inr (Subtype.ext ((connectedComponentIn_eq hmem).symm.trans hwl))

omit [LocallyPathConnectedSpace W] in
/-- **A line is a whole line of the boundary.** -/
theorem label_next_eq_inr_iff (y : Pos) (l : NewSideLine c p) :
    Q.label hp hX hb (Q.next y) = .inr l ↔ Q.label hp hX hb y = .inr l := by
  obtain ⟨hiff, hcomp⟩ := Q.line_next hp hX y
  have key : p (Q.pt y) ∈ c.newSides →
      Q.label hp hX hb (Q.next y) = Q.label hp hX hb y := fun hy => by
    rw [Q.label_of_line hp hX hb (hiff.2 hy), Q.label_of_line hp hX hb hy]
    simp only [hcomp hy]
  exact ⟨fun h => key (hiff.1 (Q.label_eq_inr hp hX hb h).1) ▸ h,
    fun h => (key (Q.label_eq_inr hp hX hb h).1).trans h⟩

/-- A line is on one lifted surface. -/
theorem piece_eq_of_line {y z : Pos} {l : NewSideLine c p} (hy : Q.label hp hX hb y = .inr l)
    (hz : Q.label hp hX hb z = .inr l) : Q.piece hp w₀ y = Q.piece hp w₀ z := by
  obtain ⟨hyn, hyl⟩ := Q.label_eq_inr hp hX hb hy
  obtain ⟨hzn, hzl⟩ := Q.label_eq_inr hp hX hb hz
  obtain ⟨_, h⟩ := c.C.subset_pieceSet_of_isPreconnected hp w₀
    (isPreconnected_connectedComponentIn (F := p ⁻¹' c.newSides) (x := Q.pt y))
    ((connectedComponentIn_subset _ _).trans (preimage_mono fun x hx => hx.1.1))
    ⟨Q.pt y, mem_connectedComponentIn hyn, Q.pt_mem_pieceSet hp w₀ y⟩
    ((hyl.trans hzl.symm) ▸ mem_connectedComponentIn (F := p ⁻¹' c.newSides) hzn)
  exact h.symm

include hb in
/-- **Adjacent faces on one surface follow each other somewhere.** -/
theorem exists_change {y z : Pos} {u v : F} (hy : Q.label hp hX hb y = .inl u)
    (hz : Q.label hp hX hb z = .inl v) (h : D.Adj u v)
    (hP : Q.piece hp w₀ y = Q.piece hp w₀ z) :
    ∃ w, Q.piece hp w₀ w = Q.piece hp w₀ y ∧
      ((Q.label hp hX hb w = .inl u ∧ Q.label hp hX hb (Q.next w) = .inl v) ∨
        (Q.label hp hX hb w = .inl v ∧ Q.label hp hX hb (Q.next w) = .inl u)) := by
  set hk := Q.exists_back_marked hp hX hb
  set e := Q.piece hp w₀ y
  have hpt : ∀ {x} {u'}, Q.label hp hX hb x = .inl u' → Q.piece hp w₀ x = e →
      Q.pt (Q.root hp hX hb x) ∈ st.place u' ∩ hp.pieceSet w₀ e := fun {x u'} hx hxe =>
    ⟨(Q.label_eq_inl_iff hp hX hb).1 hx,
      hxe ▸ Q.piece_root hp hX hb w₀ x ▸ Q.pt_mem_pieceSet hp w₀ _⟩
  have hlink := st.link_subset_pieceSet st.sides_traces c hp hb w₀ h ⟨_, hpt hy rfl⟩
    ⟨_, hpt hz hP.symm⟩
  set C := st.link u v \ (st.place u ∪ st.place v)
  have hR : st.link u v ⊆ p ⁻¹' (c.C.surface ∩ boundary 3 X) := fun x hx =>
    ⟨(hlink hx).1, closure_minimal sdiff_subset hb (st.link_subset u v h hx)⟩
  have hCm : ∀ x, Q.pt x ∈ C → ¬ Q.Marked x := fun x hx hm => hm.elim
    (fun ⟨w, hw⟩ => (st.disjoint_link_place u v w h).notMem_of_mem_left hx hw)
    fun hn => c.notMem_newSides hp (st.link_subset u v h hx.1) hn
  have hf : ∀ x, Q.pt x ∈ C → ∀ a, Q.pt x ∈ Q.arc a →
      Q.root hp hX hb a = Q.root hp hX hb x := by
    intro x hx a ha
    rcases Q.eq_or_eq x a ha with rfl | rfl
    · rfl
    · exact (lastMarked_apply Q.next Q.Marked hk (hCm _ hx)).symm
  obtain ⟨z₀, hz₀⟩ := st.link_diff_nonempty h
  obtain ⟨y₀, hy₀⟩ := mem_iUnion.1 (Q.cover (hR hz₀.1))
  set r := Q.root hp hX hb y₀
  have hcls : ∀ x {u'}, Q.label hp hX hb x = .inl u' → Q.piece hp w₀ x = e →
      (st.link u v ∩ st.place u').Nonempty →
      Q.root hp hX hb x = r ∨
        ∃ a, Q.root hp hX hb a = r ∧ Q.next a = Q.root hp hX hb x := by
    intro x u' hx hxe ⟨a, hal, hau⟩
    obtain ⟨x', rfl⟩ := Q.place_mem u' ⟨hau, (hR hal).1⟩
    have hm : Q.Marked x' := .inl ⟨u', hau⟩
    have hrx : Q.root hp hX hb x' = x' := lastMarked_of_marked Q.next Q.Marked hk hm
    have hPx : Q.piece hp w₀ x' = e := (hlink hal).2
    have heq : x' = Q.root hp hX hb x := hrx.symm.trans (Q.root_eq hp hX hb w₀
      ((Q.label_eq_inl_iff hp hX hb).2 (hrx.symm ▸ hau)) hx (hPx.trans hxe.symm))
    obtain ⟨⟨b, hbr⟩, hxb⟩ := mem_iUnion.1 (Q.subset_class (Q.root hp hX hb)
      (st.isPreconnected_link_diff u v h) (sdiff_subset.trans hR) hf hz₀ hy₀
      (st.link_subset_closure_diff h hal))
    rcases Q.eq_or_eq x' b hxb with rfl | rfl
    · exact .inl (by rw [← heq, ← hrx]; exact hbr)
    · exact .inr ⟨b, hbr, heq⟩
  have hne : Q.root hp hX hb y ≠ Q.root hp hX hb z := fun e' =>
    h.ne (Sum.inl.inj (((Q.label_eq_inl_iff hp hX hb).2
      (show Q.pt (Q.root hp hX hb z) ∈ st.place u from e' ▸ (Q.label_eq_inl_iff hp hX hb).1 hy)
      ).symm.trans hz))
  have done : ∀ {y' z' : Pos} {u' v' : F}, Q.label hp hX hb y' = .inl u' →
      Q.label hp hX hb z' = .inl v' → Q.piece hp w₀ y' = e → ∀ a,
      Q.root hp hX hb a = Q.root hp hX hb y' → Q.next a = Q.root hp hX hb z' →
      Q.piece hp w₀ a = e ∧ Q.label hp hX hb a = .inl u' ∧
        Q.label hp hX hb (Q.next a) = .inl v' := by
    intro y' z' u' v' hy' hz' hye a ha haz
    refine ⟨by rw [← Q.piece_root hp hX hb w₀ a, ha, Q.piece_root, hye], ?_, ?_⟩
    · rw [label_eq_inl_iff] at hy' ⊢
      rwa [ha]
    · rw [label_eq_inl_iff] at hz' ⊢
      rw [haz]
      rwa [show Q.root hp hX hb (Q.root hp hX hb z') = Q.root hp hX hb z' from
        lastMarked_of_marked Q.next Q.Marked hk (marked_lastMarked Q.next Q.Marked hk z')]
  have hmu := hcls y hy rfl (st.link_meets u v h)
  have hmv := hcls z hz hP.symm (st.link_comm u v ▸ st.link_meets v u h.symm)
  rcases hmu with hyr | ⟨a, har, hay⟩ <;> rcases hmv with hzr | ⟨b, hbr, hbz⟩
  · exact absurd (hyr.trans hzr.symm) hne
  · obtain ⟨h1, h2, h3⟩ := done hy hz rfl b (hbr.trans hyr.symm) hbz
    exact ⟨b, h1, .inl ⟨h2, h3⟩⟩
  · obtain ⟨h1, h2, h3⟩ := done hz hy hP.symm a (har.trans hzr.symm) hay
    exact ⟨a, h1, .inr ⟨h2, h3⟩⟩
  · refine absurd ?_ hne
    rw [← hay, ← hbz]
    exact congrArg Q.next (eq_of_lastMarked_eq Q.next Q.Marked hk
      (hay ▸ marked_lastMarked Q.next Q.Marked hk y) (hbz ▸ marked_lastMarked Q.next Q.Marked hk z)
      (har.trans hbr.symm))

variable [CompactSpace X] [LocallyCompactSpace W] [ConnectedSpace X]

/-- **The labels of a cut region.** -/
theorem label_spec :
    letI := vertexAction c.C hp w₀ st.deck
    letI := lineAction c st.deck
    let σ := st.skeleton c hp w₀ hX
    let plane := fun y => (c.C.minus (Q.piece hp w₀ y), c.C.plus (Q.piece hp w₀ y))
    let lab := Q.label hp hX
      (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x)
    (∀ g y, lab (Q.act g y) = Sum.map (g • ·) (g • ·) (lab y)) ∧
      (∀ y u, lab y = .inl u → u ∈ σ.S (plane y).1 ∧ u ∈ σ.S (plane y).2) ∧
      (∀ {u a b}, σ.T.Adj a b → u ∈ σ.S a → u ∈ σ.S b →
        ∃ z, lab z = .inl u ∧ (plane z = (a, b) ∨ plane z = (b, a))) ∧
      (∀ l, ∃ y, lab y = .inr l) ∧
      (∀ {y z l}, lab y = .inr l → lab z = .inr l → plane y = plane z) ∧
      (∀ y z, lab y = lab z → plane y = plane z → Relation.ReflTransGen
        (fun a b => lab b = lab a ∧ (b = Q.next a ∨ a = Q.next b)) y z) ∧
      (∀ y z u v, lab y = .inl u → lab z = .inl v → D.Adj u v → plane y = plane z →
        ∃ w, plane w = plane y ∧ ((lab w = .inl u ∧ lab (Q.next w) = .inl v) ∨
          (lab w = .inl v ∧ lab (Q.next w) = .inl u))) ∧
      ∀ y l, lab y = .inr l ↔ lab (Q.next y) = .inr l := by
  let := vertexAction c.C hp w₀ st.deck
  let := lineAction c st.deck
  intro σ plane lab
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  have hloc := IsSplitting.exists_nhds_loops_null hX
  have hb : IsClosed (boundary 3 X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have inj : ∀ {y z}, plane y = plane z → Q.piece hp w₀ y = Q.piece hp w₀ z := fun h =>
    c.C.ends_injective hloc (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine ⟨Q.label_act hp hX hb, fun y u hu => ?_, fun {u a b} hab ha hb' => ?_,
    Q.exists_line hp hX hb, fun {y z l} hy hz => ?_,
    fun y z hyz h => Q.connected_label hp hX hb w₀ hyz (inj h), fun y z u v hy hz h hP => ?_,
    fun y l => (Q.label_next_eq_inr_iff hp hX hb y l).symm⟩
  · refine (st.mem_skeleton_ends_iff c hp w₀ hX u (Q.piece hp w₀ y)).2 ⟨Q.pt (Q.root hp hX hb y),
      (Q.label_eq_inl_iff hp hX hb).1 hu, ?_⟩
    exact Q.piece_root hp hX hb w₀ y ▸ Q.pt_mem_pieceSet hp w₀ _
  · obtain ⟨d, hd⟩ : ∃ d, (c.C.minus d, c.C.plus d) = (a, b) ∨
        (c.C.minus d, c.C.plus d) = (b, a) :=
      ((c.C.graph_adj_iff hloc).1 hab).elim (fun ⟨d, h₁, h₂⟩ => ⟨d, .inl (Prod.ext h₁ h₂)⟩)
        fun ⟨d, h₁, h₂⟩ => ⟨d, .inr (Prod.ext h₁ h₂)⟩
    have hends : u ∈ σ.S (c.C.minus d) ∧ u ∈ σ.S (c.C.plus d) := by
      rcases hd with hd | hd <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hd
      exacts [⟨ha, hb'⟩, ⟨hb', ha⟩]
    obtain ⟨w, hwu, hwd⟩ := (st.mem_skeleton_ends_iff c hp w₀ hX u d).1 hends
    obtain ⟨z, rfl⟩ := Q.place_mem u ⟨hwu, hwd.1⟩
    have hrz : Q.root hp hX hb z = z :=
      lastMarked_of_marked Q.next Q.Marked (Q.exists_back_marked hp hX hb) (.inl ⟨u, hwu⟩)
    refine ⟨z, (Q.label_eq_inl_iff hp hX hb).2 (hrz.symm ▸ hwu), ?_⟩
    rwa [show plane z = (c.C.minus d, c.C.plus d) by
      simp only [plane, show Q.piece hp w₀ z = d from hwd.2]]
  · simp only [plane, Q.piece_eq_of_line hp hX hb w₀ hy hz]
  · obtain ⟨w, hw, h'⟩ := Q.exists_change hp hX hb w₀ hy hz h (inj hP)
    exact ⟨w, by simp only [plane, hw], h'⟩

end LiftedRim

end Manifold3.Pattern

end
