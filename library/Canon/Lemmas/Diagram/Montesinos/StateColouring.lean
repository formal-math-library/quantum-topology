/-
Adequacy, connectedness and cycles of the reduced state graph read from colourings of darts.
-/
import Canon.Diagram.Adequate
import Canon.Diagram.Reduced
import Canon.Diagram.ReducedStateGraph
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.SubgraphBoundary
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Certificates on the darts for facts about the all-`A` state

A colouring of the darts that is constant along the arcs and along the arcs of the all-`A` state
colours the state circles.  If opposite darts always differ in colour the diagram is `A`-adequate.
A function on ordered pairs of colours gives every edge of the reduced state graph a weight, one
weight for all parallel edges; if these weights are not the differences of a function of the
circles, the reduced state graph is no tree.

## Main results

* `Diagram.PD.isAAdequate_of_colouring`
* `Diagram.PD.not_isTree_of_weights`
* `Diagram.PD.isConnected_of_forall_eq`
* `SimpleGraph.IsTree.exists_additive_potential`
-/

namespace SimpleGraph

/-- On a tree every antisymmetric weight of the darts is the difference of a function of the
vertices. -/
theorem IsTree.exists_additive_potential {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}
    (hG : G.IsTree) (w : V → V → A) (hw : ∀ u v, G.Adj u v → w v u = -w u v) :
    ∃ g : V → A, ∀ u v, G.Adj u v → g v = g u + w u v := by
  classical
  obtain ⟨r⟩ := hG.1.nonempty
  choose p hp huniq using hG.existsUnique_path r
  let val : ∀ {a b}, G.Walk a b → A := fun q => (q.darts.map fun d => w d.fst d.snd).sum
  refine ⟨fun v => val (p v), fun u v h => ?_⟩
  have key : ∀ {u v}, G.Adj u v → v ∉ (p u).support → val (p v) = val (p u) + w u v := by
    intro u v h hv
    rw [← huniq v _ ((hp u).concat hv h)]
    simp [val, List.sum_append]
  by_cases hv : v ∈ (p u).support
  · have hu : u ∉ (p v).support := by
      intro hu
      have h1 := huniq v _ ((hp u).takeUntil hv)
      have h2 := huniq u _ ((hp v).takeUntil hu)
      have l1 := (p u).length_takeUntil_le_length hv
      have l2 := (p v).length_takeUntil_le_length hu
      rw [h1] at l1
      rw [h2] at l2
      have l3 : ((p u).takeUntil v hv).length < (p u).length :=
        (p u).length_takeUntil_lt_length hv h.ne'
      rw [h1] at l3
      omega
    have := key h.symm hu
    show val (p v) = val (p u) + w u v
    rw [this, hw u v h]
    simp
  · exact key h hv

end SimpleGraph

namespace Diagram.PD

variable {D : PD}

/-- A colouring constant along the arcs and the smoothing arcs is constant on the circles. -/
theorem eq_of_dartCircle_eq {β : Type*} {s : D.State} {f : D.Dart → β}
    (he : ∀ d, f (D.edge d) = f d) (hs : ∀ d, f (D.smooth s d) = f d) {d d' : D.Dart}
    (h : D.dartCircle s d = D.dartCircle s d') : f d = f d' := by
  refine (Relation.EqvGen.rec (motive := fun x y _ => f x = f y) ?_ (fun _ => rfl)
    (fun _ _ _ e => e.symm) (fun _ _ _ _ _ e e' => e.trans e')
    ((D.dartCircle_eq_iff_circleSetoid s d d').1 h))
  rintro x y (rfl | rfl)
  exacts [(he x).symm, (hs x).symm]

/-- A colouring of the all-`A` circles in which opposite darts differ shows `A`-adequacy. -/
theorem isAAdequate_of_colouring {β : Type*} (f : D.Dart → β)
    (he : ∀ d, f (D.edge d) = f d) (hs : ∀ d, f (D.smooth (fun _ => false) d) = f d)
    (ho : ∀ d, f (D.opp d) ≠ f d) : D.IsAAdequate :=
  D.isAAdequate_iff_dartCircle_ne.2 fun c h =>
    ho (c, 0) ((congrArg f (show D.opp (c, 0) = (c, 2) from rfl)).trans
      (eq_of_dartCircle_eq he hs h).symm)

/-- If the weights that a colouring gives the edges are no differences, the reduced state graph,
taken without loops, is no tree. -/
theorem not_isTree_of_weights {β : Type*} (f : D.Dart → β)
    (he : ∀ d, f (D.edge d) = f d) (hs : ∀ d, f (D.smooth (fun _ => false) d) = f d)
    (ho : ∀ d, f (D.opp d) ≠ f d) (w : β → β → ℤ) (hw : ∀ a b, w b a = -w a b)
    (hno : ∀ g : D.Dart → ℤ, (∀ d, g (D.edge d) = g d) →
      (∀ d, g (D.smooth (fun _ => false) d) = g d) →
      ¬ ∀ d, g (D.opp d) = g d + w (f d) (f (D.opp d))) :
    ¬ (D.reducedStateGraph fun _ : Fin D.numCrossings => false).toSimpleGraph.IsTree := by
  classical
  intro hT
  let G := D.reducedStateGraph fun _ : Fin D.numCrossings => false
  let q : D.Dart → ↥G.vertexSet := fun d => ⟨D.dartCircle _ d, Set.mem_univ _⟩
  let col : ↥G.vertexSet → Option β := fun C =>
    if h : ∃ d, q d = C then some (f h.choose) else none
  have hcol : ∀ d, col (q d) = some (f d) := fun d => by
    have h : ∃ d', q d' = q d := ⟨d, rfl⟩
    simp only [col, dif_pos h]
    exact congrArg some (eq_of_dartCircle_eq he hs (congrArg Subtype.val h.choose_spec))
  let W : ↥G.vertexSet → ↥G.vertexSet → ℤ := fun u v =>
    match col u, col v with
    | some a, some b => w a b
    | _, _ => 0
  obtain ⟨g, hg⟩ := hT.exists_additive_potential W fun u v _ => by
    simp only [W]
    rcases col u with - | a <;> rcases col v with - | b
    exacts [neg_zero.symm, neg_zero.symm, neg_zero.symm, hw a b]
  refine hno (fun d => g (q d)) (fun d => ?_) (fun d => ?_) fun d => ?_
  · exact congrArg g (Subtype.ext (D.dartCircle_edge _ d))
  · exact congrArg g (Subtype.ext (D.dartCircle_smooth _ d))
  · have hadj : G.toSimpleGraph.Adj (q d) (q (D.opp d)) := by
      refine ⟨fun h => ho d (eq_of_dartCircle_eq he hs (congrArg Subtype.val h)).symm,
        s(_, _), rfl, d.1, ?_⟩
      show s(D.dartCircle _ d, D.dartCircle _ (D.opp d)) = _
      have h1 := Sym2.eq_iff.1 (D.sym2_dartCircle_smooth_true d)
      have h2 := Sym2.eq_iff.1 (D.sym2_dartCircle_smooth_true (D.opp d))
      rw [show (D.opp d).1 = d.1 from rfl] at h2
      have hne : D.dartCircle (fun _ => false) d ≠ D.dartCircle (fun _ => false) (D.opp d) :=
        fun h => ho d (eq_of_dartCircle_eq he hs h).symm
      rcases h1 with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases h2 with ⟨b, -⟩ | ⟨b, -⟩
      exacts [absurd (a.trans b.symm) hne, Sym2.eq_iff.2 (.inl ⟨a, b⟩),
        Sym2.eq_iff.2 (.inr ⟨a, b⟩), absurd (a.trans b.symm) hne]
    show g (q (D.opp d)) = g (q d) + w (f d) (f (D.opp d))
    rw [hg _ _ hadj]
    simp only [W, hcol]

/-- A diagram without free circles on which every function of the crossings that is constant
along the arcs is constant is connected. -/
theorem isConnected_of_forall_eq (hl : D.loops = 0) [Nonempty D.Crossing]
    (h : ∀ g : D.Crossing → Prop, (∀ c i, g (D.edge (c, i)).1 = g c) → ∀ c c', g c = g c') :
    D.IsConnected := by
  set R := SimpleGraph.fromRel fun c c' : D.Crossing => ∃ i, (D.edge (c, i)).1 = c'
  refine Or.inr ⟨hl, (SimpleGraph.connected_iff R).2 ⟨fun a b => ?_, ‹_›⟩⟩
  refine Eq.mp (h (fun c => R.Reachable a c) (fun c i => ?_) a b) (SimpleGraph.Reachable.refl a)
  by_cases hc : (D.edge (c, i)).1 = c
  · rw [hc]
  have hadj : R.Adj c (D.edge (c, i)).1 :=
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨Ne.symm hc, Or.inl ⟨i, rfl⟩⟩
  exact propext ⟨fun e => e.trans hadj.symm.reachable, fun e => e.trans hadj.reachable⟩

end Diagram.PD
