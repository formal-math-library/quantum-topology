import Canon.Jacobi.TreeDiagram
import Canon.Jacobi.Stack
import Canon.Jacobi.WheelDiagram.Sanity
import Canon.Lemmas.Jacobi.CycleDiagrams
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.StrandChords
import Canon.Lemmas.Jacobi.TripodCoeff
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Algebra.Lie.TensorBracket
import Canon.Lemmas.Jacobi.TreeMapValues

/-!
# Tests for the span of the diagrams with a cycle

The span of the diagrams with a cycle is the span of the classes of the diagrams that have a
closed walk of at least one step that never turns back. A diagram with a loop at a vertex, and a
diagram with two edges between the same two vertices, lie in it; so do the lollipop and the
double edge. The class of a strut does not lie in it, and neither does the class of a tripod with
legs of three colours, although a tripod has a trivalent vertex. The span is a two-sided ideal
for the stacking product, so that the tree-reduced part of the diagrams on strands or with
coloured legs is again an algebra. Every wheel with a spoke lies in the span, and the span is not
zero: the wheel with two spokes is a non-zero element of it.
-/

noncomputable section

namespace Jacobi

namespace TreeDiagramTest

open Diagram SmallDiagram TangleDiagram TangleSpace

section graphs

variable {V L : Type*}

private theorem eq_of_vertexOf_eq_inr {y : HalfEdge V L} {l : L}
    (h : vertexOf y = Sum.inr l) : y = Sum.inr l := by
  rcases y with ⟨v, i⟩ | m
  · simp [vertexOf] at h
  · simpa [vertexOf] using h

/-- A walk that does not turn back cannot pass through a leg. -/
private theorem not_step_of_pair_eq_inr (D : Diagram V L) {x y : HalfEdge V L} {l : L}
    (hx : D.pair x = Sum.inr l) : ¬ D.Step x y := by
  rintro ⟨h1, h2⟩
  rw [hx] at h1 h2
  exact h2 (eq_of_vertexOf_eq_inr h1)

private theorem exists_walk_of_transGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    ∃ (n : ℕ) (x : ℕ → α), x 0 = a ∧ x (n + 1) = b ∧ ∀ i ≤ n, r (x i) (x (i + 1)) := by
  induction h with
  | @single b h1 =>
    refine ⟨0, fun i => if i = 0 then a else b, by simp, by simp, fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simpa using h1
  | @tail b c _ hbc ih =>
    obtain ⟨n, x, h0, hn, hx⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n + 1 then x i else c, by simp [h0], by simp, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · have h1 : i ≤ n + 1 := h.le
      have h2 : i + 1 ≤ n + 1 := h
      simp only [h1, h2, if_true]
      exact hx i (Nat.lt_succ_iff.mp h)
    · obtain rfl : i = n + 1 := le_antisymm hi h
      simp only [le_refl, if_true, Nat.not_succ_le_self, if_false, hn]
      exact hbc

/-- A graph has a cycle exactly when it has a closed walk of at least one step that never turns
back. -/
private theorem hasCycle_iff_exists_walk (D : Diagram V L) :
    D.HasCycle ↔ ∃ (n : ℕ) (x : ℕ → HalfEdge V L), x (n + 1) = x 0 ∧
      ∀ i ≤ n, vertexOf (x (i + 1)) = vertexOf (D.pair (x i)) ∧ x (i + 1) ≠ D.pair (x i) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨n, x, h0, hn, hx⟩ := exists_walk_of_transGen ha
    exact ⟨n, x, hn.trans h0.symm, hx⟩
  · rintro ⟨n, x, hn, hx⟩
    have key : ∀ m ≤ n, Relation.TransGen D.Step (x 0) (x (m + 1)) := by
      intro m
      induction m with
      | zero => exact fun h => Relation.TransGen.single (hx 0 h)
      | succ m ih => exact fun h => (ih (Nat.le_of_succ_le h)).tail (hx (m + 1) h)
    exact ⟨x 0, by simpa [hn] using key n le_rfl⟩

/-- A graph with a cycle has a half-edge of a trivalent vertex joined to a half-edge of a
trivalent vertex. -/
private theorem exists_pair_eq_inl_of_hasCycle (D : Diagram V L) (h : D.HasCycle) :
    ∃ (v : V) (i : Fin 3) (p : V × Fin 3), D.pair (Sum.inl (v, i)) = Sum.inl p := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hxy, -⟩ := Relation.TransGen.head'_iff.mp hx
  obtain ⟨z, -, hzx⟩ := Relation.TransGen.tail'_iff.mp hx
  rcases hp : D.pair x with p | l
  · rcases x with ⟨v, i⟩ | m
    · exact ⟨v, i, p, hp⟩
    · rcases hq : D.pair z with q | l'
      · have h1 := hzx.1
        rw [hq] at h1
        rcases q with ⟨w, j⟩
        simp [vertexOf] at h1
      · exact absurd hzx (not_step_of_pair_eq_inr D hq)
  · exact absurd hxy (not_step_of_pair_eq_inr D hp)

/-- A graph without trivalent vertices has no cycle. -/
private theorem not_hasCycle_of_isEmpty [IsEmpty V] (D : Diagram V L) : ¬ D.HasCycle := by
  intro h
  obtain ⟨v, -, -, -⟩ := exists_pair_eq_inl_of_hasCycle D h
  exact isEmptyElim v

end graphs

section span

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The span of the diagrams with a cycle is the span of the classes of the diagrams that have a
closed walk of at least one step that never turns back: half-edges `w 0, …, w (n + 1) = w 0`
such that each `w (i + 1)` sits at the vertex at the other end of the edge of `w i` and is not
the other half of that edge. -/
theorem cyclePart_eq_span_walk :
    cyclePart k κ = Submodule.span k {x | ∃ D : TangleDiagram S,
      (∃ (n : ℕ) (w : ℕ → HalfEdge D.V D.L), w (n + 1) = w 0 ∧
        ∀ i ≤ n, vertexOf (w (i + 1)) = vertexOf (D.graph.pair (w i)) ∧
          w (i + 1) ≠ D.graph.pair (w i)) ∧ x = of k κ D} := by
  rw [cyclePart]
  congr 1
  ext x
  exact ⟨fun ⟨D, hD, hx⟩ => ⟨D, (hasCycle_iff_exists_walk _).mp hD, hx⟩,
    fun ⟨D, hD, hx⟩ => ⟨D, (hasCycle_iff_exists_walk _).mpr hD, hx⟩⟩

/-- A loop at a vertex is a cycle: the class of a diagram in which two half-edges of one
trivalent vertex are joined lies in the span of the diagrams with a cycle. -/
theorem of_mem_cyclePart_of_loop (D : TangleDiagram S) (v : D.V) (i j : Fin 3)
    (h : D.graph.pair (Sum.inl (v, i)) = Sum.inl (v, j)) : of k κ D ∈ cyclePart k κ := by
  refine Submodule.subset_span ⟨D, ⟨Sum.inl (v, i), Relation.TransGen.single ⟨?_, ?_⟩⟩, rfl⟩
  · rw [h]; rfl
  · exact (D.graph.pair_ne _).symm

/-- Two edges with the same ends are a cycle: the class of a diagram in which two different
half-edges of a trivalent vertex `v` are joined to half-edges of one trivalent vertex `w` lies in
the span of the diagrams with a cycle. -/
theorem of_mem_cyclePart_of_doubleEdge (D : TangleDiagram S) (v w : D.V) {i i' : Fin 3}
    (j j' : Fin 3) (hi : i ≠ i') (h : D.graph.pair (Sum.inl (v, i)) = Sum.inl (w, j))
    (h' : D.graph.pair (Sum.inl (v, i')) = Sum.inl (w, j')) : of k κ D ∈ cyclePart k κ := by
  have h'' : D.graph.pair (Sum.inl (w, j')) = Sum.inl (v, i') := by rw [← h', D.graph.pair_pair]
  refine Submodule.subset_span ⟨D, ⟨Sum.inl (v, i), Relation.TransGen.head
    (b := Sum.inl (w, j')) ⟨?_, ?_⟩ (Relation.TransGen.single ⟨?_, ?_⟩)⟩, rfl⟩
  · rw [h]; rfl
  · rw [h, ← h, ← h']
    exact fun hc => hi (by simpa using (D.graph.pair_injective hc).symm)
  · rw [h'']; rfl
  · rw [h'']
    exact fun hc => hi (by simpa using hc)

/-- The classes of the lollipop and of the double edge lie in the span of the diagrams with a
cycle. -/
theorem of_lollipop_mem_cyclePart [DecidableEq S] (a b : S) :
    of k κ (lollipop a) ∈ cyclePart k κ ∧ of k κ (doubleEdge a b) ∈ cyclePart k κ :=
  ⟨of_mem_cyclePart_of_loop k κ (lollipop a) () 0 1
      (show lollipopGraph.pair (Sum.inl ((), 0)) = Sum.inl ((), 1) by decide),
    of_mem_cyclePart_of_doubleEdge k κ (doubleEdge a b) (0 : Fin 2) (1 : Fin 2) (i := 0) (i' := 1)
      0 1 (by decide)
      (show doubleEdgeGraph.pair (Sum.inl (0, 0)) = Sum.inl (1, 0) by decide)
      (show doubleEdgeGraph.pair (Sum.inl (0, 1)) = Sum.inl (1, 1) by decide)⟩

/-- Over a non-trivial ring the class of a strut is not in the span of the diagrams with a
cycle, which is therefore a proper submodule: the functional that counts the diagrams with two
legs and no trivalent vertex vanishes on every diagram with a cycle and is `1` on the strut. -/
theorem of_strandChord_notMem_cyclePart [Nontrivial k] [DecidableEq S] (a b : S) :
    of k κ (strandChord a b) ∉ cyclePart k κ ∧ cyclePart k κ ≠ ⊤ := by
  have hle : cyclePart k κ ≤ LinearMap.ker (vertexFree k κ 2) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of, if_neg]
    rintro ⟨hV, -⟩
    have : IsEmpty D.V := Fintype.card_eq_zero_iff.mp hV
    exact not_hasCycle_of_isEmpty D.graph hD
  have hne : of k κ (strandChord a b) ∉ cyclePart k κ := by
    intro h
    have h1 := hle h
    rw [LinearMap.mem_ker, vertexFree_of, if_pos ⟨rfl, rfl⟩] at h1
    exact one_ne_zero h1
  exact ⟨hne, fun h => hne (h ▸ Submodule.mem_top)⟩

/-- A diagram with a cycle has a trivalent vertex: the functional that reads the coefficient of
the diagrams with `n` legs and no trivalent vertex, the chord diagrams, vanishes on the span of
the diagrams with a cycle. -/
theorem cyclePart_le_ker_vertexFree (n : ℕ) :
    cyclePart k κ ≤ LinearMap.ker (vertexFree k κ n) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of, if_neg]
  rintro ⟨hV, -⟩
  have : IsEmpty D.V := Fintype.card_eq_zero_iff.mp hV
  exact not_hasCycle_of_isEmpty D.graph hD

/-- Over a non-trivial ring the class of a diagram without trivalent vertices, a chord diagram,
is never in the span of the diagrams with a cycle. -/
theorem of_notMem_cyclePart_of_card_eq_zero [Nontrivial k] (D : TangleDiagram S)
    (hD : Fintype.card D.V = 0) : of k κ D ∉ cyclePart k κ := by
  intro h
  have h1 := cyclePart_le_ker_vertexFree k κ (Fintype.card D.L) h
  rw [LinearMap.mem_ker, vertexFree_of, if_pos ⟨hD, rfl⟩] at h1
  exact one_ne_zero h1

/-- Over a non-trivial ring the class of the tripod with legs of three colours is not in the
span of the diagrams with a cycle: a trivalent vertex alone is no cycle. The functional that
counts tripods with sign vanishes on every diagram with a cycle and is `1` on this tripod. -/
theorem of_strandTripod_notMem_cyclePart [Nontrivial k] :
    of k (fun _ : Fin 3 => SiteKind.asterisk) (strandTripod (0 : Fin 3) 1 2) ∉
      cyclePart k (fun _ : Fin 3 => SiteKind.asterisk) := by
  have hle : cyclePart k (fun _ : Fin 3 => SiteKind.asterisk) ≤
      LinearMap.ker (tripodCoeff k) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    exact tripodCoeff_of_eq_zero (exists_pair_eq_inl_of_hasCycle D.graph hD)
  intro h
  have h1 := hle h
  rw [LinearMap.mem_ker, tripodCoeff_of_strandTripod] at h1
  exact one_ne_zero h1

/-- Over a non-trivial ring the class of the tree with two trivalent vertices and legs of four
colours is not in the span of the diagrams with a cycle: an edge between trivalent vertices alone
is no cycle. The map to the free Lie algebra vanishes on the span and not on this tree. -/
theorem of_strandHTree_notMem_cyclePart [Nontrivial k] :
    of k (fun _ : Fin 4 => SiteKind.asterisk) (strandHTree (0 : Fin 4) 1 2 3) ∉
      cyclePart k (fun _ : Fin 4 => SiteKind.asterisk) := by
  intro h
  have h1 := congrArg (FreeLieAlgebra.tensorCoord k (Fin 4) 0)
    (LinearMap.mem_ker.1 (cyclePart_le_ker_treeMap k 4 h))
  rw [treeMap_of_isTree k 4 (strandHTree_isTree 0 1 2 3), strandHTree_treeTensor, map_add, map_add,
    map_add, FreeLieAlgebra.tensorCoord_single_tmul_self,
    FreeLieAlgebra.tensorCoord_single_tmul_of_ne (by decide),
    FreeLieAlgebra.tensorCoord_single_tmul_of_ne (by decide),
    FreeLieAlgebra.tensorCoord_single_tmul_of_ne (by decide), add_zero, add_zero, add_zero,
    map_zero] at h1
  let _ : LieRing (Matrix (Fin 4) (Fin 4) k) := LieRing.ofAssociativeRing
  let _ : LieAlgebra k (Matrix (Fin 4) (Fin 4) k) := LieAlgebra.ofAssociativeAlgebra
  have h2 := congrArg (FreeLieAlgebra.lift k (![0, Matrix.single 2 3 1, Matrix.single 1 2 1,
    Matrix.single 0 1 1] : Fin 4 → Matrix (Fin 4) (Fin 4) k)) h1
  have h3 := congrFun (congrFun h2 0) 3
  simp [LieHom.map_lie, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single] at h3

/-- The span of the diagrams with a cycle is a two-sided ideal for the stacking product of
diagrams on strands or with coloured legs: a product with a factor in the span lies in the
span. -/
theorem stack_mem_cyclePart (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    {x : TangleSpace k κ} (hx : x ∈ cyclePart k κ) (y : TangleSpace k κ) :
    stack k κ hκ x y ∈ cyclePart k κ ∧ stack k κ hκ y x ∈ cyclePart k κ := by
  have hl : ∀ (D E : TangleDiagram S), D.graph.HasCycle → (D.stack E).graph.HasCycle := by
    rintro D E ⟨a, ha⟩
    refine ⟨sumEquiv D.V E.V D.L E.L (Sum.inl a),
      Relation.TransGen.lift (fun u => sumEquiv D.V E.V D.L E.L (Sum.inl u)) ?_ a a ha⟩
    rintro u w ⟨h1, h2⟩
    have e := stack_pair_inl D E u
    refine ⟨?_, fun hc => h2 ?_⟩
    · exact (vertexOf_sumEquiv_inl (W := E.V) (M := E.L) w).trans
        ((congrArg _ h1).trans ((vertexOf_sumEquiv_inl (W := E.V) (M := E.L)
          (D.graph.pair u)).symm.trans (congrArg vertexOf e.symm)))
    · exact Sum.inl_injective ((sumEquiv D.V E.V D.L E.L).injective (hc.trans e))
  have hr : ∀ (D E : TangleDiagram S), E.graph.HasCycle → (D.stack E).graph.HasCycle := by
    rintro D E ⟨a, ha⟩
    refine ⟨sumEquiv D.V E.V D.L E.L (Sum.inr a),
      Relation.TransGen.lift (fun u => sumEquiv D.V E.V D.L E.L (Sum.inr u)) ?_ a a ha⟩
    rintro u w ⟨h1, h2⟩
    have e := stack_pair_inr D E u
    refine ⟨?_, fun hc => h2 ?_⟩
    · exact (vertexOf_sumEquiv_inr (V := D.V) (L := D.L) w).trans
        ((congrArg _ h1).trans ((vertexOf_sumEquiv_inr (V := D.V) (L := D.L)
          (E.graph.pair u)).symm.trans (congrArg vertexOf e.symm)))
    · exact Sum.inr_injective ((sumEquiv D.V E.V D.L E.L).injective (hc.trans e))
  induction y using TangleSpace.induction_on with
  | h0 => simp
  | hof E =>
    refine ⟨?_, ?_⟩
    · refine Submodule.span_induction (p := fun x _ => stack k κ hκ x (of k κ E) ∈ cyclePart k κ)
        ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hx
      · rintro _ ⟨D, hD, rfl⟩
        rw [stack_of_of]
        exact Submodule.subset_span ⟨_, hl D E hD, rfl⟩
      · rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
      · rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha
    · refine Submodule.span_induction (p := fun x _ => stack k κ hκ (of k κ E) x ∈ cyclePart k κ)
        ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hx
      · rintro _ ⟨D, hD, rfl⟩
        rw [stack_of_of]
        exact Submodule.subset_span ⟨_, hr E D hD, rfl⟩
      · rw [map_add]; exact Submodule.add_mem _ ha hb
      · rw [map_smul]; exact Submodule.smul_mem _ c ha
  | hadd y z hy hz =>
    refine ⟨?_, ?_⟩
    · rw [map_add]; exact Submodule.add_mem _ hy.1 hz.1
    · rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hy.2 hz.2
  | hsmul c y hy =>
    refine ⟨?_, ?_⟩
    · rw [map_smul]; exact Submodule.smul_mem _ c hy.1
    · rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hy.2

end span

/-- The span of the diagrams with a cycle is not zero: the wheel with two spokes, a circle that
carries two legs, has a cycle, and over a field of characteristic zero its class is not zero. -/
theorem wheel_two_mem_cyclePart (F : Type*) [Field F] [CharZero F] :
    wheel F 2 ∈ cyclePart F (fun _ : Unit => SiteKind.asterisk) ∧ wheel F 2 ≠ 0 ∧
      cyclePart F (fun _ : Unit => SiteKind.asterisk) ≠ ⊥ := by
  have hmem : wheel F 2 ∈ cyclePart F (fun _ : Unit => SiteKind.asterisk) :=
    of_mem_cyclePart_of_doubleEdge F _ (wheelDiagram 2) (0 : Fin 2) (1 : Fin 2) (i := 1) (i' := 2)
      2 1 (by decide)
      (show (wheelGraph 2).pair (Sum.inl (0, 1)) = Sum.inl (1, 2) by decide)
      (show (wheelGraph 2).pair (Sum.inl (0, 2)) = Sum.inl (1, 1) by decide)
  have hne := WheelSanity.wheel_two_ne_zero F
  exact ⟨hmem, hne, fun h => hne ((Submodule.mem_bot F).mp (h ▸ hmem))⟩

/-- Every wheel with at least one spoke lies in the span of the diagrams with a cycle: its rim is
a cycle, however long. -/
theorem wheel_mem_cyclePart (k : Type*) [CommRing k] (n : ℕ) :
    wheel k (n + 1) ∈ cyclePart k (fun _ : Unit => SiteKind.asterisk) := by
  have hs : ∀ i : Fin (n + 1), (wheelGraph (n + 1)).Step (Sum.inl (i, 1))
      (Sum.inl (finRotate (n + 1) i, 1)) := fun i =>
    ⟨rfl, fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.snd (Sum.inl_injective h))⟩
  have hm : ∀ m : ℕ, Relation.TransGen (wheelGraph (n + 1)).Step (Sum.inl (0, 1))
      (Sum.inl ((finRotate (n + 1) ^ (m + 1)) 0, 1)) := by
    intro m
    induction m with
    | zero => exact Relation.TransGen.single (hs 0)
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.tail (hs _)
  have h1 := hm (orderOf (finRotate (n + 1)) - 1)
  rw [Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one] at h1
  exact Submodule.subset_span ⟨wheelDiagram (n + 1), ⟨_, h1⟩, rfl⟩

end TreeDiagramTest

end Jacobi

end
