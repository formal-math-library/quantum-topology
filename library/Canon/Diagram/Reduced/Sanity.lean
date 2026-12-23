/-
Tests for connected, reducible and reduced diagrams.
-/
import Canon.Diagram.Reduced
import Canon.Diagram.PlaneConnected
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.CutCrossing
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.PresentsConnected

namespace Diagram.PD.ReducedSanity

open Diagram Equiv.Perm

/-! ### Diagrams used in the tests, besides the standard ones -/

/-- The trefoil diagram together with a disjoint round circle. -/
def trefoilAndCircle : PD := { Example.trefoilLeft with loops := 1 }

/-- The arcs of the trefoil diagram with a curl. -/
abbrev trefoilWithCurlArcs : Fin 4 × ZMod 4 → Fin 4 × ZMod 4 := fun d => match d with
    | (0, 0) => (3, 3) | (3, 3) => (0, 0)
    | (0, 1) => (1, 2) | (1, 2) => (0, 1)
    | (0, 2) => (2, 1) | (2, 1) => (0, 2)
    | (0, 3) => (2, 0) | (2, 0) => (0, 3)
    | (1, 0) => (2, 3) | (2, 3) => (1, 0)
    | (1, 1) => (2, 2) | (2, 2) => (1, 1)
    | (1, 3) => (3, 0) | (3, 0) => (1, 3)
    | (3, 1) => (3, 2) | (3, 2) => (3, 1)

instance : Fact (IsPlanarPairing trefoilWithCurlArcs) := ⟨by decide⟩

/-- The trefoil diagram with a small curl added on one arc: crossings `(8,4,2,5)`, `(3,6,4,1)`,
`(5,2,6,3)` and the curl `(1,7,7,8)`. -/
def trefoilWithCurl : PD where
  numCrossings := 4
  edge := fun d => match d with
    | (0, 0) => (3, 3) | (3, 3) => (0, 0)
    | (0, 1) => (1, 2) | (1, 2) => (0, 1)
    | (0, 2) => (2, 1) | (2, 1) => (0, 2)
    | (0, 3) => (2, 0) | (2, 0) => (0, 3)
    | (1, 0) => (2, 3) | (2, 3) => (1, 0)
    | (1, 1) => (2, 2) | (2, 2) => (1, 1)
    | (1, 3) => (3, 0) | (3, 0) => (1, 3)
    | (3, 1) => (3, 2) | (3, 2) => (3, 1)
  edge_edge := by decide
  edge_ne := by decide
  isOver := PD.overOfOdd (fun _ => true)
  isOver_rot := PD.overOfOdd_rot _
  loops := 0

/-- The arcs of the curve with two clasped lobes. -/
abbrev claspedLobesArcs : Fin 5 × ZMod 4 → Fin 5 × ZMod 4 := fun d => match d with
    | (0, 1) => (1, 1) | (1, 1) => (0, 1)
    | (1, 3) => (2, 1) | (2, 1) => (1, 3)
    | (2, 3) => (0, 2) | (0, 2) => (2, 3)
    | (1, 0) => (2, 0) | (2, 0) => (1, 0)
    | (1, 2) => (2, 2) | (2, 2) => (1, 2)
    | (0, 0) => (3, 1) | (3, 1) => (0, 0)
    | (3, 3) => (4, 1) | (4, 1) => (3, 3)
    | (4, 3) => (0, 3) | (0, 3) => (4, 3)
    | (3, 0) => (4, 0) | (4, 0) => (3, 0)
    | (3, 2) => (4, 2) | (4, 2) => (3, 2)

instance : Fact (IsPlanarPairing claspedLobesArcs) := ⟨by decide⟩

/-- A curve with one crossing `0` and two lobes, each lobe clasped by a further circle (crossings
`1`, `2` on the left lobe and `3`, `4` on the right lobe): a diagram of a three-component link in
which the crossing `0` is not a curl, yet a circle through the outer face meets the diagram only
at `0`. -/
def claspedLobes : PD where
  numCrossings := 5
  edge := fun d => match d with
    | (0, 1) => (1, 1) | (1, 1) => (0, 1)
    | (1, 3) => (2, 1) | (2, 1) => (1, 3)
    | (2, 3) => (0, 2) | (0, 2) => (2, 3)
    | (1, 0) => (2, 0) | (2, 0) => (1, 0)
    | (1, 2) => (2, 2) | (2, 2) => (1, 2)
    | (0, 0) => (3, 1) | (3, 1) => (0, 0)
    | (3, 3) => (4, 1) | (4, 1) => (3, 3)
    | (4, 3) => (0, 3) | (0, 3) => (4, 3)
    | (3, 0) => (4, 0) | (4, 0) => (3, 0)
    | (3, 2) => (4, 2) | (4, 2) => (3, 2)
  edge_edge := by decide
  edge_ne := by decide
  isOver := PD.overOfOdd (fun _ => true)
  isOver_rot := PD.overOfOdd_rot _
  loops := 0

/-- The arcs of two trefoil diagrams side by side. -/
abbrev twoTrefoilsArcs : Fin 6 × ZMod 4 → Fin 6 × ZMod 4 := fun d => match d with
    | (0, 0) => (1, 3) | (1, 3) => (0, 0)
    | (0, 1) => (1, 2) | (1, 2) => (0, 1)
    | (0, 2) => (2, 1) | (2, 1) => (0, 2)
    | (0, 3) => (2, 0) | (2, 0) => (0, 3)
    | (1, 0) => (2, 3) | (2, 3) => (1, 0)
    | (1, 1) => (2, 2) | (2, 2) => (1, 1)
    | (3, 0) => (4, 3) | (4, 3) => (3, 0)
    | (3, 1) => (4, 2) | (4, 2) => (3, 1)
    | (3, 2) => (5, 1) | (5, 1) => (3, 2)
    | (3, 3) => (5, 0) | (5, 0) => (3, 3)
    | (4, 0) => (5, 3) | (5, 3) => (4, 0)
    | (4, 1) => (5, 2) | (5, 2) => (4, 1)

instance : Fact (IsPlanarPairing twoTrefoilsArcs) := ⟨by decide⟩

/-- Two trefoil diagrams side by side. -/
def twoTrefoils : PD where
  numCrossings := 6
  edge := fun d => match d with
    | (0, 0) => (1, 3) | (1, 3) => (0, 0)
    | (0, 1) => (1, 2) | (1, 2) => (0, 1)
    | (0, 2) => (2, 1) | (2, 1) => (0, 2)
    | (0, 3) => (2, 0) | (2, 0) => (0, 3)
    | (1, 0) => (2, 3) | (2, 3) => (1, 0)
    | (1, 1) => (2, 2) | (2, 2) => (1, 1)
    | (3, 0) => (4, 3) | (4, 3) => (3, 0)
    | (3, 1) => (4, 2) | (4, 2) => (3, 1)
    | (3, 2) => (5, 1) | (5, 1) => (3, 2)
    | (3, 3) => (5, 0) | (5, 0) => (3, 3)
    | (4, 0) => (5, 3) | (5, 3) => (4, 0)
    | (4, 1) => (5, 2) | (5, 2) => (4, 1)
  edge_edge := by decide
  edge_ne := by decide
  isOver := PD.overOfOdd (fun _ => true)
  isOver_rot := PD.overOfOdd_rot _
  loops := 0

theorem trefoilWithCurl_isPlanar : trefoilWithCurl.IsPlanar := by decide

theorem trefoilWithCurl_numComponents : trefoilWithCurl.numComponentsB = 1 := by decide

theorem claspedLobes_isPlanar : claspedLobes.IsPlanar := by decide

theorem claspedLobes_numComponents : claspedLobes.numComponentsB = 3 := by decide

theorem twoTrefoils_isPlanar : twoTrefoils.IsPlanar := by decide

theorem twoTrefoils_numComponents : twoTrefoils.numComponentsB = 2 := by decide

/-! ### Connected diagrams -/

theorem unknot_isConnected : Example.unknot.IsConnected := by decide

theorem kink_isConnected : Example.kink.IsConnected := by decide

theorem hopf_isConnected : Example.hopf.IsConnected := by decide

theorem trefoilLeft_isConnected : Example.trefoilLeft.IsConnected := by decide

theorem figureEight_isConnected : Example.figureEight.IsConnected := by decide

theorem claspedLobes_isConnected : claspedLobes.IsConnected := by decide

theorem empty_not_isConnected : ¬ Example.empty.IsConnected := by decide

theorem unlink_two_not_isConnected : ¬ (Example.unlink 2).IsConnected := by decide

theorem trefoilAndCircle_not_isConnected : ¬ trefoilAndCircle.IsConnected := by decide

theorem twoTrefoils_not_isConnected : ¬ twoTrefoils.IsConnected := by decide

/-- A diagram is connected exactly when its connected pieces with crossings, found by a
breadth-first search along the arcs, and its components without crossings number one in all: the
count of pieces that enters the test of planarity. -/
theorem isConnected_iff_numPieces_add_loops (D : PD) :
    D.IsConnected ↔ D.numPieces + D.loops = 1 := by
  unfold IsConnected
  change (_ ∨ (_ ∧ (SimpleGraph.fromRel D.Adj).Connected)) ↔ _
  rw [D.connected_fromRel_adj_iff]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · rw [D.numPieces_eq_zero_iff.2 h0, h1]
    · rw [h0, h1]
  · intro h
    rcases Nat.eq_zero_or_pos D.numPieces with h0 | h0
    · exact Or.inl ⟨D.numPieces_eq_zero_iff.1 h0, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- A diagram is connected exactly when it is a single closed curve without crossings, or it has a
crossing, no component without crossings, and any two crossings are joined by a chain of arcs. -/
theorem isConnected_iff (D : PD) :
    D.IsConnected ↔ (D.numCrossings = 0 ∧ D.loops = 1) ∨
      (0 < D.numCrossings ∧ D.loops = 0 ∧
        ∀ c c' : D.Crossing, Relation.ReflTransGen D.Adj c c') := by
  rw [isConnected_iff_numPieces_add_loops]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos D.numPieces with h0 | h0
    · exact Or.inl ⟨D.numPieces_eq_zero_iff.1 h0, by omega⟩
    · exact Or.inr ⟨D.numPieces_pos_iff.1 h0, by omega,
        D.reachable_of_numPieces_eq_one (by omega)⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1, h2⟩)
    · rw [D.numPieces_eq_zero_iff.2 h0, h1]
    · rw [D.numPieces_eq_one_of_reachable h0 h2, h1]

/-- A connected diagram has a component: the diagram with nothing drawn is not connected. -/
theorem IsConnected.numComponents_pos {D : PD} (h : D.IsConnected) : 0 < D.numComponentsB := by
  rcases (isConnected_iff D).1 h with ⟨-, h1⟩ | ⟨h0, -, -⟩
  · unfold numComponentsB
    omega
  · by_contra hz
    have h2 : numCycles (D.oppPerm * D.edgePerm) = 0 := by
      unfold numComponentsB at hz
      have := D.even_numCycles_strand
      rcases this with ⟨k, hk⟩
      omega
    exact absurd (D.numCycles_strand_eq_zero_iff.1 h2) (by omega)

/-- A connected diagram with a crossing has no component without crossings. -/
theorem IsConnected.loops_eq_zero {D : PD} (h : D.IsConnected) (c : D.Crossing) : D.loops = 0 := by
  rcases (isConnected_iff D).1 h with ⟨h0, -⟩ | ⟨-, h1, -⟩
  · exact absurd c.isLt (by omega)
  · exact h1

/-- The code of a plane diagram is connected exactly when the curves of the plane diagram form a
connected subset of the plane: the two notions of a connected diagram agree. -/
theorem isConnected_iff_of_presents {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k}
    (h : P.Presents o D) : P.IsConnected ↔ D.IsConnected :=
  (isConnected_iff_numPieces_add_loops P).trans h.numPieces_add_loops_eq_one_iff

/-- The crossingless diagram with `k` circles is connected exactly when `k = 1`. -/
theorem unlink_isConnected_iff (k : ℕ) : (Example.unlink k).IsConnected ↔ k = 1 := by
  rw [isConnected_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h (lt_irrefl 0)
  · intro h
    exact Or.inl ⟨rfl, h⟩

/-- A diagram of a knot is connected. -/
theorem isConnected_of_numComponents_eq_one (D : PD) (h : D.numComponentsB = 1) :
    D.IsConnected := by
  rw [isConnected_iff_numPieces_add_loops]
  rcases D.numComponents_eq_one_iff.1 h with ⟨h0, h1⟩ | ⟨h2, h1⟩
  · rw [D.numPieces_eq_zero_iff.2 h0, h1]
  · rw [D.numPieces_eq_one_of_numCycles_strand_eq_two h2, h1]

/-- Connectedness does not depend on the crossing information. -/
theorem isConnected_mirror (D : PD) : D.mirror.IsConnected ↔ D.IsConnected :=
  Iff.rfl

/-- Connectedness does not depend on the labelling of the crossings and darts. -/
theorem isConnected_congr {D D' : PD} (h : D.Iso D') : D.IsConnected ↔ D'.IsConnected := by
  obtain ⟨e, r, hv⟩ := (D.iso_iff D').1 h
  rw [isConnected_iff_numPieces_add_loops, isConnected_iff_numPieces_add_loops, hv.numPieces_eq,
    hv.loops_eq]

/-! ### Nugatory crossings -/

theorem kink_isNugatory : Example.kink.IsNugatory ⟨0, by decide⟩ := by decide

theorem trefoilLeft_not_isNugatory : ∀ c, ¬ Example.trefoilLeft.IsNugatory c := by decide

theorem trefoilWithCurl_isNugatory_iff : ∀ c, trefoilWithCurl.IsNugatory c ↔ c.val = 3 := by decide

theorem claspedLobes_isNugatory_iff : ∀ c, claspedLobes.IsNugatory c ↔ c.val = 0 := by decide

/-- A crossing joined to itself by an arc is nugatory; in particular a crossing forming a curl. -/
theorem isNugatory_of_edge_fst_eq (D : PD) {c : D.Crossing} {k : ZMod 4}
    (h : (D.edge (c, k)).1 = c) : D.IsNugatory c :=
  D.exists_sameCycle_of_edge_fst_eq h

/-- A crossing is nugatory exactly when the faces at its four corners are fewer than four: the
four darts of the crossing lie on fewer than four cycles of the face permutation. -/
theorem isNugatory_iff_ncard_lt (D : PD) (c : D.Crossing) :
    D.IsNugatory c ↔ (Set.range fun i : ZMod 4 =>
      (Quotient.mk (SameCycle.setoid (D.rotPerm * D.edgePerm)) (c, i))).ncard < 4 := by
  classical
  set f : ZMod 4 → Quotient (SameCycle.setoid (D.rotPerm * D.edgePerm)) :=
    fun i => Quotient.mk _ (c, i) with hf
  have h4 : (Finset.univ : Finset (ZMod 4)).card = 4 := by
    rw [Finset.card_univ, ZMod.card]
  have hcard : (Set.range f).ncard = (Finset.univ.image f).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hcard]
  have hle : (Finset.univ.image f).card ≤ 4 := le_trans Finset.card_image_le (le_of_eq h4)
  have hinj : (Finset.univ.image f).card = 4 ↔ Function.Injective f := by
    constructor
    · intro h
      have := Finset.card_image_iff.1 (h.trans h4.symm)
      rwa [Finset.coe_univ, Set.injOn_univ] at this
    · intro h
      rw [Finset.card_image_of_injective _ h, h4]
  have hnug : D.IsNugatory c ↔ ¬ Function.Injective f := by
    unfold IsNugatory
    constructor
    · rintro ⟨i, j, hij, hs⟩ hinj
      exact hij (hinj (Quotient.sound hs))
    · intro hn
      rw [Function.Injective] at hn
      push Not at hn
      obtain ⟨i, j, hfij, hij⟩ := hn
      exact ⟨i, j, hij, Quotient.exact hfij⟩
  rw [hnug, ← hinj]
  omega

/-- A diagram is reduced exactly when four distinct faces meet at every crossing: the four darts
of each crossing lie on four different cycles of the face permutation. -/
theorem isReduced_iff_ncard_eq (D : PD) :
    D.IsReduced ↔ ∀ c : D.Crossing, (Set.range fun i : ZMod 4 =>
      (Quotient.mk (SameCycle.setoid (D.rotPerm * D.edgePerm)) (c, i))).ncard = 4 := by
  classical
  refine forall_congr' fun c => ?_
  rw [isNugatory_iff_ncard_lt]
  have hle : (Set.range fun i : ZMod 4 =>
      (Quotient.mk (SameCycle.setoid (D.rotPerm * D.edgePerm)) (c, i))).ncard ≤ 4 := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
    refine le_trans Finset.card_image_le (le_of_eq ?_)
    rw [Finset.card_univ, ZMod.card]
  omega

/-- Being nugatory does not depend on the crossing information. -/
theorem isNugatory_mirror (D : PD) (c : D.Crossing) : D.mirror.IsNugatory c ↔ D.IsNugatory c :=
  Iff.rfl

/-- A relabelling carries nugatory crossings to nugatory crossings. -/
theorem isNugatory_of_isIsoVia {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D.IsIsoVia D' e r) {c : D.Crossing} (hc : D.IsNugatory c) :
    D'.IsNugatory (e c) := by
  obtain ⟨i, j, hij, k, hk⟩ := hc
  have hconj : ∀ d, (D'.rotPerm * D'.edgePerm) (h.dartEquiv d) =
      h.dartEquiv ((D.rotPerm * D.edgePerm) d) := by
    intro d
    change D'.rot (D'.edge (h.dartEquiv d)) = h.dartEquiv (D.rot (D.edge d))
    rw [h.edge_dartEquiv, h.rot_dartEquiv]
  have hφ : D'.rotPerm * D'.edgePerm = h.dartEquiv.permCongrHom (D.rotPerm * D.edgePerm) := by
    ext d : 1
    have := hconj (h.dartEquiv.symm d)
    simpa [Equiv.permCongrHom] using this
  refine ⟨i + r c, j + r c, fun hh => hij (add_right_cancel hh), k, ?_⟩
  change ((D'.rotPerm * D'.edgePerm) ^ k) (h.dartEquiv (c, i)) = h.dartEquiv (c, j)
  rw [hφ, ← map_zpow, ← hk]
  simp [Equiv.permCongrHom]

/-! ### Reduced diagrams -/

theorem empty_isReduced : Example.empty.IsReduced := by decide

theorem unknot_isReduced : Example.unknot.IsReduced := by decide

theorem hopf_isReduced : Example.hopf.IsReduced := by decide

theorem trefoilLeft_isReduced : Example.trefoilLeft.IsReduced := by decide

theorem trefoilRight_isReduced : Example.trefoilRight.IsReduced := by decide

theorem figureEight_isReduced : Example.figureEight.IsReduced := by decide

theorem trefoilAndCircle_isReduced : trefoilAndCircle.IsReduced := by decide

theorem twoTrefoils_isReduced : twoTrefoils.IsReduced := by decide

theorem kink_not_isReduced : ¬ Example.kink.IsReduced := by decide

theorem kinkNeg_not_isReduced : ¬ Example.kinkNeg.IsReduced := by decide

theorem trefoilWithCurl_not_isReduced : ¬ trefoilWithCurl.IsReduced := by decide

theorem claspedLobes_not_isReduced : ¬ claspedLobes.IsReduced := by decide

/-- In a reduced diagram no arc joins a crossing to itself. -/
theorem IsReduced.edge_fst_ne {D : PD} (h : D.IsReduced) (d : D.Dart) : (D.edge d).1 ≠ d.1 :=
  fun hd => h d.1 (isNugatory_of_edge_fst_eq D (c := d.1) (k := d.2) hd)

/-- Being reduced does not depend on the crossing information. -/
theorem isReduced_mirror (D : PD) : D.mirror.IsReduced ↔ D.IsReduced :=
  Iff.rfl

/-- Being reduced does not depend on the labelling of the crossings and darts. -/
theorem isReduced_congr {D D' : PD} (h : D.Iso D') : D.IsReduced ↔ D'.IsReduced := by
  obtain ⟨e, r, hv⟩ := (D.iso_iff D').1 h
  constructor
  · intro hD c' hc'
    have := isNugatory_of_isIsoVia hv.symm hc'
    exact hD _ this
  · intro hD' c hc
    exact hD' _ (isNugatory_of_isIsoVia hv hc)

/-! ### The cut test -/

theorem kink_numPiecesWithout : Example.kink.numPiecesWithout ⟨0, by decide⟩ = 2 := by decide

theorem trefoilLeft_numPiecesWithout : ∀ c, Example.trefoilLeft.numPiecesWithout c = 1 := by
  decide

theorem claspedLobes_numPiecesWithout :
    ∀ c, claspedLobes.numPiecesWithout c = if c.val = 0 then 2 else 1 := by decide

theorem trefoilAndCircle_numPiecesWithout : ∀ c, trefoilAndCircle.numPiecesWithout c = 2 := by
  decide

theorem twoTrefoils_numPiecesWithout : ∀ c, twoTrefoils.numPiecesWithout c = 2 := by decide

theorem kink_isReducible : Example.kink.IsReducible := by decide

theorem trefoilWithCurl_isReducible : trefoilWithCurl.IsReducible := by decide

theorem claspedLobes_isReducible : claspedLobes.IsReducible := by decide

theorem unknot_not_isReducible : ¬ Example.unknot.IsReducible := by decide

theorem hopf_not_isReducible : ¬ Example.hopf.IsReducible := by decide

theorem trefoilLeft_not_isReducible : ¬ Example.trefoilLeft.IsReducible := by decide

theorem figureEight_not_isReducible : ¬ Example.figureEight.IsReducible := by decide

/-- On a diagram in several pieces the cut test answers yes at every crossing, although no
crossing is nugatory. -/
theorem trefoilAndCircle_isReducible : trefoilAndCircle.IsReducible := by decide

theorem twoTrefoils_isReducible : twoTrefoils.IsReducible := by decide

/-- The search that avoids the crossing `c` is a breadth-first search along the arcs. -/
theorem mem_ballAvoiding_succ (D : PD) (c c' : D.Crossing) (k : ℕ) (x : D.Crossing) :
    x ∈ D.ballAvoiding c c' (k + 1) ↔
      x ∈ D.ballAvoiding c c' k ∨ x ≠ c ∧ ∃ y ∈ D.ballAvoiding c c' k, D.Adj y x := by
  simp only [ballAvoiding, Finset.mem_union, Finset.mem_erase, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_univ, true_and, Adj]

/-- The search that avoids the crossing `c` finds, from `c'`, exactly the crossings joined to `c'`
by a chain of arcs none of which ends at `c`. -/
theorem mem_ballAvoiding_iff (D : PD) (c c' x : D.Crossing) :
    x ∈ D.ballAvoiding c c' D.numCrossings ↔
      Relation.ReflTransGen (fun x y => y ≠ c ∧ D.Adj x y) c' x := by
  refine Finset.mem_search_iff (B := D.ballAvoiding c c') rfl (fun k x => ?_)
    (by rw [Fintype.card_fin]) x
  rw [mem_ballAvoiding_succ]
  exact or_congr Iff.rfl ⟨fun ⟨hxc, y, hy, hyx⟩ => ⟨y, hy, hxc, hyx⟩,
    fun ⟨y, hy, hxc, hyx⟩ => ⟨hxc, y, hy, hyx⟩⟩

/-- Cutting out a crossing leaves at least one piece. -/
theorem numPiecesWithout_pos (D : PD) (c : D.Crossing) : 0 < D.numPiecesWithout c := by
  have := D.card_search_pos c (D.ballAvoiding c)
  unfold numPiecesWithout
  omega

/-- Cutting out the crossing `c` leaves a picture in several pieces exactly when the diagram has a
component without crossings, or an arc joins `c` to itself, or two crossings other than `c` are
not joined by any chain of arcs avoiding `c`. -/
theorem one_lt_numPiecesWithout_iff (D : PD) (c : D.Crossing) :
    1 < D.numPiecesWithout c ↔ 0 < D.loops ∨ (∃ k, (D.edge (c, k)).1 = c) ∨
      ∃ c' c'', c' ≠ c ∧ c'' ≠ c ∧
        ¬ Relation.ReflTransGen (fun x y => y ≠ c ∧ D.Adj x y) c' c'' := by
  have h1 := D.card_search_pos c (D.ballAvoiding c)
  have h2 := D.one_lt_card_search_iff (c := c) (B := D.ballAvoiding c) (fun _ => rfl)
    (mem_ballAvoiding_succ D c)
  rw [← h2]
  unfold numPiecesWithout
  omega

/-- A diagram is reducible exactly when it has a crossing `c` such that the picture with `c` cut
out is not in one piece: there is a component without crossings, or an arc from `c` to `c`, or
two other crossings that no chain of arcs avoiding `c` joins. -/
theorem isReducible_iff (D : PD) :
    D.IsReducible ↔ ∃ c : D.Crossing, 0 < D.loops ∨ (∃ k, (D.edge (c, k)).1 = c) ∨
      ∃ c' c'', c' ≠ c ∧ c'' ≠ c ∧
        ¬ Relation.ReflTransGen (fun x y => y ≠ c ∧ D.Adj x y) c' c'' :=
  exists_congr fun c => one_lt_numPiecesWithout_iff D c

/-- A diagram in several pieces is reducible as soon as it has a crossing: the cut test answers
yes at every crossing. -/
theorem one_lt_numPiecesWithout_of_not_isConnected (D : PD) (h : ¬ D.IsConnected)
    (c : D.Crossing) : 1 < D.numPiecesWithout c := by
  rw [one_lt_numPiecesWithout_iff]
  by_cases hl : 0 < D.loops
  · exact Or.inl hl
  right
  by_cases hself : ∃ k, (D.edge (c, k)).1 = c
  · exact Or.inl hself
  right
  push Not at hself
  have hpos : 0 < D.numPieces := D.numPieces_pos_iff.2 c.pos
  have hne : D.numPieces ≠ 1 := by
    intro h1
    apply h
    rw [isConnected_iff_numPieces_add_loops]
    omega
  have hex : ∃ x, ¬ Relation.ReflTransGen D.Adj c x := by
    by_contra hall
    push Not at hall
    exact hne (D.numPieces_eq_one_of_reachable c.pos fun a b =>
      (D.reflTransGen_adj_symm (hall a)).trans (hall b))
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, (D.edge (c, 0)).1, fun hxc => hx (hxc ▸ Relation.ReflTransGen.refl), hself 0,
    fun hr => hx ?_⟩
  have h1 : Relation.ReflTransGen D.Adj x (D.edge (c, 0)).1 :=
    Relation.ReflTransGen.mono (fun _ _ hab => hab.2) _ _ hr
  exact (Relation.ReflTransGen.single ⟨0, rfl⟩).trans (D.reflTransGen_adj_symm h1)

/-- On a connected planar diagram a crossing is nugatory exactly when cutting it out leaves a
picture in several pieces. -/
theorem isNugatory_iff_one_lt_numPiecesWithout (D : PD) (hP : D.IsPlanar) (hC : D.IsConnected)
    (c : D.Crossing) : D.IsNugatory c ↔ 1 < D.numPiecesWithout c := by
  have hpos : 0 < D.numPieces := D.numPieces_pos_iff.2 c.pos
  have hC' : D.numPieces + D.loops = 1 := (isConnected_iff_numPieces_add_loops D).1 hC
  constructor
  · rintro ⟨i, j, hij, hs⟩
    have := D.one_lt_card_search_of_sameCycle hP hij hs (B := D.ballAvoiding c) (fun _ => rfl)
      (mem_ballAvoiding_succ D c)
    unfold numPiecesWithout
    omega
  · intro h
    refine D.exists_sameCycle_of_one_lt_card_search (by omega) (B := D.ballAvoiding c)
      (fun _ => rfl) (mem_ballAvoiding_succ D c) ?_
    unfold numPiecesWithout at h
    omega

/-- For connected planar diagrams the two notions of a reduced diagram agree: the cut test finds
the diagram reducible exactly when some crossing is nugatory. -/
theorem isReducible_iff_not_isReduced (D : PD) (hP : D.IsPlanar) (hC : D.IsConnected) :
    D.IsReducible ↔ ¬ D.IsReduced := by
  unfold IsReducible IsReduced
  rw [not_forall_not]
  exact exists_congr fun c => (isNugatory_iff_one_lt_numPiecesWithout D hP hC c).symm

/-- For diagrams of knots in the plane the two notions of a reduced diagram agree. -/
theorem isReducible_iff_not_isReduced_of_numComponents (D : PD) (hP : D.IsPlanar)
    (h : D.numComponentsB = 1) : D.IsReducible ↔ ¬ D.IsReduced :=
  isReducible_iff_not_isReduced D hP (isConnected_of_numComponents_eq_one D h)

/-- A diagram in several pieces with a crossing is reducible. -/
theorem isReducible_of_not_isConnected (D : PD) (h : ¬ D.IsConnected) (c : D.Crossing) :
    D.IsReducible :=
  ⟨c, one_lt_numPiecesWithout_of_not_isConnected D h c⟩

/-- The pieces left when a crossing is cut out do not depend on the crossing information. -/
theorem numPiecesWithout_mirror (D : PD) (c : D.Crossing) :
    D.mirror.numPiecesWithout c = D.numPiecesWithout c := by
  have hb : ∀ (c' : D.Crossing) (k : ℕ), D.mirror.ballAvoiding c c' k = D.ballAvoiding c c' k := by
    intro c' k
    induction k with
    | zero => rfl
    | succ k ih =>
      change D.mirror.ballAvoiding c c' k ∪ _ = D.ballAvoiding c c' k ∪ _
      rw [ih]
      rfl
  have h : ((Finset.univ.erase c).image fun c' => D.mirror.ballAvoiding c c' D.numCrossings) =
      (Finset.univ.erase c).image fun c' => D.ballAvoiding c c' D.numCrossings :=
    Finset.image_congr fun c' _ => hb c' _
  unfold numPiecesWithout
  exact congrArg (fun s : Finset (Finset D.Crossing) =>
    s.card + (Finset.univ.filter fun i : ZMod 4 => (D.edge (c, i)).1 = c).card / 2 + D.loops) h

/-- The cut test does not depend on the crossing information. -/
theorem isReducible_mirror (D : PD) : D.mirror.IsReducible ↔ D.IsReducible :=
  ⟨fun ⟨c, h⟩ => ⟨c, h.trans_eq (numPiecesWithout_mirror D c)⟩,
    fun ⟨c, h⟩ => ⟨c, h.trans_eq (numPiecesWithout_mirror D c).symm⟩⟩

end Diagram.PD.ReducedSanity
