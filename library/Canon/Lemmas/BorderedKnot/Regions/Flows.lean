/-
The regions of the row diagram of a knot: one independent cycle of slab regions.
-/
import Canon.Lemmas.BorderedKnot.Regions.Incidence
import Canon.Lemmas.BorderedKnot.Regions.Nodes
import Canon.Lemmas.BorderedKnot.StateSum.ToPD

/-!
# The cycles of the slab regions of a knot

Neighbouring slab regions meet along the intervals of the lines between the rows.  A function on
the regions that agrees along them is fixed, up to a constant, by its jumps across the strands,
which form a flow on the knot.  The flows of a knot with `c` crossings have dimension at most
`c + 1`, so the intervals have one independent cycle, the one around the diagram.

## Main results

* `BorderedKnot.Regions.finrank_ker_divergence_le_one`: one independent cycle.
* `BorderedKnot.Regions.eq_zero_of_divergence_eq_zero`: a cycle that vanishes at the left of a
  line is zero.
-/

namespace BorderedKnot.Regions

open Diagram Diagram.Sliced Module BorderedKnot.StateSum

variable {w : List (List Elementary)} {o : List (List Bool)}

/-- The piece of a row that is not a vertical strand. -/
abbrev piece (w : List (List Elementary)) (j : ℕ) : Elementary := turnPiece (layer w j)

/-- The place of that piece. -/
abbrev place (w : List (List Elementary)) (j : ℕ) : ℕ := turnAt (layer w j)

/-- The number of regions of the slab of a row. -/
def slabCount (w : List (List Elementary)) (j : ℕ) : ℕ :=
  nodeCount (piece w j) (place w j)
    (simpleEnds (layer w j) true - place w j - (piece w j).ends true)

/-- The regions of all slabs. -/
abbrev Node (w : List (List Elementary)) : Type := Σ j : Fin w.length, Fin (slabCount w j.val)

/-- The intervals of the lines between the rows. -/
abbrev Edge (w : List (List Elementary)) : Type :=
  Σ i : Fin (w.length - 1), Fin (simpleEnds (layer w (i.val + 1)) true + 1)

/-- The number of regions of a slab, with its piece at `p` and `q` strands on its right. -/
theorem slabCount_eq {j p q : ℕ} {e : Elementary} (h : RowShape w o j p e q) :
    slabCount w j = nodeCount e p q := by
  simp only [slabCount, piece, place, h.turnAt_eq, h.turnPiece_eq, h.top]
  congr 1
  omega

/-- The regions at the two lines of a row. -/
theorem node_lt_slabCount (hd : IsRowDiagram w o) {j : ℕ} (hj : j < w.length) (a : ℕ) :
    (a ≤ simpleEnds (layer w j) true → topNode (piece w j) (place w j) a < slabCount w j) ∧
      (a ≤ simpleEnds (layer w (j + 1)) true →
        botNode (piece w j) (place w j) a < slabCount w j) := by
  obtain ⟨q, h⟩ := hd.shape hj
  rw [slabCount_eq h, h.top, h.bottom]
  exact node_lt h.ne_id _ _ _

/-- The region above an interval. -/
noncomputable def upperEnd (hd : IsRowDiagram w o) (x : Edge w) : Node w :=
  ⟨⟨x.1, by omega⟩, ⟨botNode (piece w x.1) (place w x.1) x.2,
    (node_lt_slabCount hd (by omega) _).2 (Nat.le_of_lt_succ x.2.isLt)⟩⟩

/-- The region below an interval. -/
noncomputable def lowerEnd (hd : IsRowDiagram w o) (x : Edge w) : Node w :=
  ⟨⟨x.1 + 1, by omega⟩, ⟨topNode (piece w (x.1 + 1)) (place w (x.1 + 1)) x.2,
    (node_lt_slabCount hd (by omega) _).1 (Nat.le_of_lt_succ x.2.isLt)⟩⟩

/-- A function on the regions, on all numbers. -/
def valueAt (g : Node w → ℚ) (j n : ℕ) : ℚ :=
  if h : j < w.length ∧ n < slabCount w j then g ⟨⟨j, h.1⟩, ⟨n, h.2⟩⟩ else 0

/-- The value at a region. -/
theorem valueAt_node (g : Node w → ℚ) (v : Node w) : valueAt g v.1 v.2 = g v :=
  dif_pos ⟨v.1.isLt, v.2.isLt⟩

/-- A function in the kernel of the coboundary agrees along the lines. -/
theorem valueAt_line (hd : IsRowDiagram w o) {g : Node w → ℚ}
    (hg : g ∈ LinearMap.ker (coboundary (upperEnd hd) (lowerEnd hd))) {j : ℕ}
    (hj : j + 1 < w.length) {a : ℕ} (ha : a ≤ simpleEnds (layer w (j + 1)) true) :
    valueAt g j (botNode (piece w j) (place w j) a) =
      valueAt g (j + 1) (topNode (piece w (j + 1)) (place w (j + 1)) a) := by
  have h₁ := congrFun (LinearMap.mem_ker.1 hg) ⟨⟨j, by omega⟩, ⟨a, Nat.lt_succ_of_le ha⟩⟩
  rw [coboundary_apply, Pi.zero_apply, sub_eq_zero, ← valueAt_node g, ← valueAt_node g] at h₁
  exact h₁

/-- Through a point of a line the jumps are opposite. -/
theorem jump_cross (hd : IsRowDiagram w o) {g : Node w → ℚ}
    (hg : g ∈ LinearMap.ker (coboundary (upperEnd hd) (lowerEnd hd))) {z : ℕ × Bool × ℕ}
    (hz : IsEnd w z) : jump w (valueAt g) (Sliced.cross z) = -jump w (valueAt g) z := by
  have hlen := lt_length_of_lt_simpleEnds hz
  have hout := hz.isOuter hd.sliced
  obtain ⟨j, side, a⟩ := z
  obtain ⟨q, h⟩ := hd.shape hlen
  cases side
  · have ha : a < simpleEnds (layer w j) false := hz
    rw [h.bottom_eq] at ha
    have hj : j + 1 < w.length := by
      have : ¬j + 1 = w.length := by simpa [isOuter] using hout
      omega
    simp only [jump, Sliced.cross, if_true, Bool.false_eq_true, if_false]
    rw [valueAt_line hd hg hj ha.le, valueAt_line hd hg hj ha]
    simp
  · have ha : a < simpleEnds (layer w j) true := hz
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := by
      rcases j with _ | i
      · simp [isOuter] at hout
      · exact ⟨i, rfl⟩
    simp only [jump, Sliced.cross, if_true, Bool.false_eq_true, if_false, Nat.add_sub_cancel]
    rw [valueAt_line hd hg hlen ha.le, valueAt_line hd hg hlen ha]
    simp

/-- The jumps across the strands, as a linear map. -/
def jumps (w : List (List Elementary)) (o : List (List Bool)) :
    (Node w → ℚ) →ₗ[ℚ] Entering w o → ℚ where
  toFun g x := jump w (valueAt g) x.1
  map_add' g g' := by
    have : ∀ j n, valueAt (g + g') j n = valueAt g j n + valueAt g' j n := fun j n => by
      unfold valueAt; split_ifs <;> simp
    funext x
    simp only [jump, this, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c g := by
    have : ∀ j n, valueAt (c • g) j n = c * valueAt g j n := fun j n => by
      unfold valueAt; split_ifs <;> simp
    funext x
    simp only [jump, this, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- A function without jumps that vanishes at one region is zero. -/
theorem eq_zero_of_jumps_eq_zero (hd : IsRowDiagram w o) {g : Node w → ℚ}
    (hg : g ∈ LinearMap.ker (coboundary (upperEnd hd) (lowerEnd hd)))
    (hjump : jumps w o g = 0) (h₀ : valueAt g 0 0 = 0) : g = 0 := by
  have hall : ∀ z, IsEnd w z → jump w (valueAt g) z = 0 := by
    intro z hz
    cases hz' : along o z
    · have hent : IsEntering w o (exit w z) := ⟨hz.exit, by rw [hd.along_exit hz, hz']; rfl⟩
      have h₁ : jump w (valueAt g) (Sliced.next w (exit w z)) = 0 :=
        congrFun hjump ⟨_, hent.next hd⟩
      rwa [Sliced.next, hz.exit_exit, jump_cross hd hg hz, neg_eq_zero] at h₁
    · exact congrFun hjump ⟨z, hz, hz'⟩
  have hnode : ∀ j < w.length, ∀ n < slabCount w j, valueAt g j n = valueAt g j 0 := by
    intro j hj n hn
    obtain ⟨q, h⟩ := hd.shape hj
    have hne : piece w j ≠ Elementary.id := h.ne_id
    have h0 : topNode (piece w j) (place w j) 0 = 0 ∧ botNode (piece w j) (place w j) 0 = 0 := by
      revert hne
      cases piece w j <;> simp [topNode, botNode, turnNode, plainNode]
    have htop : ∀ a ≤ simpleEnds (layer w j) true,
        valueAt g j (topNode (piece w j) (place w j) a) = valueAt g j 0 := by
      intro a ha
      induction a with
      | zero => rw [h0.1]
      | succ a ih =>
        have h₁ := hall (j, true, a) (show a < simpleEnds (layer w j) true by omega)
        rw [← ih (by omega)]
        simp only [jump, if_true, sub_eq_zero] at h₁
        exact h₁
    have hbot : ∀ a ≤ simpleEnds (layer w (j + 1)) true,
        valueAt g j (botNode (piece w j) (place w j) a) = valueAt g j 0 := by
      intro a ha
      induction a with
      | zero => rw [h0.2]
      | succ a ih =>
        have h₁ := hall (j, false, a)
          (show a < simpleEnds (layer w j) false by rw [h.bottom_eq]; omega)
        rw [← ih (by omega)]
        simp only [jump, Bool.false_eq_true, if_false, sub_eq_zero] at h₁
        exact h₁.symm
    rw [slabCount_eq h] at hn
    rcases exists_node_eq hne hn with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact htop a (by rw [h.top]; exact ha)
    · exact hbot a (by rw [h.bottom]; exact ha)
  have hrow : ∀ j < w.length, valueAt g j 0 = 0 := by
    intro j hj
    induction j with
    | zero => exact h₀
    | succ j ih =>
      have h₁ := valueAt_line hd hg hj (Nat.zero_le (simpleEnds (layer w (j + 1)) true))
      have hb := (node_lt_slabCount hd (show j < w.length by omega) 0).2 (Nat.zero_le _)
      have ht := (node_lt_slabCount hd hj 0).1 (Nat.zero_le _)
      rw [hnode j (by omega) _ hb, hnode (j + 1) hj _ ht, ih (by omega)] at h₁
      exact h₁.symm
  funext v
  rw [← valueAt_node g v, hnode _ v.1.isLt _ v.2.isLt, hrow _ v.1.isLt]
  rfl

/-- The crossings, as rows. -/
def crossRows (w : List (List Elementary)) : Finset ℕ :=
  (Finset.range w.length).filter fun j => (piece w j).isCross = true

/-- An entering end at a crossing is one of its two entering ends. -/
theorem eq_in_of_isCrossEnd (hd : IsRowDiagram w o) {g : ℕ × Bool × ℕ} (hg : IsEntering w o g)
    (hc : isCrossEnd w g = true) :
    g.1 ∈ crossRows w ∧ (g = inLeft o g.1 (place w g.1) ∨ g = inRight o g.1 (place w g.1)) := by
  obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hg.1.exists_piece
  obtain ⟨j, side, a⟩ := g
  obtain rfl : a = simpleEnds s₁ side + loc := ha
  rw [isCrossEnd_of_piece hrow side hloc] at hc
  obtain ⟨hat, hpiece, hends⟩ := eq_turn_of_countP (s₁ := s₁) (s₂ := s₂) (e := e)
    (by rintro rfl; simp [Elementary.isCross] at hc) (hd.one_turn _ (List.mem_of_getElem? hrow))
  have hj : j < w.length := (List.getElem?_eq_some_iff.1 hrow).1
  refine ⟨by simp [crossRows, piece, layer_eq_of_getElem? hrow, hpiece, hc, hj], ?_⟩
  obtain ⟨q, h⟩ := hd.shape hj
  have hcross := h.cross (by rw [layer_eq_of_getElem? hrow, hpiece]; exact hc)
  have halong := hg.2
  rw [hends] at halong ⊢
  simp only [place, layer_eq_of_getElem? hrow, hat] at hcross ⊢
  have hb : ∀ i, along o (j, false, i) = dir o (j + 1) i := fun _ => rfl
  have ht : ∀ i, along o (j, true, i) = !dir o j i := fun _ => rfl
  have hlt : loc = 0 ∨ loc = 1 := by
    dsimp only at hloc
    have : e.ends side = 2 := by
      cases e <;> cases side <;> simp_all [Elementary.isCross, Elementary.ends]
    omega
  rcases hlt with rfl | rfl <;> cases side <;>
    simp only [hb, ht, Nat.add_zero, hcross.1, hcross.2, Bool.not_eq_true'] at halong <;>
    simp [inLeft, inRight, halong]

/-- The vertices of the strands: the entering ends with the two of a crossing as one. -/
def merge (w : List (List Elementary)) (o : List (List Bool)) (g : ℕ × Bool × ℕ) :
    ℕ × Bool × ℕ :=
  if isCrossEnd w g then inLeft o g.1 (place w g.1) else g

/-- The two entering ends of a crossing row. -/
theorem crossing_facts (hd : IsRowDiagram w o) {j : ℕ} (hj : j ∈ crossRows w) :
    IsEntering w o (inLeft o j (place w j)) ∧ IsEntering w o (inRight o j (place w j)) ∧
      inLeft o j (place w j) ≠ inRight o j (place w j) ∧
      isCrossEnd w (inLeft o j (place w j)) = true ∧
      isCrossEnd w (inRight o j (place w j)) = true := by
  obtain ⟨hlt, hc⟩ := Finset.mem_filter.1 hj
  obtain ⟨q, h⟩ := hd.shape (Finset.mem_range.1 hlt)
  obtain ⟨hl, hr⟩ := h.isEntering_in hc
  have hends : ∀ side i, i < 2 → isCrossEnd w (j, side, turnAt (layer w j) + i) = true := by
    intro side i hi
    have := isCrossEnd_of_piece h.row side (loc := i) (by
      revert hc; unfold piece
      cases turnPiece (layer w j) <;> cases side <;> simp [Elementary.isCross, Elementary.ends] <;>
        omega)
    rw [StateSum.simpleEnds_replicate] at this
    rw [this]
    exact hc
  refine ⟨hl, hr, ?_, ?_, ?_⟩
  · unfold inLeft inRight
    split_ifs <;> simp
  · unfold inLeft
    split_ifs
    exacts [hends false 1 (by omega), hends true 0 (by omega)]
  · unfold inRight
    split_ifs
    exacts [hends false 0 (by omega), hends true 1 (by omega)]

open Classical in
/-- The vertex of an entering end. -/
noncomputable def vertexOf (hd : IsRowDiagram w o) (g : Entering w o) :
    {g : Entering w o // merge w o g.1 = g.1} :=
  if h : isCrossEnd w g.1 = true then
    ⟨⟨_, (crossing_facts hd (eq_in_of_isCrossEnd hd g.2 h).1).1⟩, by
      have hf := crossing_facts hd (eq_in_of_isCrossEnd hd g.2 h).1
      show merge w o (inLeft o g.1.1 (place w g.1.1)) = inLeft o g.1.1 (place w g.1.1)
      rw [merge, if_pos hf.2.2.2.1, (inLeft_fst o g.1.1 (place w g.1.1)).1]⟩
  else ⟨g, by rw [merge, if_neg h]⟩

/-- The vertex of an end is its merged end. -/
theorem vertexOf_val (hd : IsRowDiagram w o) (g : Entering w o) :
    (vertexOf hd g).1.1 = merge w o g.1 := by
  unfold vertexOf merge
  split_ifs <;> rfl

open Classical in
/-- The number of the vertices of the strands. -/
theorem card_vertex (hd : IsRowDiagram w o) :
    Fintype.card {g : Entering w o // merge w o g.1 = g.1} + (crossRows w).card =
      Fintype.card (Entering w o) := by
  have hsplit := Fintype.card_subtype_compl fun g : Entering w o => merge w o g.1 = g.1
  have hle := Fintype.card_subtype_le fun g : Entering w o => merge w o g.1 = g.1
  have hbij : Fintype.card {g : Entering w o // ¬merge w o g.1 = g.1} = (crossRows w).card := by
    rw [← Fintype.card_coe]
    have hin : ∀ g : {g : Entering w o // ¬merge w o g.1 = g.1}, g.1.1.1 ∈ crossRows w ∧
        g.1.1 = inRight o g.1.1.1 (place w g.1.1.1) := by
      intro g
      have hg := g.2
      unfold merge at hg
      split_ifs at hg with hc
      · obtain ⟨hj, h⟩ := eq_in_of_isCrossEnd hd g.1.2 hc
        exact ⟨hj, h.resolve_left fun e => hg e.symm⟩
      · exact absurd rfl hg
    refine Fintype.card_of_bijective (f := fun g => ⟨_, (hin g).1⟩) ⟨fun g g' h => ?_, fun j => ?_⟩
    · have h₁ : g.1.1.1 = g'.1.1.1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext ((hin g).2.trans (h₁ ▸ (hin g').2.symm)))
    · obtain ⟨j, hj⟩ := j
      obtain ⟨-, hr, hne, -, hc⟩ := crossing_facts hd hj
      refine ⟨⟨⟨_, hr⟩, ?_⟩, Subtype.ext (inLeft_fst o j (place w j)).2⟩
      show ¬merge w o (inRight o j (place w j)) = inRight o j (place w j)
      rw [merge, if_pos hc, (inLeft_fst o j (place w j)).2]
      exact hne
  omega

open Classical in
/-- **The jumps are a flow**: what enters a vertex leaves it. -/
theorem divergence_jumps (hd : IsRowDiagram w o) {g : Node w → ℚ}
    (hg : g ∈ LinearMap.ker (coboundary (upperEnd hd) (lowerEnd hd))) :
    divergence (fun e => vertexOf hd ((stepPerm hd ∅).symm e)) (vertexOf hd) (jumps w o g) = 0 := by
  funext v
  rw [divergence_apply, ← Equiv.sum_comp (stepPerm hd ∅), ← Finset.sum_sub_distrib, Pi.zero_apply]
  simp only [Equiv.symm_apply_apply]
  have hterm : ∀ e : Entering w o, jumps w o g (stepPerm hd ∅ e) - jumps w o g e =
      -(jump w (valueAt g) (exit w e.1) + jump w (valueAt g) e.1) := fun e => by
    show jump w (valueAt g) (stepPerm hd ∅ e).1 - jump w (valueAt g) e.1 = _
    rw [stepPerm_val, stepEnd_empty, Sliced.next, jump_cross hd hg e.2.1.exit]
    ring
  have hite : ∀ e : Entering w o,
      (if vertexOf hd e = v then jumps w o g (stepPerm hd ∅ e) else 0) -
        (if vertexOf hd e = v then jumps w o g e else 0) =
      if vertexOf hd e = v then -(jump w (valueAt g) (exit w e.1) + jump w (valueAt g) e.1)
        else 0 := fun e => by
    split_ifs
    · exact hterm e
    · exact sub_zero _
  rw [Finset.sum_congr rfl fun e _ => hite e, ← Finset.sum_filter]
  have hfib : ∀ e : Entering w o, vertexOf hd e = v ↔ merge w o e.1 = v.1.1 := fun e =>
    ⟨fun h => h ▸ (vertexOf_val hd e).symm,
      fun h => Subtype.ext (Subtype.ext ((vertexOf_val hd e).trans h))⟩
  by_cases hv : isCrossEnd w v.1.1 = true
  swap
  · refine Finset.sum_eq_zero fun e he => ?_
    have he := (hfib e).1 (Finset.mem_filter.1 he).2
    unfold merge at he
    split_ifs at he with hc
    · exact absurd ((crossing_facts hd (eq_in_of_isCrossEnd hd e.2 hc).1).2.2.2.1) (he ▸ hv)
    · rw [jump_exit hd _ e.2.1 (by simpa using hc)]
      simp
  have hvm := v.2
  rw [merge, if_pos hv] at hvm
  obtain ⟨hj, -⟩ := eq_in_of_isCrossEnd hd v.1.2 hv
  obtain ⟨hl, hr, hne, hcl, hcr⟩ := crossing_facts hd hj
  set j := v.1.1.1 with hjdef
  set p := place w j with hpdef
  have hfilter : (Finset.univ.filter fun e : Entering w o => vertexOf hd e = v) =
      {⟨inLeft o j p, hl⟩, ⟨inRight o j p, hr⟩} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, hfib]
    constructor
    · intro he
      unfold merge at he
      split_ifs at he with hc
      · have hrow : e.1.1 = j := by
          have := congrArg Prod.fst he
          rwa [(inLeft_fst o _ _).1] at this
        obtain ⟨-, h⟩ := eq_in_of_isCrossEnd hd e.2 hc
        rw [hrow] at h
        exact h.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
      · exact absurd (he.symm ▸ hv) hc
    · rintro (rfl | rfl) <;> rw [merge]
      · rw [if_pos hcl, (inLeft_fst o j p).1]; exact hvm
      · rw [if_pos hcr, (inLeft_fst o j p).2]; exact hvm
  rw [hfilter, Finset.sum_pair (fun h => hne (congrArg Subtype.val h))]
  obtain ⟨hlt, hc⟩ := Finset.mem_filter.1 hj
  obtain ⟨q, h⟩ := hd.shape (Finset.mem_range.1 hlt)
  have hsum := jump_crossing (valueAt g) hc
  have hk : ∀ side i, i < 2 → exit w (j, side, p + i) = (j, !side, p + (1 - i)) := by
    intro side i hi
    rw [hpdef]
    rw [h.exit_turn (by
      revert hc; unfold piece
      cases turnPiece (layer w j) <;> cases side <;> simp [Elementary.isCross, Elementary.ends] <;>
        omega)]
    revert hc
    unfold piece
    cases turnPiece (layer w j) <;> simp [Elementary.isCross, Elementary.through]
  have k₁ := hk false 0 (by omega)
  have k₂ := hk false 1 (by omega)
  have k₃ := hk true 0 (by omega)
  have k₄ := hk true 1 (by omega)
  simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self, Bool.not_false, Bool.not_true] at k₁ k₂ k₃ k₄
  simp only [inLeft, inRight]
  rw [show turnAt (layer w j) = p from rfl] at hsum
  split_ifs <;> simp only [k₁, k₂, k₃, k₄] <;> linear_combination -hsum

/-- The numbers of slab regions and of intervals differ by the crossings and one. -/
theorem card_node (hd : IsRowDiagram w o) :
    Fintype.card (Node w) = Fintype.card (Edge w) + (crossRows w).card + 1 := by
  classical
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => slabCount w j),
    Fin.sum_univ_eq_sum_range (fun i => simpleEnds (layer w (i + 1)) true + 1), crossRows,
    Finset.card_filter]
  have hlen : 0 < w.length := List.length_pos_iff.2 hd.ne_nil
  have hkey : ∀ k ≤ w.length, 2 * ∑ j ∈ Finset.range k, slabCount w j +
      simpleEnds (layer w k) true + simpleEnds (layer w 0) true =
      2 * ∑ i ∈ Finset.range k, (simpleEnds (layer w (i + 1)) true + 1) +
        2 * simpleEnds (layer w 0) true +
        2 * ∑ j ∈ Finset.range k, (if (piece w j).isCross = true then 1 else 0) := by
    intro k hk
    induction k with
    | zero => simp; omega
    | succ k ih =>
      obtain ⟨q, h⟩ := hd.shape (show k < w.length by omega)
      have h₁ := slabCount_eq h
      have h₂ := h.top
      have h₃ := h.bottom
      have hne := h.ne_id
      have := ih (by omega)
      simp only [Finset.sum_range_succ, piece] at this ⊢
      have key : ∀ (e : Elementary) (p : ℕ), e ≠ Elementary.id → 2 * nodeCount e p q =
          p + e.ends true + q + (p + e.ends false + q) + 2 +
            2 * (if e.isCross = true then 1 else 0) := by
        intro e p he
        cases e <;> simp [nodeCount, Elementary.ends, Elementary.isCross] at he ⊢ <;> omega
      have := key _ (turnAt (layer w k)) hne
      omega
  have h := hkey w.length le_rfl
  obtain ⟨L, hL⟩ : ∃ L, w.length = L + 1 := ⟨w.length - 1, by omega⟩
  have hlast : simpleEnds (layer w (L + 1)) true = 0 := by
    simp [layer, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show w.length ≤ L + 1 by omega),
      simpleEnds]
  rw [simpleEnds_layer_zero hd.sliced] at h
  rw [hL, Finset.sum_range_succ (fun i => simpleEnds (layer w (i + 1)) true + 1), hlast] at h
  rw [hL, Nat.add_sub_cancel]
  omega

/-- **One independent cycle.**  The intervals of the diagram of a knot have one cycle only. -/
theorem finrank_ker_divergence_le_one (hd : IsRowDiagram w o)
    (hknot : ∀ g h : Entering w o, (stepPerm hd ∅).SameCycle g h) :
    finrank ℚ (LinearMap.ker (divergence (upperEnd hd) (lowerEnd hd))) ≤ 1 := by
  classical
  have hlen : 0 < w.length := List.length_pos_iff.2 hd.ne_nil
  obtain ⟨r, hs₀, -⟩ := hd.exists_last
  have hflow := finrank_ker_divergence_of_cycle (stepPerm hd ∅) (vertexOf hd)
    (fun v => ⟨v.1, Subtype.ext (Subtype.ext ((vertexOf_val hd v.1).trans v.2))⟩) ⟨_, hs₀⟩
    (hknot _)
  have hvert := card_vertex hd
  have h := finrank_ker_divergence (upperEnd hd) (lowerEnd hd)
  set P := LinearMap.ker (coboundary (upperEnd hd) (lowerEnd hd))
  set Φ := (jumps w o).domRestrict P
  have hrange : finrank ℚ (LinearMap.range Φ) ≤ finrank ℚ
      (LinearMap.ker (divergence (fun e => vertexOf hd ((stepPerm hd ∅).symm e)) (vertexOf hd))) :=
    Submodule.finrank_mono fun y hy => by
      obtain ⟨g, rfl⟩ := LinearMap.mem_range.1 hy
      exact LinearMap.mem_ker.2 (divergence_jumps hd g.2)
  have hker : finrank ℚ (LinearMap.ker Φ) ≤ 1 := by
    rw [← Submodule.finrank_map_subtype_eq P (LinearMap.ker Φ)]
    have hv : 0 < slabCount w 0 :=
      lt_of_le_of_lt (Nat.zero_le _) ((node_lt_slabCount hd hlen 0).1 (Nat.zero_le _))
    refine finrank_le_one_of_forall_eq_zero (⟨⟨0, hlen⟩, ⟨0, hv⟩⟩ : Node w) fun g hg h₀ => ?_
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hg
    refine eq_zero_of_jumps_eq_zero hd x.2 (LinearMap.mem_ker.1 hx) ?_
    rw [valueAt, dif_pos ⟨hlen, hv⟩]
    exact h₀
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have := card_node hd
  omega

/-- The cycle around the diagram. -/
def outerCycle (w : List (List Elementary)) (x : Edge w) : ℚ :=
  (if x.2.val = 0 then 1 else 0) -
    if x.2.val = simpleEnds (layer w (x.1.val + 1)) true then 1 else 0

open Classical in
/-- The cycle around the diagram has no divergence. -/
theorem divergence_outerCycle (hd : IsRowDiagram w o) :
    divergence (upperEnd hd) (lowerEnd hd) (outerCycle w) = 0 := by
  refine LinearMap.mem_ker.1 ?_
  have hlen : 0 < w.length := List.length_pos_iff.2 hd.ne_nil
  rw [LinearMap.mem_ker]
  funext v
  rw [divergence_apply, Pi.zero_apply]
  obtain ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ := v
  obtain ⟨q, h⟩ := hd.shape hj
  have hsame : topNode (piece w j) (place w j) (simpleEnds (layer w j) true) =
      botNode (piece w j) (place w j) (simpleEnds (layer w (j + 1)) true) := by
    rw [h.top, h.bottom]
    exact node_right h.ne_id _ q
  have h0 : topNode (piece w j) (place w j) 0 = 0 ∧ botNode (piece w j) (place w j) 0 = 0 := by
    have hne : piece w j ≠ Elementary.id := h.ne_id
    revert hne
    cases piece w j <;> simp [topNode, botNode, turnNode, plainNode]
  have hline : ∀ (i : Fin (w.length - 1)) (f : ℕ → ℕ) ,
      (∑ a : Fin (simpleEnds (layer w (i.val + 1)) true + 1),
        if f a.val = n then outerCycle w ⟨i, a⟩ else 0) =
      (if f 0 = n then (1 : ℚ) else 0) -
        if f (simpleEnds (layer w (i.val + 1)) true) = n then 1 else 0 := by
    intro i f
    have hsplit : ∀ a : Fin (simpleEnds (layer w (i.val + 1)) true + 1),
        (if f a.val = n then outerCycle w ⟨i, a⟩ else 0) =
          (if a = 0 then (if f 0 = n then (1 : ℚ) else 0) else 0) -
            if a = Fin.last _ then
              (if f (simpleEnds (layer w (i.val + 1)) true) = n then 1 else 0) else 0 := by
      intro a
      simp only [outerCycle, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      by_cases h₁ : a.val = 0 <;>
        by_cases h₂ : a.val = simpleEnds (layer w (i.val + 1)) true <;>
        by_cases h₃ : f a.val = n <;> simp_all
    rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp
  have hup : (∑ x : Edge w, if upperEnd hd x = ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ then outerCycle w x else 0) =
      (if botNode (piece w j) (place w j) 0 = n then (1 : ℚ) else 0) -
        if botNode (piece w j) (place w j) (simpleEnds (layer w (j + 1)) true) = n then 1
          else 0 := by
    rw [Fintype.sum_sigma]
    by_cases hlast : j + 1 < w.length
    · rw [Finset.sum_eq_single ⟨j, by omega⟩]
      · refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
          (hline ⟨j, by omega⟩ fun a => botNode (piece w j) (place w j) a)
        simp [upperEnd, Fin.ext_iff]
      · intro i _ hi
        refine Finset.sum_eq_zero fun a _ => if_neg fun e => hi ?_
        exact Fin.ext (Fin.ext_iff.1 (Sigma.ext_iff.1 e).1 : i.val = j)
      · simp
    · have h0' : simpleEnds (layer w (j + 1)) true = 0 := by
        simp [layer, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show w.length ≤ j + 1 by omega), simpleEnds]
      rw [h0', sub_self]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => if_neg fun e => ?_
      have : i.val = j := Fin.ext_iff.1 (Sigma.ext_iff.1 e).1
      omega
  have hdown : (∑ x : Edge w, if lowerEnd hd x = ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ then outerCycle w x else 0) =
      (if topNode (piece w j) (place w j) 0 = n then (1 : ℚ) else 0) -
        if topNode (piece w j) (place w j) (simpleEnds (layer w j) true) = n then 1 else 0 := by
    rw [Fintype.sum_sigma]
    rcases j with _ | i₀
    · rw [simpleEnds_layer_zero hd.sliced, sub_self]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => if_neg fun e => ?_
      have := Fin.ext_iff.1 (Sigma.ext_iff.1 e).1
      simp [lowerEnd] at this
    · rw [Finset.sum_eq_single ⟨i₀, by omega⟩]
      · refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
          (hline ⟨i₀, by omega⟩ fun a => topNode (piece w (i₀ + 1)) (place w (i₀ + 1)) a)
        simp [lowerEnd, Fin.ext_iff]
      · intro i _ hi
        refine Finset.sum_eq_zero fun a _ => if_neg fun e => hi ?_
        have := Fin.ext_iff.1 (Sigma.ext_iff.1 e).1
        exact Fin.ext (by simpa [lowerEnd] using this)
      · simp
  rw [hup, hdown, h0.1, h0.2, hsame, sub_self]

/-- **A cycle that vanishes at the left of the first line is zero.** -/
theorem eq_zero_of_divergence_eq_zero (hd : IsRowDiagram w o)
    (hknot : ∀ g h : Entering w o, (stepPerm hd ∅).SameCycle g h) {y : Edge w → ℚ}
    (hy : divergence (upperEnd hd) (lowerEnd hd) y = 0)
    (h₀ : y ⟨⟨0, by have := hd.two_le; omega⟩, ⟨0, Nat.succ_pos _⟩⟩ = 0) : y = 0 := by
  classical
  set K := LinearMap.ker (divergence (upperEnd hd) (lowerEnd hd)) with hK
  have hz : outerCycle w ∈ K := LinearMap.mem_ker.2 (divergence_outerCycle hd)
  have hne : simpleEnds (layer w 1) true ≠ 0 := by
    obtain ⟨q, h⟩ := hd.shape (show 0 < w.length by have := hd.two_le; omega)
    have h₁ := h.top
    rw [simpleEnds_layer_zero hd.sliced] at h₁
    have h₂ := h.bottom
    have hne := h.ne_id
    revert h₁ h₂ hne
    cases turnPiece (layer w 0) <;> simp [Elementary.ends] <;> omega
  have hz0 : (⟨outerCycle w, hz⟩ : K) ≠ 0 := fun e => by
    have := congrFun (congrArg Subtype.val e)
      (⟨⟨0, by have := hd.two_le; omega⟩, ⟨0, Nat.succ_pos _⟩⟩ : Edge w)
    simp [outerCycle, hne.symm] at this
  have hone : finrank ℚ K ≤ 1 := finrank_ker_divergence_le_one hd hknot
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨outerCycle w, hz⟩ : K) hz0).1
    (le_antisymm hone (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hz0⟩)) ⟨y, LinearMap.mem_ker.2 hy⟩
  have hyc : y = c • outerCycle w := (congrArg Subtype.val hc).symm
  rw [hyc] at h₀ ⊢
  simp [outerCycle, hne.symm] at h₀
  simp [h₀]

end BorderedKnot.Regions
