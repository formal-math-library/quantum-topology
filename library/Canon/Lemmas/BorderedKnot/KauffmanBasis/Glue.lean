/-
The regions of a marked sliced diagram and the slab regions.
-/
import Canon.BorderedKnot.KauffmanState
import Canon.Lemmas.BorderedKnot.Euler.Rows
import Canon.Lemmas.BorderedKnot.Regions.Outer
import Canon.Lemmas.BorderedKnot.StateSum.Knot

/-!
# The regions of a marked sliced diagram

The regions are the slab regions glued along the lines, so there are two more of them than
crossings.  The winding number tells the two regions at the marked edge apart.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.nat_card_region`: the number of regions.
* `BorderedKnot.MarkedSlicedDiagram.ncard_markedRegions`: two regions at the marked edge.
-/

namespace BorderedKnot.MarkedSlicedDiagram

open Diagram BorderedKnot.Regions BorderedKnot.StateSum Finset

variable (D : MarkedSlicedDiagram)

/-- The strands of a marked sliced diagram are one cycle. -/
theorem sameCycle_stepPerm (g h : Entering D.word D.dir) :
    (stepPerm D.isRowDiagram ∅).SameCycle g h :=
  D.isRowDiagram.sameCycle_of_leaders (le_of_eq D.oneComponent) g h

/-- The crossings are the rows with a crossing piece. -/
theorem card_crossRows : (crossRows D.word).card = D.numCrossings := by
  rw [numCrossings, crossingRows, crossRows, card_def, filter_val, range_val, Multiset.range,
    Multiset.filter_coe, Multiset.coe_card]
  congr 1
  exact List.filter_congr fun j _ => by simp [piece, pieceKind_eq_turnPiece]

/-- The piece of a row in the terms of the slab regions. -/
theorem pieceKind_layer (j : ℕ) : pieceKind (Sliced.layer D.word j) = piece D.word j :=
  pieceKind_eq_turnPiece _

variable {D}

/-- An interval on a line gives itself. -/
theorem regionOf_eq_mk {p : ℕ × ℕ} (h : p.1 ≤ D.word.length ∧ p.2 ≤ lineCount D.word p.1) :
    D.regionOf p = Quot.mk _ ⟨p, h⟩ :=
  dif_pos h

/-- Intervals that are glued lie at one slab region. -/
theorem node_eq_of_isGlued {p q : D.LineInterval} (h : D.IsGlued p q) :
    p.1.1 < D.word.length ∧ q.1.1 = p.1.1 + 1 ∧
      topNode (piece D.word p.1.1) (place D.word p.1.1) p.1.2 =
        botNode (piece D.word p.1.1) (place D.word p.1.1) q.1.2 := by
  obtain ⟨hj, hq, t, ht, hm⟩ := h
  refine ⟨hj, hq, ?_⟩
  have hk := pieceKind_eq_turnPiece (Sliced.layer D.word p.1.1)
  rw [pieceIndex_eq_turnAt] at ht hm
  obtain ⟨r, hr⟩ := D.isRowDiagram.shape hj
  have hne := hr.ne_id
  rw [hk] at hm
  unfold piece place
  cases he : turnPiece (Sliced.layer D.word p.1.1) <;> rw [he] at hm hne <;>
    simp only [ne_eq, not_true] at hne hm <;> obtain ⟨h₁, h₂⟩ := hm <;>
    simp only [h₁, h₂, topNode, botNode, turnNode, plainNode, mergeInterval] <;>
    (repeat' split) <;> omega

/-- Intervals at one slab region are in one region. -/
theorem regionOf_eq_of_node_eq {j a b : ℕ} (hj : j < D.word.length)
    (ha : a ≤ lineCount D.word j) (hb : b ≤ lineCount D.word (j + 1))
    (h : topNode (piece D.word j) (place D.word j) a =
      botNode (piece D.word j) (place D.word j) b) :
    D.regionOf (j, a) = D.regionOf (j + 1, b) := by
  rw [regionOf_eq_mk (p := (j, a)) ⟨hj.le, ha⟩, regionOf_eq_mk (p := (j + 1, b)) ⟨hj, hb⟩]
  refine Quot.sound ⟨hj, rfl, ?_⟩
  obtain ⟨r, hr⟩ := D.isRowDiagram.shape hj
  have hne := hr.ne_id
  unfold piece place at h
  simp only [pieceKind_eq_turnPiece, pieceIndex_eq_turnAt]
  cases he : turnPiece (Sliced.layer D.word j) <;> rw [he] at h hne <;>
    simp only [ne_eq, not_true, topNode, botNode, turnNode, plainNode] at hne h
  · refine ⟨a, ?_, rfl, ?_⟩ <;> split_ifs at h <;> omega
  · refine ⟨a, ?_, rfl, ?_⟩ <;> split_ifs at h <;> omega
  · refine ⟨b, ?_, rfl, ?_⟩ <;> (try simp only [mergeInterval]) <;> split_ifs at h ⊢ <;> omega
  · refine ⟨a, ?_, rfl, ?_⟩ <;> (try simp only [mergeInterval]) <;> split_ifs at h ⊢ <;> omega

variable (D)

/-- Every slab region lies in one region. -/
theorem exists_nodeRegion (v : Node D.word) :
    ∃ r : D.Region,
      (∀ a ≤ lineCount D.word v.1.val,
        topNode (piece D.word v.1.val) (place D.word v.1.val) a = v.2.val →
          D.regionOf (v.1.val, a) = r) ∧
      ∀ b ≤ lineCount D.word (v.1.val + 1),
        botNode (piece D.word v.1.val) (place D.word v.1.val) b = v.2.val →
          D.regionOf (v.1.val + 1, b) = r := by
  obtain ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ := v
  obtain ⟨q, h⟩ := D.isRowDiagram.shape hj
  dsimp only
  rw [slabCount_eq h] at hn
  set p := place D.word j with hp
  set e := piece D.word j with he
  have ht : lineCount D.word j = p + e.ends true + q := h.top
  have hb : lineCount D.word (j + 1) = p + e.ends false + q := h.bottom
  have hne : e ≠ Elementary.id := h.ne_id
  -- two intervals of one line at one slab region are beside a turn
  have htwo : (∀ a a', topNode e p a = topNode e p a' → a ≠ a' →
      botNode e p p = topNode e p a) ∧
      ∀ a a', botNode e p a = botNode e p a' → a ≠ a' → topNode e p p = botNode e p a := by
    clear_value e
    constructor <;> intro a a' h₁ h₂ <;> cases e <;> simp only [ne_eq, not_true] at hne <;>
      simp only [topNode, botNode, turnNode, plainNode] at h₁ ⊢ <;>
      split_ifs at h₁ ⊢ <;> omega
  rcases exists_node_eq hne hn with ⟨a₀, ha₀, hn₀⟩ | ⟨b₀, hb₀, hn₀⟩
  · have ha₀ : a₀ ≤ lineCount D.word j := ha₀.trans_eq ht.symm
    refine ⟨D.regionOf (j, a₀), fun a ha hm => ?_, fun b hb' hm =>
      (regionOf_eq_of_node_eq hj ha₀ hb' (hn₀.trans hm.symm)).symm⟩
    rcases eq_or_ne a a₀ with rfl | hne'
    · rfl
    have hpp : p ≤ lineCount D.word (j + 1) := by omega
    have h₁ := htwo.1 a a₀ (hm.trans hn₀.symm) hne'
    exact (regionOf_eq_of_node_eq hj ha hpp h₁.symm).trans
      (regionOf_eq_of_node_eq hj ha₀ hpp (hn₀.trans (hm.symm.trans h₁.symm))).symm
  · have hb₀ : b₀ ≤ lineCount D.word (j + 1) := hb₀.trans_eq hb.symm
    refine ⟨D.regionOf (j + 1, b₀), fun a ha hm =>
      regionOf_eq_of_node_eq hj ha hb₀ (hm.trans hn₀.symm), fun b hb' hm => ?_⟩
    rcases eq_or_ne b b₀ with rfl | hne'
    · rfl
    have hpp : p ≤ lineCount D.word j := by omega
    have h₁ := htwo.2 b b₀ (hm.trans hn₀.symm) hne'
    exact (regionOf_eq_of_node_eq hj hpp hb' h₁).symm.trans
      (regionOf_eq_of_node_eq hj hpp hb₀ (h₁.trans (hm.trans hn₀.symm)))

/-- The region of a slab region. -/
noncomputable def nodeRegion (v : Node D.word) : D.Region := (D.exists_nodeRegion v).choose

/-- The region of an interval is that of the slab region below it. -/
theorem regionOf_top {j : ℕ} (hj : j < D.word.length) {a : ℕ} (ha : a ≤ lineCount D.word j)
    {n : Fin (slabCount D.word j)} (hn : topNode (piece D.word j) (place D.word j) a = n.val) :
    D.regionOf (j, a) = D.nodeRegion ⟨⟨j, hj⟩, n⟩ :=
  (D.exists_nodeRegion ⟨⟨j, hj⟩, n⟩).choose_spec.1 a ha hn

/-- The region of an interval is that of the slab region above it. -/
theorem regionOf_bot {j : ℕ} (hj : j < D.word.length) {b : ℕ}
    (hb : b ≤ lineCount D.word (j + 1)) {n : Fin (slabCount D.word j)}
    (hn : botNode (piece D.word j) (place D.word j) b = n.val) :
    D.regionOf (j + 1, b) = D.nodeRegion ⟨⟨j, hj⟩, n⟩ :=
  (D.exists_nodeRegion ⟨⟨j, hj⟩, n⟩).choose_spec.2 b hb hn

/-- Every region holds a slab region. -/
theorem nodeRegion_surjective : Function.Surjective D.nodeRegion := by
  intro r
  obtain ⟨⟨⟨j, a⟩, hj, ha⟩, rfl⟩ := Quot.exists_rep r
  rw [← regionOf_eq_mk ⟨hj, ha⟩]
  rcases Nat.lt_or_ge j D.word.length with h | h
  · exact ⟨_, (D.regionOf_top h ha (n := ⟨_, (node_lt_slabCount D.isRowDiagram h a).1 ha⟩) rfl).symm⟩
  · have := D.isRowDiagram.two_le
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact ⟨_, (D.regionOf_bot (show i < D.word.length by omega) ha
      (n := ⟨_, (node_lt_slabCount D.isRowDiagram (by omega) a).2 ha⟩) rfl).symm⟩

/-- There are finitely many regions. -/
instance finiteRegion : Finite D.Region := Finite.of_surjective _ D.nodeRegion_surjective

/-- The two ends of an interval between two rows are in one region. -/
theorem nodeRegion_upperEnd (e : Edge D.word) :
    D.nodeRegion (upperEnd D.isRowDiagram e) = D.nodeRegion (lowerEnd D.isRowDiagram e) := by
  obtain ⟨⟨i, hi⟩, a⟩ := e
  have ha := Nat.le_of_lt_succ a.isLt
  exact (D.regionOf_bot (show i < D.word.length by omega) ha rfl).symm.trans
    (D.regionOf_top (show i + 1 < D.word.length by omega) ha rfl)

/-- The value at an interval of a function on the slab regions. -/
def intervalValue (g : Node D.word → ℚ) (p : ℕ × ℕ) : ℚ :=
  if p.1 < D.word.length then valueAt g p.1 (topNode (piece D.word p.1) (place D.word p.1) p.2)
  else valueAt g (p.1 - 1) (botNode (piece D.word (p.1 - 1)) (place D.word (p.1 - 1)) p.2)

/-- A function that agrees along the lines has one value at every region. -/
theorem exists_of_mem_ker {g : Node D.word → ℚ}
    (hg : g ∈ LinearMap.ker (coboundary (upperEnd D.isRowDiagram) (lowerEnd D.isRowDiagram))) :
    ∃ G : D.Region → ℚ, ∀ v, G (D.nodeRegion v) = g v := by
  have hbot : ∀ j < D.word.length, ∀ a ≤ lineCount D.word (j + 1),
      D.intervalValue g (j + 1, a) =
        valueAt g j (botNode (piece D.word j) (place D.word j) a) := by
    intro j _ a ha
    unfold intervalValue
    dsimp only
    split_ifs with h₁
    · exact (valueAt_line D.isRowDiagram hg h₁ ha).symm
    · rw [Nat.add_sub_cancel]
  refine ⟨Quot.lift (fun p : D.LineInterval => D.intervalValue g p.1) ?_, ?_⟩
  · intro p q h
    obtain ⟨hj, hq, hn⟩ := node_eq_of_isGlued h
    obtain ⟨⟨_, a⟩, hq₁, hq₂⟩ := q
    dsimp only at hq hq₁ hq₂ hn ⊢
    subst hq
    rw [hbot _ hj _ hq₂, ← hn, intervalValue, if_pos hj]
  · rintro ⟨⟨j, hj⟩, ⟨n, hn⟩⟩
    obtain ⟨q, h⟩ := D.isRowDiagram.shape hj
    have hv : valueAt g j n = g ⟨⟨j, hj⟩, ⟨n, hn⟩⟩ := valueAt_node g ⟨⟨j, hj⟩, ⟨n, hn⟩⟩
    have hn' := hn
    rw [slabCount_eq h] at hn'
    rcases exists_node_eq h.ne_id hn' with ⟨a, ha, hna⟩ | ⟨a, ha, hna⟩
    · have ha' : a ≤ lineCount D.word j := ha.trans_eq h.top.symm
      rw [← D.regionOf_top hj ha' (n := ⟨n, hn⟩) hna, regionOf_eq_mk (p := (j, a)) ⟨hj.le, ha'⟩, ← hv, ← hna]
      exact if_pos hj
    · have ha' : a ≤ lineCount D.word (j + 1) := ha.trans_eq h.bottom.symm
      rw [← D.regionOf_bot hj ha' (n := ⟨n, hn⟩) hna, regionOf_eq_mk (p := (j + 1, a)) ⟨hj, ha'⟩, ← hv, ← hna]
      exact hbot j hj a ha'

/-- A function that agrees along the lines is the same on the slab regions of one region. -/
theorem eq_of_nodeRegion_eq {g : Node D.word → ℚ}
    (hg : g ∈ LinearMap.ker (coboundary (upperEnd D.isRowDiagram) (lowerEnd D.isRowDiagram)))
    {v v' : Node D.word} (h : D.nodeRegion v = D.nodeRegion v') : g v = g v' := by
  obtain ⟨G, hG⟩ := D.exists_of_mem_ker hg
  rw [← hG v, h, hG]

/-- **The number of regions is the number of crossings plus two.** -/
theorem nat_card_region : Nat.card D.Region = D.numCrossings + 2 := by
  classical
  have := Fintype.ofFinite D.Region
  let Φ : (D.Region → ℚ) →ₗ[ℚ] Node D.word → ℚ := LinearMap.funLeft ℚ ℚ D.nodeRegion
  have hinj : Function.Injective Φ :=
    LinearMap.funLeft_injective_of_surjective ℚ ℚ _ D.nodeRegion_surjective
  have hrange : LinearMap.range Φ =
      LinearMap.ker (coboundary (upperEnd D.isRowDiagram) (lowerEnd D.isRowDiagram)) := by
    ext g
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨G, rfl⟩
      funext e
      rw [coboundary_apply, Pi.zero_apply, sub_eq_zero]
      exact congrArg G (D.nodeRegion_upperEnd e)
    · intro hg
      obtain ⟨G, hG⟩ := D.exists_of_mem_ker (LinearMap.mem_ker.2 hg)
      exact ⟨G, funext hG⟩
  have h₁ := (LinearEquiv.ofInjective Φ hinj).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, hrange,
    finrank_ker_coboundary D.isRowDiagram D.sameCycle_stepPerm, card_crossRows] at h₁
  rw [Nat.card_eq_fintype_card, h₁]

/-- One, up or down. -/
def signQ (b : Bool) : ℚ := if b then 1 else -1

/-- The winding number at an interval. -/
def winding (p : ℕ × ℕ) : ℚ := ∑ i ∈ range p.2, signQ (StateSum.dir D.dir p.1 i)

/-- The winding number is the same at glued intervals. -/
theorem winding_eq_of_isGlued {p q : D.LineInterval} (h : D.IsGlued p q) :
    D.winding p.1 = D.winding q.1 := by
  obtain ⟨hj, hq, hn⟩ := node_eq_of_isGlued h
  obtain ⟨⟨j, a⟩, hp⟩ := p
  obtain ⟨⟨i, b⟩, hq'⟩ := q
  dsimp only at hj hq hn ⊢
  subst hq
  obtain ⟨r, hr⟩ := D.isRowDiagram.shape hj
  have hne := hr.ne_id
  set p := turnAt (Sliced.layer D.word j) with hp'
  set e := turnPiece (Sliced.layer D.word j) with he'
  change topNode e p a = botNode e p b at hn
  have hleft : ∀ k ≤ p, D.winding (j, k) = D.winding (j + 1, k) := fun k hk =>
    sum_congr rfl fun i hi => by rw [hr.left i (lt_of_lt_of_le (mem_range.1 hi) hk)]
  have hright : ∀ k, D.winding (j, p + e.ends true + k) =
      D.winding (j + 1, p + e.ends false + k) := by
    intro k
    induction k with
    | zero =>
      have h₀ := hleft p le_rfl
      have h₁ := hr.cross
      have h₂ := hr.max_turn
      have h₃ := hr.min_turn
      unfold winding at h₀ ⊢
      dsimp only at h₀ ⊢
      clear_value e
      cases e <;>
        simp [Elementary.ends, Elementary.isCross] at hne h₁ h₂ h₃ ⊢ <;>
        simp only [sum_range_succ, h₀] <;>
        first
        | (rw [h₁.1, h₁.2]; ring)
        | (rw [h₂]; cases StateSum.dir D.dir (j + 1) p <;> simp [signQ])
        | (rw [h₃]; cases StateSum.dir D.dir j p <;> simp [signQ])
    | succ k ih =>
      unfold winding at ih ⊢
      dsimp only at ih ⊢
      rw [← Nat.add_assoc, ← Nat.add_assoc, sum_range_succ, sum_range_succ, ih, hr.right k]
  have hcase : (a ≤ p ∧ b = a) ∨ ∃ k, a = p + e.ends true + k ∧ b = p + e.ends false + k := by
    clear_value e
    cases e <;> simp only [ne_eq, not_true, topNode, botNode, turnNode, plainNode] at hne hn <;>
      simp only [Elementary.ends]
    all_goals
      split_ifs at hn <;>
        first
        | omega
        | exact Or.inl ⟨by omega, by omega⟩
        | exact Or.inr ⟨a - (p + 2), by omega, by omega⟩
        | exact Or.inr ⟨a - p, by omega, by omega⟩
  rcases hcase with ⟨h₁, h₂⟩ | ⟨k, h₁, h₂⟩
  · rw [h₂]
    exact hleft a h₁
  · rw [h₁, h₂]
    exact hright k

/-- **The two regions at the marked edge are different**: the winding number is zero in one and
one or minus one in the other. -/
theorem ncard_markedRegions : D.markedRegions.ncard = 2 := by
  refine Set.ncard_pair fun h => ?_
  have h₂ : lineCount D.word (D.word.length - 1) = 2 := (last_row D.isRowDiagram).2.2
  rw [regionOf_eq_mk ⟨Nat.zero_le _, Nat.zero_le _⟩,
    regionOf_eq_mk ⟨Nat.sub_le .., show (1 : ℕ) ≤ lineCount D.word (D.word.length - 1) by omega⟩]
    at h
  have := congrArg (Quot.lift (fun p : D.LineInterval => D.winding p.1)
    fun p q hpq => D.winding_eq_of_isGlued hpq) h
  simp only [winding, sum_range_zero, sum_range_one, signQ] at this
  split_ifs at this <;> norm_num at this

end BorderedKnot.MarkedSlicedDiagram
