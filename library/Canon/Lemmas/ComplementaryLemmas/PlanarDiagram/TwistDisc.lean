import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Twist
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.Disc

/-!
# The disc with its twist arc and its special edge

The planar diagram of a disc that lies over the square with one Morse point, a cap, from which the
twist arc and the special edge go down to the bottom.

## Main definitions

* `ComplementaryLemmas.TwistDisc.twistGraphic`: the twist arc.
* `ComplementaryLemmas.TwistDisc.stem`, `ComplementaryLemmas.TwistDisc.wall`: the special edge.
* `ComplementaryLemmas.TwistDisc.order`: the order of the two sheets, which changes at the special edge.
-/

open Set Filter GenericMap
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.TwistDisc

/-! ### The twist arc -/

/-- The twist arc of the disc: the segment from `(3/8, 0)` to the Morse point `(1/2, 1/2)`, without
the latter. -/
def arc : Set (Fin 2 → ℝ) := {y | y 0 = 3 / 8 + y 1 / 4 ∧ y 1 ∈ Ico (0 : ℝ) (1 / 2)}

/-- The twist arc is a graph over the height. -/
theorem arc_eq_image : arc = (fun t : ℝ => (![3 / 8 + t / 4, t] : Fin 2 → ℝ)) '' Ico 0 (1 / 2) := by
  ext y
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨y 1, h1, funext fun i => ?_⟩
    fin_cases i
    exacts [h0.symm, rfl]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl, ht⟩

/-- The twist arc lies under the arch. -/
theorem lt_arch_of_mem_arc {y : Fin 2 → ℝ} (hy : y ∈ arc) : y 1 < Cap.arch (y 0) := by
  rw [Cap.arch, hy.1]
  nlinarith [hy.2.1, hy.2.2]

/-- The twist arc lies in the square. -/
theorem arc_subset : arc ⊆ Icc (0 : Fin 2 → ℝ) 1 := fun y hy => by
  rw [Cap.mem_square, hy.1]
  obtain ⟨h0, h1⟩ := hy.2
  exact ⟨⟨by linarith, by linarith⟩, h0, by linarith⟩

/-- The twist arc is to the left of the special edge. -/
theorem lt_half_of_mem_arc {y : Fin 2 → ℝ} (hy : y ∈ arc) : y 0 < 1 / 2 := by
  rw [hy.1]
  linarith [hy.2.2]

/-- The twist arc is disjoint from the arch. -/
theorem disjoint_arc_locus : Disjoint arc Cap.graphic.locus :=
  disjoint_left.2 fun y hy h => by
    rw [Cap.graphic_locus] at h
    exact (lt_arch_of_mem_arc hy).ne h.1

/-- The twist arc ends at the Morse point. -/
theorem top_mem_closure_arc : Cap.top ∈ closure arc := by
  have hc : Continuous fun t : ℝ => (![3 / 8 + t / 4, t] : Fin 2 → ℝ) := by fun_prop
  have h : (1 / 2 : ℝ) ∈ closure (Ico (0 : ℝ) (1 / 2)) := by
    rw [closure_Ico (by norm_num)]
    norm_num
  have h' := image_closure_subset_closure_image hc ⟨_, h, rfl⟩
  rw [← arc_eq_image] at h'
  convert h' using 1
  ext i
  fin_cases i <;> norm_num [Cap.top]

/-- The closure of the twist arc adds the Morse point. -/
theorem closure_arc_subset : closure arc ⊆ arc ∪ {Cap.top} := by
  have h : closure arc ⊆ {y | y 0 = 3 / 8 + y 1 / 4 ∧ y 1 ∈ Icc (0 : ℝ) (1 / 2)} := by
    refine closure_minimal (fun y hy => ⟨hy.1, hy.2.1, hy.2.2.le⟩) (IsClosed.inter ?_ ?_)
    · exact isClosed_eq (continuous_apply 0) (by fun_prop)
    · exact isClosed_Icc.preimage (continuous_apply 1)
  intro y hy
  obtain ⟨h0, h1, h2⟩ := h hy
  rcases h2.eq_or_lt with h3 | h3
  · right
    ext i
    fin_cases i
    · show y 0 = 1 / 2
      rw [h0, h3]
      norm_num
    · exact h3
  · exact Or.inl ⟨h0, h1, h3⟩

/-- The Morse point is not on the twist arc. -/
theorem top_notMem_arc : Cap.top ∉ arc := fun h => lt_irrefl (1 / 2 : ℝ) h.2.2

/-- The twist graphic of the disc: one arc, from the Morse point to the bottom of the square. -/
def twistGraphic : TwistGraphic Cap.graphic where
  Arc := Unit
  arc := fun _ => arc
  turn := ∅
  crossing := ∅
  arc_subset := fun _ => arc_subset
  point_subset := by simp
  isConnected := fun _ => by
    rw [arc_eq_image]
    exact (isConnected_Ico (by norm_num)).image _ (by fun_prop)
  isLocalGraph := fun _ p hp => by
    refine ⟨fun t => 3 / 8 + t / 4, by fun_prop, {q | q 1 < 1 / 2},
      (isOpen_lt (continuous_apply 1) continuous_const).mem_nhds hp.2.2, ?_⟩
    ext q
    constructor
    · rintro ⟨h, hU⟩
      exact ⟨⟨h.1, hU⟩, arc_subset h⟩
    · rintro ⟨⟨h, hU⟩, hs⟩
      exact ⟨⟨h, hs.1 1, hU⟩, hU⟩
  closure_subset := fun _ y hy => by
    rcases closure_arc_subset hy.1 with h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr (Finset.mem_coe.2 (Finset.mem_singleton.2 h))
  disjoint_point := fun _ => by
    show Disjoint arc (_ ∪ _ ∪ ↑({Cap.top} : Finset (Fin 2 → ℝ)) ∪ ↑(∅ : Finset (Fin 2 → ℝ)))
    simpa using top_notMem_arc
  disjoint_foldCrossing := fun _ c c' h => by
    rw [(disjoint_iff_inter_eq_empty.1 (Cap.disjoint_arm h) :
      Cap.graphic.curve c ∩ Cap.graphic.curve c' = ∅)]
    exact disjoint_empty _
  transverse_fold := fun _ c p hp => (disjoint_left.1 disjoint_arc_locus hp.1
    (Or.inl (Or.inl (mem_iUnion.2 ⟨c, hp.2⟩)))).elim
  transverse_arc := fun a b h => (h (Subsingleton.elim a b)).elim
  no_triple := fun a => absurd (a.injective (Subsingleton.elim (a 0) (a 1))) (by decide)
  turn_model := by simp
  crossing_model := by simp
  existsUnique_morse := fun p hp => by
    obtain rfl : p = Cap.top := Finset.mem_singleton.1 hp
    exact ⟨(), top_mem_closure_arc, fun _ _ => rfl⟩
  morse_side := fun p _ _ => by
    have hp : p.1 = Cap.top := Finset.mem_singleton.1 p.2
    filter_upwards [self_mem_nhdsWithin] with q hq
    have h1 : q 1 < 1 / 2 := hq.2.2
    rw [hp]
    show 0 < (((-1 : ℤˣ) : ℤ) : ℝ) * (q 1 - 1 / 2)
    push_cast
    linarith

/-- The twist graphic is its one arc. -/
theorem twistGraphic_locus : twistGraphic.locus = arc := by
  show (⋃ _ : Unit, arc) ∪ ↑(∅ : Finset (Fin 2 → ℝ)) ∪ ↑(∅ : Finset (Fin 2 → ℝ)) = arc
  simp only [iUnion_const, Finset.coe_empty, union_empty]

/-! ### The special edge -/

/-- The first piece of the special edge: the segment from the Morse point to `(1/2, 1/4)`. -/
def stem : Set (Fin 2 → ℝ) := {y | y 0 = 1 / 2 ∧ y 1 ∈ Icc (1 / 4 : ℝ) (1 / 2)}

/-- The first piece of the special edge is the image of an interval of heights. -/
theorem stem_eq_image :
    stem = (fun t : ℝ => (![1 / 2, t] : Fin 2 → ℝ)) '' Icc (1 / 4) (1 / 2) := by
  ext y
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨y 1, h1, funext fun i => ?_⟩
    fin_cases i
    exacts [h0.symm, rfl]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl, ht⟩

/-- The point of the line `y₀ = 1/2` at the height `t`. -/
theorem eq_mid_iff {y : Fin 2 → ℝ} (hy : y 0 = 1 / 2) (t : ℝ) : y = ![1 / 2, t] ↔ y 1 = t := by
  refine ⟨fun h => by rw [h]; rfl, fun h => funext fun i => ?_⟩
  fin_cases i
  exacts [hy, h]

/-- The first piece of the special edge lies in the interior of the square. -/
theorem stem_subset : stem ⊆ interior (Icc (0 : Fin 2 → ℝ) 1) := fun y hy => by
  obtain ⟨h0, h1, h2⟩ := hy
  have hX : y ∈ Icc (0 : Fin 2 → ℝ) 1 := by
    rw [Cap.mem_square, h0]
    exact ⟨by norm_num, by linarith, by linarith⟩
  by_contra h
  obtain ⟨-, i, hi⟩ := FoldLine.mem_frontier_square.1 ⟨subset_closure hX, h⟩
  fin_cases i
  · norm_num [h0] at hi
  · rcases hi with hi | hi
    · exact absurd h1 (by rw [show y 1 = 0 from hi]; norm_num)
    · exact absurd h2 (by rw [show y 1 = 1 from hi]; norm_num)

/-- The graphic of the disc is the arch. -/
theorem diagram_locus :
    Disc.diagram.graphic.locus = {y | y 1 = Cap.arch (y 0)} ∩ Icc (0 : Fin 2 → ℝ) 1 :=
  Cap.graphic_locus

/-- The segment is the first piece of a special edge at the Morse point. -/
theorem isSpecialStem (p : Disc.diagram.graphic.morse) :
    IsSpecialStem Disc.diagram.chambering p stem := by
  have hp : p.1 = ![1 / 2, 1 / 2] := Finset.mem_singleton.1 p.2
  have hp1 : p.1 1 = 1 / 2 := by rw [hp]; rfl
  have hu : uIcc (1 / 2 : ℝ) (1 / 4) = Icc (1 / 4) (1 / 2) := uIcc_of_ge (by norm_num)
  refine ⟨fun _ => 1 / 2, 1 / 4, ?_, continuousOn_const, ?_, stem_subset, ?_, ?_, rfl, ?_⟩
  · rw [hp1]
    show 0 < (((-1 : ℤˣ) : ℤ) : ℝ) * (1 / 4 - 1 / 2)
    push_cast
    norm_num
  · rw [hp1, hu, stem_eq_image]
  · rw [diagram_locus, hp]
    ext y
    constructor
    · rintro ⟨hy, h, -⟩
      have h' : y 1 = Cap.arch (y 0) := h
      rw [hy.1, Cap.arch] at h'
      exact (eq_mid_iff hy.1 _).2 (by linarith)
    · rintro rfl
      exact ⟨⟨rfl, by norm_num⟩, by norm_num [Cap.arch], Cap.top_mem⟩
  · ext y
    constructor
    · rintro ⟨hy, hy'⟩
      exact (eq_mid_iff hy.1 _).2 (le_antisymm hy'.2.2 hy.2.1)
    · rintro rfl
      exact ⟨⟨rfl, by norm_num⟩, Segment.vertex_mem_edge⟩
  · intro q hq hne
    have hq1 : q 1 < 1 / 2 := hq.2.2.lt_of_ne fun h => hne (hp ▸ (eq_mid_iff hq.1 _).2 h)
    refine ⟨fun _ => 1 / 2, contDiffAt_const, {y | 0 < y 1} ∩ {y | y 1 < 1 / 2},
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt (continuous_apply 1) continuous_const)).mem_nhds
        ⟨lt_of_lt_of_le (by norm_num) hq.2.1, hq1⟩, ?_⟩
    ext y
    constructor
    · rintro ⟨h | h, hU⟩
      exacts [⟨h.1, hU⟩, ⟨h.1, hU⟩]
    · rintro ⟨h, hU⟩
      refine ⟨?_, hU⟩
      rcases le_total (y 1) (1 / 4) with h4 | h4
      · exact Or.inl ⟨h, hU.1.le, h4⟩
      · exact Or.inr ⟨h, h4, hU.2.le⟩

/-- The twist arc does not meet the line `y₀ = 1/2`. -/
theorem disjoint_arc {A : Set (Fin 2 → ℝ)} (hA : ∀ y ∈ A, y 0 = 1 / 2) : Disjoint arc A :=
  disjoint_left.2 fun y hy h => (lt_half_of_mem_arc hy).ne (hA y h)

/-- What the twist arc does not meet, the twist graphic does not meet. -/
theorem disjoint_twist {A : Set (Fin 2 → ℝ)} (h : Disjoint arc A) : Disjoint twistGraphic.locus A :=
  twistGraphic_locus.symm ▸ h

/-- The twist arc and the special edge fit the planar diagram of the disc. -/
theorem isTwistAdapted : Disc.diagram.IsTwistAdapted twistGraphic fun _ => stem := by
  refine ⟨Disc.isBoundaryAdapted, disjoint_twist <| disjoint_left.2 fun y hy h => ?_,
    disjoint_twist <| disjoint_arc fun _ hy => congrFun hy 0, disjoint_left.2 fun y hy _ => ?_,
    fun _ p hp => (disjoint_left.1 (disjoint_arc fun y hy => hy.1) hp.1
      (show p ∈ Segment.edge from hp.2)).elim,
    fun p => ⟨isSpecialStem p, (disjoint_twist <| disjoint_arc fun _ hy => hy.1).symm⟩,
    fun p q h => (h (Subtype.ext ((Finset.mem_singleton.1 p.2).trans
      (Finset.mem_singleton.1 q.2).symm))).elim⟩
  · obtain ⟨h0, h1, h2⟩ := hy
    rcases h with h | h <;> rw [h] at h0 <;> linarith
  · rcases hy with h | h <;> exact Finset.notMem_empty y h

/-- The chambering graph of the disc with its special edge. -/
def wall : Set (Fin 2 → ℝ) := Disc.diagram.chambering.wall fun _ => stem

/-- The wall of the disc is the segment from the middle of the bottom side to the Morse point. -/
theorem mem_wall_iff {y : Fin 2 → ℝ} :
    y ∈ wall ↔ y 0 = 1 / 2 ∧ y 1 ∈ Icc (0 : ℝ) (1 / 2) := by
  constructor
  · rintro (⟨h, h0, h1⟩ | h)
    · exact ⟨h, h0, by linarith⟩
    · obtain ⟨-, h, h0, h1⟩ := mem_iUnion.1 h
      exact ⟨h, by linarith, h1⟩
  · rintro ⟨h, h0, h1⟩
    rcases le_total (y 1) (1 / 4) with h4 | h4
    · exact Or.inl ⟨h, h0, h4⟩
    · exact Or.inr (mem_iUnion.2 ⟨⟨Cap.top, Finset.mem_singleton_self _⟩, h, h4, h1⟩)

/-! ### The sheets and their order -/

/-- The regions of the one chart of the disc. -/
abbrev Region : Type := ConnectedComponents ↥(Icc (0 : Fin 2 → ℝ) 1 \ Cap.graphic.locus)

/-- The region under the arch (`true`) and the region outside it (`false`). -/
def region (b : Bool) : Region := Cap.sideEquiv.symm fun _ => b

/-- The region `b` is under the arch if `b` is `true`. -/
theorem side_region (b : Bool) : Cap.sideEquiv (region b) 0 = b :=
  congrFun (Equiv.apply_symm_apply Cap.sideEquiv _) 0

/-- The sheets over a region. -/
abbrev Sheets (r : Region) : Type := Disc.diagram.RegionSheets () r

/-- The name of a sheet: the positive sheet is `true` and the negative one `false`. -/
def name {r : Region} (t : Sheets r) : Bool := Sum.elim Empty.elim (fun t => t.2) t

/-- A sheet is given by its name. -/
theorem name_injective {r : Region} : Function.Injective (name (r := r)) := by
  rintro (s | ⟨⟨k, hk⟩, b⟩) (s' | ⟨⟨k', hk'⟩, b'⟩) h
  · exact s.elim
  · exact s.elim
  · exact s'.elim
  · obtain rfl : k = k' := Subsingleton.elim _ _
    obtain rfl : b = b' := h
    rfl

/-- The sign of a sheet. -/
theorem sign_eq {r : Region} (t : Sheets r) :
    Disc.diagram.sign () (Disc.diagram.sheetData.region () r) t = if name t then 1 else -1 := by
  rcases t with s | ⟨_, b⟩
  · exact s.elim
  · cases b <;> rfl

/-- The sheet with a given name over a region under the arch. -/
def sheet {r : Region} (hr : Cap.sideEquiv r 0 = true) (b : Bool) : Sheets r :=
  Sum.inr ⟨⟨0, hr⟩, b⟩

/-- A region with a sheet is under the arch. -/
theorem side_of_sheet {r : Region} (t : Sheets r) : Cap.sideEquiv r 0 = true := by
  rcases t with s | ⟨⟨k, hk⟩, b⟩
  · exact s.elim
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    exact hk

/-- Under the arch there are two sheets. -/
theorem card_sheets {r : Region} (hr : Cap.sideEquiv r 0 = true) : Nat.card (Sheets r) = 2 := by
  rw [Nat.card_eq_of_bijective name ⟨name_injective, fun b => ⟨sheet hr b, rfl⟩⟩]
  simp

/-- The order of the sheets over a region in which the sheet `b` is the first one. -/
def number (r : Region) (b : Bool) : Sheets r ≃ Fin (Nat.card (Sheets r)) :=
  Equiv.ofBijective (fun t => ⟨if name t = b then 0 else 1, by
    rw [card_sheets (side_of_sheet t)]
    split_ifs <;> norm_num⟩) <| (Nat.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => name_injective ((by decide : ∀ b c c' : Bool,
        (if c = b then 0 else 1) = (if c' = b then 0 else 1) → c = c') b _ _ (congrArg Fin.val h)),
        by simp⟩

/-- A chamber of a region. -/
abbrev Chamber (r : Region) : Type :=
  ConnectedComponents ↥(Disc.diagram.regionSet () r \ wall)

/-- A chamber has a point to the left of the wall. -/
def IsLeft {r : Region} (C : Chamber r) : Prop := ∃ y, ConnectedComponents.mk y = C ∧ y.1 0 < 1 / 2

/-- The points of a region are under the arch if the region is. -/
theorem side_eq {r : Region} {y : Fin 2 → ℝ} (hy : y ∈ Disc.diagram.regionSet () r) :
    Cap.sideEquiv r 0 = decide (y 1 < Cap.arch (y 0)) := by
  obtain ⟨h, rfl⟩ := hy
  rfl

/-- Under the arch a chamber is on one side of the wall. -/
theorem isLeft_mk_iff {r : Region} (hr : Cap.sideEquiv r 0 = true)
    (y : ↥(Disc.diagram.regionSet () r \ wall)) :
    IsLeft (.mk y) ↔ y.1 0 < 1 / 2 := by
  refine ⟨?_, fun h => ⟨y, rfl, h⟩⟩
  rintro ⟨z, hz, h⟩
  have hne (q : ↥(Disc.diagram.regionSet () r \ wall)) : q.1 0 ≠ 1 / 2 := fun h => by
    have h1 := of_decide_eq_true ((side_eq q.2.1).symm.trans hr)
    obtain ⟨⟨hX, -⟩, -⟩ := q.2.1
    rw [h, Cap.arch] at h1
    exact q.2.2 (mem_wall_iff.2 ⟨h, (Cap.mem_square.1 hX).2.1, by linarith⟩)
  have hc : Continuous fun q : ↥(Disc.diagram.regionSet () r \ wall) => q.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have hf : Continuous fun q : ↥(Disc.diagram.regionSet () r \ wall) =>
      decide (q.1 0 < 1 / 2) := by
    refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
    · convert isClosed_le hc (continuous_const (y := (1 / 2 : ℝ))) using 1
      ext q
      exact decide_eq_true_iff.trans ⟨le_of_lt, fun h => lt_of_le_of_ne h (hne q)⟩
    · convert isOpen_lt hc (continuous_const (y := (1 / 2 : ℝ))) using 1
      ext q
      exact decide_eq_true_iff
  have := congrArg hf.connectedComponentsLift hz
  exact of_decide_eq_true (this.symm.trans (decide_eq_true h))

/-- On the side `σ` of a point a chamber has points that are as near to it as one likes. -/
theorem exists_of_isSideAt {V Ψ U : Set (Fin 2 → ℝ)} {C : ConnectedComponents ↥(V \ Ψ)}
    {p : Fin 2 → ℝ} {σ : ℤˣ} (hC : IsSideAt C p σ) (hU : U ∈ 𝓝 p) :
    ∃ y, ConnectedComponents.mk y = C ∧ y.1 ∈ U ∧ 0 < ((σ : ℤ) : ℝ) * (y.1 0 - p 0) := by
  have hc : Continuous fun s : ℝ => p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ) := by
    fun_prop
  have hU' : ∀ᶠ s in 𝓝[>] (0 : ℝ), p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ) ∈ U :=
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds (by simpa using hU))
  obtain ⟨s, ⟨⟨h, hs⟩, hsU⟩, hs0⟩ := ((hC.and hU').and self_mem_nhdsWithin).exists
  refine ⟨_, hs, hsU, ?_⟩
  have h1 : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have h2 : (p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) 0 - p 0 =
      ((σ : ℤ) : ℝ) * s := by simp
  show 0 < ((σ : ℤ) : ℝ) * ((p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) 0 - p 0)
  rw [h2, ← mul_assoc, h1, one_mul]
  exact hs0

open Classical in
/-- The name of the first sheet over a chamber: the positive sheet on the left of the wall and the
negative one on the right. -/
def first {r : Region} (C : Chamber r) : Bool := decide (IsLeft C)

/-- Under the arch the first sheet is the positive one to the left of the wall. -/
theorem first_mk {r : Region} (hr : Cap.sideEquiv r 0 = true)
    (y : ↥(Disc.diagram.regionSet () r \ wall)) :
    first (.mk y : Chamber r) = decide (y.1 0 < 1 / 2) :=
  decide_eq_decide.2 (isLeft_mk_iff hr y)

/-- The order of the sheets over a chamber. -/
def order (r : Region) (C : Chamber r) : Sheets r ≃ Fin (Nat.card (Sheets r)) := number r (first C)

/-- Outside the arch there are no sheets. -/
theorem isEmpty_sheets {r : Region} (hr : Cap.sideEquiv r 0 = false) : IsEmpty (Sheets r) :=
  ⟨fun s => absurd (side_of_sheet s) (by rw [hr]; decide)⟩

/-- Along both fold arcs the inclusion of the sheets outside the arch into those under it is the map
from the empty set. -/
theorem isInclAt {r r' : Region} (hr : Cap.sideEquiv r 0 = false) (hr' : Cap.sideEquiv r' 0 = true)
    {c : Bool} {p : Fin 2 → ℝ} (hp : p ∈ Icc (0 : Fin 2 → ℝ) 1 ∩ Cap.graphic.smoothFold c)
    (e : Sheets r → Sheets r') : (Disc.diagram.sheetData.loc ()).IsInclAt
      (Disc.diagram.sheetData.arcs.wall () c (.mk ⟨p, hp⟩)) e := by
  refine ⟨funext fun k => ?_, funext fun k => ?_, fun s => ?_⟩
  · rw [Subsingleton.elim k 0]
    exact hr.symm
  · rw [Subsingleton.elim k 0]
    exact hr'.symm
  · rcases s with s | ⟨⟨_, hk⟩, -⟩
    exacts [s.elim, absurd (show false = true from hk) (by decide)]

/-- Along both fold arcs every sheet is folded. -/
theorem isFoldedAt {r : Region} (t : Sheets r) {q : Fin 2 → ℝ}
    (hq : q ∈ Cap.graphic.locus \ {Cap.top}) : Disc.diagram.IsFoldedAt () r t q := by
  rw [Cap.graphic_locus] at hq
  obtain ⟨⟨h1, hX⟩, h2⟩ := hq
  obtain ⟨c, hc⟩ := (Cap.mem_arm_or_eq_top h1 hX).resolve_right h2
  have hc' : q ∈ Cap.graphic.smoothFold c := (Cap.graphic_smoothFold c).symm ▸ hc
  have := isEmpty_sheets (side_region false)
  exact ⟨c, ⟨hX, hc'⟩, region false, isEmptyElim, isInclAt (side_region _) (side_of_sheet t) _ _,
    fun ⟨s, _⟩ => isEmptyElim s⟩

/-- Every sheet is folded near the Morse point. -/
theorem isFoldedNear {r : Region} (t : Sheets r) : Disc.diagram.IsFoldedNear () r t Cap.top := by
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isFoldedAt t hq

/-- A region that meets the twist arc is under the arch. -/
theorem side_of_twist {r : Region}
    (C : ConnectedComponents ↥(Disc.diagram.regionSet () r ∩ arc)) : Cap.sideEquiv r 0 = true := by
  obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe C
  exact (side_eq y.2.1).trans (decide_eq_true (lt_arch_of_mem_arc y.2.2))

/-- A region above a fold arc is under the arch, and one below it is outside. -/
theorem side_of_isInclAt {c : Bool} {p : Fin 2 → ℝ}
    (hp : p ∈ Icc (0 : Fin 2 → ℝ) 1 ∩ Cap.graphic.smoothFold c) {r r' : Region}
    {e : Sheets r → Sheets r'} (he : (Disc.diagram.sheetData.loc ()).IsInclAt
      (Disc.diagram.sheetData.arcs.wall () c (.mk ⟨p, hp⟩)) e) :
    Cap.sideEquiv r 0 = false ∧ Cap.sideEquiv r' 0 = true := by
  obtain ⟨h, h', -⟩ := he
  exact ⟨(congrFun h 0).symm, (congrFun h' 0).symm⟩

/-- On the inner side of the left arm (`false`) the positive sheet is the first one, on the inner
side of the right arm (`true`) the negative one. -/
theorem first_of_isSideAt {c : Bool} {p : Fin 2 → ℝ} (hp : p ∈ Cap.arm c) {r : Region}
    (hr : Cap.sideEquiv r 0 = true) {C : Chamber r} (hC : IsSideAt C p (Cap.foldSign c)) :
    first C = !c := by
  have h0 := hp.1.2
  obtain ⟨y, rfl, hy, -⟩ := exists_of_isSideAt hC ((Cap.isOpen_armSide c).mem_nhds h0)
  rw [first_mk hr y]
  cases c
  · exact decide_eq_true (show y.1 0 < 1 / 2 from hy)
  · exact decide_eq_false (show 1 / 2 < y.1 0 from hy).not_gt

/-- Below the Morse point the positive sheet is the first one to the left of the wall, and the
negative one to its right. -/
theorem first_of_isSideAt_wall {q : Fin 2 → ℝ} (hq0 : q 0 = 1 / 2) (hq1 : q 1 < 1 / 2) {r : Region}
    {C C' : Chamber r} (hC : IsSideAt C q (-1)) (hC' : IsSideAt C' q 1) :
    Cap.sideEquiv r 0 = true ∧ first C = true ∧ first C' = false := by
  have hU : {y : Fin 2 → ℝ | y 1 < Cap.arch (y 0)} ∈ 𝓝 q :=
    (isOpen_lt (continuous_apply 1) (Cap.contDiff_arch.continuous.comp
      (continuous_apply 0))).mem_nhds (by
        show q 1 < Cap.arch (q 0)
        rw [hq0, Cap.arch]
        linarith)
  obtain ⟨y, rfl, hy, hy0⟩ := exists_of_isSideAt hC hU
  obtain ⟨z, rfl, -, hz0⟩ := exists_of_isSideAt hC' hU
  have hr : Cap.sideEquiv r 0 = true := (side_eq y.2.1).trans (decide_eq_true hy)
  push_cast at hy0 hz0
  exact ⟨hr, (first_mk hr y).trans (decide_eq_true (by linarith)),
    (first_mk hr z).trans (decide_eq_false (by linarith))⟩

/-- The sign of the sheet with a given number over a chamber under the arch. -/
theorem sign_order_symm {r : Region} (C : Chamber r) (k : Fin (Nat.card (Sheets r))) :
    Disc.diagram.sign () (Disc.diagram.sheetData.region () r) ((order r C).symm k) =
      if (k : ℕ) = 0 then if first C then 1 else -1 else if first C then -1 else 1 := by
  obtain ⟨t, rfl⟩ := (order r C).surjective k
  rw [Equiv.symm_apply_apply, sign_eq]
  exact (by decide : ∀ a b : Bool, (if a then (1 : ℤˣ) else -1) =
    if (if a = b then 0 else 1) = 0 then if b then 1 else -1 else if b then -1 else 1) _ _

/-- A point of the bottom of the square is under the arch if it lies between the feet. -/
theorem zero_lt_arch_iff (x : ℝ) : 0 < Cap.arch x ↔ 1 / 4 < x ∧ x < 3 / 4 := by
  unfold Cap.arch
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h, h'⟩
    nlinarith

/-! ### Chambers at the bottom of the square -/

/-- Beside a point there is a chamber, if the points beside it lie in the region off the wall. -/
theorem exists_isSideAt {V Ψ : Set (Fin 2 → ℝ)} {p : Fin 2 → ℝ} {σ : ℤˣ}
    (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ) ∈ V \ Ψ) :
    ∃ C : ConnectedComponents ↥(V \ Ψ), IsSideAt C p σ := by
  obtain ⟨ε, hε, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  have hε' : ε / 2 ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
  refine ⟨.mk ⟨_, hs hε'⟩, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs'
  refine ⟨hs hs', FoldLine.mk_eq_mk_of_mem (isPreconnected_Ioo.image
    (fun s => p + (((σ : ℤ) : ℝ) * s) • (Pi.single 0 1 : Fin 2 → ℝ)) (by fun_prop))
    (image_subset_iff.2 hs) ⟨s, hs', rfl⟩ ⟨_, hε', rfl⟩⟩

/-- Beside a point of a line there are no other given points near it. -/
theorem eventually_add_mul_ne (σ : ℤˣ) (x v : ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), x + ((σ : ℤ) : ℝ) * s ≠ v := by
  have hσ : ((σ : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rcases eq_or_ne x v with rfl | h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [hσ] using ne_of_gt hs
  · have hc : Continuous fun s : ℝ => x + ((σ : ℤ) : ℝ) * s := by fun_prop
    exact nhdsWithin_le_nhds (hc.continuousAt.eventually_ne (by simpa using h))

/-- A point of the bottom of the square is in the region under the arch if it lies between the feet,
and in the one outside the arch otherwise. -/
theorem mem_regionSet_bottom {x : ℝ} {b : Bool} (hx : x ∈ Icc (0 : ℝ) 1) (h1 : x ≠ 1 / 4)
    (h3 : x ≠ 3 / 4) (hb : 1 / 4 < x ∧ x < 3 / 4 ↔ b = true) :
    (![x, 0] : Fin 2 → ℝ) ∈ Disc.diagram.regionSet () (region b) := by
  have hX : (![x, 0] : Fin 2 → ℝ) ∈ Icc (0 : Fin 2 → ℝ) 1 \ Cap.graphic.locus := by
    refine ⟨Cap.mem_square.2 ⟨hx, le_rfl, zero_le_one⟩, fun h => ?_⟩
    rw [Cap.graphic_locus] at h
    have h0 : 0 = Cap.arch x := h.1
    have h4 : (x - 1 / 4) * (x - 3 / 4) = 0 := by
      unfold Cap.arch at h0
      linarith
    exact (mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h3)) h4
  refine ⟨hX, Cap.sideEquiv.injective ?_⟩
  rw [region, Equiv.apply_symm_apply]
  refine (Cap.sideEquiv_mk ⟨_, hX⟩).trans (funext fun _ => ?_)
  show decide (0 < Cap.arch x) = b
  rw [Bool.eq_iff_iff, decide_eq_true_iff, zero_lt_arch_iff, hb]

/-- Beside a point of the bottom of the square there is a chamber of the region under the arch if
the points there lie between the feet, and one of the region outside it otherwise. -/
theorem exists_isSideAt_bottom {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (σ : ℤˣ) (b : Bool)
    (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (1 / 4 < x + ((σ : ℤ) : ℝ) * s ∧ x + ((σ : ℤ) : ℝ) * s < 3 / 4 ↔ b = true)) :
    ∃ C : Chamber (region b), IsSideAt C ![x, 0] σ := by
  refine exists_isSideAt ?_
  have hc : Continuous fun s : ℝ => x + ((σ : ℤ) : ℝ) * s := by fun_prop
  have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + ((σ : ℤ) : ℝ) * s ∈ Ioo (0 : ℝ) 1 :=
    nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (by simpa using isOpen_Ioo.mem_nhds hx))
  filter_upwards [hb, hI, eventually_add_mul_ne σ x (1 / 4), eventually_add_mul_ne σ x (1 / 2),
    eventually_add_mul_ne σ x (3 / 4)] with s hs hI h1 h2 h3
  have hp : (![x, 0] + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1 : Fin 2 → ℝ) =
      ![x + ((σ : ℤ) : ℝ) * s, 0] := by
    ext i
    fin_cases i <;> simp
  rw [hp]
  exact ⟨mem_regionSet_bottom ⟨hI.1.le, hI.2.le⟩ h1 h3 hs, fun h => h2 (mem_wall_iff.1 h).1⟩

end ComplementaryLemmas.TwistDisc
