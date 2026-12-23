/-
The region under a fattened top bar grows out of a fattened bottom bar in one slab.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Moves
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Radial

/-!
# The block of one clasp

In units of `1/240`, with `X` measured from the centre of a handle, the square bottom hook stands
on the floor `z ≤ -72`, in the plane `y = 0`, with legs at `X = ±60` and its bar at `z = 36`, and
the square top hook hangs from the ceiling, in the plane `X = 0`, with legs at `y = ±60` and its
bar at `z = -36`.  A chain of fifteen absorptions of boxes, keeping the top tube fixed, shows that
the fattened bottom hook with the floor is carried to the block below the height `72` over a
rectangle, off the fattened top hook, and a pinch along the rays of the rectangle makes the sides
of the block slant, so that it lies under a continuous graph.

## Main results

* `FiniteTypeFoundations.Clasp.exists_homeomorph_block`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-- The floor with the fattened bottom hook. -/
def fatBottom : List Box :=
  [((-120, 120), (-240, 240), (-240, -72)), ((-70, -50), (-10, 10), (-72, 42)),
    ((50, 70), (-10, 10), (-72, 42)), ((-70, 70), (-10, 10), (30, 42))]

/-- The top tube, with the zone of the ceiling. -/
def topObstacle : List Box :=
  [((-5, 5), (-65, 65), (-39, -33)), ((-5, 5), (55, 65), (-39, 240)),
    ((-5, 5), (-65, -55), (-39, 240)), ((-120, 120), (-240, 240), (76, 240))]

/-- The classes of the fattened top hook, open but for its ends. -/
def fatTop : List Box :=
  [((-19, 19), (-139, 139), (-83, -61)), ((-19, 19), (101, 139), (-83, 146)),
    ((-19, 19), (-139, -101), (-83, 146))]

/-- The classes of the room of the moves. -/
def moveRoom : Box :=
  ((-239, 239), (-478, 478), (-478, 478))

/-- The fifteen moves. -/
def blockMoves : List Move :=
  [⟨((-50, 50), (-10, 10), (-72, -42)), (.both, .none, .low), 2⟩,
    ⟨((-50, -10), (-10, 10), (-42, 30)), (.low, .none, .both), 0⟩,
    ⟨((10, 50), (-10, 10), (-42, 30)), (.high, .none, .both), 0⟩,
    ⟨((-10, 10), (-10, 10), (-30, 30)), (.both, .none, .high), 2⟩,
    ⟨((-70, 70), (-10, 10), (42, 72)), (.none, .none, .low), 2⟩,
    ⟨((-70, 70), (-100, -10), (-72, -42)), (.none, .high, .low), 2⟩,
    ⟨((-70, 70), (10, 100), (-72, -42)), (.none, .low, .low), 2⟩,
    ⟨((-70, -10), (-100, -10), (-42, 72)), (.none, .high, .low), 2⟩,
    ⟨((10, 70), (-100, -10), (-42, 72)), (.none, .high, .low), 2⟩,
    ⟨((-70, -10), (10, 100), (-42, 72)), (.none, .low, .low), 2⟩,
    ⟨((10, 70), (10, 100), (-42, 72)), (.none, .low, .low), 2⟩,
    ⟨((-10, 10), (-100, -70), (-42, 72)), (.both, .none, .low), 2⟩,
    ⟨((-10, 10), (70, 100), (-42, 72)), (.both, .none, .low), 2⟩,
    ⟨((-10, 10), (-50, -10), (-30, 72)), (.both, .high, .none), 1⟩,
    ⟨((-10, 10), (10, 50), (-30, 72)), (.both, .low, .none), 1⟩]

/-- The floor with the rectangle over it. -/
def floorBlock : List Box :=
  [((-120, 120), (-240, 240), (-240, -72)), ((-70, 70), (-100, 100), (-72, 72))]

theorem chainAllowed_blockMoves :
    chainAllowed moveRoom (topObstacle.map double) blockMoves fatBottom = true := by
  decide +kernel

/-- An order of the boxes after the moves and of the fattened top hook in which subtracting them
from the block leaves few pieces on the way. -/
def coverOrder : List ℕ :=
  [3, 10, 2, 13, 9, 11, 8, 1, 14, 4, 12, 0, 16, 6, 5, 15, 19, 18, 20, 17, 21, 7]

/-- The boxes after the moves and the fattened top hook, in the order `coverOrder`. -/
def coverBoxes : List Box :=
  coverOrder.filterMap fun i =>
    ((chainEnd blockMoves fatBottom).reverse.map double ++ fatTop)[i]?

theorem covers_blockMoves :
    covers (floorBlock.map double) coverBoxes = true ∧
      covers ((chainEnd blockMoves fatBottom).map double) (floorBlock.map double) = true ∧
      (fatTop.all fun b => misses b ((chainEnd blockMoves fatBottom).map double)) = true := by
  decide +kernel

/-- The union after the moves is the floor with the rectangle, off the fattened top hook. -/
theorem mem_chainEnd_iff {p : ℝ × ℝ × ℝ} :
    p ∈ boxes ((chainEnd blockMoves fatBottom).map double) ↔
      p ∈ boxes (floorBlock.map double) ∧ p ∉ boxes fatTop := by
  obtain ⟨h1, h2, h3⟩ := covers_blockMoves
  refine ⟨fun h => ⟨subset_of_covers h2 h, ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · rintro ⟨b, hb, hp⟩
    exact notMem_of_misses (List.all_eq_true.1 h3 b hb) hp h
  · obtain ⟨b, hb, hp⟩ := subset_of_covers h1 h
    obtain ⟨i, -, hi⟩ := List.mem_filterMap.1 hb
    rcases List.mem_append.1 (List.mem_of_getElem? hi) with hb | hb
    exacts [⟨b, by rwa [List.map_reverse, List.mem_reverse] at hb, hp⟩,
      absurd ⟨b, hb, hp⟩ h']

/-- The gauge of the rectangle. -/
def rectGauge (v : ℝ × ℝ) : ℝ :=
  max (|v.1| / 70) (|v.2| / 100)

/-- The height of the block over a value of the gauge. -/
def blockTop (P : ℝ) : ℝ :=
  -72 + 144 * max 0 (min 1 (3 - 2 * P))

/-- The value of the gauge at which the slanting side has the height `z`. -/
def blockSide (z : ℝ) : ℝ :=
  3 / 2 - max 0 (min 1 ((z + 72) / 144)) / 2

theorem blockSide_mem (z : ℝ) : blockSide z ∈ Icc (1 : ℝ) (3 / 2) := by
  have h0 : (0 : ℝ) ≤ max 0 (min 1 ((z + 72) / 144)) := le_max_left _ _
  have h1 : max (0 : ℝ) (min 1 ((z + 72) / 144)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  simp only [blockSide, mem_Icc]
  constructor <;> linarith

theorem le_blockTop_iff {P z : ℝ} :
    z ≤ -72 ∨ (z ≤ 72 ∧ P ≤ blockSide z) ↔ z ≤ blockTop P := by
  rcases le_or_gt z (-72) with hz | hz
  · refine iff_of_true (Or.inl hz) (hz.trans (by simp [blockTop]))
  rw [or_iff_right (by linarith), blockTop, blockSide]
  rcases le_total (3 - 2 * P) 0 with h0 | h0
  · rw [max_eq_left ((min_le_right _ _).trans h0)]
    refine iff_of_false (fun ⟨hz', h⟩ => ?_) (by linarith)
    rw [min_eq_right (by rw [div_le_one] <;> linarith),
      max_eq_right (div_nonneg (by linarith) (by norm_num))] at h
    linarith
  rw [max_eq_right (le_min zero_le_one h0)]
  constructor
  · rintro ⟨hz', h⟩
    rw [min_eq_right (by rw [div_le_one] <;> linarith),
      max_eq_right (div_nonneg (by linarith) (by norm_num))] at h
    rcases le_total (3 - 2 * P) 1 with h1 | h1
    · rw [min_eq_right h1]; linarith
    · rw [min_eq_left h1]; linarith
  · intro h
    have h1 := min_le_left (1 : ℝ) (3 - 2 * P)
    have h2 := min_le_right (1 : ℝ) (3 - 2 * P)
    refine ⟨by linarith, ?_⟩
    rw [min_eq_right (by rw [div_le_one] <;> linarith),
      max_eq_right (div_nonneg (by linarith) (by norm_num))]
    linarith

/-- The slanting of the sides of the block. -/
def slantPinch : RadialPinch (ℝ × ℝ) ℝ where
  gauge := rectGauge
  knot _ _ := 1
  image _ z := blockSide z
  start := 4 / 5
  stop := 17 / 10
  room := 1 / 5
  continuous_gauge := by unfold rectGauge; fun_prop
  gauge_nonneg _ := le_max_of_le_left (by positivity)
  eq_zero_of_gauge v h := by
    have h1 : |v.1| / 70 ≤ 0 := (le_max_left _ _).trans h.le
    have h2 : |v.2| / 100 ≤ 0 := (le_max_right _ _).trans h.le
    exact Prod.ext (abs_nonpos_iff.1 (by linarith)) (abs_nonpos_iff.1 (by linarith))
  gauge_smul k v hk := by
    simp only [rectGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hk,
      mul_div_assoc]
    exact (mul_max_of_nonneg _ _ hk.le).symm
  continuousOn_knot := continuousOn_const
  continuousOn_image := (by unfold blockSide; fun_prop :
    Continuous fun q : (ℝ × ℝ) × ℝ => blockSide q.2).continuousOn
  knot_smul _ _ _ _ := rfl
  image_smul _ _ _ _ := rfl
  start_nonneg := by norm_num
  room_pos := by norm_num
  knot_mem _ _ := by norm_num
  image_mem _ z := by
    have := blockSide_mem z
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The room of one slab. -/
def slabRoom : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < 120 ∧ |p.2.1| ≤ 239}

theorem moveRoom_subset : boxSet moveRoom ⊆ slabRoom := by
  rintro p ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩
  simp only [moveRoom] at h1 h2 h3 h4
  have e : (-239 : ℤ) = 2 * (-120) + 1 := by norm_num
  rw [e, Int.add_one_le_iff, two_mul_lt_cls] at h1
  rw [show (239 : ℤ) = 2 * 120 - 1 by norm_num, Int.le_sub_one_iff, cls_lt_two_mul] at h2
  rw [show (-478 : ℤ) = 2 * (-239) by norm_num, two_mul_le_cls] at h3
  rw [show (478 : ℤ) = 2 * 239 by norm_num, cls_le_two_mul] at h4
  push_cast at h1 h2 h3 h4
  exact ⟨abs_lt.2 ⟨by linarith, h2⟩, abs_le.2 ⟨by linarith, h4⟩⟩

theorem rectGauge_le_of_mem_topTube {p : ℝ × ℝ × ℝ}
    (hp : p ∈ boxes ((topObstacle.take 3).map double) ∪ boxes fatTop) :
    rectGauge (p.1, p.2.1) ≤ 7 / 10 := by
  suffices h : |p.1| ≤ 10 ∧ |p.2.1| ≤ 70 from
    max_le (by linarith [h.1]) (by linarith [h.2])
  have hX : covers ((topObstacle.take 3).map double ++ fatTop)
      [((-20, 20), (-140, 140), (-1000, 1000))] = true := by decide +kernel
  have hmem : p ∈ boxes ((topObstacle.take 3).map double ++ fatTop) := by
    rcases hp with ⟨b, hb, h⟩ | ⟨b, hb, h⟩
    exacts [⟨b, List.mem_append_left _ hb, h⟩, ⟨b, List.mem_append_right _ hb, h⟩]
  obtain ⟨b, hb, hpb⟩ := subset_of_covers hX hmem
  rw [List.mem_singleton] at hb
  subst hb
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := hpb
  simp only at h1 h2 h3 h4
  rw [show (-20 : ℤ) = 2 * (-10) by norm_num, two_mul_le_cls] at h1
  rw [show (20 : ℤ) = 2 * 10 by norm_num, cls_le_two_mul] at h2
  rw [show (-140 : ℤ) = 2 * (-70) by norm_num, two_mul_le_cls] at h3
  rw [show (140 : ℤ) = 2 * 70 by norm_num, cls_le_two_mul] at h4
  push_cast at h1 h2 h3 h4
  exact ⟨abs_le.2 ⟨h1, h2⟩, abs_le.2 ⟨h3, h4⟩⟩

theorem abs_le_of_mem_moveRoom {p : ℝ × ℝ × ℝ} (hp : p ∈ boxSet moveRoom) : |p.2.2| ≤ 240 := by
  obtain ⟨-, -, h1, h2⟩ := hp
  simp only [moveRoom] at h1 h2
  rw [show (-478 : ℤ) = 2 * (-239) by norm_num, two_mul_le_cls] at h1
  rw [show (478 : ℤ) = 2 * 239 by norm_num, cls_le_two_mul] at h2
  push_cast at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The block grows out of the fattened bottom hook.**  A homeomorphism of the slab, fixed
outside it, on the top tube and near the ceiling and keeping the range of the heights of the cube,
carries the region under the graph of the block, off the fattened top hook, onto the floor with
the fattened bottom hook. -/
theorem exists_homeomorph_block :
    ∃ φ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), (∀ p ∉ slabRoom, φ p = p) ∧
      (∀ p ∈ boxes (topObstacle.map double), φ p = p) ∧
      (∀ p, |(φ p).2.2| ≤ 240 ↔ |p.2.2| ≤ 240) ∧
      ∀ p : ℝ × ℝ × ℝ, |p.1| ≤ 120 → |p.2.1| ≤ 240 → |p.2.2| ≤ 240 →
        (φ p ∈ boxes (fatBottom.map double) ↔
          p.2.2 ≤ blockTop (rectGauge (p.1, p.2.1)) ∧ p ∉ boxes fatTop) := by
  obtain ⟨φ, hT, hD, hK⟩ := exists_homeomorph_moves chainAllowed_blockMoves
  obtain ⟨σ, hσ⟩ := slantPinch.exists_homeomorph
  let A : (ℝ × ℝ) × ℝ ≃ₜ ℝ × ℝ × ℝ := Homeomorph.prodAssoc ℝ ℝ ℝ
  -- the slanting, backwards
  let χ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) := A.symm.trans (σ.symm.trans A)
  have hz : ∀ p, (χ p).2.2 = p.2.2 := fun p => by
    have h := (hσ (σ.symm (A.symm p))).1
    rw [σ.apply_symm_apply] at h
    exact (congrArg Prod.snd h).symm
  have hP : ∀ p, rectGauge (p.1, p.2.1) =
      pinch (4 / 5) 1 (blockSide p.2.2) (17 / 10) (rectGauge ((χ p).1, (χ p).2.1)) := fun p => by
    have h := (hσ (σ.symm (A.symm p))).2
    rw [σ.apply_symm_apply] at h
    exact h.trans (by rw [← hz p]; rfl)
  have hfix : ∀ p, rectGauge (p.1, p.2.1) ≤ 4 / 5 ∨ 17 / 10 ≤ rectGauge (p.1, p.2.1) →
      χ p = p := fun p hp => by
    have e : σ (A.symm p) = A.symm p := (hσ _).1.trans (hp.elim
      (fun h => slantPinch.toFun_of_gauge_le h) (fun h => slantPinch.toFun_of_le_gauge h))
    show A (σ.symm (A.symm p)) = p
    rw [(Homeomorph.symm_apply_eq σ).2 e.symm]
    rfl
  have hrange : ∀ p, |(φ (χ p)).2.2| ≤ 240 ↔ |p.2.2| ≤ 240 := fun p => by
    rw [← hz p]
    by_cases h : χ p ∈ boxSet moveRoom
    · refine iff_of_true (abs_le_of_mem_moveRoom ?_) (abs_le_of_mem_moveRoom h)
      by_contra h'
      exact h' ((φ.injective (hD _ h')).symm ▸ h)
    · rw [hD _ h]
  refine ⟨χ.trans φ, fun p hp => ?_, fun p hp => ?_, hrange, fun p hx hy hw => ?_⟩
  · have hχ : χ p = p := hfix p (Or.inr (le_of_not_gt fun h => hp (by
      obtain ⟨h1, h2⟩ := max_lt_iff.1 h
      exact ⟨by linarith, by linarith⟩)))
    show φ (χ p) = p
    rw [hχ]
    exact hD p fun h => hp (moveRoom_subset h)
  · show φ (χ p) = p
    suffices h : χ p = p by rw [h]; exact hT p hp
    obtain ⟨b, hb, hpb⟩ := hp
    simp only [topObstacle, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    by_cases h76 : b = double ((-120, 120), (-240, 240), (76, 240))
    · subst h76
      -- above the block the sides are upright
      have h76 : (76 : ℝ) ≤ p.2.2 := by
        have := (inIv_doubleIv.1 hpb.2.2).1
        simpa using this
      have e : σ (A.symm p) = A.symm p := (hσ _).1.trans (slantPinch.toFun_of_knot_eq (by
        show blockSide p.2.2 = 1
        rw [blockSide, min_eq_left (by rw [one_le_div] <;> linarith),
          max_eq_right zero_le_one]
        norm_num))
      show A (σ.symm (A.symm p)) = p
      rw [(Homeomorph.symm_apply_eq σ).2 e.symm]
      rfl
    · refine hfix p (Or.inl ((rectGauge_le_of_mem_topTube (Or.inl ⟨b, ?_, hpb⟩)).trans
        (by norm_num)))
      simp only [topObstacle, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false]
      tauto
  · show φ (χ p) ∈ _ ↔ _
    rw [hK, mem_chainEnd_iff]
    have htop : χ p ∈ boxes fatTop ↔ p ∈ boxes fatTop := by
      constructor <;> intro h
      · have hc := rectGauge_le_of_mem_topTube (Or.inr h)
        have e : p = χ p := by
          have := hP p
          rw [pinch_of_le (by linarith) (by norm_num)] at this
          exact (hfix p (Or.inl (by linarith))).symm
        rwa [← e] at h
      · rw [hfix p (Or.inl ((rectGauge_le_of_mem_topTube (Or.inr h)).trans (by norm_num)))]
        exact h
    rw [htop]
    refine and_congr_left fun _ => ?_
    rw [← le_blockTop_iff]
    have hfloor : ∀ q : ℝ × ℝ × ℝ, q ∈ boxes (floorBlock.map double) ↔
        (|q.1| ≤ 120 ∧ |q.2.1| ≤ 240 ∧ -240 ≤ q.2.2 ∧ q.2.2 ≤ -72) ∨
          (rectGauge (q.1, q.2.1) ≤ 1 ∧ -72 ≤ q.2.2 ∧ q.2.2 ≤ 72) := fun q => by
      rw [floorBlock, boxes_double_cons, boxes_double_cons, boxSet_double, boxSet_double]
      simp only [List.map_nil, mem_union, mem_prod, mem_Icc, rectGauge, max_le_iff, abs_le]
      rw [div_le_one (by norm_num), div_le_one (by norm_num), abs_le, abs_le]
      simp [boxes, and_assoc]
    rw [hfloor, hz p]
    have hw' := abs_le.1 hw
    have hroom : |(χ p).1| ≤ 120 ∧ |(χ p).2.1| ≤ 240 := by
      by_cases h : χ p = p
      · rw [h]; exact ⟨hx, hy⟩
      have hlt : rectGauge ((χ p).1, (χ p).2.1) < 17 / 10 := by
        by_contra hc
        apply h
        have := hP p
        rw [pinch_of_ge (not_lt.1 hc) (by norm_num)] at this
        exact hfix p (Or.inr (by linarith [not_lt.1 hc]))
      obtain ⟨h1, h2⟩ := max_lt_iff.1 hlt
      exact ⟨by linarith, by linarith⟩
    have hmono := (strictMono_pinch (a := 4 / 5) (b := 1) (c := blockSide p.2.2) (d := 17 / 10)
      (by norm_num) (by norm_num) (by linarith [(blockSide_mem p.2.2).1])
      (by linarith [(blockSide_mem p.2.2).2])).le_iff_le
      (a := rectGauge ((χ p).1, (χ p).2.1)) (b := 1)
    rw [pinch_apply_knot (by norm_num) (by norm_num), ← hP p] at hmono
    rw [← hmono]
    constructor
    · rintro (⟨-, -, -, h⟩ | ⟨h, h1, h2⟩)
      exacts [Or.inl h, Or.inr ⟨h2, h⟩]
    · rintro (h | ⟨h2, h⟩)
      · exact Or.inl ⟨hroom.1, hroom.2, hw'.1, h⟩
      · rcases le_or_gt p.2.2 (-72) with h1 | h1
        exacts [Or.inl ⟨hroom.1, hroom.2, hw'.1, h1⟩, Or.inr ⟨h, h1.le, h2⟩]

end Clasp

end FiniteTypeFoundations

end
