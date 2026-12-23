/-
A thickened punctured torus with two handles is a handle.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.BlockBall
import Canon.Lemmas.DiscEmbedding.HandleModel.Rescale

/-!
# A thickened stage with its two child handles is a handle

The product of the saddle block with an interval is the handle `D × D`, the unit ball of `ℂ × ℂ`:
the second factor is the level `t` together with the new coordinate `u`. The punctured torus
times the square of `(t, u)` becomes the stage, the two holes become child handles, whose fibre
coordinates are the coordinate along the removed curve and `u`. The attaching region of the stage
is that of the handle, by one map of the boundary curve, the children meet the stage exactly in
their attaching regions, and the back `D × ∂D` of a child lies in the back of the handle.
-/

open Set Metric Topology

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock

noncomputable section

/-- The homeomorphism of the block onto the cylinder. -/
def blockMap : ℝ × ℝ × ℝ → ℂ × ℝ := exists_block_map.choose

theorem continuous_blockMap : Continuous blockMap := exists_block_map.choose_spec.1

theorem bijOn_blockMap : BijOn blockMap {q | blockGauge q ≤ 1} (closedBall 0 1) :=
  exists_block_map.choose_spec.2.1

theorem norm_blockMap (q : ℝ × ℝ × ℝ) : ‖blockMap q‖ = blockGauge q :=
  exists_block_map.choose_spec.2.2.1 q

theorem blockMap_bottom {q : ℝ × ℝ × ℝ} (hq : q ∈ bottom) : (blockMap q).2 = -1 :=
  exists_block_map.choose_spec.2.2.2.1 q hq

theorem blockMap_top {q : ℝ × ℝ × ℝ} (hq : q ∈ top) : (blockMap q).2 = 1 :=
  exists_block_map.choose_spec.2.2.2.2.1 q hq

theorem blockMap_edge {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) :
    blockMap (move t p) = (edgeMap p, t) :=
  exists_block_map.choose_spec.2.2.2.2.2 t ht p hp

/-- A point of the block with a value of `u`, as a point of the handle. -/
def toHandle (z : (ℝ × ℝ × ℝ) × ℝ) : ℂ × ℂ :=
  ((blockMap z.1).1, round ((blockMap z.1).2, z.2))

/-- The block times the interval. -/
def thickBlock : Set ((ℝ × ℝ × ℝ) × ℝ) := {q | blockGauge q ≤ 1} ×ˢ Icc (-1) 1

theorem continuous_toHandle : Continuous toHandle :=
  (continuous_blockMap.fst.comp continuous_fst).prodMk
    (continuous_round.comp ((continuous_blockMap.snd.comp continuous_fst).prodMk continuous_snd))

theorem norm_toHandle_snd (z : (ℝ × ℝ × ℝ) × ℝ) :
    ‖(toHandle z).2‖ = max |(blockMap z.1).2| |z.2| := norm_round _

theorem bijOn_toHandle : BijOn toHandle thickBlock (closedBall 0 1) := by
  refine ⟨fun z hz => ?_, fun z hz z' hz' he => ?_, fun w hw => ?_⟩
  · have h := (norm_blockMap z.1).trans_le hz.1
    rw [mem_closedBall_zero_iff, Prod.norm_def, norm_toHandle_snd]
    exact max_le ((norm_fst_le (blockMap z.1)).trans h)
      (max_le ((norm_snd_le (blockMap z.1)).trans h) (abs_le.2 hz.2))
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    have h3 := congrArg square h2
    simp only [toHandle, square_round, Prod.mk.injEq] at h1 h3
    exact Prod.ext (bijOn_blockMap.injOn hz.1 hz'.1 (Prod.ext h1 h3.1)) h3.2
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hw
    obtain ⟨hs1, hs2⟩ := abs_square_le hw.2
    obtain ⟨q, hq, he⟩ := bijOn_blockMap.surjOn
      (show (w.1, (square w.2).1) ∈ closedBall (0 : ℂ × ℝ) 1 by
        rw [mem_closedBall_zero_iff, Prod.norm_def]
        exact max_le hw.1 hs1)
    refine ⟨(q, (square w.2).2), ⟨hq, abs_le.1 hs2⟩, ?_⟩
    simp only [toHandle, he, Prod.mk.eta, round_square]

/-- The point of the lower hole with section coordinate `w` and coordinate `y` along the removed
curve. -/
def holePoint (w : ℂ) (y : ℝ) : ℝ × ℝ × ℝ := (w.re, y, w.im - 5 / 4)

theorem depth_holePoint_le_iff {w : ℂ} {y : ℝ} :
    depth (holePoint w y) ≤ -1 ↔ sectionGauge w ≤ 1 := by
  simp only [depth, tail, holePoint, sectionGauge, max_le_iff, ← max_add_add_left, add_zero]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have : |w.im| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := abs_le.1 (show |w.im| ≤ 1 / 4 by linarith)
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- On the boundary of the section the depth is `-1`. -/
theorem depth_holePoint_of_eq {w : ℂ} {y : ℝ} (hw : sectionGauge w = 1) :
    depth (holePoint w y) = -1 := by
  refine le_antisymm (depth_holePoint_le_iff.2 hw.le) ?_
  simp only [depth, holePoint]
  rcases max_choice (4 * |w.im|) (4 / 5 * (|w.re| + w.im)) with h | h <;>
    rw [sectionGauge, h] at hw
  · rcases abs_choice w.im with e | e <;> rw [e] at hw
    · exact le_max_of_le_left (by linarith [tail_nonneg w.re])
    · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith [sub_one_le_tail w.re])

theorem holeA_eq : holeA =
    (fun z : ℂ × ℝ => holePoint z.1 z.2) '' {z | sectionGauge z.1 ≤ 1 ∧ |z.2| ≤ 1} := by
  ext q
  refine ⟨fun hq => ⟨(⟨q.1, q.2.2 + 5 / 4⟩, q.2.1), ⟨?_, hq.1⟩, ?_⟩, ?_⟩
  · refine (depth_holePoint_le_iff (y := q.2.1)).1 ?_
    simpa [holePoint] using hq.2
  · simp [holePoint]
  · rintro ⟨z, ⟨hz, hy⟩, rfl⟩
    exact ⟨hy, depth_holePoint_le_iff.2 hz⟩

/-- The lower (`false`) or upper (`true`) hole, as a symmetry of the block. -/
def sheet : Bool → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | false => id
  | true => swap

theorem continuous_sheet : ∀ ε, Continuous (sheet ε)
  | false => continuous_id
  | true => continuous_swap

theorem sheet_sheet : ∀ ε (q : ℝ × ℝ × ℝ), sheet ε (sheet ε q) = q
  | false, _ => rfl
  | true, q => swap_swap q

theorem blockGauge_sheet : ∀ ε (q : ℝ × ℝ × ℝ), blockGauge (sheet ε q) = blockGauge q
  | false, _ => rfl
  | true, q => blockGauge_swap q

/-- The level at which a hole is glued. -/
def holeLevel : Bool → ℝ
  | false => -1
  | true => 1

/-- The start of a child's circle: a half turn for the lower one. -/
def turn : Bool → ℂ → ℂ
  | false => fun b => -b
  | true => id

theorem norm_turn : ∀ ε (b : ℂ), ‖turn ε b‖ = ‖b‖
  | false, b => norm_neg b
  | true, _ => rfl

theorem turn_turn : ∀ ε (b : ℂ), turn ε (turn ε b) = b
  | false, b => neg_neg b
  | true, _ => rfl

/-- The point of the thick block given by a point of the child handle. -/
def childPoint (ε : Bool) (z : ℂ × ℂ) : (ℝ × ℝ × ℝ) × ℝ :=
  (sheet ε (holePoint (sectionPoint z.1) (square (turn ε z.2)).1), (square (turn ε z.2)).2)

/-- The child handle, straight. -/
def childCore (ε : Bool) (z : ℂ × ℂ) : ℂ × ℂ := toHandle (childPoint ε z)

/-- The point of the thick block given by a point of the surface and of the disc. -/
def stagePoint (z : (ℝ × ℝ × ℝ) × ℂ) : (ℝ × ℝ × ℝ) × ℝ :=
  (move (square z.2).1 z.1, (square z.2).2)

/-- The thickened stage, straight. -/
def stageCore (z : (ℝ × ℝ × ℝ) × ℂ) : ℂ × ℂ := toHandle (stagePoint z)

theorem square_fst_mem {b : ℂ} (hb : ‖b‖ ≤ 1) : (square b).1 ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 (abs_square_le hb).1

theorem stagePoint_mem {z : (ℝ × ℝ × ℝ) × ℂ} (hp : z.1 ∈ surface) (hb : ‖z.2‖ ≤ 1) :
    stagePoint z ∈ thickBlock :=
  ⟨block_eq.symm.subset (Or.inl (Or.inl ⟨(_, z.1), ⟨square_fst_mem hb, hp⟩, rfl⟩)),
    abs_le.1 (abs_square_le hb).2⟩

theorem childPoint_fst_mem (ε : Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) :
    sheet ε (childPoint ε z).1 ∈ holeA := by
  rw [childPoint, sheet_sheet, holeA_eq]
  exact ⟨(_, _), ⟨(sectionGauge_sectionPoint _).trans_le hc,
    (abs_square_le ((norm_turn ε _).trans_le hb)).1⟩, rfl⟩

theorem childPoint_mem (ε : Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) :
    childPoint ε z ∈ thickBlock := by
  refine ⟨block_eq.symm.subset ?_, abs_le.1 (abs_square_le ((norm_turn ε _).trans_le hb)).2⟩
  have h := childPoint_fst_mem ε hc hb
  cases ε
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem continuous_stageCore : Continuous stageCore :=
  continuous_toHandle.comp ((continuous_move.comp
    ((continuous_square.comp continuous_snd).fst.prodMk continuous_fst)).prodMk
      (continuous_square.comp continuous_snd).snd)

theorem continuous_childCore (ε : Bool) : Continuous (childCore ε) := by
  have h : Continuous fun z : ℂ × ℂ => square (turn ε z.2) := by
    refine continuous_square.comp ?_
    cases ε
    · exact continuous_snd.neg
    · exact continuous_snd
  have hw : Continuous fun z : ℂ × ℂ => sectionPoint z.1 :=
    continuous_sectionPoint.comp continuous_fst
  refine continuous_toHandle.comp (((continuous_sheet ε).comp ?_).prodMk h.snd)
  exact (Complex.continuous_re.comp hw).prodMk
    (h.fst.prodMk ((Complex.continuous_im.comp hw).sub continuous_const))

theorem injOn_stageCore : InjOn stageCore (surface ×ˢ closedBall 0 1) := by
  rintro ⟨p, b⟩ ⟨hp, hb⟩ ⟨p', b'⟩ ⟨hp', hb'⟩ he
  rw [mem_closedBall_zero_iff] at hb hb'
  have h := bijOn_toHandle.injOn (stagePoint_mem (z := (p, b)) hp hb)
    (stagePoint_mem (z := (p', b')) hp' hb') he
  simp only [stagePoint, Prod.mk.injEq] at h
  have h2 := injOn_move (mk_mem_prod (square_fst_mem hb) hp)
    (mk_mem_prod (square_fst_mem hb') hp') h.1
  simp only [Prod.mk.injEq] at h2
  have hs : square b = square b' := Prod.ext h2.1 h.2
  rw [h2.2, ← round_square b, hs, round_square]

theorem injOn_childCore (ε : Bool) : InjOn (childCore ε) (closedBall 0 1 ×ˢ closedBall 0 1) := by
  rintro ⟨c, b⟩ ⟨hc, hb⟩ ⟨c', b'⟩ ⟨hc', hb'⟩ he
  rw [mem_closedBall_zero_iff] at hc hb hc' hb'
  have h := bijOn_toHandle.injOn (childPoint_mem ε (z := (c, b)) hc hb)
    (childPoint_mem ε (z := (c', b')) hc' hb') he
  simp only [childPoint, Prod.mk.injEq] at h
  have h1 := (Function.LeftInverse.injective (sheet_sheet ε)) h.1
  simp only [holePoint, Prod.mk.injEq, sub_left_inj] at h1
  have hb2 : turn ε b = turn ε b' := by
    rw [← round_square (turn ε b), ← round_square (turn ε b'),
      show square (turn ε b) = square (turn ε b') from Prod.ext h1.2.1 h.2]
  rw [sectionPoint_injective (Complex.ext h1.1 h1.2.2), ← turn_turn ε b, hb2, turn_turn]

theorem disjoint_childCore :
    Disjoint (childCore false '' (closedBall 0 1 ×ˢ closedBall 0 1))
      (childCore true '' (closedBall 0 1 ×ˢ closedBall 0 1)) := by
  rw [disjoint_left]
  rintro _ ⟨z, ⟨hc, hb⟩, rfl⟩ ⟨z', ⟨hc', hb'⟩, he⟩
  rw [mem_closedBall_zero_iff] at hc hb hc' hb'
  have h := congrArg Prod.fst (bijOn_toHandle.injOn (childPoint_mem true hc' hb')
    (childPoint_mem false hc hb) he)
  exact disjoint_left.1 disjoint_holes (childPoint_fst_mem false hc hb)
    (show (childPoint false z).1 ∈ holeB from h ▸ childPoint_fst_mem true hc' hb')

/-- The stage and the children fill the handle. -/
theorem handle_subset : closedBall (0 : ℂ × ℂ) 1 ⊆
    stageCore '' (surface ×ˢ closedBall 0 1) ∪
      ⋃ ε, childCore ε '' (closedBall 0 1 ×ˢ closedBall 0 1) := by
  intro w hw
  obtain ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩ := bijOn_toHandle.surjOn hw
  have hu1 : |u| ≤ 1 := abs_le.2 hu
  have child : ∀ ε, sheet ε q ∈ holeA →
      toHandle (q, u) ∈ childCore ε '' (closedBall 0 1 ×ˢ closedBall 0 1) := by
    intro ε h
    rw [holeA_eq] at h
    obtain ⟨⟨w', y⟩, ⟨hg, hy⟩, he⟩ := h
    obtain ⟨c, rfl⟩ := exists_sectionPoint_eq w'
    refine ⟨(c, turn ε (round (y, u))), ⟨?_, ?_⟩, ?_⟩
    · exact mem_closedBall_zero_iff.2 ((sectionGauge_sectionPoint c).symm.trans_le hg)
    · rw [mem_closedBall_zero_iff, norm_turn, norm_round]
      exact max_le hy hu1
    · simp only [childCore, childPoint, turn_turn, square_round]
      rw [show holePoint (sectionPoint c) y = sheet ε q from he, sheet_sheet]
  rcases block_eq.subset hq with (⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩ | h) | h
  · refine Or.inl ⟨(p, round (t, u)), ⟨hp, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_round]
      exact max_le (abs_le.2 ht) hu1
    · simp only [stageCore, stagePoint, square_round]
  · exact Or.inr (mem_iUnion.2 ⟨false, child false h⟩)
  · exact Or.inr (mem_iUnion.2 ⟨true, child true h⟩)

theorem childCore_mem (ε : Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) :
    childCore ε z ∈ closedBall 0 1 :=
  bijOn_toHandle.mapsTo (childPoint_mem ε hc hb)

theorem stageCore_mem {z : (ℝ × ℝ × ℝ) × ℂ} (hp : z.1 ∈ surface) (hb : ‖z.2‖ ≤ 1) :
    stageCore z ∈ closedBall 0 1 :=
  bijOn_toHandle.mapsTo (stagePoint_mem hp hb)

/-- The stage meets a child only in the attaching region of the child. -/
theorem norm_fst_eq_one_of_mem_stageCore (ε : Bool) {p : ℝ × ℝ × ℝ} {e : ℂ} {z : ℂ × ℂ}
    (hp : p ∈ surface) (he : ‖e‖ ≤ 1) (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1)
    (h : childCore ε z = stageCore (p, e)) :
    ‖z.1‖ = 1 ∧ (square e).1 = holeLevel ε ∧ (square e).2 = (square (turn ε z.2)).2 ∧
      sheet ε p ∈ stripA ∧ (sheet ε p).2.1 = (square (turn ε z.2)).1 := by
  have h' := bijOn_toHandle.injOn (childPoint_mem ε hc hb) (stagePoint_mem (z := (p, e)) hp he) h
  simp only [childPoint, stagePoint, Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have hmem := childPoint_fst_mem ε hc hb
  simp only [childPoint, h1] at hmem
  have ht := square_fst_mem he
  have key : ∀ {t : ℝ} {r : ℝ × ℝ × ℝ}, r ∈ surface → t ∈ Icc (-1 : ℝ) 1 → move t r ∈ holeA →
      holePoint (sectionPoint z.1) (square (turn ε z.2)).1 = move t r →
      t = -1 ∧ r ∈ stripA ∧ r.2.1 = (square (turn ε z.2)).1 ∧ ‖z.1‖ = 1 := by
    intro t r hr ht' hm hq
    obtain ⟨rfl, hrA⟩ := (move_mem_holeA_iff ht' hr).1 hm
    refine ⟨rfl, hrA, ?_, le_antisymm hc ?_⟩
    · rw [← move_snd_fst_of_stripA (-1) hrA, ← hq]
      rfl
    · have hd := depth_move_of_stripA ht' hrA
      rw [← hq] at hd
      by_contra hlt
      rw [not_le, ← sectionGauge_sectionPoint] at hlt
      simp only [depth, tail, holePoint, ← max_add_add_left, add_zero] at hd
      simp only [sectionGauge, max_lt_iff] at hlt
      obtain ⟨h3, h4⟩ := abs_lt.1 (show |(sectionPoint z.1).im| < 1 / 4 by linarith [hlt.1])
      linarith [max_lt (max_lt (show (sectionPoint z.1).im - 5 / 4 < -1 by linarith)
        (show (sectionPoint z.1).im - 5 / 4 + (|(sectionPoint z.1).re| - 1) < -1 by linarith))
        (show -2 * ((sectionPoint z.1).im - 5 / 4) - 4 < -1 by linarith)]
  cases ε
  · obtain ⟨e1, e2, e3, e4⟩ := key hp ht hmem h1
    exact ⟨e4, e1, h2.symm, e2, e3⟩
  · simp only [sheet] at hmem h1
    have h1' := congrArg swap h1
    rw [swap_swap, swap_move] at h1'
    rw [swap_move] at hmem
    obtain ⟨e1, e2, e3, e4⟩ := key (swap_mem_surface hp) (neg_mem_Icc ht) hmem h1'
    exact ⟨e4, by simp only [holeLevel]; linarith, h2.symm, e2, e3⟩

/-- The attaching region of a child lies in the stage. -/
theorem exists_stageCore_eq (ε : Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ = 1) (hb : ‖z.2‖ ≤ 1) :
    ∃ p ∈ surface, ∃ e : ℂ, ‖e‖ ≤ 1 ∧ stageCore (p, e) = childCore ε z := by
  set y := (square (turn ε z.2)).1
  set u := (square (turn ε z.2)).2
  obtain ⟨hy, hu⟩ := abs_square_le ((norm_turn ε z.2).trans_le hb)
  have hd : depth (holePoint (sectionPoint z.1) y) = -1 :=
    depth_holePoint_of_eq ((sectionGauge_sectionPoint _).trans hc)
  obtain ⟨r, hr, he⟩ := exists_stripA_move (q := holePoint (sectionPoint z.1) y) hy
    (by rw [hd]; norm_num)
  rw [hd] at he
  have hlev : |holeLevel ε| ≤ 1 := by cases ε <;> simp [holeLevel]
  refine ⟨sheet ε r, ?_, round (holeLevel ε, u),
    (norm_round _).trans_le (max_le hlev hu), ?_⟩
  · cases ε
    · exact Or.inl hr
    · exact swap_mem_surface (Or.inl hr)
  · simp only [stageCore, childCore, stagePoint, childPoint, square_round]
    refine congrArg (fun q => toHandle (q, u)) ?_
    cases ε
    · exact he
    · show move 1 (swap r) = swap _
      rw [← he, swap_move, neg_neg]

/-- The back of a child is the part of it in the back of the handle. -/
theorem norm_childCore_snd_eq_one_iff (ε : Bool) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1)
    (hb : ‖z.2‖ ≤ 1) : ‖(childCore ε z).2‖ = 1 ↔ ‖z.2‖ = 1 := by
  set q := holePoint (sectionPoint z.1) (square (turn ε z.2)).1
  have hmem : q ∈ holeA := by simpa [childPoint, sheet_sheet] using childPoint_fst_mem ε hc hb
  have hgauge : blockGauge (sheet ε q) ≤ 1 := (childPoint_mem ε hc hb).1
  have key : |(blockMap (sheet ε q)).2| = 1 ↔ |q.2.1| = 1 := by
    constructor
    · intro h
      have hg : blockGauge q = 1 := by
        refine le_antisymm (blockGauge_sheet ε q ▸ hgauge) ?_
        rw [← blockGauge_sheet ε q, ← norm_blockMap, ← h]
        exact norm_snd_le (blockMap (sheet ε q))
      have hI : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
      rcases boundary_eq.subset hg with (hq | hq) | ⟨⟨t, p⟩, ⟨ht, hp⟩, he⟩
      · rcases hq with ⟨p, hp, he⟩ | hq
        · have hpA := ((move_mem_holeA_iff hI (Or.inr hp.1)).1 (he ▸ hmem)).2
          have hz := (z_mem_of_stripA hp.1).2
          have hz' := (z_mem_of_stripA hpA).2
          simp only [swap] at hz
          have hz0 : p.2.2 = 0 := by linarith
          rw [← he, move_snd_fst_of_stripA _ hpA]
          refine le_antisymm hpA.1 ?_
          have := hp.2
          simp only [swap, hz0] at this
          linarith
        · exact hq.1
      · rw [top_eq] at hq
        rcases hq with ⟨p, hp, he⟩ | hq
        · have := ((move_mem_holeA_iff (by norm_num) (Or.inl hp.1)).1 (he ▸ hmem)).1
          norm_num at this
        · exact absurd hq.1 (disjoint_left.1 disjoint_holes hmem)
      · have he' : move t p = q := he
        obtain ⟨rfl, hpA⟩ := (move_mem_holeA_iff ht (edge_subset_surface hp)).1 (he' ▸ hmem)
        rw [← he, move_snd_fst_of_stripA _ hpA]
        rcases hp with hp | hp
        · exact hp.2
        · have hz := (z_mem_of_stripA hp.1.1).2
          have hz' := (z_mem_of_stripA hpA).2
          simp only [swap] at hz
          refine le_antisymm hpA.1 ?_
          have := hp.1.2
          simp only [swap] at this
          linarith
    · intro h
      have hbot : q ∈ bottom := Or.inr ⟨h, hmem.2⟩
      cases ε
      · show |(blockMap q).2| = 1
        rw [blockMap_bottom hbot, abs_neg, abs_one]
      · show |(blockMap (swap q)).2| = 1
        rw [blockMap_top (show swap (swap q) ∈ bottom by
          rwa [swap_swap]), abs_one]
  have hle : |(blockMap (sheet ε q)).2| ≤ 1 :=
    (norm_snd_le _).trans ((norm_blockMap _).trans_le hgauge)
  obtain ⟨hy, hu⟩ := abs_square_le ((norm_turn ε z.2).trans_le hb)
  rw [childCore, norm_toHandle_snd, ← norm_turn ε z.2, ← norm_square (turn ε z.2), Prod.norm_def]
  simp only [childPoint, Real.norm_eq_abs]
  constructor <;> intro h
  · rcases max_choice |(blockMap (sheet ε q)).2| |(square (turn ε z.2)).2| with e | e <;>
      rw [e] at h
    · exact le_antisymm (max_le hy hu) ((key.1 h).ge.trans (le_max_left _ _))
    · exact le_antisymm (max_le hy hu) (h.ge.trans (le_max_right _ _))
  · rcases max_choice |(square (turn ε z.2)).1| |(square (turn ε z.2)).2| with e | e <;>
      rw [e] at h
    · exact le_antisymm (max_le hle hu) ((key.2 h).ge.trans (le_max_left _ _))
    · exact le_antisymm (max_le hle hu) (h.ge.trans (le_max_right _ _))

/-- In the back of the handle the stage has fibre coordinate of length one. -/
theorem norm_eq_one_of_norm_stageCore_snd {p : ℝ × ℝ × ℝ} {e : ℂ} (hp : p ∈ surface)
    (he : ‖e‖ ≤ 1) (h : ‖(stageCore (p, e)).2‖ = 1) : ‖e‖ = 1 := by
  rw [stageCore, norm_toHandle_snd] at h
  obtain ⟨ht, hu⟩ := abs_square_le he
  rw [← norm_square e, Prod.norm_def]
  simp only [Real.norm_eq_abs]
  refine le_antisymm (max_le ht hu) ?_
  rcases max_choice |(blockMap (stagePoint (p, e)).1).2| |(stagePoint (p, e)).2| with e' | e' <;>
    rw [e'] at h
  · refine le_max_of_le_left (le_of_eq ?_)
    have hg : blockGauge (move (square e).1 p) = 1 := by
      refine le_antisymm (stagePoint_mem (z := (p, e)) hp he).1 ?_
      rw [← norm_blockMap, ← h]
      exact norm_snd_le (blockMap (stagePoint (p, e)).1)
    have hI : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have hI' : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    rcases boundary_eq.subset hg with (hq | hq) | ⟨⟨t, r⟩, ⟨ht', hr⟩, hq⟩
    · rcases hq with ⟨r, hr, hq⟩ | hq
      · have := congrArg Prod.fst (injOn_move (mk_mem_prod hI (Or.inr hr.1))
          (mk_mem_prod (square_fst_mem he) hp) hq)
        rw [← this, abs_neg, abs_one]
      · rw [((move_mem_holeA_iff (square_fst_mem he) hp).1 ⟨hq.1.le, hq.2⟩).1, abs_neg, abs_one]
    · rw [top_eq] at hq
      rcases hq with ⟨r, hr, hq⟩ | hq
      · have := congrArg Prod.fst (injOn_move (mk_mem_prod hI' (Or.inl hr.1))
          (mk_mem_prod (square_fst_mem he) hp) hq)
        rw [← this, abs_one]
      · have hm : move (-(square e).1) (swap p) ∈ holeA := swap_move _ p ▸ hq.1
        have := ((move_mem_holeA_iff (neg_mem_Icc (square_fst_mem he))
          (swap_mem_surface hp)).1 hm).1
        rw [show (square e).1 = 1 by linarith, abs_one]
    · have := injOn_move (mk_mem_prod ht' (edge_subset_surface hr))
        (mk_mem_prod (square_fst_mem he) hp) hq
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have hb := blockMap_edge ht' hr
      simp only [stagePoint, hb] at h
      exact h.symm
  · exact le_max_of_le_right h.ge

/-- The attaching region of the stage is that of the handle. -/
theorem stageCore_edge {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) {e : ℂ} (he : ‖e‖ ≤ 1) :
    stageCore (p, e) = (edgeMap p, e) := by
  simp only [stageCore, toHandle, stagePoint, blockMap_edge (square_fst_mem he) hp, Prod.mk.eta,
    round_square]

end

end StageHandle

end DiscEmbedding
