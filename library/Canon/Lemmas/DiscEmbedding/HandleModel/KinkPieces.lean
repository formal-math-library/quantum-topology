/-
The handle split into a twisted stage, the lower child and the twisted upper child.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.WhiteheadPattern

/-!
# The pieces of the handle after the twist

The twist carries the stage and the upper child to pieces which, with the lower child, again fill
the handle. The twisted child is disjoint from the lower one, meets the twisted stage only in its
attaching region and less this region is open in the handle. So the rest of the handle, a stage
with the lower child glued by a twist, is a kinky handle.
-/

open Set Metric Topology

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock

noncomputable section

/-- The twisted thickened stage. -/
def twistedStage (n : ℤ) (z : (ℝ × ℝ × ℝ) × ℂ) : ℂ × ℂ := toHandle (twist n (stagePoint z))

theorem stagePoint_mem_offHole {z : (ℝ × ℝ × ℝ) × ℂ} (hp : z.1 ∈ surface) (hb : ‖z.2‖ ≤ 1) :
    stagePoint z ∈ offHole := by
  have hP := stagePoint_mem hp hb
  refine ⟨hP, fun hx => ?_⟩
  simp only [stagePoint] at hx ⊢
  set q := move (square z.2).1 z.1
  have ht := square_fst_mem hb
  by_contra hc
  simp only [not_or, not_le] at hc
  have hA : gaugeA q ≤ 1 := by
    refine (min_le_iff.1 (show min _ _ ≤ (1 : ℝ) from hP.1)).resolve_right fun h => ?_
    have h' : gaugeA (swap q) ≤ 1 := h
    linarith [(gaugeA_swap_le_one_iff.1 h').2.1]
  have hd : depth q < -1 := by
    refine max_lt ?_ (by linarith)
    rw [tail_eq_zero hx.le]
    linarith
  obtain ⟨h1, h2⟩ := (move_mem_holeA_iff ht hp).1 ⟨(gaugeA_le_one_iff.1 hA).1, hd.le⟩
  rw [show q = move (square z.2).1 z.1 from rfl, depth_move_of_stripA ht h2, h1] at hd
  exact lt_irrefl _ hd

theorem mem_childCore_false_of_holeA {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ thickBlock)
    (h : P.1 ∈ holeA) :
    toHandle P ∈ childCore false '' (closedBall 0 1 ×ˢ closedBall 0 1) := by
  rw [holeA_eq] at h
  obtain ⟨⟨w, y⟩, ⟨hg, hy⟩, he⟩ := h
  obtain ⟨c, rfl⟩ := exists_sectionPoint_eq w
  refine ⟨(c, turn false (round (y, P.2))), ⟨?_, ?_⟩, ?_⟩
  · exact mem_closedBall_zero_iff.2 ((sectionGauge_sectionPoint c).symm.trans_le hg)
  · rw [mem_closedBall_zero_iff, norm_turn, norm_round]
    exact max_le hy (abs_le.2 hP.2)
  · simp only [childCore, childPoint, turn_turn, square_round, sheet, id_eq]
    rw [show holePoint (sectionPoint c) y = P.1 from he]

/-- The twist keeps the points of the lower hole off its open part. -/
theorem twist_mem_holeA (n : ℤ) {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ offHole) (h : P.1 ∈ holeA) :
    (twist n P).1 ∈ holeA := by
  by_cases hc : |P.1.1| ≤ 1 / 2 ∧ -5 / 4 ≤ P.1.2.2
  · have hu := mem_upperSlab_of_offHole hP hc.1 hc.2
    have hz : P.1.2.2 = -1 := by
      refine le_antisymm ?_ hu.2.2
      linarith [(le_max_left _ _).trans h.2, tail_nonneg P.1.1]
    obtain ⟨⟨x, y, z⟩, u⟩ := P
    simp only at hz hc ⊢
    subst hz
    have hu1 : |u| ≤ 1 := abs_le.2 hu.1.2
    rw [twist_face n hu.2.1 h.1 hu1]
    refine ⟨(abs_square_le ?_).1, max_le ?_ (by norm_num)⟩
    · rw [norm_unitPoint_mul, norm_round]
      exact max_le h.1 hu1
    · rw [tail_eq_zero (by linarith [hc.1] : |x| ≤ 1)]
      norm_num
  · rwa [twist, if_neg hc]

theorem continuousOn_twistedStage (n : ℤ) :
    ContinuousOn (twistedStage n) (surface ×ˢ closedBall 0 1) := by
  have h : Continuous stagePoint := (continuous_move.comp
    ((continuous_square.comp continuous_snd).fst.prodMk continuous_fst)).prodMk
      (continuous_square.comp continuous_snd).snd
  exact continuous_toHandle.comp_continuousOn ((continuousOn_twist n).comp h.continuousOn
    fun z hz => stagePoint_mem_offHole hz.1 (mem_closedBall_zero_iff.1 hz.2))

theorem injOn_twistedStage (n : ℤ) : InjOn (twistedStage n) (surface ×ˢ closedBall 0 1) := by
  intro z hz w hw h
  have hz' := stagePoint_mem_offHole hz.1 (mem_closedBall_zero_iff.1 hz.2)
  have hw' := stagePoint_mem_offHole hw.1 (mem_closedBall_zero_iff.1 hw.2)
  have h1 := bijOn_toHandle.injOn (mapsTo_twist n hz').1 (mapsTo_twist n hw').1 h
  exact injOn_stageCore hz hw (congrArg toHandle ((bijOn_twist n).injOn hz' hw' h1))

/-- The attaching region of the twisted stage is that of the handle. -/
theorem twistedStage_edge (n : ℤ) {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    twistedStage n (p, b) = (edgeMap p, b) := by
  show toHandle (twist n (move (square b).1 p, (square b).2)) = _
  rw [twist_edge n hp (square_fst_mem hb), ← stageCore_edge hp hb]
  rfl

theorem disjoint_kinkCore_childCore (n : ℤ) :
    Disjoint (kinkCore n '' (closedBall 0 1 ×ˢ closedBall 0 1))
      (childCore false '' (closedBall 0 1 ×ˢ closedBall 0 1)) := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
  obtain ⟨hc, hb⟩ := mem_handle_fibre hz
  obtain ⟨hc', hb'⟩ := mem_handle_fibre hz'
  have hP := kinkPoint_mem n hc hb
  have h := bijOn_toHandle.injOn (childPoint_mem false hc' hb') hP.1 he
  have hA : (kinkPoint n z).1 ∈ holeA := h ▸ childPoint_fst_mem false hc' hb'
  have hb2 := (norm_kinkFibre (kinkShift n z.1) z.2).trans_le hb
  have hq := twist_mem_holeA (-n) hP hA
  rw [kinkPoint, twist_twist _ _ (childPoint_true_mem_offHole hc hb2), neg_add_cancel,
    twist_zero (childPoint_true_mem_offHole hc hb2)] at hq
  exact disjoint_left.1 disjoint_holes hq
    (childPoint_fst_mem true (z := (z.1, kinkFibre (kinkShift n z.1) z.2)) hc hb2)

/-- The twisted child meets the twisted stage only in its attaching region. -/
theorem norm_fst_eq_one_of_mem_twistedStage (n : ℤ) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1)
    {p : ℝ × ℝ × ℝ} {e : ℂ} (hp : p ∈ surface) (he : ‖e‖ ≤ 1)
    (h : kinkCore n z = twistedStage n (p, e)) : ‖z.1‖ = 1 := by
  have hb2 := (norm_kinkFibre (kinkShift n z.1) z.2).trans_le hb
  have hP := childPoint_true_mem_offHole hc hb2
  have hS := stagePoint_mem_offHole (z := (p, e)) hp he
  have h1 := (bijOn_twist n).injOn hP hS
    (bijOn_toHandle.injOn (mapsTo_twist n hP).1 (mapsTo_twist n hS).1 h)
  exact (norm_fst_eq_one_of_mem_stageCore true (z := (z.1, kinkFibre (kinkShift n z.1) z.2))
    hp he hc hb2 (congrArg toHandle h1)).1

/-- The attaching region of the twisted child lies in the twisted stage. -/
theorem exists_twistedStage_eq (n : ℤ) {z : ℂ × ℂ} (hc : ‖z.1‖ = 1) (hb : ‖z.2‖ ≤ 1) :
    ∃ p ∈ surface, ∃ e : ℂ, ‖e‖ ≤ 1 ∧ twistedStage n (p, e) = kinkCore n z := by
  have hb2 := (norm_kinkFibre (kinkShift n z.1) z.2).trans_le hb
  obtain ⟨p, hp, e, he, h⟩ :=
    exists_stageCore_eq true (z := (z.1, kinkFibre (kinkShift n z.1) z.2)) hc hb2
  refine ⟨p, hp, e, he, ?_⟩
  show toHandle (twist n _) = toHandle (twist n _)
  rw [bijOn_toHandle.injOn (stagePoint_mem (z := (p, e)) hp he)
    (childPoint_mem true (z := (z.1, kinkFibre (kinkShift n z.1) z.2)) hc.le hb2) h]

/-- The three pieces fill the handle. -/
theorem handle_subset_twisted (n : ℤ) : closedBall (0 : ℂ × ℂ) 1 ⊆
    twistedStage n '' (surface ×ˢ closedBall 0 1) ∪
      childCore false '' (closedBall 0 1 ×ˢ closedBall 0 1) ∪
        kinkCore n '' (closedBall 0 1 ×ˢ closedBall 0 1) := by
  intro w hw
  obtain ⟨Q, hQ, rfl⟩ := bijOn_toHandle.surjOn hw
  by_cases hA : Q.1 ∈ holeA
  · exact Or.inl (Or.inr (mem_childCore_false_of_holeA hQ hA))
  have hoff : Q ∈ offHole := by
    refine ⟨hQ, fun hx => ?_⟩
    by_contra hc
    simp only [not_or, not_le] at hc
    refine hA ⟨?_, max_le ?_ (by linarith)⟩
    · rcases min_le_iff.1 (show min _ _ ≤ (1 : ℝ) from hQ.1) with h | h
      · exact (gaugeA_le_one_iff.1 h).1
      · linarith [(gaugeA_swap_le_one_iff.1 h).2.1]
    · rw [tail_eq_zero hx.le]
      linarith
  set P := twist (-n) Q with hPdef
  have hP : P ∈ offHole := mapsTo_twist _ hoff
  have hQP : twist n P = Q := by rw [hPdef, twist_twist _ _ hoff, add_neg_cancel, twist_zero hoff]
  rcases handle_subset (bijOn_toHandle.mapsTo hP.1) with ⟨z, hz, he⟩ | h
  · refine Or.inl (Or.inl ⟨z, hz, ?_⟩)
    show toHandle (twist n (stagePoint z)) = _
    rw [bijOn_toHandle.injOn (stagePoint_mem hz.1 (mem_closedBall_zero_iff.1 hz.2)) hP.1 he, hQP]
  · obtain ⟨ε, z, hz, he⟩ := mem_iUnion.1 h
    obtain ⟨hc, hb⟩ := mem_handle_fibre hz
    have hzP := bijOn_toHandle.injOn (childPoint_mem ε hc hb) hP.1 he
    cases ε
    · exact absurd (hQP ▸ twist_mem_holeA n hP
        (hzP ▸ childPoint_fst_mem false hc hb)) hA
    · obtain ⟨b, hbn, hbe⟩ := exists_kinkFibre_eq (kinkShift n z.1) z.2
      refine Or.inr ⟨(z.1, b), ⟨hz.1, mem_closedBall_zero_iff.2 (hbn.trans_le hb)⟩, ?_⟩
      show toHandle (twist n (childPoint true (z.1, kinkFibre (kinkShift n z.1) b))) = _
      rw [hbe, Prod.mk.eta, hzP, hQP]

/-- A twisted child over the open disc lies over the open disc. -/
theorem norm_kinkCore_fst_lt (n : ℤ) {z : ℂ × ℂ} (hc : ‖z.1‖ < 1) (hb : ‖z.2‖ ≤ 1) :
    ‖(kinkCore n z).1‖ < 1 := by
  have hm := mem_closedBall_zero_iff.1 (mapsTo_kinkCore n
    (mk_mem_prod (mem_closedBall_zero_iff.2 hc.le) (mem_closedBall_zero_iff.2 hb)))
  refine lt_of_le_of_ne ((_root_.norm_fst_le _).trans hm) fun h1 => hc.ne ?_
  obtain ⟨p, hp, hpv⟩ := bijOn_edgeMap.surjOn (mem_sphere_zero_iff_norm.2 h1)
  have he : ‖(kinkCore n z).2‖ ≤ 1 := (_root_.norm_snd_le _).trans hm
  refine norm_fst_eq_one_of_mem_twistedStage n hc.le hb (edge_subset_surface hp) he ?_
  rw [twistedStage_edge n hp he, hpv]

/-- The twisted child less its attaching region is open in the handle. -/
theorem exists_isOpen_kinkCore (n : ℤ) : ∃ O : Set (ℂ × ℂ), IsOpen O ∧
    O ∩ closedBall 0 1 = kinkCore n '' (ball 0 1 ×ˢ closedBall 0 1) := by
  refine ⟨(twistedStage n '' (surface ×ˢ closedBall 0 1) ∪
    childCore false '' (closedBall 0 1 ×ˢ closedBall 0 1))ᶜ, ?_, ?_⟩
  · rw [isOpen_compl_iff]
    exact ((isCompact_surface.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (continuousOn_twistedStage n)).isClosed.union (((isCompact_closedBall _ _).prod
        (isCompact_closedBall _ _)).image (continuous_childCore false)).isClosed
  ext w
  constructor
  · rintro ⟨hw, hwb⟩
    rcases handle_subset_twisted n hwb with h | ⟨z, hz, rfl⟩
    · exact absurd h hw
    obtain ⟨hc, hb⟩ := mem_handle_fibre hz
    refine ⟨z, ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne hc fun h1 => hw (Or.inl ?_)), hz.2⟩, rfl⟩
    obtain ⟨p, hp, e, he, h⟩ := exists_twistedStage_eq n h1 hb
    exact ⟨(p, e), ⟨hp, mem_closedBall_zero_iff.2 he⟩, h⟩
  · rintro ⟨z, ⟨hc, hb⟩, rfl⟩
    rw [mem_ball_zero_iff] at hc
    have hz : z ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
      ⟨mem_closedBall_zero_iff.2 hc.le, hb⟩
    refine ⟨fun h => ?_, mapsTo_kinkCore n hz⟩
    rcases h with ⟨⟨p, e⟩, ⟨hp, he⟩, h⟩ | h
    · exact hc.ne (norm_fst_eq_one_of_mem_twistedStage n hc.le (mem_closedBall_zero_iff.1 hb) hp
        (mem_closedBall_zero_iff.1 he) h.symm)
    · exact disjoint_left.1 (disjoint_kinkCore_childCore n) ⟨z, hz, rfl⟩ h

end

end StageHandle

end DiscEmbedding
