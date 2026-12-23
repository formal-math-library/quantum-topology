/-
The cap of a pure braid, placed in space off the lines, and the germ which braids it.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Connected
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Pushed
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.Reading
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Factor.BodyEmbedding
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig

/-!
# The cap of a pure braid

The exterior of the bent straight arcs in the cube is a box body whose chart places it in space
off the lines, over everything that the germ of a pure word changes.  The germ makes of it the
exterior of the bent braid, a cap of the class of the plat of the word.

## Main results

* `FiniteTypeFoundations.LineCap.exists_capChart`.
-/

open Set Filter Topology TopManifold Metric AlgebraicTopology FiniteTypeFoundations.LocalDegree
open Canon (BraidWord)
open Canon.BraidGroup (ofWord toPerm)
open Canon.SlabTangle (straight braidTangle)
open FiniteTypeFoundations.Slots (IsLineGerm)

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {m : ℕ} {w : BraidWord m}

/-- A pure word presents with its bent drawing the class of each word of the same braid. -/
theorem isPlatClass_bent (hw : toPerm (ofWord w) = 1) {x : CobordismClass m 0}
    (hx : IsPresentedClass (isDrawing_bent hw).tangle x) {v : BraidWord m}
    (hv : ofWord v = ofWord w) :
    IsPlatClass (g := m) (f := 0) Fin.elim0
      (gatherLegs m ++ positions v ++ undoCrossings (gatherLegs m)) x := by
  have h₀ := isDrawing_movingLegs (w := w) hw (s := 0) (p := 0) (q := 0) (r := 0)
    (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one) (.inr ⟨rfl, rfl⟩) (.inr rfl) (.inr rfl)
  have h := isPlatClass_of_freeEndIsotopic hw h₀ (isDrawing_bent hw).hasStandardEnds_tangle
    (freeEndIsotopic_movingLegs hw h₀ (isDrawing_bent hw)) hx
  have hpure : ∀ u : BraidWord m, ofWord u = ofWord w →
      Braid.BraidGroup.mk m (FreeGroup.mk u) ∈ Braid.PureBraidGroup m := fun u hu =>
    Braid.PureBraidGroup.mem_iff.2 (by rw [← Braid.toPerm_groupEquiv, groupEquiv_mk, hu]; exact hw)
  rw [IsPlatClass, ← capWord, platSlabs_zero] at h ⊢
  refine h.congr (isPath_capWord (hpure v hv)) fun hW => ofWord_capWord_congr (hpure w rfl) ?_ _ _
  exact (Bridge.Braid.groupEquiv m).injective (by rw [groupEquiv_mk, groupEquiv_mk, hv])

/-- The cube without open tubes, lowered, is a box body. -/
theorem isBoxBody_lowered {S : FramedTangleB (m + 0) 0} {K : ArcIndex m 0 → ℝ × ℂ → Space}
    {J : Fin 0 → ℝ × ℂ → Space} (hT : AreTubesOf S K J) :
    IsBoxBody {v : Space | v + vertical ∈
      standardCube \ ⋃ a, K a '' (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1)} := by
  set T := ⋃ a, K a '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1)
  have hTc : IsCompact T := isCompact_iUnion fun a =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (hT.1 a).1.continuous
  let μ : Space → ℝ := fun q => max (max |q 0| |q 1|) (-q 2)
  have hμ : ∀ q ∈ T, μ q < 1 := by
    intro q hq
    obtain ⟨a, ⟨t, v⟩, ⟨ht, hv⟩, rfl⟩ := mem_iUnion.1 hq
    rw [mem_closedBall_zero_iff] at hv
    have hend : ∀ e : Bool, μ (endPoint (g := m) (f := 0) a e v : Space) < 1 := fun e => by
      rcases a with a | a
      swap
      · exact a.elim0
      have hi := abs_le.1 ((Complex.abs_im_le_norm v).trans hv)
      have hr := abs_le.1 ((Complex.abs_re_le_norm v).trans hv)
      have ha : ((a : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a.isLt
      have ha0 : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := Nat.cast_nonneg _
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      simp only [μ, coe_endPoint _ e (show ‖v‖ ≤ 2 by linarith)]
      simp [ArcIndex.endX, ArcIndex.footWidth, ArcIndex.rightEnd, ArcIndex.isTop, faceHeight,
        pairPoint, abs_lt]
      cases e <;> simp <;> refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩ <;>
        field_simp <;> linarith
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [(hT.2.2.1 a v (by linarith)).1]
      exact hend false
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [(hT.2.2.1 a v (by linarith)).2]
      exact hend true
    obtain ⟨k0, k1, k2⟩ := hT.2.2.2.1 a t ⟨h0, h1⟩ v (by linarith)
    exact max_lt (max_lt k0 k1) (by linarith [(abs_lt.1 k2).1])
  obtain ⟨s, hs, hsT⟩ : ∃ s : ℝ, s < 1 ∧ ∀ q ∈ T, μ q ≤ s := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, by simp [h]⟩
    · have hμc : Continuous μ := by fun_prop
      obtain ⟨q, hq, hmax⟩ := hTc.exists_isMaxOn h hμc.continuousOn
      exact ⟨μ q, hμ q hq, fun y hy => hmax hy⟩
  have hsub : (⋃ a, K a '' (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1)) ⊆ T :=
    iUnion_mono fun a => image_mono (prod_mono subset_rfl ball_subset_closedBall)
  refine ⟨?_, fun v hv => ?_, s, hs, fun v hv hz => ?_, fun v h0 h1 h2 h3 hside => ?_⟩
  · have hc : IsCompact (standardCube \ ⋃ a, K a '' (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1)) := by
      have : IsCompact ((cubeTangle hT).exterior) :=
        haveI := (cubeTangle hT).compactSpace
        haveI := (cubeTangle hT).isTopologicalManifold.t2Space
        (cubeTangle hT).isClosed_exterior.isCompact
      convert this.image (tangleVal hT).continuous using 1
      ext q
      exact ⟨fun hq => ⟨⟨q, hq.1⟩, (mem_exterior_cubeTangle hT _).2 hq.2, rfl⟩,
        fun ⟨y, hy, e⟩ => e ▸ ⟨(y : ↥standardCube).2, (mem_exterior_cubeTangle hT y).1 hy⟩⟩
    convert hc.image (f := fun q : Space => q - vertical) (by fun_prop) using 1
    ext v
    exact ⟨fun hv => ⟨v + vertical, hv, add_sub_cancel_right v _⟩,
      fun ⟨q, hq, e⟩ => e ▸ (show q - vertical + vertical ∈ _ by rwa [sub_add_cancel])⟩
  · obtain ⟨⟨h0, h1, h2⟩, -⟩ := hv
    simp [vertical] at h0 h1 h2
    exact ⟨h0, h1, by linarith [(abs_le.1 h2).1]⟩
  · obtain ⟨⟨-, -, h2⟩, -⟩ := hv
    simp [vertical] at h2
    linarith [(abs_le.1 h2).2]
  · refine ⟨⟨by simpa [vertical] using h0, by simpa [vertical] using h1, ?_⟩, fun hm => ?_⟩
    · simp [vertical, abs_le]
      constructor <;> linarith
    · have := hsT _ (hsub hm)
      simp [μ, vertical] at this
      rcases hside with h | h
      · exact absurd h (not_lt.2 (max_le this.1.1 this.1.2))
      · linarith [this.2]

section chart

variable {r : ℝ} {K₀ K : ArcIndex m 0 → ℝ × ℂ → Space}

/-- What is dug in the chart covers all that the germ changes. -/
theorem closure_compl_subset (hd : ∀ a p, K₀ a p ∈ cubeDomain m r)
    (hc : ∀ a, Continuous (K₀ a)) :
    closure (chart m '' (standardCube \ ⋃ a, K₀ a '' (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1)))ᶜ ⊆
      germDomain m r := by
  set T := ⋃ a, K₀ a '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1)
  have hTc : IsClosed T := (isCompact_iUnion fun a =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (hc a)).isClosed
  intro x hx
  by_contra hU
  obtain ⟨hC, -⟩ := not_or.1 hU
  rw [mem_compl_iff, not_not] at hC
  have h01 : x 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hC.2.2.1], by linarith [hC.2.2.2]⟩
  rw [closure_compl] at hx
  refine hx (mem_interior.2 ⟨chart m '' (openCube \ T), image_mono (sdiff_subset_sdiff
    openCube_subset_standardCube (iUnion_mono fun a => image_mono
      (prod_mono subset_rfl ball_subset_closedBall))),
    isOpen_image_chart (IsOpen.sdiff ?_ hTc),
    chartInv m x, ⟨chartInv_mem_openCube hC, fun hm => hU ?_⟩, chart_chartInv h01⟩)
  · simp only [openCube, ofPred_and]
    exact (isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 3)).abs continuous_const).inter
      ((isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 3)).abs continuous_const).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ (2 : Fin 3)).abs continuous_const))
  · obtain ⟨a, p, -, e⟩ := mem_iUnion.1 hm
    have := hd a p
    rwa [cubeDomain, mem_preimage, e, chart_chartInv h01] at this

/-- The germ carries what is dug for the straight arcs onto what is dug for the strands. -/
theorem image_compl_eq (hw : toPerm (ofWord w) = 1) (hr : r ≤ 1 / 8)
    (hK : ∀ a p, K a p = cubeMove w r (K₀ a p)) :
    strandGerm w r '' (chart m '' (standardCube \
        ⋃ a, K₀ a '' (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1)))ᶜ =
      (chart m '' (standardCube \ ⋃ a, K a '' (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1)))ᶜ := by
  have hfix : ∀ {x}, x ∉ moveBox m → strandGerm w r x = x := fun h =>
    strandGerm_of_notMem hw (by linarith) h
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩ ⟨q, ⟨hq, hqT⟩, e⟩
    by_cases hC : x ∈ moveBox m
    · have h01 : x 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hC.2.2.1], by linarith [hC.2.2.2]⟩
      have hcube := openCube_subset_standardCube (chartInv_mem_openCube hC)
      obtain ⟨a, p, hp, ep⟩ := mem_iUnion.1 (not_not.1 fun hn =>
        hx ⟨chartInv m x, ⟨hcube, hn⟩, chart_chartInv h01⟩)
      refine hqT (mem_iUnion.2 ⟨a, p, hp, injective_chart (m := m) ?_⟩)
      rw [hK, chart_cubeMove, ep, chart_chartInv h01, e]
    · rw [hfix hC] at e
      obtain ⟨a, p, hp, ep⟩ := mem_iUnion.1 (not_not.1 fun hn => hx ⟨q, ⟨hq, hn⟩, e⟩)
      refine hqT (mem_iUnion.2 ⟨a, p, hp, injective_chart (m := m) ?_⟩)
      rw [hK, chart_cubeMove, ep, e, hfix hC]
  · intro y hy
    by_cases hin : y 2 ∈ Ioo (0 : ℝ) 1 ∧ chartInv m y ∈ standardCube
    · obtain ⟨a, p, hp, ep⟩ := mem_iUnion.1 (not_not.1 fun hn =>
        hy ⟨chartInv m y, ⟨hin.2, hn⟩, chart_chartInv hin.1⟩)
      refine ⟨chart m (K₀ a p), ?_, by
        rw [← chart_cubeMove, ← hK, ep, chart_chartInv hin.1]⟩
      rintro ⟨q, ⟨-, hq⟩, e⟩
      obtain rfl := injective_chart e
      exact hq (mem_iUnion.2 ⟨a, p, hp, rfl⟩)
    · refine ⟨y, fun ⟨q, hq, e⟩ => hin (e ▸ ⟨chart_two_mem q, by rw [chartInv_chart]; exact hq.1⟩),
        hfix fun hC => hin ⟨⟨by linarith [hC.2.2.1], by linarith [hC.2.2.2]⟩,
          openCube_subset_standardCube (chartInv_mem_openCube hC)⟩⟩

end chart

/-- **The cap of a pure word**: a cap of the plat of the empty word placed in space off the lines
over all that the germ of the word changes, and the cap of the plat of the word that the germ
makes of it; near the lines the germ translates them onto the strands. -/
theorem exists_capChart (w : BraidWord m) (hw : toPerm (ofWord w) = 1) :
    ∃ (P P' : Cobordism m 0) (V : Set Space) (φ : P.carrier ≃ₜ V) (G : Space → Space)
      (O : Set Space) (h : Space → Space) (U : Set Space) (ψ' : P'.carrier → Space),
      IsBoxBody V ∧ (∀ q, (φ (P.side q) : Space) = q - vertical) ∧
      (∀ x, (φ (P.bottom x) : Space) = x - vertical - vertical) ∧
      IsOpen O ∧ (!₂[0, 0, -2] : Space) ∈ O ∧ ContinuousOn G (V ∪ O) ∧ InjOn G (V ∪ O) ∧
      MapsTo G (V ∪ O) (lineTubes m 0)ᶜ ∧ Carries spaceClass spaceClass G !₂[0, 0, -2] ∧
      IsPreconnected ((lineTubes m 0)ᶜ \ G '' V) ∧
      IsLineGerm (braidTangle w hw) h U ∧
      (∀ i t, ∀ᶠ u in 𝓝 ((straight m 0).toFun i t),
        h u = u + ((braidTangle w hw).toFun i (u 2) - (straight m 0).toFun i (u 2))) ∧
      closure (G '' V)ᶜ ⊆ U ∧
      IsEmbedding ψ' ∧ range ψ' = (h '' (G '' V)ᶜ)ᶜ ∧
      (∀ x, ψ' (P'.param x) = h (G (φ (P.param x)))) ∧
      IsPlatClass (g := m) (f := 0) Fin.elim0
        (gatherLegs m ++ positions ([] : List (Fin (m - 1) × Bool)) ++
          undoCrossings (gatherLegs m))
        (Quot.mk _ P) ∧
      ∀ v, Bridge.Braid.groupEquiv m (Braid.BraidGroup.mk m (FreeGroup.mk v)) = ofWord w →
        IsPlatClass (g := m) (f := 0) Fin.elim0
          (gatherLegs m ++ positions v ++ undoCrossings (gatherLegs m)) (Quot.mk _ P') := by
  obtain ⟨r, ⟨hr₀, hr⟩, hsep⟩ := exists_strand_radius hw
  have hh := isLineGerm_strandGerm hw hr₀ hr hsep
  obtain ⟨K₀, K, hT₀, hT, hd, hK⟩ := exists_bentTubes hw hr₀ hr hh.injOn
  obtain ⟨M, hM⟩ := (cubeTangle hT₀).exists_presents
  obtain ⟨j, hj, hjr, hside, hbot, hhandle, htop, hloops⟩ := id hM
  -- the germ in the cube
  have hF : ContinuousOn (cubeMove w r) (cubeDomain m r) := fun q hq =>
    (contDiffAt_cubeMove hw hr hq).continuousAt.continuousWithinAt
  obtain ⟨M', ι, hι, hιr, hιp, hM'⟩ := exists_pushed_presents hT₀ hT hF
    (fun a t _ v _ => hd a _) (fun a t _ v _ => (hK a _).symm)
    (fun q hq => ⟨.inl fun hm => hq (chartInv_chart (m := m) q ▸ chartInv_mem_openCube hm),
      cubeMove_of_notMem_openCube hw hr hq⟩) hj hjr hside hbot hhandle htop hloops
  -- the lowered exterior
  set E₀ := standardCube \ ⋃ a, K₀ a '' (Icc (0 : ℝ) 1 ×ˢ ball (0 : ℂ) 1) with hE₀
  set V : Set Space := {v | v + vertical ∈ E₀}
  have hjE : ∀ y, tangleVal hT₀ (j y) ∈ E₀ := fun y =>
    ⟨(j y : ↥standardCube).2, (mem_exterior_cubeTangle hT₀ (j y)).1 (hjr.subset (mem_range_self y))⟩
  have := M.compactSpace
  let φ₀ : M.carrier → V := fun y => ⟨tangleVal hT₀ (j y) - vertical, by simp [V, hjE y]⟩
  have hφi : Function.Injective φ₀ := fun y y' e =>
    hj.injective (Subtype.val_injective (sub_left_injective (congrArg Subtype.val e)))
  have hφs : Function.Surjective φ₀ := fun ⟨v, hv⟩ => by
    obtain ⟨y, hy⟩ := hjr.symm.subset ((mem_exterior_cubeTangle hT₀ ⟨_, hv.1⟩).2 hv.2)
    exact ⟨y, Subtype.ext (sub_eq_iff_eq_add.2 (congrArg (tangleVal hT₀) hy))⟩
  let φ : M.carrier ≃ₜ V := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective φ₀ ⟨hφi, hφs⟩)
    (((((tangleVal hT₀).continuous.comp j.continuous).sub continuous_const)).subtype_mk _)
  have hφ : ∀ y, (φ y : Space) = tangleVal hT₀ (j y) - vertical := fun _ => rfl
  set G : Space → Space := fun v => chart m (v + vertical)
  have hGc : Continuous G := contDiff_chart.continuous.comp (continuous_id.add continuous_const)
  have hGV : G '' V = chart m '' E₀ := by
    ext x
    exact ⟨fun ⟨v, hv, e⟩ => ⟨v + vertical, hv, e⟩,
      fun ⟨q, hq, e⟩ => ⟨q - vertical, by simpa [V] using hq, by simpa [G] using e⟩⟩
  have hoff : ∀ q ∈ E₀, chart m q ∉ lineTubes m 0 := fun q hq hl => by
    rcases chart_mem_lines_cases hT₀ hl with ⟨a, t, ht, rfl⟩ | ⟨h2, -⟩
    · exact hq.2 (mem_iUnion.2 ⟨a, (t, 0), ⟨ht, mem_ball_self one_pos⟩, rfl⟩)
    · linarith [(abs_le.1 hq.1.2.2).2]
  have hpO : G !₂[0, 0, -2] ∉ lineTubes m 0 := by
    intro hl
    have he : (!₂[0, 0, -2] : Space) + vertical = !₂[0, 0, -1] := by
      ext i
      fin_cases i <;> simp [vertical]
      norm_num
    simp only [G, he] at hl
    rcases chart_mem_lines_cases hT₀ hl with ⟨a, t, ht, e⟩ | ⟨h2, -⟩
    · rcases a with a | a
      swap
      · exact a.elim0
      rcases ht.1.eq_or_lt with rfl | h0
      · have := congrArg (fun x : Space => x 2) (e.trans (hT₀.2.2.1 _ 0 (by simp)).1)
        simp [coe_endPoint, ArcIndex.isTop, faceHeight] at this
        norm_num at this
      rcases ht.2.eq_or_lt with rfl | h1
      · have := congrArg (fun x : Space => x 2) (e.trans (hT₀.2.2.1 _ 0 (by simp)).2)
        simp [coe_endPoint, ArcIndex.isTop, faceHeight] at this
        norm_num at this
      have := (hT₀.2.2.2.1 (.inl a) t ⟨h0, h1⟩ 0 (by simp)).2.2
      rw [← e] at this
      simp at this
    · simp at h2
      linarith
  have hcarry : Carries spaceClass spaceClass G !₂[0, 0, -2] := by
    have ht := (carries_spaceClass_of_hasFDerivAt (F := fun v : Space => v + vertical) isOpen_univ
      (mem_univ !₂[0, 0, -2]) (by fun_prop) (fun _ _ _ _ e => add_right_cancel e)
      ((hasFDerivAt_id _).add_const vertical)).1 (by simp [ContinuousLinearMap.det])
    refine ht.comp (κ := spaceClass) (g := chart m) ?_
    convert carries_chart (m := m) using 1
    ext i
    fin_cases i <;> simp [vertical]
    norm_num
  refine ⟨M, M', V, φ, G, G ⁻¹' (lineTubes m 0)ᶜ, strandGerm w r, germDomain m r,
    fun y => chart m (ι y), isBoxBody_lowered hT₀, fun q => ?_, fun x => ?_,
    (isClosed_lineTubes 0).isOpen_compl.preimage hGc, hpO, hGc.continuousOn,
    (injective_chart.comp (add_left_injective vertical)).injOn, ?_, hcarry, ?_, hh,
    eventually_strandGerm hw hr₀ (by linarith), ?_,
    (IsOpenEmbedding.of_continuous_injective_isOpenMap contDiff_chart.continuous injective_chart
      fun _ => isOpen_image_chart).isEmbedding.comp hι, ?_, fun x => ?_, ?_, fun v hv => ?_⟩
  · rw [hφ, hside q]
    rfl
  · obtain ⟨q', hq'⟩ : ∃ q' : standardSurface 0, (q' : Space) = x := ⟨x, rfl⟩
    rw [hφ, hbot x q' hq']
    show (q' : Space) - vertical - vertical = _
    rw [hq']
  · rintro v (hv | hv)
    exacts [hoff _ hv, hv]
  · rw [hGV]
    exact isPreconnected_diff_chart hT₀
  · rw [hGV]
    exact closure_compl_subset hd fun a => (hT₀.1 a).1.continuous
  · rw [hGV, image_compl_eq hw hr hK, compl_compl, ← hιr, ← range_comp]
    rfl
  · show chart m (ι (M'.param x)) = _
    rw [hιp]
    simp only [G, hφ, sub_add_cancel]
    exact chart_cubeMove _
  · exact isPlatClass_bent toPerm_ofWord_nil
      ⟨cubeTangle hT₀, M, isSurgeryPresentation_cubeTangle hT₀, hM, rfl⟩ rfl
  · rw [groupEquiv_mk] at hv
    exact isPlatClass_bent hw
      ⟨cubeTangle hT, M', isSurgeryPresentation_cubeTangle hT, hM', rfl⟩ hv

end FiniteTypeFoundations.LineCap

end
