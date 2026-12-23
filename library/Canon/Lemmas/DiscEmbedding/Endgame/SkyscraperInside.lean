/-
What a skyscraper tree puts inside the inner handle.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.SkyscraperFilling

/-!
# The inside of the filling of a skyscraper tree

The inner handle ends at the level `1/4`, inside the interval of the word `[false]`. So the
filling given by a skyscraper tree puts nothing inside it that is not in the lower branch: the
tower of the word `[false]` with the regions over its tori. Only the lower branch has to be
present where the handle is to be found.

## Main results

* `DiscEmbedding.SkyscraperTree.exists_designFilling_inside`: a filling with its inside in the
  lower branch.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

theorem topRadius_false : topRadius [false] = 5 / 12 := by
  norm_num [topRadius, sheetRadius, levelAt]

attribute [local instance] LevelTori.finite

variable {T : LevelTori ℂ (SolidTorus ℂ)}

namespace SkyscraperTree

variable (S : SkyscraperTree T)

/-- The lower branch: the sheet of the word `[false]` with the regions over its tori. -/
def lowerBranch : Set (ℂ × ℂ) := S.sheet [false] ∪ ⋃ i, S.region [false] i

theorem isCompact_lowerBranch : IsCompact S.lowerBranch :=
  (S.isCompact_sheet _).union (isCompact_iUnion fun i => S.isCompact_region [false] i)

theorem lowerBranch_subset_handle :
    S.lowerBranch ⊆ closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) (3 / 4) :=
  union_subset (image_subset_iff.2 fun _ hz => S.emb_mem_handle hz)
    (iUnion_subset fun i => S.region_subset_handle (List.cons_ne_nil _ _) i)

theorem emb_mem_lowerBranch {w y : List Bool} (hw : w = y ++ [false]) {z : ℂ × ℂ}
    (hz : z ∈ S.dom w) : S.emb w z ∈ S.lowerBranch := by
  subst hw
  exact (S.emb_mem_sheet_or_region y [false] hz).imp_right mem_iUnion.2

/-- The lower levels of the design go to the lower branch. -/
theorem toFun_mem_lowerBranch {z : ℂ × ℂ} (hz : z ∈ handleDesign T \ handleEnds T)
    (h : ‖z.2‖ ≤ 5 / 12) : S.toFun z ∈ S.lowerBranch := by
  have hroot : ∀ {z}, z ∈ S.dom [] → ‖z.2‖ ≤ topRadius [false] →
      S.emb [] z ∈ S.lowerBranch := fun {z} hd ht =>
    Or.inl ⟨z, S.mem_dom_append (y := [false]) hd ht, S.emb_cons false [] ⟨hd, ht⟩⟩
  rcases S.design_cases hz with ⟨w, hw⟩ | ⟨hl, -, hs⟩ | ⟨hb, -⟩
  · rw [S.toFun_eq hw]
    rcases eq_or_ne w [] with rfl | hne
    · exact hroot hw.1 (topRadius_false ▸ h)
    obtain ⟨y, x, rfl⟩ : ∃ y x, w = y ++ [x] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
    cases x
    · exact S.emb_mem_lowerBranch rfl hw.1
    · have h1 : bottomRadius [true] = 7 / 12 := by norm_num [bottomRadius, sheetRadius, levelAt]
      linarith [(bottomRadius_le_append y [true]).trans
        (show bottomRadius (y ++ [true]) ≤ ‖z.2‖ from hw.2)]
  · rw [hs, show z = S.emb [] z from (S.emb_nil (S.lowDom_subset_dom _ hl)).symm]
    exact hroot (S.lowDom_subset_dom _ hl) (topRadius_false ▸ h)
  · linarith

/-- The gaps of the holes in the inner handle lie in the lower branch. -/
theorem stageGap_subset_lowerBranch (hroot : ∀ j, range (T.chart [] j) ⊆ torusInterior ℂ) (n : ℕ)
    (k : InnerHole T) : S.stageGap n (some k.1) ⊆ S.lowerBranch := by
  obtain ⟨_ | ⟨v, i⟩, hk⟩ := k
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := S.stageGap_some_none_subset n hp
    exact S.emb_mem_lowerBranch (y := List.replicate n false) (List.replicate_succ')
      (S.lowDom_subset_dom _ hq)
  obtain ⟨y, rfl⟩ : ∃ y, v = y ++ [false] := by
    obtain ⟨x, hx, -⟩ := edge_worldHole hroot (some (some ⟨v, i⟩))
    have hb := mem_ball_zero_iff.1 (hk hx).2
    obtain ⟨p, ⟨q, hq, hqe⟩, rfl⟩ := hx
    have hs : levelAt v q.2 = (p.2 : ℝ) := congrArg Prod.snd hqe
    have hcol := T.mem_column_of_mem_model hq
    rw [norm_polar_snd, ← hs] at hb
    rcases eq_or_ne v [] with rfl | hne
    · rw [levelAt] at hb
      linarith [hcol.1]
    obtain ⟨y, x, rfl⟩ : ∃ y x, v = y ++ [x] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
    cases x
    · exact ⟨y, rfl⟩
    · have h := levelAt_mem_third y true (column_subset_Ioo hcol)
      simp only [if_true] at h
      linarith [h.1]
  intro p hp
  obtain ⟨-, ⟨q, ⟨hq, -⟩, rfl⟩, -⟩ := S.mem_stageGap hp
  exact S.emb_mem_lowerBranch
    (y := List.replicate (n - (y ++ [false]).length) false ++ true :: y) (by simp [upperEdge])
    (S.lowDom_subset_dom _ (S.openLow_subset _ hq))

include S in
/-- **The inside lies in the lower branch.** A skyscraper tree gives a filling whose inside lies
in the lower branch over the closed unit disc, and over the unit circle in the inner handle. -/
theorem exists_designFilling_inside
    (hsub : ∀ j, range (T.chart [] j) ⊆ {y | ‖(y.1 : ℂ)‖ < 1 / 2}) :
    ∃ F : DesignFilling T, ∀ x ∈ F.inside, x ∈ S.lowerBranch ∧ ‖x.1‖ ≤ 1 ∧
      (1 ≤ ‖x.1‖ → ‖x.2‖ ≤ 3 / 8) := by
  obtain ⟨F, hF, hgap⟩ := S.exists_designFilling hsub
  have hroot : ∀ j, range (T.chart [] j) ⊆ torusInterior ℂ := fun j y hy => by
    have h : ‖(y.1 : ℂ)‖ < 1 / 2 := hsub j hy
    show ‖(y.1 : ℂ)‖ < 1
    linarith
  set U : Set (ℂ × ℂ) := {z | ‖z.2‖ < 5 / 12}
  have hU : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have hclos : handleDesign T ∩ innerHandle ⊆ closure ((handleDesign T \ handleEnds T) ∩ U) := by
    rintro z ⟨hz, hzi⟩
    have hzU : z ∈ U := show ‖z.2‖ < 5 / 12 by linarith [(mem_innerHandle hzi).2]
    refine IsOpen.closure_inter hU ⟨?_, hzU⟩
    by_cases he : z ∈ handleEnds T
    swap
    · exact subset_closure ⟨hz, he⟩
    obtain ⟨x, hx, rfl⟩ := he
    refine closure_mono ?_ (mem_closure_image continuous_polar.continuousAt
      (T.designEnds_subset_closure hx))
    rintro _ ⟨y, ⟨hyd, hye⟩, rfl⟩
    exact ⟨polar_mem_handleDesign hyd, fun ⟨y', hy', he⟩ => hye (injective_polar he ▸ hy')⟩
  have hmem : F.inside ⊆ S.lowerBranch := by
    refine union_subset ?_ (iUnion_subset fun k => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      refine (S.isCompact_lowerBranch.isClosed).closure_subset_iff.2 ?_
        (((F.continuousOn z hz.1).mono (inter_subset_left.trans sdiff_subset)).mem_closure_image
          (hclos hz))
      rintro _ ⟨q, hq, rfl⟩
      rw [hF hq.1]
      exact S.toFun_mem_lowerBranch hq.1 (show ‖q.2‖ < 5 / 12 from hq.2).le
    · rw [hgap]
      exact iUnion_subset fun n => S.stageGap_subset_lowerBranch hroot n k
  refine ⟨F, fun x hx => ⟨hmem hx, ?_⟩⟩
  have hcol : 1 ≤ ‖x.1‖ → x ∈ innerHandle := fun h => by
    obtain ⟨h1, h2⟩ := S.lowerBranch_subset_handle (hmem hx)
    have hxc : x ∈ collar := ⟨h, mem_closedBall_zero_iff.1 h1,
      (mem_closedBall_zero_iff.1 h2).trans (by norm_num)⟩
    rcases hx with ⟨z, hz, hze⟩ | hx
    · exact F.injOn hz.1 (DesignFilling.collar_subset hroot hxc)
        (hze.trans (F.eqOn_collar hxc).symm) ▸ hz.2
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      refine absurd hk ?_
      rw [← show F.toFun x = x from F.eqOn_collar hxc]
      exact F.notMem_gap (DesignFilling.collar_subset hroot hxc)
  exact ⟨(le_or_gt ‖x.1‖ 1).elim id fun h => (mem_innerHandle (hcol h.le)).1,
    fun h => (mem_innerHandle (hcol h)).2⟩

end SkyscraperTree

end DiscEmbedding
