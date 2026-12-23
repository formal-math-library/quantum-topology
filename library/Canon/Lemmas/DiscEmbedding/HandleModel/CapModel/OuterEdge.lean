/-
The levelled kinky handle over the attaching circle of the twisted child.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.KinkFill
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Levelled

/-!
# The levelled kinky handle over its outline

Over the attaching circle of the twisted child the rest of the levelled handle lies in the plumbed
disc over the outline, with the pushed frame of the kink as fibre.

The rest of the handle meets what lies over the outside of the fill only there.

## Main results

* `DiscEmbedding.CapModel.comp_levelPlace_edge`: the reading.
-/

open Set Metric

namespace DiscEmbedding.CapModel

open StageHandle SaddleBlock

/-- The outline stays outside the two discs, so no push moves it. -/
theorem pushDisc_kinkOutline (s : ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    pushDisc s (kinkOutline c) = kinkOutline c := by
  have h := kinkRimPoint_notMem_kinkFill (edgeMap_inv_mem hc).1
  exact pushDisc_of_far s (not_lt.1 fun h' => h (disc_mem_kinkFill (Or.inl h')))
    (not_lt.1 fun h' => h (disc_mem_kinkFill (Or.inr h')))

/-- **The rest of the levelled handle over the outline.** -/
theorem comp_levelPlace_edge {X : Type*} [TopologicalSpace X] {n : ℤ} (hn : n = 1 ∨ n = -1)
    {K : ℂ × ℂ → X} (hK : IsPlumbed n K) {c b : ℂ} (hc : ‖c‖ = 1) (hb : ‖b‖ ≤ 1) :
    (c, b) ∈ levelBody n ∧ K (levelPlace n (c, b)) =
      K (kinkOutline c, pushBall (levelPush b) (kinkFrame n c * levelBase b)) := by
  obtain ⟨hp, hpc⟩ := edgeMap_inv_mem hc
  set p := Function.invFunOn edgeMap SaddleBlock.edge c
  have he := norm_levelBase_le b
  have htw : twistedStage n (p, levelBase b) = (c, levelBase b) := by
    rw [twistedStage_edge n hp he, hpc]
  have hbody : (c, levelBase b) ∈ kinkBody n :=
    Or.inl ⟨_, ⟨edge_subset_surface hp, mem_closedBall_zero_iff.2 he⟩, htw⟩
  have hfr : ‖kinkRimFrame n p * levelBase b‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ ((kinkRimFrame_spec n hp).2.trans (by norm_num [boxWidth])) (norm_nonneg _) he
  refine ⟨⟨mem_closedBall_zero_iff.2 (max_le hc.le hb), hbody⟩, ?_⟩
  have hs := levelPush_mem hb
  have hplace : kinkPlace n (c, levelBase b) = stagePlace n (p, levelBase b) := by
    rw [← htw, kinkPlace_twistedStage hn (edge_subset_surface hp) he]
  have hdom : stagePlace n (p, levelBase b) ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 :=
    hplace ▸ mem_domain_kinkPlace hn hbody
  have hdom' : (kinkRimPoint p, kinkRimFrame n p * levelBase b) ∈
      closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 :=
    ⟨mem_closedBall_zero_iff.2 (kinkRimPoint_mem_domain hp), mem_closedBall_zero_iff.2 hfr⟩
  have key := congrArg (fun f : C(↥(Icc (0 : ℝ) (1 / 4)), X) => f ⟨levelPush b, hs⟩)
    (comp_stagePlace_edge hn (isPlumbed_pushPath hK) hp he)
  simp only [pushPath_apply hK hdom, pushPath_apply hK hdom'] at key
  show K (thicken (levelPush b) (kinkPlace n (c, levelBase b))) = _
  rw [hplace, key]
  exact congrArg K (Prod.ext (pushDisc_kinkOutline _ hc) rfl)

/-- What bounds the fill is the outline. -/
theorem exists_kinkOutline_eq {x : ℂ} (h : x ∈ closure kinkFill) (h' : x ∉ kinkFill) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ x = kinkOutline c := by
  obtain ⟨Q, -, hQc, hQ⟩ := exists_outlineMove
  rw [← hQ, ← Q.image_closure, closure_ball (0 : ℂ) one_ne_zero] at h
  obtain ⟨y, hy, rfl⟩ := h
  rw [mem_closedBall_zero_iff] at hy
  have hy1 : ‖y‖ = 1 := hy.eq_or_lt.resolve_right fun hlt =>
    h' (hQ ▸ mem_image_of_mem Q (mem_ball_zero_iff.2 hlt))
  refine ⟨y, hy1, ?_⟩
  simpa using hQc y hy1 1 ⟨zero_le_one, le_rfl⟩

end DiscEmbedding.CapModel
