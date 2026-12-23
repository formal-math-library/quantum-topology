/-
The motion of the inner nodes of a cut leg.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.CutOff
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.LegCut.Webs

/-!
# The motion of a ladder at a cut leg

The inner nodes and the centre of one ladder in a disc are moved by shares of one small vector by
a fan motion of the pieces of the diagram that stands still off the interior of the disc, and at
all corners and plain segments at the end.

## Main results

* `FloerLinks.InnerMoves.exists_legMotion`: the motion.
-/

noncomputable section

open Set AffineMap GlFoam FoamCat

namespace FloerLinks.InnerMoves

open SmallMove

variable {A : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- The shares are at most one and not negative. -/
theorem legWeight_mem (k j : Fin 8) : legWeight k j ∈ Icc (0 : ℝ) 1 := by
  unfold legWeight
  split_ifs <;> constructor <;> norm_num

/-- The inner nodes and the centre of a ladder in the disc are in its interior. -/
theorem node_mem_interior_of_inner (hU : Convex ℝ U) (hA : FitsDisc A U m)
    {c : Fin A.numCrossings} (hc : m ≤ (c : ℕ)) :
    (∀ j : Fin 8, 4 ≤ j → A.node c j ∈ interior U) ∧ A.ladderMid c ∈ interior U := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hA.2.2.2 c hc
  have hnode : ∀ j : Fin 8, 4 ≤ j → A.node c j ∈ interior U := fun j hj =>
    interior_mono (convexHull_min (by rintro y (rfl | rfl | rfl | rfl) <;> assumption) hU)
      (node_mem_interior c hj)
  refine ⟨hnode, ?_⟩
  have half : ∀ a b : Fin 8, 4 ≤ a → 4 ≤ b →
      (1 / 2 : ℝ) • (A.node c a + A.node c b) ∈ interior U := fun a b ha hb =>
    hU.interior.segment_subset (hnode a ha) (hnode b hb)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  refine hU.interior.segment_subset (half 5 4 (by decide) (by decide))
    (half 7 6 (by decide) (by decide))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [← (A.quadCentre_inner c).1, quadCentre]
  show _ = (1 / 4 : ℝ) • (A.node c 5 + A.node c 4 + A.node c 7 + A.node c 6)
  module

/-- **The motion.**  For every small vector a fan motion of the pieces moves the inner nodes of
the ladder at `c` by their shares of it and the centre by a quarter, keeps every other node and
centre and every plain point, and rests off the interior of the disc. -/
theorem exists_legMotion (hA : AgreeOutside A A U m) {c : Fin A.numCrossings}
    (hc : m ≤ (c : ℕ)) (k : Fin 8) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ w : ℝ × ℝ, ‖w‖ < η → ∃ ψ : PlaneIsotopy,
      (∀ z ≤ (1 / 3 : ℝ), ∀ x, ψ.toFun z x = x) ∧
      (∀ z, (2 / 3 : ℝ) ≤ z → ∀ x, ψ.toFun z x = ψ.toFun 1 x) ∧
      (∀ x ∉ interior U, ∀ z, ψ.toFun z x = x) ∧
      (∀ (d : Fin A.numCrossings) (j : Fin 8), 4 ≤ j → ψ.toFun 1 (A.node d j) =
        A.node d j + (if d = c then legWeight k j else 0) • w) ∧
      (∀ d, ψ.toFun 1 (A.ladderMid d) =
        A.ladderMid d + (if d = c then (1 / 4 : ℝ) else 0) • w) ∧
      (∀ (d : Fin A.numCrossings) (j : Fin 8), j < 4 → ψ.toFun 1 (A.node d j) = A.node d j) ∧
      (∀ x ∈ plainSupport A, ψ.toFun 1 x = x) ∧
      ∀ x : A.Piece, (∀ e, x = .inl e → A.IsPlain e) →
        MovesAsFan ψ (A.pieceTail x) (A.pieceHead x) (ψ.toFun 1 (A.pieceTail x))
          (ψ.toFun 1 (A.pieceHead x)) ∧
        ∀ v, v = A.pieceTail x ∨ v = A.pieceHead x → ‖ψ.toFun 1 v - v‖ < ρ := by
  classical
  obtain ⟨hU, hcpt, -, hu, -, hf, -, -, -⟩ := id hA
  obtain ⟨hni, hmi⟩ := node_mem_interior_of_inner hU.convex hf hc
  obtain ⟨η, hη, hmove⟩ := (isSegmentSystem_pieces hu).exists_fanMotion_fixing
    (X := (interior U)ᶜ) (δ := fun x => Metric.infDist x (interior U)ᶜ)
    (Metric.lipschitz_infDist_pt _) (fun x hx => Metric.infDist_zero_of_mem hx)
    (infDist_cutoff hU.convex hcpt hf)
  refine ⟨min η ρ, lt_min hη hρ, fun w hw => ?_⟩
  -- the shares
  let W : ℝ × ℝ → ℝ := Function.extend (fun j : {j : Fin 8 // 4 ≤ j} => A.node c j)
    (fun j => legWeight k j) fun p => if p = A.ladderMid c then 1 / 4 else 0
  have hinj : Function.Injective fun j : {j : Fin 8 // 4 ≤ j} => A.node c j := fun i j h =>
    Subtype.ext (A.inner_inj i.2 h).2
  have hWn : ∀ j : Fin 8, 4 ≤ j → W (A.node c j) = legWeight k j := fun j hj =>
    hinj.extend_apply _ _ (⟨j, hj⟩ : {j : Fin 8 // 4 ≤ j})
  have hW0 : ∀ p, (∀ j : Fin 8, 4 ≤ j → A.node c j ≠ p) →
      W p = if p = A.ladderMid c then 1 / 4 else 0 := fun p hp =>
    Function.extend_apply' _ _ _ fun ⟨⟨j, hj⟩, e⟩ => hp j hj e
  have hend : ∀ p, (∃ i, ladderSource i = p ∨ ladderTarget i = p) := exists_ladder_end
  have hmid : ∀ d j, A.node d j ≠ A.ladderMid c := fun d j h => by
    obtain ⟨i, hi⟩ := hend j
    refine (ladderMid_not_mem_piece A c).1 (.inr (d, i)) (fun e h => nomatch h) ?_
    rw [← h]
    rcases hi with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hWmid : ∀ d, W (A.ladderMid d) = if d = c then 1 / 4 else 0 := fun d => by
    rw [hW0 _ fun j hj h => ?_]
    · exact if_congr
        ⟨fun h => by_contra fun hne => (ladderMid_not_mem_piece A d).2 c (Ne.symm hne) h,
          fun h => h ▸ rfl⟩ rfl rfl
    · obtain ⟨i, hi⟩ := hend j
      refine (ladderMid_not_mem_piece A d).1 (.inr (c, i)) (fun e h => nomatch h) ?_
      rw [← h]
      rcases hi with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  have hWd : ∀ d j, ¬(d = c ∧ 4 ≤ j) → W (A.node d j) = 0 := fun d j hdj => by
    rw [hW0 _ fun i hi h => hdj ?_, if_neg (hmid d j)]
    obtain ⟨rfl, rfl⟩ := A.inner_inj hi h
    exact ⟨rfl, hi⟩
  have hWend : ∀ e, A.IsPlain e → W (A.tail e) = 0 ∧ W (A.head e) = 0 := fun e he => by
    have key : ∀ p ∈ segment ℝ (A.tail e) (A.head e), p ≠ A.ladderMid c := fun p hp h =>
      (ladderMid_not_mem_piece A c).1 (.inl e) (fun e' h' => by cases h'; exact he) (h ▸ hp)
    exact ⟨by
      rw [hW0 _ fun j hj => (A.inner_ne_end c hj e).1, if_neg (key _ (left_mem_segment ℝ _ _))],
      by rw [hW0 _ fun j hj => (A.inner_ne_end c hj e).2, if_neg (key _ (right_mem_segment ℝ _ _))]⟩
  have hW1 : ∀ p, W p ∈ Icc (0 : ℝ) 1 := fun p => by
    by_cases hp : ∃ j : Fin 8, 4 ≤ j ∧ A.node c j = p
    · obtain ⟨j, hj, rfl⟩ := hp
      exact hWn j hj ▸ legWeight_mem k j
    · rw [hW0 p fun j hj h => hp ⟨j, hj, h⟩]
      split_ifs <;> constructor <;> norm_num
  set g : ℝ × ℝ → ℝ × ℝ := fun p => p + W p • w with hg
  have hnear : ∀ p, ‖g p - p‖ < min η ρ := fun p => by
    simp only [hg, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hW1 p).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hW1 p).2).trans_lt hw
  have hout : ∀ p ∉ interior U, g p = p := fun p hp => by
    simp only [hg]
    rw [hW0 p fun j hj h => hp (by rw [← h]; exact hni j hj),
      if_neg fun h => hp (by rw [h]; exact hmi)]
    simp
  obtain ⟨π, ψ, hlow, hhigh, hpt, hseg, hfix⟩ := hmove id g (fun t => by simp [hη])
    (fun t => ⟨(hnear _).trans_le (min_le_left _ _), (hnear _).trans_le (min_le_left _ _)⟩)
    fun t => ⟨fun h => ⟨rfl, hout _ h⟩, fun h => ⟨rfl, hout _ h⟩⟩
  have hnode : ∀ d j, ψ.toFun 1 (A.node d j) = g (A.node d j) := fun d j => by
    obtain ⟨i, hi⟩ := hend j
    obtain ⟨-, -, a', b'⟩ := hpt (.inl ⟨.inr (d, i), fun e h => nomatch h⟩)
    rcases hi with rfl | rfl
    exacts [a', b']
  have hpiece : ∀ x : A.Piece, (∀ e, x = .inl e → A.IsPlain e) →
      ψ.toFun 1 (A.pieceTail x) = g (A.pieceTail x) ∧
        ψ.toFun 1 (A.pieceHead x) = g (A.pieceHead x) ∧
        MovesAsFan ψ (A.pieceTail x) (A.pieceHead x) (g (A.pieceTail x)) (g (A.pieceHead x)) :=
    fun x hx => ⟨(hpt (.inl ⟨x, hx⟩)).2.2.1, (hpt (.inl ⟨x, hx⟩)).2.2.2,
      (hseg (.inl ⟨x, hx⟩) (A.pieceTail_ne_pieceHead x)).1⟩
  refine ⟨ψ, hlow, hhigh, fun x hx => (hfix x hx).2, fun d j hj => ?_, fun d => ?_,
    fun d j hj => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hnode]
    show _ + W _ • w = _
    by_cases hd : d = c
    · subst hd
      rw [hWn j hj, if_pos rfl]
    · rw [hWd d j fun h => hd h.1, if_neg hd]
  · refine ((hpt (.inr d)).2.2.1).trans ?_
    show _ + W _ • w = _
    exact congrArg (fun a : ℝ => A.ladderMid d + a • w) (hWmid d)
  · rw [hnode]
    show _ + W _ • w = _
    rw [hWd d j fun h => not_le_of_gt hj h.2, zero_smul, add_zero]
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    rw [segment_eq_image_lineMap] at hxe
    obtain ⟨s, hs, rfl⟩ := hxe
    obtain ⟨-, -, hfan⟩ := hpiece (.inl e) fun e' h => by cases h; exact he
    refine (hfan.apply_one hs).trans ?_
    simp [hg, (hWend e he).1, (hWend e he).2, DrawnDiagram.pieceTail, DrawnDiagram.pieceHead]
  · obtain ⟨a, b, hfan⟩ := hpiece x hx
    rw [a, b]
    refine ⟨hfan, fun v hv => ?_⟩
    rcases hv with rfl | rfl
    exacts [a ▸ (hnear _).trans_le (min_le_right _ _), b ▸ (hnear _).trans_le (min_le_right _ _)]

end FloerLinks.InnerMoves

end
