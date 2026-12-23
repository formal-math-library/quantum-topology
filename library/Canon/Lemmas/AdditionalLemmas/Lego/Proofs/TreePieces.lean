/-
Markings of bracketings which agree outside a piece.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Fusion
import Canon.BordismPresentation.GenusZero.Proofs.PairNode
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.AdditionalLemmas.Lego.Cells

/-!
# Markings of bracketings and pieces

The markings of two bracketings in two parametrisations of a surface of genus zero agree outside the
image of a set in the plane, if off this set the bracketings have the same nodes and the
parametrisations are equal.

## Main definitions

* `AdditionalLemmas.Lego.treeStd`: the marking of a bracketing, as a standard marking.
* `AdditionalLemmas.Lego.KeepsNodes`: the same nodes off a set.

## Main results

* `AdditionalLemmas.Lego.agreeOutside_of_keepsNodes`
-/

open scoped Manifold ContDiff
open Metric Set BordismPresentation BordismPresentation.GenusZero Surface

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {k : ℕ} {Ψ Ψ' : ℂ → S} {t t' : Bracketing Unit} {Ω : Set ℂ} {M M' : Marking X}

/-- The marking of a bracketing in a parametrisation, as a standard marking. -/
def treeStd (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k) : StandardMarking X :=
  ⟨(treeData hΨ ht hk).marking, (treeData hΨ ht hk).isStandard⟩

omit [FiniteDimensional ℝ E] in
/-- It is the marking of the bracketing. -/
theorem isTreeMarking_treeStd (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k) :
    IsTreeMarking X Ψ t (treeStd hΨ hk ht).1 :=
  isTreeMarking_treeData hΨ ht hk

omit [FiniteDimensional ℝ E] in
/-- Its nodes are pairs of pants. -/
theorem isPants_node (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k) {x : ℕ × ℕ × ℕ}
    (hx : x ∈ pieces 0 t) : Markings.IsPants (treeStd hΨ hk ht).1 (Ψ '' nodeRegion k x) := by
  rw [Markings.IsPants, (isTreeMarking_treeStd hΨ hk ht).curves_eq]
  exact hΨ.isCutComponent_node ht hk hx

/-- Off the set `Ω` the nodes of `t` in the parametrisation `Ψ` are those of `t'` in `Ψ'`. -/
structure KeepsNodes (k : ℕ) (Ψ Ψ' : ℂ → S) (Ω : Set ℂ) (t t' : Bracketing Unit) : Prop where
  /-- The nodes. -/
  nodes : ∀ x ∈ pieces 0 t, nodeRegion k x ⊆ Ω ∨ x ∈ pieces 0 t' ∧ EqOn Ψ Ψ' (nodeClosure k x)
  /-- The circles. -/
  circles : ∀ x ∈ (pieces 0 t).tail, nodeCircle k x ⊆ Ω ∨
    (∃ y ∈ (pieces 0 t').tail, y.1 = x.1 ∧ y.2.1 + y.2.2 = x.2.1 + x.2.2) ∧
      EqOn Ψ Ψ' (nodeCircle k x)

omit [FiniteDimensional ℝ E] in
/-- Curves, points and seams off the set. -/
theorem KeepsNodes.spec (h : KeepsNodes k Ψ Ψ' Ω t t') (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    (ht : size t = k) (ht' : size t' = k) (hM : IsTreeMarking X Ψ t M)
    (hM' : IsTreeMarking X Ψ' t' M') :
    (∀ c ∈ M.curves, ¬ c ⊆ Ψ '' Ω → c ∈ M'.curves) ∧
      (∀ p ∈ M.points, p ∉ Ψ '' Ω → p ∈ M'.points) ∧
        ∀ A ∈ M.seams, ¬ (A ∩ Ψ '' Ω).Nonempty → A ∈ M'.seams := by
  subst ht
  refine ⟨fun c hc hcΩ => ?_, fun p hp hpΩ => ?_, fun A hA hAΩ => ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hM.curves_eq.subset hc
    obtain ⟨⟨y, hy, e1, e2⟩, he⟩ := (h.circles x hx).resolve_left fun h => hcΩ (image_mono h)
    refine hM'.curves_eq.symm.subset ⟨_, ⟨y, hy, rfl⟩, ?_⟩
    show Ψ' '' nodeCircle (size t') y = Ψ '' nodeCircle (size t) x
    rw [ht', nodeCircle, e1, e2]
    exact (image_congr he).symm
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hM.points_eq.subset hp
    obtain ⟨hx1, hx2, -⟩ := mem_pieces (List.mem_of_mem_tail hx)
    have hpc := nodePoint_mem_nodeCircle (k := size t) (show 1 ≤ x.2.1 + x.2.2 by omega)
    obtain ⟨⟨y, hy, e1, e2⟩, he⟩ := (h.circles x hx).resolve_left fun h =>
      hpΩ (mem_image_of_mem _ (h hpc))
    refine hM'.points_eq.symm.subset ⟨_, ⟨y, hy, rfl⟩, ?_⟩
    rw [ht', nodePoint, e1, e2]
    exact (he hpc).symm
  · obtain ⟨B, hB, rfl⟩ := hM.seams_eq.subset hA
    obtain ⟨x, hx, hB⟩ := mem_iUnion₂.1 hB
    obtain ⟨hx1, hx2, -⟩ := mem_pieces hx
    obtain ⟨hy, he⟩ := (h.nodes x hx).resolve_left fun h => hAΩ <| by
      have hs := (hM.isStandardChart_nodeMap hΨ rfl hk hx).2
      obtain ⟨B', hB', rfl⟩ := hB
      have h1 := hs.symm.subset ⟨B', hB', image_comp _ _ _⟩
      refine h1.2.mono (inter_subset_inter_right _ ?_)
      rw [image_comp, image_nodeMap_open hx1 hx2]
      exact image_mono h
    refine hM'.seams_eq.symm.subset ⟨B, mem_iUnion₂.2 ⟨x, hy, ht' ▸ hB⟩, ?_⟩
    exact (image_congr (he.mono (nodeSeam_subset hx1 hx2 hB))).symm

omit [FiniteDimensional ℝ E] in
/-- **Markings of bracketings which agree outside a piece.** -/
theorem agreeOutside_of_keepsNodes (hΨ : IsParam X k Ψ) (hΨ' : IsParam X k Ψ') (hk : 2 ≤ k)
    (ht : size t = k) (ht' : size t' = k) (hM : IsTreeMarking X Ψ t M)
    (hM' : IsTreeMarking X Ψ' t' M') (hΩ : Ψ' '' Ω = Ψ '' Ω) (h : KeepsNodes k Ψ Ψ' Ω t t')
    (h' : KeepsNodes k Ψ' Ψ Ω t' t) (hU : M.IsAdapted (Ψ '' Ω)) (hU' : M'.IsAdapted (Ψ '' Ω)) :
    Marking.AgreeOutside (Ψ '' Ω) M M' := by
  obtain ⟨hc, hp, hs⟩ := h.spec hΨ hk ht ht' hM hM'
  obtain ⟨hc', hp', hs'⟩ := h'.spec hΨ' hk ht' ht hM' hM
  rw [hΩ] at hc' hp' hs'
  refine ⟨hU, hU', ?_, ?_, ?_⟩ <;> ext A
  · exact ⟨fun h => ⟨hc A h.1 h.2, h.2⟩, fun h => ⟨hc' A h.1 h.2, h.2⟩⟩
  · exact ⟨fun h => ⟨hp A h.1 h.2, h.2⟩, fun h => ⟨hp' A h.1 h.2, h.2⟩⟩
  · exact ⟨fun h => have hA := fun hn => h.2 ⟨h.1, hn⟩; ⟨hs A h.1 hA, fun h' => hA h'.2⟩,
      fun h => have hA := fun hn => h.2 ⟨h.1, hn⟩; ⟨hs' A h.1 hA, fun h' => hA h'.2⟩⟩

/-! ### Rotations -/

/-- The bracketings `t` and `t'` of `k` letters differ by a rotation of the blocks of `p`, `q` and `r`
letters from the letter `s` on. -/
structure IsFlip (k : ℕ) (t t' : Bracketing Unit) (s p q r : ℕ) : Prop where
  /-- They differ by a rotation. -/
  rotates : t.Rotates t'
  /-- The number of letters. -/
  size_eq : size t = k
  /-- The upper node of the first bracketing. -/
  upper : (s, p + q, r) ∈ pieces 0 t
  /-- The lower node of the first bracketing. -/
  lower : (s, p, q) ∈ pieces 0 t
  /-- The nodes of the second bracketing. -/
  mem_iff : ∀ x, x ∈ pieces 0 t' ↔ x = (s, p, q + r) ∨ x = (s + p, q, r) ∨
    x ∈ pieces 0 t ∧ x ≠ (s, p + q, r) ∧ x ≠ (s, p, q)

/-- The lists of nodes decide where a rotation happens. -/
theorem IsFlip.of_forall {s p q r : ℕ} (hr : t.Rotates t') (ht : size t = k)
    (h : (s, p + q, r) ∈ pieces 0 t ∧ (s, p, q) ∈ pieces 0 t ∧ (s, p, q + r) ∈ pieces 0 t' ∧
      (s + p, q, r) ∈ pieces 0 t')
    (h₁ : ∀ x ∈ pieces 0 t', x = (s, p, q + r) ∨ x = (s + p, q, r) ∨
      x ∈ pieces 0 t ∧ x ≠ (s, p + q, r) ∧ x ≠ (s, p, q))
    (h₂ : ∀ x ∈ pieces 0 t, x = (s, p + q, r) ∨ x = (s, p, q) ∨ x ∈ pieces 0 t') :
    IsFlip k t t' s p q r :=
  ⟨hr, ht, h.1, h.2.1, fun x => ⟨h₁ x, by
    rintro (rfl | rfl | ⟨hx, h1, h2⟩)
    exacts [h.2.2.1, h.2.2.2, ((h₂ x hx).resolve_left h1).resolve_left h2]⟩⟩

namespace IsFlip

variable {s p q r : ℕ} (h : IsFlip k t t' s p q r)
include h

/-- The second bracketing has the same number of letters. -/
theorem size_eq' : size t' = k := by
  rw [← h.size_eq, size, size, h.rotates.word_eq]

/-- The blocks are not empty. -/
theorem one_le : 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧ s + p + q + r ≤ k := by
  obtain ⟨-, hr, -, hk⟩ := mem_pieces h.upper
  obtain ⟨hp, hq, -⟩ := mem_pieces h.lower
  rw [h.size_eq] at hk
  simp only at hr hk hp hq
  omega

/-- The nodes of the first bracketing lie in the sphere with four holes. -/
theorem nodeRegion_subset : nodeRegion k (s, p + q, r) ⊆ fourRegion k s p q r ∧
    nodeRegion k (s, p, q) ⊆ fourRegion k s p q r := by
  obtain ⟨hp, hq, hr, -⟩ := h.one_le
  rw [fourRegion_eq hp hq hr]
  exact ⟨fun z hz => .inl (.inl hz), fun z hz => .inl (.inr hz)⟩

/-- The nodes of the second bracketing, too, lie in the sphere with four holes. -/
theorem subset_fourRegion : nodeRegion k (s, p, q + r) ⊆ fourRegion k s p q r ∧
    nodeRegion k (s + p, q, r) ⊆ fourRegion k s p q r ∧
      nodeCircle k (s + p, q, r) ⊆ fourRegion k s p q r := by
  obtain ⟨hp, hq, hr, -⟩ := h.one_le
  have h1 : Disjoint (closedBall (nodeCentre k s p) (nodeRadius p))
      (closedBall (nodeCentre k (s + p) (q + r)) (nodeRadius (q + r))) :=
    disjoint_closedBall_node (by omega) (by omega)
  have h2 : closedBall (nodeCentre k (s + p) (q + r)) (nodeRadius (q + r)) ⊆
      ball (nodeCentre k s (p + q + r)) (nodeRadius (p + q + r)) :=
    closedBall_node_subset_ball (by omega) (by omega) (by omega) (by omega)
  have h3 : closedBall (nodeCentre k (s + p) q) (nodeRadius q) ⊆
      ball (nodeCentre k (s + p) (q + r)) (nodeRadius (q + r)) :=
    closedBall_node_subset_ball hq (by omega) le_rfl (by omega)
  have h4 : closedBall (nodeCentre k (s + p + q) r) (nodeRadius r) ⊆
      ball (nodeCentre k (s + p) (q + r)) (nodeRadius (q + r)) :=
    closedBall_node_subset_ball hr (by omega) (by omega) (by omega)
  simp only [nodeRegion, nodeCircle, fourRegion]
  refine ⟨fun z hz => ⟨Nat.add_assoc p q r ▸ hz.1, ?_⟩, fun z hz =>
    ⟨h2 (ball_subset_closedBall hz.1), ?_⟩, fun z hz => ⟨h2 (sphere_subset_closedBall hz), ?_⟩⟩
  · rintro ((h | h) | h)
    exacts [hz.2 (.inl h), hz.2 (.inr (ball_subset_closedBall (h3 h))),
      hz.2 (.inr (ball_subset_closedBall (h4 h)))]
  · rintro ((h | h) | h)
    exacts [disjoint_left.1 h1 h (ball_subset_closedBall hz.1), hz.2 (.inl h), hz.2 (.inr h)]
  · rintro ((h | h) | h)
    exacts [disjoint_left.1 h1 h (sphere_subset_closedBall hz), (mem_ball.1 (h3 h)).ne hz,
      (mem_ball.1 (h4 h)).ne hz]

omit [TopologicalSpace S] in
/-- Off the sphere with four holes the bracketings have the same nodes. -/
theorem keepsNodes (Ψ : ℂ → S) : KeepsNodes k Ψ Ψ (fourRegion k s p q r) t t' ∧
    KeepsNodes k Ψ Ψ (fourRegion k s p q r) t' t := by
  obtain ⟨hp, hq, hr, -⟩ := h.one_le
  obtain ⟨h1, h2, h3⟩ := h.subset_fourRegion
  have h0 := fourRegion_eq (k := k) (s := s) hp hq hr
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · by_cases hxA : x = (s, p + q, r)
    · exact .inl (hxA ▸ h0 ▸ fun z hz => .inl (.inl hz))
    by_cases hxB : x = (s, p, q)
    · exact .inl (hxB ▸ h0 ▸ fun z hz => .inl (.inr hz))
    exact .inr ⟨(h.mem_iff x).2 (.inr (.inr ⟨hx, hxA, hxB⟩)), fun _ _ => rfl⟩
  · obtain ⟨hx, hxk⟩ := (mem_tail_iff h.size_eq).1 hx
    by_cases hxB : x = (s, p, q)
    · exact .inl (hxB ▸ h0 ▸ fun z hz => .inr hz)
    refine .inr ⟨?_, fun _ _ => rfl⟩
    by_cases hxA : x = (s, p + q, r)
    · subst hxA
      exact ⟨(s, p, q + r), (mem_tail_iff h.size_eq').2 ⟨(h.mem_iff _).2 (.inl rfl), by
        simp only at hxk ⊢; omega⟩, rfl, by simp only; omega⟩
    · exact ⟨x, (mem_tail_iff h.size_eq').2 ⟨(h.mem_iff x).2 (.inr (.inr ⟨hx, hxA, hxB⟩)), hxk⟩, rfl,
        rfl⟩
  · rcases (h.mem_iff x).1 hx with rfl | rfl | hx
    exacts [.inl h1, .inl h2, .inr ⟨hx.1, fun _ _ => rfl⟩]
  · obtain ⟨hx, hxk⟩ := (mem_tail_iff h.size_eq').1 hx
    rcases (h.mem_iff x).1 hx with rfl | rfl | hx
    · refine .inr ⟨⟨(s, p + q, r), (mem_tail_iff h.size_eq).2 ⟨h.upper, ?_⟩, rfl, ?_⟩, fun _ _ => rfl⟩
      all_goals simp only at hxk ⊢; omega
    · exact .inl h3
    · exact .inr ⟨⟨x, (mem_tail_iff h.size_eq).2 ⟨hx.1, hxk⟩, rfl, rfl⟩, fun _ _ => rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The sphere with four holes is a piece of the surface cut along all curves but one. -/
theorem isCutComponent (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (hM : IsTreeMarking X Ψ t M) :
    IsCutComponent I (M.curves \ {Ψ '' nodeCircle k (s, p, q)}) (Ψ '' fourRegion k s p q r) := by
  obtain ⟨hp, hq, hr, -⟩ := h.one_le
  obtain ⟨G, G', hG⟩ := exists_isFusionPair k s hp hq hr
  exact hM.curves_eq ▸ isCutComponent_four hΨ h.size_eq hk h.upper h.lower hG

omit [TopologicalSpace S] [T2Space S] in
/-- The remaining curve lies inside. -/
theorem curve_subset : Ψ '' nodeCircle k (s, p, q) ⊆ Ψ '' fourRegion k s p q r := by
  obtain ⟨hp, hq, hr, -⟩ := h.one_le
  exact image_mono (fourRegion_eq hp hq hr ▸ subset_union_right)

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- The remaining curve is one of the marking. -/
theorem curve_mem (hM : IsTreeMarking X Ψ t M) : Ψ '' nodeCircle k (s, p, q) ∈ M.curves := by
  obtain ⟨hp, hq, hr, hk⟩ := h.one_le
  rw [hM.curves_eq]
  refine ⟨_, ⟨(s, p, q), (mem_tail_iff h.size_eq).2 ⟨h.lower, ?_⟩, rfl⟩, by rw [h.size_eq]⟩
  simp only
  omega

omit [FiniteDimensional ℝ E] in
/-- No other curve lies inside. -/
theorem inner_eq (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (hM : IsTreeMarking X Ψ t M) :
    Markings.inner M (Ψ '' fourRegion k s p q r) = {Ψ '' nodeCircle k (s, p, q)} := by
  ext d
  refine ⟨fun hd => by_contra fun hdc => ?_, fun hd => hd ▸ ⟨h.curve_mem hM, h.curve_subset⟩⟩
  obtain ⟨y, hy⟩ := (Marking.isSimpleClosedCurve _ d hd.1).isConnected.nonempty
  exact (Markings.mem_region.1 (Markings.subset_region (h.isCutComponent hΨ hk hM) (hd.2 hy))).2 d
    ⟨hd.1, hdc⟩ hy

omit [FiniteDimensional ℝ E] in
/-- The piece is a place of moves. -/
theorem isMovePiece (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) :
    Marking.IsMovePiece (Ψ '' fourRegion k s p q r) :=
  have hM := isTreeMarking_treeStd hΨ hk h.size_eq
  Markings.isMovePiece_of_ncard_eq_one ⟨_, sdiff_subset, h.isCutComponent hΨ hk hM⟩
    (ncard_eq_one.2 ⟨_, h.inner_eq hΨ hk hM⟩)

omit [FiniteDimensional ℝ E] in
/-- **Rotations happen in the sphere with four holes.** -/
theorem agreeOutside (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (hM : IsTreeMarking X Ψ t M)
    (hM' : IsTreeMarking X Ψ t' M') : Marking.AgreeOutside (Ψ '' fourRegion k s p q r) M M' := by
  have hcut := h.isCutComponent hΨ hk hM
  obtain ⟨h1, h2⟩ := h.keepsNodes Ψ
  refine agreeOutside_of_keepsNodes hΨ hΨ hk h.size_eq h.size_eq' hM hM' rfl h1 h2
    ⟨_, sdiff_subset, hcut⟩ ⟨_, fun c hc => (h1.spec hΨ hk h.size_eq h.size_eq' hM hM').1 c hc.1
      fun hcU => ?_, hcut⟩
  obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve c hc.1).isConnected.nonempty
  exact (Markings.mem_region.1 (Markings.subset_region hcut (hcU hy))).2 c hc hy

omit [FiniteDimensional ℝ E] in
/-- The standard markings of the two bracketings. -/
theorem agreeOutside_treeStd (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) :
    Marking.AgreeOutside (Ψ '' fourRegion k s p q r) (treeStd hΨ hk h.size_eq).1
      (treeStd hΨ hk h.size_eq').1 :=
  h.agreeOutside hΨ hk (isTreeMarking_treeStd hΨ hk _) (isTreeMarking_treeStd hΨ hk _)

omit [FiniteDimensional ℝ E] in
/-- The second bracketing, too, has one curve inside. -/
theorem inner_eq' (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) :
    Markings.inner (treeStd hΨ hk h.size_eq').1 (Ψ '' fourRegion k s p q r) =
      {Ψ '' nodeCircle k (s + p, q, r)} := by
  have h1 := (Markings.isPieceCount X).ncard_eq _ _ _ (h.agreeOutside_treeStd hΨ hk)
  rw [h.inner_eq hΨ hk (isTreeMarking_treeStd hΨ hk h.size_eq), ncard_singleton] at h1
  obtain ⟨c, hc⟩ := ncard_eq_one.1 h1.symm
  rw [hc, singleton_eq_singleton_iff, eq_comm, ← mem_singleton_iff, ← hc]
  refine ⟨?_, image_mono h.subset_fourRegion.2.2⟩
  obtain ⟨hp, hq, hr, hk'⟩ := h.one_le
  rw [(isTreeMarking_treeStd hΨ hk h.size_eq').curves_eq]
  refine ⟨_, ⟨(s + p, q, r), (mem_tail_iff h.size_eq').2
    ⟨(h.mem_iff _).2 (.inr (.inl rfl)), ?_⟩, rfl⟩, by rw [h.size_eq']⟩
  simp only
  omega

end IsFlip

/-! ### Blocks of holes -/

/-- The open model inside the circle around the holes `s, …, s + m - 1`. -/
def blockRegion (k s m : ℕ) : Set ℂ :=
  ball (nodeCentre k s m) (nodeRadius m) ∩ modelRegion k

/-- Inside the circle around some holes only these are missing. -/
theorem mem_blockRegion {s m : ℕ} (hm : 1 ≤ m) (hs : s + m ≤ k) {z : ℂ} :
    z ∈ blockRegion k s m ↔ z ∈ ball (nodeCentre k s m) (nodeRadius m) ∧
      ∀ i, s ≤ i → i < s + m → z ∉ closedBall (nodeCentre k i 1) (nodeRadius 1) := by
  have hball (i : ℕ) : z ∉ closedBall (nodeCentre k i 1) (nodeRadius 1) ↔
      1 / 2 < ‖z - GenusZero.holeCentre k i‖ := by
    rw [mem_closedBall, not_le, nodeRadius_one, ← holeCentre_eq_nodeCentre, dist_eq_norm]
  refine and_congr_right fun hz => ?_
  rw [mem_modelRegion]
  refine ⟨fun h i _ hi => (hball i).2 (h.2 i (by omega)), fun h => ⟨?_, fun i hi => (hball i).1 ?_⟩⟩
  · have := ball_node_subset hm (Nat.zero_le s) (show s + m ≤ 0 + k by omega) hz
    rwa [nodeCentre_self, mem_ball_zero_iff] at this
  · by_cases h1 : s ≤ i ∧ i < s + m
    · exact h i h1.1 h1.2
    · exact disjoint_left.1 (disjoint_closedBall_node_or hm le_rfl (by omega))
        (ball_subset_closedBall hz)

/-- Two holes. -/
theorem nodeRegion_eq_blockRegion {i : ℕ} (hi : i + 2 ≤ k) :
    nodeRegion k (i, 1, 1) = blockRegion k i 2 := by
  ext z
  rw [mem_blockRegion (by omega) hi]
  refine and_congr_right fun _ => ?_
  simp only [mem_union, not_or]
  refine ⟨fun h j h1 h2 => ?_, fun h => ⟨h i le_rfl (by omega), h (i + 1) (by omega) (by omega)⟩⟩
  obtain rfl | rfl : j = i ∨ j = i + 1 := by omega
  exacts [h.1, h.2]

/-- Three holes. -/
theorem fourRegion_eq_blockRegion {s : ℕ} (hs : s + 3 ≤ k) :
    fourRegion k s 1 1 1 = blockRegion k s 3 := by
  ext z
  rw [mem_blockRegion (by omega) hs]
  refine and_congr_right fun _ => ?_
  simp only [mem_union, not_or]
  refine ⟨fun h j h1 h2 => ?_, fun h => ⟨⟨h s le_rfl (by omega), h (s + 1) (by omega) (by omega)⟩,
    h (s + 2) (by omega) (by omega)⟩⟩
  obtain rfl | rfl | rfl : j = s ∨ j = s + 1 ∨ j = s + 2 := by omega
  exacts [h.1.1, h.1.2, h.2]

omit [TopologicalSpace S] in
/-- A homeomorphism which moves only points inside the circle of a node keeps the nodes off it. -/
theorem keepsNodes_block (Ψ : ℂ → S) (ht : size t = k) {x₀ : ℕ × ℕ × ℕ} (hx₀ : x₀ ∈ pieces 0 t)
    {g : ℂ → ℂ} (hg : ∀ z ∉ ball (nodeCentre k x₀.1 (x₀.2.1 + x₀.2.2))
      (nodeRadius (x₀.2.1 + x₀.2.2)), g z = z) :
    KeepsNodes k Ψ (Ψ ∘ g) (blockRegion k x₀.1 (x₀.2.1 + x₀.2.2)) t t := by
  obtain ⟨h1, h2, -⟩ := mem_pieces hx₀
  have hin {x} (hx : x ∈ pieces 0 t) (h : x = x₀ ∨ IsBelow x x₀) :
      nodeRegion k x ⊆ blockRegion k x₀.1 (x₀.2.1 + x₀.2.2) := by
    obtain ⟨h3, h4, -⟩ := mem_pieces hx
    refine subset_inter (nodeRegion_subset_ball.trans ?_) (nodeRegion_subset_modelRegion ht hx)
    rcases h with rfl | h
    · rfl
    · exact ball_node_subset (by omega) h.1 (by have := h.2.1; omega)
  have hout {x} (hx : x ∈ pieces 0 t) (h : IsBelow x₀ x ∨ x.1 + x.2.1 + x.2.2 ≤ x₀.1 ∨
      x₀.1 + x₀.2.1 + x₀.2.2 ≤ x.1) : Disjoint (nodeClosure k x)
        (ball (nodeCentre k x₀.1 (x₀.2.1 + x₀.2.2)) (nodeRadius (x₀.2.1 + x₀.2.2))) := by
    obtain ⟨h3, h4, -⟩ := mem_pieces hx
    rcases h with h | h
    · refine disjoint_left.2 fun z hz hz' => hz.2 ?_
      exact (h.subset_child h1).imp (fun h => h.2 hz') fun h => h.2 hz'
    · exact (disjoint_closedBall_node_or (by omega) (by omega) (by omega)).mono
        nodeClosure_subset_closedBall ball_subset_closedBall
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases pieces_laminar hx hx₀ with h | h | h
    · exact .inl (hin hx (.inl h))
    · exact .inl (hin hx (.inr h))
    · exact .inr ⟨hx, fun z hz => congrArg Ψ (hg z (disjoint_left.1 (hout hx h) hz)).symm⟩
  · have hx' := List.mem_of_mem_tail hx
    obtain ⟨h3, h4, -⟩ := mem_pieces hx'
    by_cases hb : IsBelow x x₀
    · refine .inl (subset_inter (sphere_subset_closedBall.trans (closedBall_node_subset_ball
        (by omega) ?_ hb.1 ?_)) (nodeCircle_subset_modelRegion ht hx)) <;>
      · have := hb.2
        have := hb.1
        omega
    · refine .inr ⟨⟨x, hx, rfl, rfl⟩, fun z hz => congrArg Ψ (hg z fun hz' => ?_).symm⟩
      rcases pieces_laminar hx' hx₀ with rfl | h | h
      · exact (mem_ball.1 hz').ne hz
      · exact hb h
      · exact disjoint_left.1 (hout hx' h) (nodeCircle_subset_nodeClosure h3 h4 hz) hz'

/-- A homeomorphism of the model which moves only points inside a circle keeps the region there. -/
theorem image_blockRegion {s m : ℕ} {g : ℂ ≃ₜ ℂ} (hg : IsModelHomeo k g)
    (hgf : ∀ z ∉ ball (nodeCentre k s m) (nodeRadius m), g z = z) :
    g '' blockRegion k s m = blockRegion k s m := by
  have key (z : ℂ) : g z ∈ blockRegion k s m ↔ z ∈ blockRegion k s m := by
    refine and_congr ⟨fun h => by_contra fun hz => hz (hgf z hz ▸ h), fun h => by_contra fun hz => ?_⟩
      (hg.mem_modelRegion_iff z)
    rw [g.injective (hgf _ hz)] at hz
    exact hz h
  ext z
  obtain ⟨z, rfl⟩ := g.surjective z
  rw [g.injective.mem_set_image, key]

omit [FiniteDimensional ℝ E] in
/-- **Changes inside the circle of a node.** -/
theorem agreeOutside_block (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k) {s p q m : ℕ}
    (hx : (s, p, q) ∈ pieces 0 t) (hm : p + q = m) {g : ℂ ≃ₜ ℂ} (hg : IsModelHomeo k g)
    (hgf : ∀ z ∉ ball (nodeCentre k s m) (nodeRadius m), g z = z)
    (hU : ∀ {Ψ : ℂ → S} {M : Marking X}, IsParam X k Ψ → IsTreeMarking X Ψ t M →
      M.IsAdapted (Ψ '' blockRegion k s m))
    (hM : IsTreeMarking X Ψ t M) (hM' : IsTreeMarking X (Ψ ∘ g) t M') :
    Marking.AgreeOutside (Ψ '' blockRegion k s m) M M' := by
  subst hm
  have himg : (Ψ ∘ g) '' blockRegion k s (p + q) = Ψ '' blockRegion k s (p + q) := by
    rw [image_comp, image_blockRegion hg hgf]
  have h := keepsNodes_block Ψ ht hx hgf
  refine agreeOutside_of_keepsNodes hΨ (hΨ.comp_modelHomeo hg) hk ht ht hM hM' himg h
    ⟨fun x hx => (h.nodes x hx).imp_right fun h => ⟨h.1, h.2.symm⟩,
      fun x hx => (h.circles x hx).imp_right fun h => ⟨h.1, h.2.symm⟩⟩ (hU hΨ hM) ?_
  exact himg ▸ hU (hΨ.comp_modelHomeo hg) hM'

omit [FiniteDimensional ℝ E] in
/-- **Changes in the node of two neighbouring holes.** -/
theorem agreeOutside_pair (hΨ : IsParam X k Ψ) (hk : 2 ≤ k) (ht : size t = k) {i : ℕ}
    (hi : (i, 1, 1) ∈ pieces 0 t) {g : ℂ ≃ₜ ℂ} (hg : IsModelHomeo k g)
    (hgf : ∀ z ∉ ball (nodeCentre k i 2) (nodeRadius 2), g z = z) (hM : IsTreeMarking X Ψ t M)
    (hM' : IsTreeMarking X (Ψ ∘ g) t M') :
    Marking.AgreeOutside (Ψ '' nodeRegion k (i, 1, 1)) M M' := by
  have hik : i + 2 ≤ k := by
    have := (mem_pieces hi).2.2.2
    simp only at this
    omega
  rw [nodeRegion_eq_blockRegion hik]
  refine agreeOutside_block hΨ hk ht hi rfl hg hgf (fun {Ψ M} hΨ hM => ?_) hM hM'
  rw [← nodeRegion_eq_blockRegion hik]
  exact ⟨M.curves, Subset.rfl, hM.curves_eq ▸ hΨ.isCutComponent_node ht hk hi⟩

omit [FiniteDimensional ℝ E] in
/-- **Changes inside the circle around three holes.** -/
theorem IsFlip.agreeOutside_block {s : ℕ} (h : IsFlip k t t' s 1 1 1) (hΨ : IsParam X k Ψ) (hk : 2 ≤ k)
    {g : ℂ ≃ₜ ℂ} (hg : IsModelHomeo k g)
    (hgf : ∀ z ∉ ball (nodeCentre k s 3) (nodeRadius 3), g z = z) (hM : IsTreeMarking X Ψ t M)
    (hM' : IsTreeMarking X (Ψ ∘ g) t M') :
    Marking.AgreeOutside (Ψ '' fourRegion k s 1 1 1) M M' := by
  have hs : s + 3 ≤ k := by
    have := h.one_le.2.2.2
    omega
  rw [fourRegion_eq_blockRegion hs]
  refine AdditionalLemmas.Lego.agreeOutside_block hΨ hk h.size_eq h.upper rfl hg hgf
    (fun {Ψ M} hΨ hM => ?_) hM hM'
  rw [← fourRegion_eq_blockRegion hs]
  exact ⟨_, sdiff_subset, h.isCutComponent hΨ hk hM⟩

end AdditionalLemmas.Lego
