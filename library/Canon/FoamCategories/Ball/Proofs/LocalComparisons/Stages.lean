/-
The stages of a motion inside a disc as moves there.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.Move
import Canon.Lemmas.FloerLinks.InnerMoves.Follow
import Canon.Lemmas.FloerLinks.SameLink.Followed
import Canon.Lemmas.FloerLinks.SameLink.TrackCuts

/-!
# Stages inside a disc

A motion that rests outside a compact set inside a disc, and keeps the over segments straight, is
tracked stage by stage on fine cuts of a diagram that fits the disc: the repaired images move
inside the disc alone, so they are joined by a chain of moves there.

## Main results

* `FloerLinks.InnerMoves.exists_innerChain_stages`: the chain to the last stage.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink

/-- Where a map with germs rests on a segment, the repaired segment rests. -/
theorem movedPoint_of_fixed {D : DrawnDiagram} {S : Fin D.numEdges → Finset ℝ}
    {F : ℝ × ℝ → ℝ × ℝ} {r R ρ η : ℝ} {v p q : Fin D.numCrossings → ℝ × ℝ}
    (hF : RepairData D S F r R ρ η v p q) {e : Fin D.numEdges}
    (hfix : ∀ a ∈ Icc (0 : ℝ) 1, F (point D e a) = point D e a) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) : movedPoint D F p q η e a = point D e a := by
  by_cases hex : ∃ c, D.underEdge c = e ∧ |a - underParam D c| ≤ η
  · obtain ⟨c, rfl, hc⟩ := hex
    have hρ := hF.ρ_pos
    have hρr := hF.radii.ρ_le
    obtain ⟨k₁, k₂⟩ := hF.cuts.under_marks c
    have hu := hfix _ (Ioo_subset_Icc_self (underParam_mem c))
    have hX : crossPt D c = point D (D.underEdge c) (underParam D c) := point_overParam c
    -- both halves go along the segment
    have hp : p c = D.head (D.underEdge c) - D.tail (D.underEdge c) := by
      have h := hF.germs.under_pos c (underParam D c + ρ) (by linarith) (by linarith)
      rw [hX, hu, hfix _ (hF.cuts.subset _ _ k₂), add_sub_cancel_left, point_eq, point_eq,
        add_smul, ← add_assoc, add_right_inj] at h
      exact (smul_right_injective _ hρ.ne' h).symm
    have hq : q c = D.head (D.underEdge c) - D.tail (D.underEdge c) := by
      have h := hF.germs.under_neg c (underParam D c - ρ) (by linarith) (by linarith)
      rw [hX, hu, hfix _ (hF.cuts.subset _ _ k₁), sub_sub_cancel_left, point_eq, point_eq,
        sub_eq_add_neg, add_smul, ← add_assoc, add_right_inj] at h
      exact (smul_right_injective _ (neg_ne_zero.2 hρ.ne') h).symm
    rw [movedPoint_inner hc, mid, hp, hq, hX, hu, point_eq, point_eq]
    module
  · rw [movedPoint_outer fun c hc => not_le.1 fun h => hex ⟨c, hc.symm, h⟩, hfix a ha]

/-- The repaired image moves inside the disc when the map rests outside, keeps the inside and
takes the crossings there further than the distance of the repair from the rim. -/
theorem movesInside_movedPoint {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} (H : IsInner D U m)
    {S : Fin D.numEdges → Finset ℝ} {F : ℝ × ℝ → ℝ × ℝ} {r R ρ η : ℝ}
    {v p q : Fin D.numCrossings → ℝ × ℝ} (hF : RepairData D S F r R ρ η v p q)
    (hout : ∀ x ∉ interior U, F x = x) (hin : ∀ x ∈ interior U, F x ∈ interior U)
    (hnear : ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) → ∀ w : ℝ × ℝ, ‖w‖ < R →
      F (crossPt D c) + w ∈ interior U) :
    MovesInside D U hF.cuts.toIsCuts
      (fun i => movedPoint D F p q η (parent i) (start i)) := by
  have hS := hF.cuts.toIsCuts
  have hI : ∀ i : Fin (cutPieces D S).card, start i ∈ Icc (0 : ℝ) 1 ∧ stop i ∈ Icc (0 : ℝ) 1 :=
    fun i => ⟨hS.subset _ _ (hS.piece_spec i).1, hS.subset _ _ (hS.piece_spec i).2.2.2.1⟩
  have hstill : ∀ i : Fin (cutPieces D S).card, ¬InDisc D U (parent i) → ∀ a ∈ Icc (0 : ℝ) 1,
      movedPoint D F p q η (parent i) a = point D (parent i) a := fun i hi a ha =>
    movedPoint_of_fixed hF (fun b hb =>
      hout _ (H.notMem_interior hi (mem_segment_iff.2 ⟨b, hb, rfl⟩))) ha
  refine ⟨hF.isPosition, fun i => ?_, fun i hi => ⟨hstill i hi _ (hI i).1, ?_⟩⟩
  · by_cases hi : InDisc D U (parent i)
    · rcases hF.start_cases i with ⟨e, -⟩ | ⟨c, hc, hη, e⟩ <;> rw [e]
      · by_cases hx : point D (parent i) (start i) ∈ interior U
        · exact .inl (hin _ hx)
        · exact .inr (hout _ hx)
      · have h := (hF.norm_lt c (a := 0) (b := start i - underParam D c) (x := 0)
          (by simp [hF.ρ_pos.le]) (hη.trans_le hF.radii.η_lt.le) (by simp [hF.ρ_pos.le])).1
        rw [zero_smul, zero_add] at h
        exact .inl (hnear c ((H.inDisc_crossing c).2.1 (hc ▸ hi)) _
          (h.trans (half_lt_self hF.germs.R_pos)))
    · exact .inr (hstill i hi _ (hI i).1)
  · show movedPoint D F p q η (parent ((cutDiagram D S hS).succEdge i))
      (start ((cutDiagram D S hS).succEdge i)) = _
    rw [succEdge_cutDiagram, hF.movedPoint_nextPiece i]
    exact hstill i hi _ (hI i).2

/-- **The stages.**  A motion inside the disc that keeps the over segments straight is tracked by a
chain of moves inside it, from the diagram cut in the disc to its repaired last image, and by one
back. -/
theorem exists_innerChain_stages {E : DrawnDiagram} {U K : Set (ℝ × ℝ)} {m : ℕ} (H : IsInner E U m)
    (hK : IsCompact K) (hKU : K ⊆ interior U) {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ d ∈ l, IsPush d)
    (hoff : ∀ j, ∀ x ∉ K, motion (l.take j) x = x)
    (hstr : ∀ j c s s', CrossesAt E c s s' → IsStraightAt (motion (l.take j))
      (E.tail (E.overEdge c)) (E.head (E.overEdge c)) s)
    (M : Fin E.numEdges → Finset ℝ)
    (hMo : ∀ c, overParam E c ∉ M (E.overEdge c))
    (hMu : ∀ c, underParam E c ∉ M (E.underEdge c)) :
    ∃ (ρ η r R : ℝ) (S : Fin E.numEdges → Finset ℝ) (v p q : Fin E.numCrossings → ℝ × ℝ)
      (hF : RepairData E S (motion l) r R ρ η v p q),
      (∀ c, ρ < overParam E c ∧ overParam E c + ρ < 1 ∧
        ρ < underParam E c ∧ underParam E c + ρ < 1) ∧
      (∀ e, ∀ y ∈ M e, y ∈ Icc (0 : ℝ) 1 → y ∈ S e ∧
        (∀ c, e = E.overEdge c → ρ < |y - overParam E c|) ∧
        ∀ c, e = E.underEdge c → ρ < |y - underParam E c|) ∧
      ∃ hT : MovesInside E U hF.cuts.toIsCuts
          (fun i => movedPoint E (motion l) p q η (parent i) (start i)),
      ∃ kn : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
        IsFollowedBy (cutDiagram E S hF.cuts.toIsCuts) (cutDiagram E S hF.cuts.toIsCuts).tail
          (fun i => movedPoint E (motion l) p q η (parent i) (start i)) (Homeomorph.refl _) kn ∧
        InnerChain U m (cutDiagram E _ (isCuts_innerCuts (U := U) hF.cuts.toIsCuts))
          (reposition (cutDiagram E _ (isCuts_innerCuts (U := U) hF.cuts.toIsCuts))
            (coarse U hF.cuts.toIsCuts
              (fun i => movedPoint E (motion l) p q η (parent i) (start i)))
            (hT.isPosition_coarse H)) kn.symm ∧
        InnerChain U m (reposition (cutDiagram E _ (isCuts_innerCuts (U := U) hF.cuts.toIsCuts))
            (coarse U hF.cuts.toIsCuts
              (fun i => movedPoint E (motion l) p q η (parent i) (start i)))
            (hT.isPosition_coarse H))
          (cutDiagram E _ (isCuts_innerCuts (U := U) hF.cuts.toIsCuts)) kn := by
  -- room round what is moved and round the crossings inside
  obtain ⟨P, hP⟩ : ∃ P, P = K ∪ crossPt E '' {c | m ≤ (c : ℕ)} := ⟨_, rfl⟩
  have hPU : P ⊆ interior U := by
    rw [hP]
    rintro x (hx | ⟨c, hc, rfl⟩)
    exacts [hKU hx, H.point_mem_interior ((H.inDisc_crossing c).1.2 hc) (overParam_mem c)]
  obtain ⟨δ, hδ, hthick⟩ :=
    (hP ▸ hK.union ((Set.toFinite _).image _).isCompact : IsCompact P).exists_thickening_subset_open
      isOpen_interior hPU
  have hKK : ∀ j, ∀ x ∈ K, motion (l.take j) x ∈ K := fun j x hx => by
    by_contra h
    exact h ((injective_motion (isPush_of_mem_take hl j) (hoff j _ h)).symm ▸ hx)
  have hPP : ∀ j, ∀ x ∈ P, motion (l.take j) x ∈ P := fun j x hx => by
    by_cases hxK : x ∈ K
    · exact hP ▸ .inl (hKK j x hxK)
    · rwa [hoff j x hxK]
  have hkeep : ∀ j, ∀ x ∈ interior U, motion (l.take j) x ∈ interior U := fun j x hx => by
    by_cases hxK : x ∈ K
    · exact hKU (hKK j x hxK)
    · rwa [hoff j x hxK]
  have hcross : ∀ c : Fin E.numCrossings, m ≤ (c : ℕ) → crossPt E c ∈ P := fun c hc =>
    hP ▸ Or.inr ⟨c, hc, rfl⟩
  have hconv : Convex ℝ (interior U) := H.strictConvex.convex.interior
  obtain ⟨ρ, η, r, R, S, v, p, q, hRδ, hρ, hMS, hdata, hinit⟩ :=
    exists_repairData E hl hstr M hMo hMu hδ
  have hF : RepairData E S (motion l) r R ρ η (v l.length) (p l.length) (q l.length) := by
    have h := hdata l.length le_rfl 0 (left_mem_Icc.2 zero_le_one)
    have e : stageMap l l.length 0 = motion l := by
      funext x
      rw [stageMap, List.take_length]
      simp
    simpa only [e, sub_zero, one_smul, zero_smul, add_zero] using h
  have hS := hF.cuts.toIsCuts
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Fin (cutPieces E S).card → ℝ × ℝ, ∀ j, T j = fun i =>
      movedPoint E (motion (l.take j)) (p j) (q j) η (parent i) (start i) := ⟨_, fun _ => rfl⟩
  -- all times between two stages move inside
  have hpath : ∀ j ≤ l.length, ∀ t ∈ Icc (0 : ℝ) 1,
      MovesInside E U hS (fun i => (1 - t) • T j i + t • T (j + 1) i) := by
    intro j hj t ht
    have h := movesInside_movedPoint H (hdata j hj t ht)
      (fun x hx => by
        have hxK : x ∉ K := fun h => hx (hKU h)
        rw [stageMap, hoff j x hxK, hoff (j + 1) x hxK]
        module)
      (fun x hx => hconv (hkeep j x hx) (hkeep (j + 1) x hx) (by linarith [ht.2]) ht.1
        (sub_add_cancel 1 t))
      (fun c hc w hw => by
        have hmem : ∀ i, motion (l.take i) (crossPt E c) + w ∈ interior U := fun i =>
          hthick (Metric.mem_thickening_iff.2 ⟨_, hPP i _ (hcross c hc),
            by rw [dist_eq_norm, add_sub_cancel_left]; exact hw.trans_le hRδ⟩)
        have := hconv (hmem j) (hmem (j + 1)) (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1
          (sub_add_cancel 1 t)
        convert this using 1
        rw [stageMap]
        module)
    simp only [hT, ← movedPoint_stageMap]
    exact h
  suffices key : ∀ j ≤ l.length, ∀ V, V = T j → ∃ (hV : MovesInside E U hS V)
      (k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      IsFollowedBy (cutDiagram E S hS) (cutDiagram E S hS).tail V (Homeomorph.refl _) k ∧
      InnerChain U m (cutDiagram E _ (isCuts_innerCuts (U := U) hS))
        (reposition (cutDiagram E _ (isCuts_innerCuts (U := U) hS)) (coarse U hS V)
          (hV.isPosition_coarse H)) k.symm ∧
      InnerChain U m (reposition (cutDiagram E _ (isCuts_innerCuts (U := U) hS)) (coarse U hS V)
          (hV.isPosition_coarse H)) (cutDiagram E _ (isCuts_innerCuts (U := U) hS)) k by
    obtain ⟨hV, kn, hf, hch⟩ := key l.length le_rfl
      (fun i => movedPoint E (motion l) (p l.length) (q l.length) η (parent i) (start i))
      (by simp only [hT, List.take_length])
    exact ⟨ρ, η, r, R, S, _, _, _, hF, hρ, hMS, hV, kn, hf, hch⟩
  intro j
  induction j with
  | zero =>
    intro _ V hV
    obtain rfl : V = (cutDiagram E S hS).tail := (hV.trans (hT 0)).trans <| funext fun i => by
      show movedPoint E (motion (l.take 0)) (p 0) (q 0) η (parent i) (start i) =
        point E (parent i) (start i)
      rw [List.take_zero, show motion ([] : List (ℝ × ℝ → ℝ × ℝ)) = fun x => x from
        funext motion_nil]
      exact movedPoint_id (fun c => (hinit c).2) η _ _
    exact ⟨movesInside_tail, Homeomorph.refl _, IsFollowedBy.refl _ _ _,
      (reposition_coarse_tail _).symm ▸ InnerChain.refl _,
      (reposition_coarse_tail _).symm ▸ InnerChain.refl _⟩
  | succ j ih =>
    intro hj V hV
    set Tp : ℝ → Fin (cutPieces E S).card → ℝ × ℝ := fun t i =>
      (1 - t) • T j i + t • T (j + 1) i with hTp
    have hM : ∀ t ∈ Icc (0 : ℝ) 1, MovesInside E U hS (Tp t) := hpath j (by omega)
    have hcont : Continuous Tp := by fun_prop
    obtain ⟨hV₁, k₁, hf₁, hch₁, hback₁⟩ := ih (by omega) (Tp 0) (funext fun i => by simp [hTp])
    obtain ⟨k₂, hf₂⟩ := exists_isFollowedBy_of_path (D := cutDiagram E S hS) hcont.continuousOn
      (fun t ht => (hM t ht).position) k₁
    obtain rfl : V = Tp 1 := hV.trans (funext fun i => by simp [hTp])
    obtain ⟨hch₂, hback₂⟩ := innerChain_of_path H (hM 0 (left_mem_Icc.2 zero_le_one))
      (hM 1 (right_mem_Icc.2 zero_le_one)) Tp hcont.continuousOn hM rfl rfl hf₂
    have e : (k₂.symm ∘ k₁) ∘ k₁.symm = k₂.symm := funext fun x => by simp
    have e' : (k₁ : ℝ × ℝ → ℝ × ℝ) ∘ (k₁.symm ∘ k₂) = k₂ := funext fun x => by simp
    exact ⟨hM 1 (right_mem_Icc.2 zero_le_one), k₂, hf₁.trans hf₂,
      e ▸ InnerChain.trans hch₁ hch₂, e' ▸ InnerChain.trans hback₂ hback₁⟩

end FloerLinks.InnerMoves
