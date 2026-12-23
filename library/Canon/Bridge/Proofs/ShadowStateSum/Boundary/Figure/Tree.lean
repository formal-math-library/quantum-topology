import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.Bands

/-!
# A connected figure holds a disc with all its nodes

Starting from one node, a band leaving the nodes so far and the node at its far end are added,
each meeting the disc so far in one arc.  At the end all nodes and some of the bands form a disc,
which the other bands meet exactly in their ends.

## Main results

* `Canon.ShadowRow.RibbonFigure.exists_tree`: the disc.
-/

open Set Metric Topology
open Jordan

noncomputable section

namespace Canon.ShadowRow

namespace RibbonFigure

variable {N B : Type*} (F : RibbonFigure ℂ N B)

/-- The union of the nodes in `S` and the bands in `P`. -/
def partSupport (S : Set N) (P : Set B) : Set ℂ :=
  (⋃ n ∈ S, F.node n '' closedBall 0 1) ∪ ⋃ e ∈ P, F.band e '' bandDomain

theorem isPlaneDisc_node (n : N) : IsPlaneDisc (F.node n '' closedBall 0 1) :=
  ⟨F.node n, F.continuousOn_node n, F.injOn_node n, rfl⟩

theorem end_mem_node (e : B) (b : Bool) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    F.band e (endTime b, a) ∈ F.node (F.ends e b) '' closedBall 0 1 :=
  image_mono sphere_subset_closedBall (F.band_end e b a ha)

/-- A band meets a set of nodes and other bands only in its ends at these nodes. -/
theorem band_mem_partSupport {S : Set N} {P : Set B} {e : B} (he : e ∉ P) {x : ℝ × ℝ}
    (hx : x ∈ bandDomain) (h : F.band e x ∈ F.partSupport S P) :
    ∃ b, x.1 = endTime b ∧ F.ends e b ∈ S := by
  rcases h with h | h
  · simp only [mem_iUnion] at h
    obtain ⟨n, hn, h⟩ := h
    obtain ⟨b, hb, rfl⟩ := F.band_node e n x hx h
    exact ⟨b, hb, hn⟩
  · simp only [mem_iUnion] at h
    obtain ⟨f, hf, h⟩ := h
    exact absurd h (disjoint_left.1 (F.disjoint_band fun hef => he (by rw [hef]; exact hf)) ⟨x,
        hx, rfl⟩)

/-- The inner points of a band next to an end segment. -/
theorem mem_closure_inner {e : B} (b : Bool) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) {T : Set ℂ}
    (hT : ∀ s ∈ Ioo (0 : ℝ) 1, F.band e (s, a) ∈ T) :
    F.band e (endTime b, a) ∈ closure T := by
  have hc : ContinuousOn (fun s => F.band e (s, a)) (Icc 0 1) :=
    (F.continuousOn_band e).comp (Continuous.prodMk_left a).continuousOn fun _ hs => ⟨hs, ha⟩
  have hmem : endTime b ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact endTime_mem b
  refine closure_mono (image_subset_iff.2 hT) ?_
  exact ((hc _ (endTime_mem b)).mono Ioo_subset_Icc_self).mem_closure_image hmem

/-- The end segment of a band is an arc. -/
theorem isArc_end (e : B) (b : Bool) :
    IsArc ((fun a => F.band e (endTime b, a)) '' Icc (-1) 1) (F.band e (endTime b, -1))
      (F.band e (endTime b, 1)) :=
  IsArc.of_Icc (by norm_num) ((F.continuousOn_band e).comp
    (Continuous.prodMk_right (endTime b)).continuousOn fun _ ha => ⟨endTime_mem b, ha⟩)
    fun _ ha _ ha' h => congrArg Prod.snd
      (F.injOn_band e ⟨endTime_mem b, ha⟩ ⟨endTime_mem b, ha'⟩ h)

/-- One band leaving the disc so far and the node at its far end are added. -/
theorem isPlaneDisc_grow {S : Set N} {P : Set B} (hP : ∀ f ∈ P, ∀ b, F.ends f b ∈ S)
    (hD : IsPlaneDisc (F.partSupport S P)) {e : B} {b : Bool} (hb : F.ends e b ∈ S)
    (hb' : F.ends e (!b) ∉ S) :
    IsPlaneDisc (F.partSupport (insert (F.ends e (!b)) S) (insert e P)) := by
  set m := F.ends e (!b)
  have heP : e ∉ P := fun h => hb' (hP e h (!b))
  set D := F.partSupport S P
  set A := F.band e '' bandDomain
  set seg : Bool → Set ℂ := fun b => (fun a => F.band e (endTime b, a)) '' Icc (-1) 1
  obtain ⟨hA, hAf⟩ := isPlaneDisc_band (F.continuousOn_band e) (F.injOn_band e)
  have hedge : ∀ c, seg c ⊆ frontier A := by
    rintro c _ ⟨a, ha, rfl⟩
    refine hAf.symm.subset ⟨_, ⟨⟨endTime_mem c, ha⟩, ?_⟩, rfl⟩
    cases c
    exacts [.inl rfl, .inr (.inl rfl)]
  have hmem : ∀ {x}, x ∈ bandDomain → F.band e x ∈ D → x.1 = endTime b := fun hx h => by
    obtain ⟨c, hc, hcS⟩ := F.band_mem_partSupport heP hx h
    rwa [show c = b by
      by_contra hne
      rw [Bool.eq_not.2 hne] at hcS
      exact hb' hcS] at hc
  have hDA : D ∩ A = seg b := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hz, ⟨x, hx, rfl⟩⟩
      exact ⟨x.2, hx.2, by simp only; rw [← hmem hx hz]⟩
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨.inl ?_, _, ⟨endTime_mem b, ha⟩, rfl⟩
      exact mem_iUnion₂.2 ⟨_, hb, F.end_mem_node e b ha⟩
  have hout : ∀ {s a : ℝ}, s ∈ Ioo (0 : ℝ) 1 → a ∈ Icc (-1 : ℝ) 1 → F.band e (s, a) ∉ D := by
    intro s a hs ha h
    have h' : s = endTime b := hmem (x := (s, a)) ⟨Ioo_subset_Icc_self hs, ha⟩ h
    subst h'
    cases b <;> simp [endTime] at hs
  have hD1 : seg b ⊆ frontier D := by
    rintro _ ⟨a, ha, rfl⟩
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure (.inl (mem_iUnion₂.2 ⟨_, hb, F.end_mem_node e b ha⟩)),
      F.mem_closure_inner b ha fun s hs => hout hs ha⟩
  have h1 : IsPlaneDisc (D ∪ A) := hD.union hA (by rw [hDA]; exact F.isArc_end e b)
      (hDA.le.trans hD1)
    (hDA.le.trans (hedge b))
  -- the node at the far end
  have hnode : ∀ z ∈ closedBall (0 : ℂ) 1, F.node m z ∈ D ∪ A → F.node m z ∈ seg (!b) := by
    intro z hz h
    rcases h with (h | h) | ⟨x, hx, h⟩
    · simp only [mem_iUnion] at h
      obtain ⟨n, hn, h⟩ := h
      exact absurd h (disjoint_left.1
        (F.disjoint_node fun hmn => hb' (show m ∈ S by rw [hmn]; exact hn))
        ⟨z, hz, rfl⟩)
    · simp only [mem_iUnion] at h
      obtain ⟨f, hf, x, hx, h⟩ := h
      obtain ⟨c, -, hc⟩ := F.band_node f m x hx ⟨z, hz, h.symm⟩
      exact absurd (hc ▸ hP f hf c) hb'
    · obtain ⟨c, hc, hcm⟩ := F.band_node e m x hx ⟨z, hz, h.symm⟩
      have hcb : c = !b := by
        by_contra hne
        have hcb : c = b := by simpa using Bool.eq_not.2 hne
        exact hb' (show m ∈ S from hcm ▸ hcb ▸ hb)
      exact ⟨x.2, hx.2, by simp only [← hcb, ← hc]; exact h⟩
  have hin : seg (!b) ⊆ (D ∪ A) ∩ F.node m '' closedBall 0 1 := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨.inr ⟨_, ⟨endTime_mem _, ha⟩, rfl⟩, F.end_mem_node e (!b) ha⟩
  have hDm : (D ∪ A) ∩ F.node m '' closedBall 0 1 = seg (!b) :=
    Subset.antisymm (by rintro _ ⟨h, z, hz, rfl⟩; exact hnode z hz h) hin
  have hm1 : seg (!b) ⊆ F.node m '' sphere 0 1 := by
    rintro _ ⟨a, ha, rfl⟩
    exact F.band_end e (!b) a ha
  have hmf : frontier (F.node m '' closedBall 0 1) = F.node m '' sphere 0 1 :=
    (frontier_image_closedBall (F.continuousOn_node m) (F.injOn_node m)).1
  have hball : ∀ w ∈ ball (0 : ℂ) 1, F.node m w ∉ D ∪ A := fun w hw h => by
    obtain ⟨w', hw', e'⟩ := hm1 (hnode w (ball_subset_closedBall hw) h)
    rw [← F.injOn_node m (sphere_subset_closedBall hw') (ball_subset_closedBall hw) e'] at hw
    rw [mem_sphere_zero_iff_norm] at hw'
    rw [mem_ball_zero_iff] at hw
    linarith
  have h2 : IsPlaneDisc ((D ∪ A) ∪ F.node m '' closedBall 0 1) := by
    refine h1.union (F.isPlaneDisc_node m)
      (by rw [hDm]; exact F.isArc_end e (!b)) (hDm.le.trans ?_)
      (hDm.le.trans (hm1.trans hmf.symm.subset))
    intro q hq
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure (hin hq).1, ?_⟩
    obtain ⟨z, hz, rfl⟩ := hm1 hq
    refine closure_mono (s := F.node m '' ball 0 1) (t := (D ∪ A)ᶜ)
      (image_subset_iff.2 fun w hw => hball w hw) ?_
    refine ((F.continuousOn_node m z (sphere_subset_closedBall hz)).mono
      ball_subset_closedBall).mem_closure_image ?_
    rw [closure_ball 0 one_ne_zero]
    exact sphere_subset_closedBall hz
  convert h2 using 1
  simp only [partSupport, biUnion_insert, D, A]
  ac_rfl

/-- **A connected figure holds a disc with all its nodes.** -/
theorem exists_tree [Finite N] (hF : F.Connected) (n₀ : N) :
    ∃ P : Set B, IsPlaneDisc (F.partSupport univ P) := by
  suffices ∀ k : ℕ, ∀ (S : Set N) (P : Set B), n₀ ∈ S → (∀ f ∈ P, ∀ b, F.ends f b ∈ S) →
      IsPlaneDisc (F.partSupport S P) → Sᶜ.ncard ≤ k →
      ∃ P, IsPlaneDisc (F.partSupport univ P) by
    refine this _ {n₀} ∅ rfl (by simp) ?_ le_rfl
    rw [show F.partSupport {n₀} ∅ = F.node n₀ '' closedBall 0 1 by simp [partSupport]]
    exact F.isPlaneDisc_node n₀
  intro k
  induction k with
  | zero =>
    intro S P _ _ hD hk
    obtain rfl : S = univ := compl_empty_iff.1 ((ncard_eq_zero).1 (Nat.le_zero.1 hk))
    exact ⟨P, hD⟩
  | succ k ih =>
    intro S P hn hP hD hk
    rcases eq_or_ne S univ with rfl | hS
    · exact ⟨P, hD⟩
    obtain ⟨e, b, hb, hb'⟩ := hF S ⟨n₀, hn⟩ hS
    refine ih (insert (F.ends e (!b)) S) (insert e P) (mem_insert_of_mem _ hn)
      (fun f hf c => ?_) (F.isPlaneDisc_grow hP hD hb hb') (Nat.le_of_lt_succ ?_)
    · rcases hf with rfl | hf
      · cases c <;> cases b <;> simp_all
      · exact mem_insert_of_mem _ (hP f hf c)
    · exact (ncard_lt_ncard (compl_lt_compl_iff_lt.2 (ssubset_insert hb'))).trans_le hk

end RibbonFigure

end Canon.ShadowRow

end
