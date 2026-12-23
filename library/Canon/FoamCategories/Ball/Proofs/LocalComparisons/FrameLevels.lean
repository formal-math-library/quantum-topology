/-
The levels of a frame round part of a diagram put in place.
-/
import Canon.Lemmas.FloerLinks.SameLink.Levels

/-!
# Levels in a frame round part of a diagram

A diagram may leave a frame through the two level sides.  A homeomorphism that fixes the points
of the diagram off the inside of the frame is moved within the frame until it keeps given generic
levels and fixes their meetings with the diagram.

## Main definitions

* `FloerLinks.InnerMoves.IsFramed`: the frame round part of a diagram.

## Main results

* `FloerLinks.InnerMoves.IsFramed.exists_moves_lines`: the levels are put in place.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.InnerMoves

open SameLink

/-- The diagram meets the frame only at heights between its edges, the special points in it are
inside and the tilt separates the special points. -/
structure IsFramed (D : DrawnDiagram) (ε A M : ℝ) : Prop where
  /-- The height is positive. -/
  M_pos : 0 < M
  /-- The width is positive. -/
  A_pos : 0 < A
  /-- Points in the frame are between its edges. -/
  height : ∀ x ∈ diagramSupport D, x ∈ closedRegion (band ε (-A) A M) → x.2 ∈ Ioo (-M) M
  /-- Special points in the frame are inside. -/
  special : ∀ z ∈ specialPoints D, z ∈ closedRegion (band ε (-A) A M) →
    z ∈ openRegion (band ε (-A) A M)
  /-- The tilt separates the special points. -/
  injOn : InjOn (tilt ε) (specialPoints D)

variable {D : DrawnDiagram} {ε A M t : ℝ} {T : Finset ℝ}

/-- A move keeps a fixed point of the diagram that it does not reach. -/
theorem eq_self_of_moves {O : Set (ℝ × ℝ)} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hm : Moves D O h h')
    {x : ℝ × ℝ} (hx : x ∈ diagramSupport D) (hhx : h x = x) (hxO : x ∉ O) : h' x = x := by
  obtain ⟨l, -, -, hoff, he⟩ := hm
  rw [he hx, Function.comp_apply, hhx, ← List.take_length (l := l)]
  exact hoff _ x hxO

namespace IsFramed

variable (F : IsFramed D ε A M)
include F

/-- A crossing off the inside of the frame is off the frame, and so is its over branch near
it. -/
theorem eventually_notMem {h : ℝ × ℝ → ℝ × ℝ}
    (hout : ∀ x ∈ diagramSupport D, x ∉ openRegion (band ε (-A) A M) → h x = x)
    {c : Fin D.numCrossings}
    (hc : point D (D.overEdge c) (overParam D c) ∉ openRegion (band ε (-A) A M)) :
    ∀ᶠ r in 𝓝 (overParam D c),
      h (point D (D.overEdge c) r) ∉ openRegion (band ε (-A) A M) := by
  have hK : point D (D.overEdge c) (overParam D c) ∉ closedRegion (band ε (-A) A M) :=
    fun h' => hc (F.special _ (crossing_mem_specialPoints c) h')
  filter_upwards [lineMap_continuous.continuousAt.preimage_mem_nhds
    ((isClosed_closedRegion _).isOpen_compl.mem_nhds hK),
    (show CrossesAt D c _ _ from point_overParam c).eventually_mem] with r hr hrD h'
  have hr' : point D (D.overEdge c) r ∉ openRegion (band ε (-A) A M) :=
    fun h'' => hr (openRegion_subset_closedRegion h'')
  exact hr' (hout _ hrD hr' ▸ h')

/-- A level reaches the frame from below and from above at two straight edges of the grid, the
diagram staying away. -/
theorem docks_levelEnds (ht : t ∈ Ioo (-A) A) (htT : t ∉ T) :
    Docks (gridSet ε A M T ∪ diagramSupport D) (levelEnds ε t M).1 (levelEnds ε t M).2 (1, 0) ∧
      Docks (gridSet ε A M T ∪ diagramSupport D) (levelEnds ε t M).2 (levelEnds ε t M).1
        (1, 0) := by
  have hM := F.M_pos
  have hline : ∀ p q : ℝ × ℝ, tilt ε p = t → (p.2 = -M ∨ p.2 = M) →
      p.2 + q.2 = 0 → Docks (gridSet ε A M T ∪ diagramSupport D) p q (1, 0) := by
    intro p q hpt hp hq
    refine ⟨by simp only [det2, Prod.snd_sub]; rcases hp with h | h <;> linarith, ?_⟩
    have hpD : p ∉ diagramSupport D := fun h => by
      have h' := F.height p h (mem_closedRegion_band.2 ⟨hpt.symm ▸ Ioo_subset_Icc_self ht, by
        rcases hp with h | h <;> rw [h] <;> constructor <;> linarith⟩)
      rcases hp with hp | hp <;> rw [hp] at h' <;> exact absurd h' (by simp)
    have hclosed : IsClosed (diagramSupport D) :=
      (isSegmentUnion_diagramSupport D).isCompact.isClosed
    have hne : ∀ s ∈ insert (-A) (insert A T), s ≠ t := fun s hs e => by
      subst e
      rcases Finset.mem_insert.1 hs with h | h
      · exact ht.1.ne' h
      rcases Finset.mem_insert.1 h with h | h
      · exact ht.2.ne h
      · exact htT h
    have htilt : ContinuousAt (fun x => tilt ε x) p :=
      (tilt ε).continuous_of_finiteDimensional.continuousAt
    have hnear : ∀ᶠ x in 𝓝 p, ∀ s ∈ insert (-A) (insert A T), tilt ε x ≠ s := by
      refine (Finset.eventually_all _).2 fun s hs => ?_
      exact htilt.eventually_ne (hpt ▸ (hne s hs).symm)
    have hside : ∀ᶠ x in 𝓝 p, (p.2 = -M → x.2 < M) ∧ (p.2 = M → -M < x.2) ∧
        tilt ε x ∈ Ioo (-A) A :=
      ((eventually_imp_distrib_left.2 fun h =>
        continuous_snd.continuousAt.eventually_lt continuousAt_const (by linarith)).and
        ((eventually_imp_distrib_left.2 fun h =>
          continuousAt_const.eventually_lt continuous_snd.continuousAt (by linarith)).and
        (htilt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rwa [hpt])))))
    filter_upwards [hclosed.isOpen_compl.mem_nhds hpD, hnear, hside] with x hxD hxT
      ⟨hlo, hhi, hxA⟩
    obtain ⟨hlow, hhigh⟩ := mem_edge_levelEnds (M := M) F.A_pos (Ioo_subset_Icc_self hxA)
    refine ⟨fun hx => ?_, fun hx => Or.inl ?_⟩
    · rcases (hx.resolve_right hxD : x ∈ gridSet ε A M T) with (hx | hx) | hx
      · rw [segment_eq_image_lineMap] at hx
        obtain ⟨r, -, rfl⟩ := hx
        have hx2 : (lineMap (levelEnds ε (-A) M).1 (levelEnds ε A M).1 r : ℝ × ℝ).2 = -M := by
          simp [lineMap_apply_module', levelEnds]
        rcases hp with h | h
        · simp [det2, hx2, h]
        · exact absurd hx2 (hhi h).ne'
      · rw [segment_eq_image_lineMap] at hx
        obtain ⟨r, -, rfl⟩ := hx
        have hx2 : (lineMap (levelEnds ε (-A) M).2 (levelEnds ε A M).2 r : ℝ × ℝ).2 = M := by
          simp [lineMap_apply_module', levelEnds]
        rcases hp with h | h
        · exact absurd hx2 (hlo h).ne
        · simp [det2, hx2, h]
      · obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 hx
        exact absurd ((mem_segment_levelEnds hM).1 hx).1 (hxT s hs)
    · simp only [det2, Prod.snd_sub, one_mul, zero_mul, sub_zero] at hx
      rcases hp with h | h
      · exact Or.inl (Or.inl (hlow (by linarith)))
      · exact Or.inl (Or.inr (hhigh (by linarith)))
  constructor <;> refine hline _ _ ?_ ?_ ?_ <;> simp [levelEnds]

/-- One more level is put in place. -/
theorem exists_moves_insert (hT : ∀ s ∈ T, s ∈ Ioo (-A) A ∧ ∀ z ∈ specialPoints D, tilt ε z ≠ s)
    (ht : t ∈ Ioo (-A) A) (htz : ∀ z ∈ specialPoints D, tilt ε z ≠ t) (htT : t ∉ T)
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hh : IsGridMap D ε A M T h)
    (hout : ∀ x ∈ diagramSupport D, x ∉ openRegion (band ε (-A) A M) → h x = x) :
    ∃ h', Moves D (openRegion (band ε (-A) A M)) h h' ∧
      IsGridMap D ε A M (insert t T) h' := by
  classical
  have hM := F.M_pos
  have hA := F.A_pos
  set L := insert (-A) (insert A T) with hL
  obtain ⟨a, ha, hamax⟩ := (L.filter (· < t)).exists_max_image id
    ⟨-A, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, ht.1⟩⟩
  obtain ⟨b, hb, hbmin⟩ := (L.filter (t < ·)).exists_min_image id
    ⟨A, Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ht.2⟩⟩
  obtain ⟨haL, hat⟩ := Finset.mem_filter.1 ha
  obtain ⟨hbL, htb⟩ := Finset.mem_filter.1 hb
  have hrange : ∀ s ∈ L, -A ≤ s ∧ s ≤ A := fun s hs => by
    rcases Finset.mem_insert.1 hs with rfl | hs
    · constructor <;> linarith
    rcases Finset.mem_insert.1 hs with rfl | hs
    · constructor <;> linarith
    · exact ⟨(hT s hs).1.1.le, (hT s hs).1.2.le⟩
  have hgap : ∀ s ∈ T, s ∉ Ioo a b := fun s hs hab' => by
    rcases lt_trichotomy s t with h' | rfl | h'
    · exact absurd (hamax s (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem hs), h'⟩)) hab'.1.not_ge
    · exact htT hs
    · exact absurd (hbmin s (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem hs), h'⟩)) hab'.2.not_ge
  have ha' := (hrange a haL).1
  have hb' := (hrange b hbL).2
  have hsub : openRegion (band ε a b M) ⊆ openRegion (band ε (-A) A M) := fun x hx =>
    mem_openRegion_band.2 ⟨Ioo_subset_Ioo ha' hb' (mem_openRegion_band.1 hx).1,
      (mem_openRegion_band.1 hx).2⟩
  obtain ⟨hne, hp, hpo, hq, hqo, hopen⟩ := isChord_levelEnds (ε := ε) hM hat htb
  obtain ⟨S₀, hS, hSw⟩ := exists_finset_level F.injOn htz
  set S := S₀.filter fun x => x ∈ closedRegion (band ε (-A) A M) with hSdef
  obtain ⟨hd₁, hd₂⟩ := F.docks_levelEnds ht htT
  have hend : ∀ (i : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ), (i = Prod.fst ∨ i = Prod.snd) →
      i (levelEnds ε t M) ∈ gridSet ε A M T ∧ h (i (levelEnds ε t M)) = i (levelEnds ε t M) := by
    intro i hi
    constructor
    · have htA : tilt ε (i (levelEnds ε t M)) ∈ Icc (-A) A := by
        rcases hi with rfl | rfl <;> simp [levelEnds, ht.1.le, ht.2.le]
      obtain ⟨hlow, hhigh⟩ := mem_edge_levelEnds (M := M) hA htA
      rcases hi with rfl | rfl
      exacts [Or.inl (Or.inl (hlow rfl)), Or.inl (Or.inr (hhigh rfl))]
    · rcases hi with rfl | rfl <;>
        refine hh.fixed _ (mem_closedRegion_band.2 ?_) fun h' =>
          absurd (mem_openRegion_band.1 h').2 (by simp [levelEnds]) <;>
        simp [levelEnds, ht.1.le, ht.2.le, hM.le]
  have hmarks : openSegment ℝ (levelEnds ε t M).1 (levelEnds ε t M).2 ∩ diagramSupport D =
      ↑S := by
    ext x
    rw [hSdef, Finset.coe_filter, mem_ofPred_eq, ← Finset.mem_coe, ← hS, mem_ofPred_eq]
    constructor
    · exact fun ⟨hx, hxD⟩ =>
        ⟨⟨hxD, ((mem_segment_levelEnds hM).1 (openSegment_subset_segment ℝ _ _ hx)).1⟩,
          mem_closedRegion_band.2 ⟨((mem_segment_levelEnds hM).1
            (openSegment_subset_segment ℝ _ _ hx)).1.symm ▸ Ioo_subset_Icc_self ht,
            ((mem_segment_levelEnds hM).1 (openSegment_subset_segment ℝ _ _ hx)).2⟩⟩
    · rintro ⟨⟨hxD, hxt⟩, hxK⟩
      have hx2 := F.height x hxD hxK
      refine ⟨mem_openSegment_of_ne_left_right (fun e => ?_) (fun e => ?_)
        ((mem_segment_levelEnds hM).2 ⟨hxt, Ioo_subset_Icc_self hx2⟩), hxD⟩
      · rw [← e] at hx2; simp [levelEnds] at hx2
      · rw [← e] at hx2; simp [levelEnds] at hx2
  obtain ⟨h', hm, heq, hfar, hlevel, hfix⟩ := exists_cut (D := D) (W := gridSet ε A M T)
    (isCompact_band ε a b M) hne hp hpo hq hqo hopen (hend _ (Or.inl rfl)).2
    (hend _ (Or.inr rfl)).2 hh.far (isSegmentUnion_gridSet ε A M T)
    (by rw [hh.image_gridSet hM hA]; exact isSegmentUnion_gridSet ε A M T) hh.adapted.1
    (disjoint_left.2 fun x hx hxg =>
      notMem_band_of_mem_gridSet hM hgap ha' hb' hxg (hopen hx))
    (Or.inl (hend _ (Or.inl rfl)).1) (Or.inl (hend _ (Or.inr rfl)).1) hd₁ hd₂ S hmarks
    (fun m hm => by
      obtain ⟨w, hw, hev⟩ := hSw m (Finset.mem_filter.1 hm).1
      refine ⟨w, fun h0 => hw ?_, hev⟩
      simp only [det2, levelEnds, Prod.fst_sub, Prod.snd_sub] at h0
      rw [tilt_apply]
      have h0' : (w.1 + ε * w.2) * (2 * M) = 0 := by linear_combination h0
      exact (mul_eq_zero.1 h0').resolve_right (by linarith))
    (fun h₁ he hf => (hh.of_moves hM hA hgap ha' hb' (empty_subset _)
      (Moves.of_eqOn (O := ∅) fun x hx => he (Or.inr hx)) hf fun x hx _ => he hx).mapsTo_band hM hA
        haL hbL ha' hb')
    hh.adapted.2
    (fun c s s' hx h' => by
      obtain ⟨rfl, -⟩ := eq_params_of_crossesAt hx
      exact htz _ (crossing_mem_specialPoints c) ((mem_segment_levelEnds hM).1 h').1)
    fun c s s' hx => by
      obtain ⟨rfl, -⟩ := eq_params_of_crossesAt hx
      set z := point D (D.overEdge c) (overParam D c) with hz
      by_cases hzF : z ∈ openRegion (band ε (-A) A M)
      swap
      · exact Or.inl ((F.eventually_notMem hout hzF).mono fun r hr h' => hr (hsub h'))
      by_cases hin : z ∈ openRegion (band ε a b M)
      · exact Or.inr (hh.mapsTo_band hM hA haL hbL ha' hb' hin)
      refine Or.inl ?_
      obtain ⟨hzA, hz2⟩ := mem_openRegion_band.1 hzF
      have hoff : ∀ s ∈ L, tilt ε z ≠ s := fun s hs => by
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact hzA.1.ne'
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact hzA.2.ne
        · exact (hT s hs).2 z (crossing_mem_specialPoints c)
      have hopenU : IsOpen {x : ℝ × ℝ | tilt ε x ∉ Icc a b} :=
        (isClosed_Icc.preimage (tilt ε).continuous_of_finiteDimensional).isOpen_compl
      have hzU : tilt ε z ∉ Icc a b := fun h' => hin (mem_openRegion_band.2
        ⟨⟨h'.1.lt_of_ne (hoff a haL).symm, h'.2.lt_of_ne (hoff b hbL)⟩, hz2⟩)
      filter_upwards [(lineMap_continuous.continuousAt).preimage_mem_nhds
        (hopenU.mem_nhds hzU)] with r hr h'
      exact hr (Ioo_subset_Icc_self
        (mem_openRegion_band.1 (hh.mem_band_of_apply_mem hM hA haL hbL ha' hb' h')).1)
  have hh' := hh.of_moves hM hA hgap ha' hb' subset_rfl hm hfar heq
  refine ⟨h', hm.mono hsub, hh'.adapted, hh'.far, hh'.fixed, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    exacts [hlevel, hh'.level s hs]
  · intro s hs x hx hxs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · by_cases hxK : x ∈ closedRegion (band ε (-A) A M)
      · exact hfix x (Finset.mem_filter.2 ⟨Finset.mem_coe.1 (hS ▸ ⟨hx, hxs⟩), hxK⟩)
      · have hxo : x ∉ openRegion (band ε (-A) A M) :=
          fun h'' => hxK (openRegion_subset_closedRegion h'')
        exact eq_self_of_moves hm hx (hout x hx hxo) fun h'' => hxo (hsub h'')
    · exact hh'.mark s hs x hx hxs

/-- Levels of the frame are moved onto themselves, their meetings with the diagram put in
place. -/
theorem exists_moves_lines (T : Finset ℝ)
    (hT : ∀ t ∈ T, t ∈ Ioo (-A) A ∧ ∀ z ∈ specialPoints D, tilt ε z ≠ t)
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (had : IsAdapted D h)
    (hfar : ∀ᶠ x in cocompact (ℝ × ℝ), h x = x)
    (hfix : ∀ x ∈ closedRegion (band ε (-A) A M), x ∉ openRegion (band ε (-A) A M) → h x = x)
    (hout : ∀ x ∈ diagramSupport D, x ∉ openRegion (band ε (-A) A M) → h x = x) :
    ∃ h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), Moves D (openRegion (band ε (-A) A M)) h h' ∧
      IsGridMap D ε A M T h' := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨h, Moves.of_eqOn fun x _ => rfl, had, hfar, hfix, by simp, by simp⟩
  | insert t T htT ih =>
    obtain ⟨ht, htz⟩ := hT t (Finset.mem_insert_self t T)
    have hT' := fun s hs => hT s (Finset.mem_insert_of_mem hs)
    obtain ⟨h₁, hm₁, hh₁⟩ := ih hT'
    obtain ⟨h₂, hm₂, hh₂⟩ := F.exists_moves_insert hT' ht htz htT hh₁
      fun x hx hxo => eq_self_of_moves hm₁ hx (hout x hx hxo) hxo
    exact ⟨h₂, hm₁.trans hm₂, hh₂⟩

end IsFramed

end FloerLinks.InnerMoves
