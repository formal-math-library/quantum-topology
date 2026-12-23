/-
Attaching circles of one side of the cover branched along bridge data.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Complements
import Canon.Lemmas.BranchedCover.Connected
import Canon.Lemmas.Manifold3.AttachingCircles

/-!
# Attaching circles from arcs and loops

On either side of the equator let the link be bridges over `g + 1` arcs, `r` one of them, and let
some of the others carry discs of the plane, any two disjoint or nested, each arc inside a disc
or outside it, and the disc of an arc inside every other disc which contains the arc.  Then the
preimages of the other arcs and one lift of the boundary of each disc are attaching circles of
that side.  The discs are those over arcs and loops; the complement is connected since the part
next to a disc inside it has a free end of an arc, over which the two sheets join, and so the
lift not chosen of each boundary joins it to the part outside.

## Main results

* `BranchedCover.BridgeModel.BridgeData.isAttachingCircles_of_laminar`.
-/

open Set Metric Manifold Manifold3 Topology

noncomputable section

namespace BranchedCover.BridgeModel

theorem range_inter_range_eq_equator {ε ε' : ℤˣ} (hne : ε ≠ ε') :
    range (ClosedBall.hemisphere (n := 3) ε) ∩ range (ClosedBall.hemisphere ε') = equator := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact inter_comm _ _
  · exact absurd rfl hne

namespace BridgeData

variable {g : ℕ} (D : BridgeData (g + 1)) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

omit [T2Space Y] in
/-- A disc transferred to a circle in the image of its boundary still meets the other piece only
in its boundary. -/
theorem exists_disc_of_circle {H H' : Set Y} {F : closedBall (0 : ℂ) 1 → Y} (hF : IsEmbedding F)
    (hFH : range F ⊆ H) (hFH' : ∀ z, F z ∈ H' ↔ ‖(z : ℂ)‖ = 1) {b : Circle → Y}
    (hb : IsEmbedding b) (hsub : range b ⊆ F '' {z | ‖(z : ℂ)‖ = 1}) :
    ∃ F' : closedBall (0 : ℂ) 1 → Y, IsEmbedding F' ∧ range F' ⊆ H ∧
      (∀ z, F' z ∈ H' ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F' z = b u := by
  obtain ⟨F', hF', hr, hrim, hb'⟩ := exists_disc_of_range_subset hF hb hsub
  refine ⟨F', hF', hr ▸ hFH, fun z => ⟨fun hz => ?_, fun hz => ?_⟩, hb'⟩
  · obtain ⟨w, hw⟩ := hr.le (mem_range_self z)
    obtain ⟨z', hz', e⟩ := hrim.ge ⟨w, (hFH' w).1 (hw ▸ hz), rfl⟩
    exact hF'.injective (e.trans hw) ▸ hz'
  · obtain ⟨w, hw, e⟩ := hrim.le ⟨z, hz, rfl⟩
    exact e ▸ (hFH' w).2 hw

/-- **Attaching circles of a side.** -/
theorem isAttachingCircles_of_laminar (hπ : IsDoubleBranchedCover π D.carrier) {ε ε' : ℤˣ}
    (hne : ε ≠ ε') {A : Fin (g + 1) → Set ℂ} {u : Fin (g + 1) → Bool → ℂ}
    (hA : ∀ i, Jordan.IsArc (A i) (u i false) (u i true))
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hP : D.points = range fun e : Fin (g + 1) × Bool => dir (u e.1 e.2))
    (hcar : ∀ x, ClosedBall.hemisphere ε x ∈ D.carrier ↔ x.val ∈ D.bridges A)
    {r : Fin (g + 1)} {J : Set (Fin (g + 1))} (hrJ : r ∉ J)
    {Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ} (hΔ : ∀ j ∈ J, IsEmbedding (Δ j))
    (hin : ∀ j ∈ J, A j ⊆ Δ j '' {z | ‖(z : ℂ)‖ < 1})
    (hside : ∀ j ∈ J, ∀ i, Disjoint (A i) (range (Δ j)) ∨ A i ⊆ Δ j '' {z | ‖(z : ℂ)‖ < 1})
    (hroot : ∀ j ∈ J, Disjoint (A r) (range (Δ j)))
    (hnest : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → Disjoint (range (Δ j)) (range (Δ j')) ∨
      range (Δ j) ⊆ Δ j' '' {z | ‖(z : ℂ)‖ < 1} ∨ range (Δ j') ⊆ Δ j '' {z | ‖(z : ℂ)‖ < 1})
    (hown : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → A j ⊆ Δ j' '' {z | ‖(z : ℂ)‖ < 1} →
      range (Δ j) ⊆ Δ j' '' {z | ‖(z : ℂ)‖ < 1})
    {γ : Fin g → Circle → Y} (s : Fin g ≃ {i : Fin (g + 1) // i ≠ r})
    (hγ : ∀ a, IsEmbedding (γ a))
    (harc : ∀ a, (s a).1 ∉ J → range (γ a) = π ⁻¹' (equatorPoint '' A (s a).1))
    (hloop : ∀ a, (s a).1 ∈ J →
      range (γ a) ⊆ π ⁻¹' (equatorPoint '' (Δ (s a).1 '' {z | ‖(z : ℂ)‖ = 1}))) :
    IsAttachingCircles (π ⁻¹' range (ClosedBall.hemisphere ε))
      (π ⁻¹' range (ClosedBall.hemisphere ε')) γ := by
  classical
  set O : Fin (g + 1) → Set ℂ := fun j => Δ j '' {z | ‖(z : ℂ)‖ < 1}
  set rim : Fin (g + 1) → Set ℂ := fun j => Δ j '' {z | ‖(z : ℂ)‖ = 1}
  have hOr : ∀ j, O j ⊆ range (Δ j) := fun j => image_subset_range _ _
  have hrimr : ∀ j, rim j ⊆ range (Δ j) := fun j => image_subset_range _ _
  have hsplit : ∀ j, range (Δ j) ⊆ O j ∪ rim j := by
    rintro j _ ⟨z, rfl⟩
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
    exacts [Or.inl ⟨z, h, rfl⟩, Or.inr ⟨z, h, rfl⟩]
  have hdisj : ∀ j ∈ J, ∀ v ∈ O j, v ∉ rim j := by
    rintro j hj _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    obtain rfl := (hΔ j hj).injective e
    exact (hz : ‖(z' : ℂ)‖ < 1).ne hz'
  have hnsub : ∀ j ∈ J, ¬ range (Δ j) ⊆ O j := fun j hj h =>
    hdisj j hj _ (h (mem_range_self ⟨1, by simp⟩)) ⟨⟨1, by simp⟩, by simp, rfl⟩
  -- the laminar family
  set M : Fin (g + 1) → Set ℂ := fun i => if i ∈ J then range (Δ i) else A i
  have hMJ : ∀ i ∈ J, M i = range (Δ i) := fun i hi => if_pos hi
  have hMA : ∀ i ∉ J, M i = A i := fun i hi => if_neg hi
  have hMc : ∀ i, IsCompact (M i) := fun i => by
    by_cases hi : i ∈ J
    · have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      exact hMJ i hi ▸ isCompact_range (hΔ i hi).continuous
    · exact hMA i hi ▸ (hA i).isCompact
  have hMlog : ∀ i, Jordan.IsLogTrivial (M i) := fun i => by
    by_cases hi : i ∈ J
    · let f : ℂ → ℂ := fun w => if h : w ∈ closedBall (0 : ℂ) 1 then Δ i ⟨w, h⟩ else 0
      have hf : ∀ z : closedBall (0 : ℂ) 1, f z = Δ i z := fun z => dif_pos z.2
      have himg : range (Δ i) = f '' closedBall 0 1 := by
        ext v
        exact ⟨fun ⟨z, e⟩ => ⟨z, z.2, (hf z).trans e⟩,
          fun ⟨w, hw, e⟩ => ⟨⟨w, hw⟩, (hf ⟨w, hw⟩).symm.trans e⟩⟩
      rw [hMJ i hi, himg]
      refine Jordan.isLogTrivial_image (isCompact_closedBall _ _) (convex_closedBall _ _)
        (continuousOn_iff_continuous_domRestrict.2 ((hΔ i hi).continuous.congr fun z => (hf z).symm))
        fun v hv w hw e => ?_
      rw [show f v = _ from hf ⟨v, hv⟩, show f w = _ from hf ⟨w, hw⟩] at e
      exact congrArg Subtype.val ((hΔ i hi).injective e)
    · exact hMA i hi ▸ (hA i).isLogTrivial
  have hlam : ∀ i i', i ≠ i' → Disjoint (M i) (M i') ∨ (i' ∈ J ∧ M i ⊆ O i') ∨
      (i ∈ J ∧ M i' ⊆ O i) := fun i i' h => by
    by_cases hi : i ∈ J <;> by_cases hi' : i' ∈ J
    · rw [hMJ i hi, hMJ i' hi']
      exact (hnest i hi i' hi' h).imp_right (Or.imp (fun e => ⟨hi', e⟩) fun e => ⟨hi, e⟩)
    · rw [hMJ i hi, hMA i' hi']
      exact (hside i hi i').imp (fun h => Disjoint.symm h) fun e => Or.inr ⟨hi, e⟩
    · rw [hMA i hi, hMJ i' hi']
      exact (hside i' hi' i).imp_right fun e => Or.inl ⟨hi', e⟩
    · rw [hMA i hi, hMA i' hi']
      exact Or.inl (hd h)
  set anc : Fin (g + 1) → Finset (Fin (g + 1)) := fun i =>
    Finset.univ.filter fun q => q ≠ i ∧ q ∈ J ∧ M i ⊆ O q
  have hanc : ∀ {i q}, i ∈ J → M i ⊆ O q → q ∈ J → q ≠ i := fun hi h hq e => by
    subst e
    exact hnsub _ hi (hMJ _ hi ▸ h)
  have hanc_lt : ∀ {i p}, p ∈ J → p ∈ anc i → (anc p).card < (anc i).card := fun {i p} hp h => by
    obtain ⟨-, -, hsub⟩ := (Finset.mem_filter.1 h).2
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun q hq => ?_, fun e => ?_⟩)
    · obtain ⟨hqp, hqJ, hpq⟩ := (Finset.mem_filter.1 hq).2
      have hiq : M i ⊆ O q :=
        hsub.trans ((hOr p).trans (hMJ p hp ▸ hpq))
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun eq => ?_, hqJ, hiq⟩
      subst eq
      exact hnsub q hqJ (hMJ q hqJ ▸ hiq)
    · exact (Finset.mem_filter.1 (e.symm ▸ h : p ∈ anc p)).2.1 rfl
  -- the parts: inside a disc, and outside all
  set U : Fin (g + 1) → Set ℂ := fun j =>
    O j \ ⋃ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ i ≠ r ∧ M i ⊆ O j), M i
  set W : Set ℂ := ⋃ i ∈ Finset.univ.filter (fun i => i ≠ r), M i
  have hWlam : ∀ S : Finset (Fin (g + 1)), Jordan.IsLogTrivial (⋃ i ∈ S, M i) := fun S =>
    isLogTrivial_laminar S (fun i _ => hMlog i) (fun i _ => hMc i) fun i _ i' _ => by
      by_cases e : i = i'
      · exact e ▸ Or.inr (Or.inl subset_rfl)
      rcases hlam i i' e with h | ⟨h1, h⟩ | ⟨h1, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl (h.trans ((hOr i').trans (hMJ i' h1).ge)))
      · exact Or.inr (Or.inr (h.trans ((hOr i).trans (hMJ i h1).ge)))
  have hMu : ∀ i, u i false ∈ A i := fun i => (hA i).left_mem
  have hk : 0 < g + 1 := g.succ_pos
  have hbranch : ∀ i, equatorPoint (u i false) ∈ D.carrier := fun i =>
    (D.equatorPoint_mem_carrier_iff hk _).2 (hP ▸ ⟨(i, false), rfl⟩)
  have hUmem : ∀ j ∈ J, u j false ∈ U j := fun j hj => by
    refine ⟨hin j hj (hMu j), fun h => ?_⟩
    obtain ⟨i, hi, hu⟩ := mem_iUnion₂.1 h
    obtain ⟨hij, -, hsub⟩ := (Finset.mem_filter.1 hi).2
    by_cases hiJ : i ∈ J
    · rw [hMJ i hiJ] at hu hsub
      rcases hside i hiJ j with h' | h'
      · exact disjoint_left.1 h' (hMu j) hu
      · exact hnsub j hj ((hown j hj i hiJ hij.symm h').trans ((hOr i).trans hsub))
    · rw [hMA i hiJ] at hu
      exact disjoint_left.1 (hd hij) hu (hMu j)
  have hWmem : equatorPoint (u r false) ∈ equator \ equatorPoint '' W := by
    refine ⟨equatorPoint_mem_equator _, fun ⟨v, hv, e⟩ => ?_⟩
    obtain rfl := equatorPoint_injective e
    obtain ⟨i, hi, hu⟩ := mem_iUnion₂.1 hv
    by_cases hiJ : i ∈ J
    · exact disjoint_left.1 (hroot i hiJ) (hMu r) (hMJ i hiJ ▸ hu)
    · exact disjoint_left.1 (hd (Finset.mem_filter.1 hi).2) (hMA i hiJ ▸ hu) (hMu r)
  have hUconn : ∀ j ∈ J, IsPreconnected (π ⁻¹' (equatorPoint '' U j)) := fun j hj =>
    isPreconnected_preimage_of_mem hπ ((isPreconnected_image_ball_diff (hΔ j hj) (hWlam _)
      (Finset.finite_toSet _ |>.isCompact_biUnion fun i _ => hMc i)
      (iUnion₂_subset fun i hi => (Finset.mem_filter.1 hi).2.2.2)).image _
      continuous_equatorPoint.continuousOn) (mem_image_of_mem _ (hUmem j hj)) (hbranch j)
  have hW0 : IsPreconnected (π ⁻¹' (equator \ equatorPoint '' W)) :=
    isPreconnected_preimage_of_mem hπ (isPreconnected_equator_diff (hWlam _)
      (Finset.finite_toSet _ |>.isCompact_biUnion fun i _ => hMc i)) hWmem (hbranch r)
  -- the circles
  have hrim_mem : ∀ {a : Fin g} {y}, y ∈ range (γ a) → (s a).1 ∈ J →
      ∃ v ∈ rim (s a).1, equatorPoint v = π y := fun {a y} hy hJ => hloop a hJ hy
  have hγeq : ∀ a, range (γ a) ⊆ π ⁻¹' equator := fun a y hy => by
    by_cases hJ : (s a).1 ∈ J
    · obtain ⟨v, -, e⟩ := hrim_mem hy hJ
      exact (e ▸ equatorPoint_mem_equator v : π y ∈ equator)
    · obtain ⟨v, -, e⟩ := (harc a hJ).le hy
      exact (e ▸ equatorPoint_mem_equator v : π y ∈ equator)
  have hover : ∀ a, ∀ y ∈ range (γ a),
      ∃ v, equatorPoint v = π y ∧ v ∈ M (s a).1 ∧ ((s a).1 ∈ J → v ∈ rim (s a).1) := fun a y hy => by
    by_cases hJ : (s a).1 ∈ J
    · obtain ⟨v, hv, e⟩ := hrim_mem hy hJ
      exact ⟨v, e, hMJ _ hJ ▸ hrimr _ hv, fun _ => hv⟩
    · obtain ⟨v, hv, e⟩ := (harc a hJ).le hy
      exact ⟨v, e, (hMA _ hJ).symm ▸ hv, fun h => absurd h hJ⟩
  have hγd : Pairwise fun a b => Disjoint (range (γ a)) (range (γ b)) := fun a b hab => by
    refine disjoint_left.2 ?_
    intro y ha hb
    obtain ⟨v, e, hva, hra⟩ := hover a y ha
    obtain ⟨w, e', hwb, hrb⟩ := hover b y hb
    obtain rfl := equatorPoint_injective (e.trans e'.symm)
    have hne' : (s a).1 ≠ (s b).1 := fun h => hab (s.injective (Subtype.ext h))
    rcases hlam _ _ hne' with h | ⟨h1, h⟩ | ⟨h1, h⟩
    · exact disjoint_left.1 h hva hwb
    · exact hdisj _ h1 v (h hva) (hrb h1)
    · exact hdisj _ h1 v (h hwb) (hra h1)
  -- the lifts of the boundaries
  have hdiscs : ∀ a, (s a).1 ∈ J → ∃ F₀ F₁ : closedBall (0 : ℂ) 1 → Y, IsEmbedding F₀ ∧
      range F₀ ⊆ π ⁻¹' range (ClosedBall.hemisphere ε) ∧
      (∀ z, F₀ z ∈ π ⁻¹' range (ClosedBall.hemisphere ε') ↔ ‖(z : ℂ)‖ = 1) ∧
      range (γ a) ⊆ F₀ '' {z | ‖(z : ℂ)‖ = 1} ∧
      Disjoint (range F₀) (range F₁) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → π (F₁ z) = equatorPoint (Δ (s a).1 z) := by
    intro a hJ
    obtain ⟨F, hFe, hFH, hFH', hF01, hFp, hFall⟩ := D.exists_discs_of_loop hπ hne
      (fun i => (hA i).isCompact) hcar (hΔ _ hJ) (hside _ hJ)
    have hc : IsPreconnected (range (γ a)) := isPreconnected_range (hγ a).continuous
    have hsub : range (γ a) ⊆ F 0 '' {z | ‖(z : ℂ)‖ = 1} ∪ F 1 '' {z | ‖(z : ℂ)‖ = 1} :=
      fun y hy => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hFall (hloop a hJ hy))
        fin_cases j
        exacts [Or.inl hj, Or.inr hj]
    have hclosed : ∀ j, IsClosed (F j '' {z | ‖(z : ℂ)‖ = 1}) := fun j => by
      have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      exact ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image
        (hFe j).continuous).isClosed
    have hd01 : Disjoint (F 0 '' {z | ‖(z : ℂ)‖ = 1}) (F 1 '' {z | ‖(z : ℂ)‖ = 1}) :=
      hF01.mono (image_subset_range _ _) (image_subset_range _ _)
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (isCompact_range
      (hγ a).continuous).isClosed).1 hc _ _
      (hclosed 0) (hclosed 1) hsub hd01 with h | h
    · exact ⟨F 0, F 1, hFe 0, hFH 0, hFH' 0, h, hF01, hFp 1⟩
    · exact ⟨F 1, F 0, hFe 1, hFH 1, hFH' 1, h, hF01.symm, hFp 0⟩
  refine ⟨hγ, fun a => ?_, hγd, fun a => ?_, ?_⟩
  · rw [← preimage_inter, range_inter_range_eq_equator hne]
    exact hγeq a
  · by_cases hJ : (s a).1 ∈ J
    · obtain ⟨F, -, hFe, hFH, hFH', hsub, -, -⟩ := hdiscs a hJ
      exact exists_disc_of_circle hFe hFH hFH' (hγ a) hsub
    · obtain ⟨F, hFe, hFH, hFH', hrimF⟩ := D.exists_disc_of_arc hπ hne hA hd hP hcar (s a).1
      exact exists_disc_of_circle hFe hFH hFH' (hγ a) ((harc a hJ).le.trans hrimF.ge)
  rw [← preimage_inter, range_inter_range_eq_equator hne]
  set P : Set Y := π ⁻¹' equator \ ⋃ a, range (γ a)
  -- which points are off the circles
  have hPof : ∀ y, π y ∈ equator → (∀ a v, equatorPoint v = π y → v ∈ M (s a).1 →
      ((s a).1 ∈ J → v ∈ rim (s a).1) → False) → y ∈ P := fun y hy h => by
    refine ⟨hy, fun hmem => ?_⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hmem
    obtain ⟨v, e, h1, h2⟩ := hover a y ha
    exact h a v e h1 h2
  have hW0P : π ⁻¹' (equator \ equatorPoint '' W) ⊆ P := fun y hy =>
    hPof y hy.1 fun a v e hv _ => hy.2 ⟨v, mem_iUnion₂.2 ⟨(s a).1,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (s a).2⟩, hv⟩, e⟩
  have hUP : ∀ j ∈ J, π ⁻¹' (equatorPoint '' U j) ⊆ P := fun j hj y ⟨w, hw, e⟩ => by
    refine hPof y (e ▸ equatorPoint_mem_equator w) fun a v ev hv hr => ?_
    obtain rfl := equatorPoint_injective (ev.trans e.symm)
    by_cases hij : (s a).1 = j
    · exact hdisj j hj v hw.1 (hij ▸ hr (hij ▸ hj))
    rcases hlam _ _ hij with h | ⟨-, h⟩ | ⟨h1, h⟩
    · exact disjoint_left.1 h hv (hMJ j hj ▸ hOr j hw.1)
    · exact hw.2 (mem_iUnion₂.2 ⟨(s a).1, Finset.mem_filter.2
        ⟨Finset.mem_univ _, hij, (s a).2, h⟩, hv⟩)
    · exact hdisj _ h1 v (h (hMJ j hj ▸ hOr j hw.1)) (hr h1)
  obtain ⟨y₀, hy₀⟩ : (π ⁻¹' (equator \ equatorPoint '' W)).Nonempty := by
    obtain ⟨y, hy⟩ := surjective_of_isDoubleBranchedCover hπ (equatorPoint (u r false))
    exact ⟨y, show π y ∈ equator \ equatorPoint '' W from hy.symm ▸ hWmem⟩
  set C := connectedComponentIn P y₀
  have hjoin : ∀ {S : Set Y}, IsPreconnected S → S ⊆ P → ∀ {y}, y ∈ S → y ∈ C → S ⊆ C :=
    fun {S} hS hSP {y} hy hyC => (hS.subset_connectedComponentIn hy hSP).trans
      (connectedComponentIn_eq hyC).ge
  have hWC : π ⁻¹' (equator \ equatorPoint '' W) ⊆ C := hW0.subset_connectedComponentIn hy₀ hW0P
  have hopen : IsOpenMap π := fun V hV => isOpen_iff_mem_nhds.2 fun x ⟨y, hy, e⟩ =>
    e ▸ image_mem_nhds hπ hV hy
  -- a point of a part's closure joins it
  have hattach : ∀ {R : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)},
      IsPreconnected (π ⁻¹' R) → π ⁻¹' R ⊆ P → ∀ {y}, y ∈ P → π y ∈ closure R →
      ∀ {y'}, y' ∈ insert y (π ⁻¹' R) → y' ∈ C → insert y (π ⁻¹' R) ⊆ C :=
    fun {R} hR hRP {y} hyP hy {y'} hy' hy'C =>
      hjoin (hR.subset_closure (subset_insert _ _) (insert_subset
          (hopen.preimage_closure_subset_closure_preimage hy) subset_closure))
        (insert_subset hyP hRP) hy' hy'C
  have hinner : ∀ j ∈ J, ∀ v ∈ rim j, equatorPoint v ∈ closure (equatorPoint '' U j) :=
    fun j hj v hv => by
      refine image_closure_subset_closure_image continuous_equatorPoint (mem_image_of_mem _ ?_)
      have hK : IsClosed (⋃ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ i ≠ r ∧ M i ⊆ O j), M i) :=
        (Finset.finite_toSet _).isClosed_biUnion fun i _ => (hMc i).isClosed
      have hvK : v ∈ (⋃ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ i ≠ r ∧ M i ⊆ O j), M i)ᶜ :=
        fun h => by
          obtain ⟨i, hi, hvi⟩ := mem_iUnion₂.1 h
          exact hdisj j hj v ((Finset.mem_filter.1 hi).2.2.2 hvi) hv
      have := hK.isOpen_compl.inter_closure ⟨hvK,
        range_subset_closure_image_ball (hΔ j hj).continuous (hrimr j hv)⟩
      rwa [inter_comm, ← Set.sdiff_eq] at this
  -- every disc is joined to the outside
  have hall : ∀ n, ∀ j ∈ J, (anc j).card = n → π ⁻¹' (equatorPoint '' U j) ⊆ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro j hj hn
    have hjr : j ≠ r := fun e => hrJ (e ▸ hj)
    set one : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
    have h1 : ‖(one : ℂ)‖ = 1 := by simp [one]
    set v := Δ j one
    have hv : v ∈ rim j := ⟨one, h1, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, (s a).1 = j := ⟨s.symm ⟨j, hjr⟩, by simp⟩
    obtain ⟨F₀, F₁, -, -, -, hsub, h01, hF₁⟩ := hdiscs a (ha.symm ▸ hj)
    set y := F₁ one
    have hy : π y = equatorPoint v := by
      rw [hF₁ one h1, ha]
    have hyP : y ∈ P := by
      refine ⟨show π y ∈ equator from hy ▸ equatorPoint_mem_equator v, fun hmem => ?_⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 hmem
      by_cases hba : b = a
      · subst hba
        exact disjoint_left.1 h01 (image_subset_range _ _ (hsub hb)) (mem_range_self _)
      · obtain ⟨w, e, hw, hrw⟩ := hover b y hb
        obtain rfl := equatorPoint_injective (e.trans hy)
        have hbj : (s b).1 ≠ j := fun h => hba (s.injective (Subtype.ext (h.trans ha.symm)))
        rcases hlam _ _ hbj with h | ⟨-, h⟩ | ⟨h2, h⟩
        · exact disjoint_left.1 h hw (hMJ j hj ▸ hrimr j hv)
        · exact hdisj j hj v (h hw) hv
        · exact hdisj _ h2 v (h (hMJ j hj ▸ hrimr j hv)) (hrw h2)
    -- the boundary point is in few other members
    have hmem : ∀ i, i ≠ j → v ∈ M i → i ∈ anc j := fun i hij hvi => by
      rcases hlam i j hij with h | ⟨-, h⟩ | ⟨hiJ, h⟩
      · exact absurd (hMJ j hj ▸ hrimr j hv) (disjoint_left.1 h hvi)
      · exact absurd hv (hdisj j hj v (h hvi))
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hij, hiJ, h⟩
    -- the part outside next to the disc
    obtain ⟨R, hRC, hvR⟩ : ∃ R, π ⁻¹' R ⊆ C ∧ IsPreconnected (π ⁻¹' R) ∧
        equatorPoint v ∈ closure R := by
      have hout : ∀ {V : Set ℂ}, IsOpen V → v ∈ V → v ∈ closure (V ∩ (range (Δ j))ᶜ) :=
        fun hV hvV => hV.inter_closure ⟨hvV, by
          obtain ⟨z, hz, e⟩ := hv
          exact e ▸ mem_closure_compl_range (hΔ j hj) hz⟩
      rcases (anc j).eq_empty_or_nonempty with h0 | hne'
      · refine ⟨_, hWC, hW0, ?_⟩
        set V : Set ℂ := (⋃ i ∈ Finset.univ.filter (fun i => i ≠ r ∧ i ≠ j), M i)ᶜ
        have hV : IsOpen V :=
          ((Finset.finite_toSet _).isClosed_biUnion fun i _ => (hMc i).isClosed).isOpen_compl
        have hvV : v ∈ V := fun h => by
          obtain ⟨i, hi, hvi⟩ := mem_iUnion₂.1 h
          exact Finset.notMem_empty i (h0 ▸ hmem i (Finset.mem_filter.1 hi).2.2 hvi)
        refine closure_mono ?_ (image_closure_subset_closure_image continuous_equatorPoint
          (mem_image_of_mem _ (hout hV hvV)))
        rintro _ ⟨w, ⟨hwV, hwj⟩, rfl⟩
        refine ⟨equatorPoint_mem_equator w, fun ⟨w', hw', e⟩ => ?_⟩
        obtain rfl := equatorPoint_injective e
        obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hw'
        by_cases hij : i = j
        · exact hwj (hMJ j hj ▸ hij ▸ hwi)
        · exact hwV (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2
            ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2, hij⟩, hwi⟩)
      · obtain ⟨p, hp, hmax⟩ := (anc j).exists_max_image (fun q => (anc q).card) hne'
        obtain ⟨hpj, hpJ, hjp⟩ := (Finset.mem_filter.1 hp).2
        refine ⟨_, ih _ (hn ▸ hanc_lt hpJ hp) p hpJ rfl, hUconn p hpJ, ?_⟩
        set V : Set ℂ := O p \
          ⋃ i ∈ Finset.univ.filter (fun i => i ≠ p ∧ i ≠ r ∧ i ≠ j ∧ M i ⊆ O p), M i
        have hV : IsOpen V := (isOpen_image_ball (hΔ p hpJ)).sdiff
          ((Finset.finite_toSet _).isClosed_biUnion fun i _ => (hMc i).isClosed)
        have hvV : v ∈ V := ⟨hjp (hMJ j hj ▸ hrimr j hv), fun h => by
          obtain ⟨i, hi, hvi⟩ := mem_iUnion₂.1 h
          obtain ⟨hip, -, hij, hiO⟩ := (Finset.mem_filter.1 hi).2
          have hia := hmem i hij hvi
          have hiJ := (Finset.mem_filter.1 hia).2.2.1
          have : p ∈ anc i := Finset.mem_filter.2 ⟨Finset.mem_univ _, hip.symm, hpJ, hiO⟩
          exact (hmax i hia).not_gt (hanc_lt hpJ this)⟩
        refine closure_mono ?_ (image_closure_subset_closure_image continuous_equatorPoint
          (mem_image_of_mem _ (hout hV hvV)))
        rintro _ ⟨w, ⟨⟨hwO, hwV⟩, hwj⟩, rfl⟩
        refine mem_image_of_mem _ ⟨hwO, fun h => ?_⟩
        obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 h
        obtain ⟨hip, hir, hiO⟩ := (Finset.mem_filter.1 hi).2
        by_cases hij : i = j
        · exact hwj (hMJ j hj ▸ hij ▸ hwi)
        · exact hwV (mem_iUnion₂.2
            ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hip, hir, hij, hiO⟩, hwi⟩)
    obtain ⟨hRpre, hvR⟩ := hvR
    have hRP : π ⁻¹' R ⊆ P := hRC.trans (connectedComponentIn_subset P y₀)
    have hyC : y ∈ C := by
      obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨_, hvR⟩
      obtain ⟨y', hy'⟩ := surjective_of_isDoubleBranchedCover hπ x
      have hy'R : y' ∈ π ⁻¹' R := show π y' ∈ R from hy'.symm ▸ hx
      exact hattach hRpre hRP hyP (hy ▸ hvR) (mem_insert_of_mem _ hy'R) (hRC hy'R)
        (mem_insert _ _)
    exact (subset_insert y _).trans (hattach (hUconn j hj) (hUP j hj) hyP
      (hy ▸ hinner j hj v hv) (mem_insert _ _) hyC)
  -- every point is joined
  have hcover : P ⊆ C := by
    intro y hy
    by_cases hyW : π y ∈ equatorPoint '' W
    swap
    · exact hWC ⟨hy.1, hyW⟩
    obtain ⟨v, hv, e⟩ := hyW
    obtain ⟨i₀, hi₀, hvi₀⟩ := mem_iUnion₂.1 hv
    have hmemJ : ∀ i, i ≠ r → v ∈ M i → i ∈ J := fun i hir hvi => by
      by_contra hiJ
      refine hy.2 (mem_iUnion.2 ⟨s.symm ⟨i, hir⟩, ?_⟩)
      rw [harc _ (by simpa using hiJ)]
      exact ⟨v, by simpa [hMA i hiJ] using hvi, e⟩
    obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun i => i ≠ r ∧ v ∈ M i).exists_max_image
      (fun q => (anc q).card) ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi₀).2, hvi₀⟩⟩
    obtain ⟨hir, hvi⟩ := (Finset.mem_filter.1 hi).2
    have hiJ := hmemJ i hir hvi
    rcases hsplit i (hMJ i hiJ ▸ hvi) with hO | hrim'
    · refine hall _ i hiJ rfl ⟨v, ⟨hO, fun h => ?_⟩, e⟩
      obtain ⟨i', hi', hvi'⟩ := mem_iUnion₂.1 h
      obtain ⟨hne', hr', hsub⟩ := (Finset.mem_filter.1 hi').2
      exact (hmax i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr', hvi'⟩)).not_gt
        (hanc_lt hiJ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne'.symm, hiJ, hsub⟩))
    · obtain ⟨y', hy'⟩ := surjective_of_isDoubleBranchedCover hπ (equatorPoint (u i false))
      have hy'U : y' ∈ π ⁻¹' (equatorPoint '' U i) := ⟨u i false, hUmem i hiJ, hy'.symm⟩
      exact hattach (hUconn i hiJ) (hUP i hiJ) hy (e ▸ hinner i hiJ v hrim')
        (mem_insert_of_mem _ hy'U) (hall _ i hiJ rfl hy'U) (mem_insert _ _)
  refine ⟨⟨y₀, hW0P hy₀⟩, ?_⟩
  rw [subset_antisymm hcover (connectedComponentIn_subset P y₀)]
  exact isPreconnected_connectedComponentIn

end BridgeData

end BranchedCover.BridgeModel
