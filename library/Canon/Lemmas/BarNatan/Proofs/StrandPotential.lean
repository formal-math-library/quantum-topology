/-
Merging a circle with one strand and with another one.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Push
import Canon.Lemmas.BarNatan.DiskCob3l.StrandFunction
import Canon.Lemmas.BarNatan.Proofs.StrandMerge
import Canon.Lemmas.Covering.CoverPotential

/-!
# The potential of the strands

A circle that lies beside two strands of a smoothing merges with one of them or with the other one.
Both morphisms are the identity after the birth of the circle, so their difference begins with its
death, and an endomorphism of the smoothing remains.  This endomorphism does not change when the
circle moves, and for three strands the endomorphisms add up.  As the disc is simply connected, they
are the differences of one function on the strands.

## Main definitions and results

* `BarNatan.DiskCob3l.IsPotential S e`: the function `e` on the strands of the smoothing `S`
  accounts for these differences.
* `BarNatan.DiskCob3l.exists_isPotential`: there is such a function.
-/

open Set Metric Topology CategoryTheory

noncomputable section

namespace BarNatan.DiskCob3

open DiskCob3l (proj)

variable {B O : Set ℂ} {S T : DiskCob3 B} {D : Set ℂ}

/-- A morphism that vanishes on the birth of a circle begins with its death. -/
theorem AddsDisc.exists_eq_death_comp (h : AddsDisc S T D) (hS : S.curve.Nonempty)
    {X : DiskCob3l B} {x : (proj B).obj T ⟶ X} (hx : (proj B).map h.birth ≫ x = 0) :
    ∃ y, x = (proj B).map h.death ≫ y := by
  obtain ⟨f, g, hfg⟩ := h.id_eq_add hS
  refine ⟨g ≫ x, ?_⟩
  conv_lhs => rw [← Category.id_comp x, hfg, Preadditive.add_comp, Category.assoc, hx,
    Limits.comp_zero, zero_add, Category.assoc]

/-- A disc in an open set lies in the inside of a larger disc in this set. -/
theorem exists_disc_nhds (hD : ∃ n : ℂ ≃ₜ ℂ, n '' closedBall 0 1 = D) (hO : IsOpen O)
    (hDO : D ⊆ O) : ∃ n : ℂ ≃ₜ ℂ, D ⊆ n '' ball 0 1 ∧ n '' closedBall 0 1 ⊆ O := by
  obtain ⟨n, rfl⟩ := hD
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (hO.preimage n.continuous) (image_subset_iff.1 hDO)
  rw [cthickening_closedBall hδ.le zero_le_one] at h
  have h1 : 0 < 1 + δ := by linarith
  let m : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (1 + δ) h1.ne'
  have hm : ∀ w, ‖m w‖ = (1 + δ) * ‖w‖ := fun w => by
    change ‖(1 + δ) • w‖ = _
    rw [norm_smul, Real.norm_of_nonneg h1.le]
  refine ⟨m.trans n, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨m.symm w, ?_, congrArg n (m.apply_symm_apply w)⟩
    rw [mem_ball_zero_iff]
    have h2 := hm (m.symm w)
    rw [m.apply_symm_apply] at h2
    have h3 := mem_closedBall_zero_iff.1 hw
    nlinarith [norm_nonneg (m.symm w)]
  · rintro _ ⟨w, hw, rfl⟩
    refine h (mem_closedBall_zero_iff.2 ?_)
    have h2 : ‖m.toEquiv w‖ = _ := hm w
    have h3 := mem_closedBall_zero_iff.1 hw
    rw [h2]
    nlinarith

end BarNatan.DiskCob3

namespace BarNatan.DiskCob3l

open DiskCob3

variable {B : Set ℂ} {S T T' : DiskCob3 B} {D E : Set ℂ} {g g' g'' : ℂ ≃ₜ ℂ} {z : ℂ}

/-- Deaths of circles beside a strand may be cancelled. -/
theorem death_cancel (h : AddsDisc S T D) (hg : IsStrand S g) (hD : D ⊆ g '' ball 0 1)
    {X : DiskCob3l B} {y y' : (proj B).obj S ⟶ X}
    (e : (proj B).map h.death ≫ y = (proj B).map h.death ≫ y') : y = y' := by
  have h1 := congrArg (split g h ≫ ·) e
  simpa only [← Category.assoc, split_death h hg hD, Category.id_comp] using h1

/-- The difference between merging a circle with one strand and with another one is the same for a
smaller circle. -/
theorem merge_sub_of_subset (hg : IsStrand S g) (hg' : IsStrand S g') (h : AddsDisc S T D)
    (hD : D ⊆ g '' ball 0 1) (hD' : D ⊆ g' '' ball 0 1) {c : (proj B).obj S ⟶ (proj B).obj S}
    (e : merge g h - merge g' h = (proj B).map h.death ≫ c) (hE : AddsDisc S T' E)
    (hED : E ⊆ D) : merge g hE - merge g' hE = (proj B).map hE.death ≫ c := by
  obtain ⟨n, hDn, hn⟩ := exists_disc_nhds h.isDisc (((g.isOpenMap _ isOpen_ball).inter
    (g'.isOpenMap _ isOpen_ball)).inter (isOpen_ball.inter S.isCompact.isClosed.isOpen_compl))
    fun z hz => ⟨⟨hD hz, hD' hz⟩, h.subset hz, fun h1 => disjoint_left.1 h.disjoint h1 hz⟩
  obtain ⟨d, hd⟩ := h.isDisc
  obtain ⟨e', he'⟩ := hE.isDisc
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℂ ≃ₜ ℂ, (∀ z ∉ n '' ball 0 1, k z = z) ∧ k '' D = E := by
    rw [← hd, ← he']
    exact Jordan.exists_homeomorph_image_disc_eq (n.isOpenMap _ isOpen_ball)
      ((convex_ball (0 : ℂ) 1).isPreconnected.image n n.continuous.continuousOn)
      d.continuous.continuousOn d.injective.injOn (hd.trans_subset hDn)
      e'.continuous.continuousOn e'.injective.injOn (he'.trans_subset (hED.trans hDn))
  have hk' : ∀ z ∉ n '' closedBall 0 1, k z = z := fun z hz =>
    hk z fun h1 => hz (image_mono ball_subset_closedBall h1)
  have hnS : Disjoint S.curve (n '' closedBall 0 1) :=
    disjoint_left.2 fun z hz hz' => (hn hz').2.2 hz
  have hki : IsInner k := by
    obtain ⟨r, hr, h1⟩ := exists_lt_subset_ball (n.isClosedMap _ isClosed_closedBall)
      (fun z hz => (hn hz).2.1 : n '' closedBall 0 1 ⊆ ball 0 1)
    exact ⟨r, hr, fun z hz => hk' z fun h2 => hz.not_gt (mem_ball_zero_iff.1 (h1 h2))⟩
  have hT : Carries k T T' := ⟨hki, by
    rw [h.curve_eq, hE.curve_eq, image_union, (carries_of_disjoint hki hnS hk').image_eq,
      k.image_frontier]⟩
  obtain ⟨h1, -, h2, -⟩ := trace_merge h hg hD rfl (fun z hz => (hn hz).1.1) hnS hk' hT hE
  obtain ⟨-, -, h3, -⟩ := trace_merge h hg' hD' rfl (fun z hz => (hn hz).1.2) hnS hk' hT hE
  rw [← h2, ← h3, ← Preadditive.comp_sub, ← h1, Functor.map_comp, Category.assoc] at e
  exact (cancel_epi _).1 e

/-- Merging a circle with one strand and with another one differ by a morphism after the death of
the circle. -/
theorem exists_merge_sub (hS : S.curve.Nonempty) (hg : IsStrand S g) (hg' : IsStrand S g')
    (h : AddsDisc S T D) (hD : D ⊆ g '' ball 0 1) (hD' : D ⊆ g' '' ball 0 1) :
    ∃ c, merge g h - merge g' h = (proj B).map h.death ≫ c :=
  h.exists_eq_death_comp hS (by
    rw [Preadditive.comp_sub, birth_merge h hg hD, birth_merge h hg' hD', sub_self])

/-- The morphism `c` is the difference between merging a small circle at the point `z` with the
strand of the window `g` and with that of the window `g'`; there is none at the points of the
smoothing. -/
def IsJump (S : DiskCob3 B) (g g' : ℂ ≃ₜ ℂ) (z : ℂ) (c : (proj B).obj S ⟶ (proj B).obj S) : Prop :=
  (z ∈ S.curve → c = 0) ∧ (z ∉ S.curve → ∃ (T : DiskCob3 B) (D : Set ℂ) (h : AddsDisc S T D),
    D ∈ 𝓝 z ∧ D ⊆ g '' ball 0 1 ∧ D ⊆ g' '' ball 0 1 ∧
      merge g h - merge g' h = (proj B).map h.death ≫ c)

section IsJump

variable {c c' : (proj B).obj S ⟶ (proj B).obj S}

/-- The difference may be read off at every circle about the point. -/
theorem IsJump.merge_sub (hj : IsJump S g g' z c) (hS : S.curve.Nonempty) (hg : IsStrand S g)
    (hg' : IsStrand S g') (hz : z ∉ S.curve) (h : AddsDisc S T D) (hDz : D ∈ 𝓝 z)
    (hD : D ⊆ g '' ball 0 1) (hD' : D ⊆ g' '' ball 0 1) :
    merge g h - merge g' h = (proj B).map h.death ≫ c := by
  obtain ⟨T₁, D₁, h₁, hz₁, hD₁, hD₁', e₁⟩ := hj.2 hz
  obtain ⟨c', e⟩ := exists_merge_sub hS hg hg' h hD hD'
  obtain ⟨T₂, D₂, h₂, hD₂, -⟩ := exists_addsDisc_nhds (S := S) (Filter.inter_mem hDz hz₁)
    (h.subset (mem_of_mem_nhds hDz)) hz
  have h3 := merge_sub_of_subset hg hg' h hD hD' e h₂ fun w hw => (hD₂ hw).1
  have h4 := merge_sub_of_subset hg hg' h₁ hD₁ hD₁' e₁ h₂ fun w hw => (hD₂ hw).2
  rw [e, death_cancel h₂ hg (fun w hw => hD (hD₂ hw).1) (h3.symm.trans h4)]

theorem IsJump.unique (hj : IsJump S g g' z c) (hj' : IsJump S g g' z c')
    (hS : S.curve.Nonempty) (hg : IsStrand S g) (hg' : IsStrand S g') : c = c' := by
  by_cases hz : z ∈ S.curve
  · rw [hj.1 hz, hj'.1 hz]
  · obtain ⟨T, D, h, hDz, hD, hD', e⟩ := hj.2 hz
    exact death_cancel h hg hD (e.symm.trans (hj'.merge_sub hS hg hg' hz h hDz hD hD'))

theorem exists_isJump (hS : S.curve.Nonempty) (hg : IsStrand S g) (hg' : IsStrand S g')
    (hz : z ∈ g '' ball 0 1) (hz' : z ∈ g' '' ball 0 1) : ∃ c, IsJump S g g' z c := by
  by_cases hzS : z ∈ S.curve
  · exact ⟨0, fun _ => rfl, absurd hzS⟩
  · obtain ⟨T, D, h, hD, hDz⟩ := exists_addsDisc_nhds (S := S) (Filter.inter_mem
      (image_ball_mem_nhds g hz) (image_ball_mem_nhds g' hz'))
      (hg.image_subset (image_mono ball_subset_closedBall hz)) hzS
    obtain ⟨c, e⟩ := exists_merge_sub hS hg hg' h (fun w hw => (hD hw).1) fun w hw => (hD hw).2
    exact ⟨c, fun h => absurd h hzS, fun _ => ⟨T, D, h, hDz, fun w hw => (hD hw).1,
      fun w hw => (hD hw).2, e⟩⟩

/-- The difference is locally constant. -/
theorem IsJump.eventually (hj : IsJump S g g' z c) (hg : IsStrand S g) (hg' : IsStrand S g')
    (hz : z ∈ g '' ball 0 1) (hz' : z ∈ g' '' ball 0 1) : ∀ᶠ y in 𝓝 z, IsJump S g g' y c := by
  by_cases hzS : z ∈ S.curve
  · obtain rfl := hj.1 hzS
    obtain ⟨w, hw0, hw, -, hwS⟩ := exists_window S
      (hg.image_subset (image_mono ball_subset_closedBall hz)) (Filter.inter_mem
      (image_ball_mem_nhds g hz) (image_ball_mem_nhds g' hz'))
    have hw' : IsStrand S w := ⟨hw.trans inter_subset_right, hwS hzS⟩
    filter_upwards [image_ball_mem_nhds w ⟨0, mem_ball_self one_pos, hw0⟩] with y hy
    refine ⟨fun _ => rfl, fun hyS => ?_⟩
    obtain ⟨T, D, h, hD, hDy⟩ := exists_addsDisc_nhds (S := S) (image_ball_mem_nhds w hy)
      (hw'.image_subset (image_mono ball_subset_closedBall hy)) hyS
    have hwb := (image_mono ball_subset_closedBall).trans hw
    refine ⟨T, D, h, hDy, fun v hv => (hwb (hD hv)).1.1, fun v hv => (hwb (hD hv)).1.2, ?_⟩
    rw [← (merge_eq_merge h hg hw' (fun v hv => (hwb hv).1.1) hD).1,
      ← (merge_eq_merge h hg' hw' (fun v hv => (hwb hv).1.2) hD).1, sub_self, Limits.comp_zero]
  · obtain ⟨T, D, h, hDz, hD, hD', e⟩ := hj.2 hzS
    filter_upwards [eventually_mem_nhds_iff.2 hDz] with y hy
    exact ⟨fun hyS => absurd (mem_of_mem_nhds hy) (disjoint_left.1 h.disjoint hyS),
      fun _ => ⟨T, D, h, hy, hD, hD', e⟩⟩

/-- The differences add up. -/
theorem IsJump.add (hj : IsJump S g g' z c) (hj' : IsJump S g' g'' z c')
    (hS : S.curve.Nonempty) (hg : IsStrand S g) (hg' : IsStrand S g') (hg'' : IsStrand S g'')
    (hz : z ∈ g '' ball 0 1) (hz' : z ∈ g' '' ball 0 1) (hz'' : z ∈ g'' '' ball 0 1) :
    IsJump S g g'' z (c + c') := by
  by_cases hzS : z ∈ S.curve
  · refine ⟨fun _ => ?_, absurd hzS⟩
    rw [hj.1 hzS, hj'.1 hzS, add_zero]
  · obtain ⟨T, D, h, hD, hDz⟩ := exists_addsDisc_nhds (S := S) (Filter.inter_mem
      (image_ball_mem_nhds g hz) (Filter.inter_mem (image_ball_mem_nhds g' hz')
        (image_ball_mem_nhds g'' hz'')))
      (hg.image_subset (image_mono ball_subset_closedBall hz)) hzS
    have h1 : D ⊆ g '' ball 0 1 := fun w hw => (hD hw).1
    have h2 : D ⊆ g' '' ball 0 1 := fun w hw => (hD hw).2.1
    have h3 : D ⊆ g'' '' ball 0 1 := fun w hw => (hD hw).2.2
    refine ⟨fun h => absurd h hzS, fun _ => ⟨T, D, h, hDz, h1, h3, ?_⟩⟩
    rw [Preadditive.comp_add, ← hj.merge_sub hS hg hg' hzS h hDz h1 h2,
      ← hj'.merge_sub hS hg' hg'' hzS h hDz h2 h3, sub_add_sub_cancel]

end IsJump

/-- The function `e` on the strands of the smoothing `S` accounts for the differences between
merging a circle with one strand and with another one. -/
structure IsPotential (S : DiskCob3 B) (e : ℂ → ((proj B).obj S ⟶ (proj B).obj S)) : Prop where
  eq_of_isPreconnected {A : Set ℂ} (hA : IsPreconnected A) (hAS : A ⊆ S.curve) {x y : ℂ}
    (hx : x ∈ A) (hy : y ∈ A) : e x = e y
  merge_sub {g g' : ℂ ≃ₜ ℂ} (hg : IsStrand S g) (hg' : IsStrand S g') {T : DiskCob3 B} {D : Set ℂ}
    (h : AddsDisc S T D) (hD : D ⊆ g '' ball 0 1) (hD' : D ⊆ g' '' ball 0 1) :
    merge g h - merge g' h = (proj B).map h.death ≫ (e (g 0) - e (g' 0))

/-- **Merging with the strands has a potential.** -/
theorem exists_isPotential (hS : S.curve.Nonempty) : ∃ e, IsPotential S e := by
  have hX : SimplyConnectedSpace (ball (0 : ℂ) 1) := by
    have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    infer_instance
  have hX' : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyPathConnectedSpace
  let N : {g // IsStrand S g} → Set (ball (0 : ℂ) 1) := fun g => Subtype.val ⁻¹' (g.1 '' ball 0 1)
  choose! δ hδ using fun (i j : {g // IsStrand S g}) (x : ball (0 : ℂ) 1) (hx : x ∈ N i ∩ N j) =>
    exists_isJump hS i.2 j.2 hx.1 hx.2
  have hball : ∀ g : {g // IsStrand S g}, g.1 '' ball 0 1 ⊆ ball 0 1 := fun g =>
    (image_mono ball_subset_closedBall).trans g.2.image_subset
  have hN : ∀ i, IsOpen (N i) := fun i => (i.1.isOpenMap _ isOpen_ball).preimage
    continuous_subtype_val
  have hNc : ∀ i, IsPreconnected (N i) := fun i => ((convex_ball (0 : ℂ) 1).isPreconnected.image i.1
    i.1.continuous.continuousOn).preimage_of_isOpenMap Subtype.val_injective
    isOpen_ball.isOpenMap_subtype_val (by rw [Subtype.range_coe]; exact hball i)
  have hNx : ∀ x, ∃ i, x ∈ N i := fun x => by
    obtain ⟨g, hg, -, hx⟩ := exists_isStrand isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      Subset.rfl (inter_ball_nonempty hS) x.2
    exact ⟨⟨g, hg⟩, hx⟩
  obtain ⟨u, hu⟩ := exists_sub_eq_of_cover hN hNc hNx (δ := δ) (fun i j x hx => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((hδ i j x hx).eventually i.2 j.2 hx.1 hx.2), ((hN i).inter (hN j)).mem_nhds hx] with y hy hy'
    exact (hδ i j y hy').unique hy hS i.2 j.2) fun i j k x hx =>
      (hδ i k x ⟨hx.1.1, hx.2⟩).unique ((hδ i j x hx.1).add (hδ j k x ⟨hx.1.2, hx.2⟩) hS i.2 j.2 k.2
        hx.1.1 hx.1.2 hx.2) hS i.2 k.2
  have key : ∀ i j : {g // IsStrand S g}, ∀ z ∈ S.curve, z ∈ i.1 '' ball 0 1 → z ∈ j.1 '' ball 0 1 →
      u i = u j := fun i j z hz hi hj => by
    have h1 := hu i j ⟨z, hball i hi⟩ ⟨hi, hj⟩
    rwa [(hδ i j ⟨z, hball i hi⟩ ⟨hi, hj⟩).1 hz, sub_eq_zero] at h1
  have hex : ∀ z : ℂ, ∃ c, ∀ i : {g // IsStrand S g}, z ∈ S.curve → z ∈ i.1 '' ball 0 1 →
      u i = c := fun z => by
    by_cases h : ∃ i : {g // IsStrand S g}, z ∈ S.curve ∧ z ∈ i.1 '' ball 0 1
    · obtain ⟨i, hz, hi⟩ := h
      exact ⟨u i, fun j _ hj => key j i z hz hj hi⟩
    · exact ⟨0, fun i hz hi => absurd ⟨i, hz, hi⟩ h⟩
  choose e he using hex
  have he' : ∀ {g} (hg : IsStrand S g) {w : ℂ}, w ∈ ball (0 : ℂ) 1 → w.im = 0 →
      e (g w) = u ⟨g, hg⟩ := fun {g} hg {w} hw hw0 =>
    (he (g w) ⟨g, hg⟩ ((hg.mem_iff w (ball_subset_closedBall hw)).2 hw0)
      (mem_image_of_mem _ hw)).symm
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hconst : ∀ {A : Set ℂ}, IsPreconnected A → A ⊆ S.curve ∩ ball 0 1 → ∀ {x y}, x ∈ A → y ∈ A →
      e x = e y := fun hA hAS _ _ hx hy => DiskCob3.eq_of_isPreconnected
    (fun g hg w hw hw0 => by rw [he' hg hw hw0, he' hg h0 rfl]) hA hAS hx hy
  -- the function is extended to the ends of the strands
  obtain ⟨ρ, hρ, hρS⟩ := exists_push S isClosed_empty (empty_subset _)
  have hρS' : ∀ z ∈ S.curve, ρ z ∈ S.curve ∩ ball 0 1 := fun z hz => by
    obtain ⟨h1, A, hA, -, -, h2, -⟩ := hρS z hz
    exact ⟨hA h2, h1⟩
  have hρe : ∀ {g} (hg : IsStrand S g), e (ρ (g 0)) = u ⟨g, hg⟩ := fun {g} hg => by
    obtain ⟨-, A, hA, hAc, h1, h2, h3, -⟩ := hρS (g 0)
      ((hg.mem_iff 0 (mem_closedBall_self zero_le_one)).2 rfl)
    rw [← he' hg h0 rfl]
    exact hconst hAc (subset_inter hA (h3 (hball ⟨g, hg⟩ (mem_image_of_mem g h0)))) h2 h1
  refine ⟨fun z => e (ρ z), fun hA hAS _ _ hx hy => hconst (hA.image ρ hρ.continuousOn)
    (image_subset_iff.2 fun z hz => hρS' z (hAS hz)) (mem_image_of_mem ρ hx)
    (mem_image_of_mem ρ hy), ?_⟩
  intro g g' hg hg' T D h hD hD'
  rw [hρe hg, hρe hg']
  obtain ⟨z, hz⟩ : (interior D).Nonempty := by
    obtain ⟨n, rfl⟩ := h.isDisc
    rw [← n.image_interior, interior_closedBall _ one_ne_zero]
    exact (nonempty_ball.2 one_pos).image n
  have hz1 := interior_subset hz
  have hzS : z ∉ S.curve := fun h1 => disjoint_left.1 h.disjoint h1 hz1
  have h1 := hδ ⟨g, hg⟩ ⟨g', hg'⟩ ⟨z, h.subset hz1⟩ ⟨hD hz1, hD' hz1⟩
  rw [h1.merge_sub hS hg hg' hzS h (mem_interior_iff_mem_nhds.1 hz) hD hD',
    hu ⟨g, hg⟩ ⟨g', hg'⟩ ⟨z, h.subset hz1⟩ ⟨hD hz1, hD' hz1⟩]

end BarNatan.DiskCob3l

end
