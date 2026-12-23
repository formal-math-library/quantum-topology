/-
A circle null in the surgered surface with discs pushed off the slabs, keeping a null disc.
-/
import Canon.Bridge.Proofs.Waldhausen.ConsBand
import Canon.Bridge.Proofs.Waldhausen.PushOff
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain

/-!
# Pushing a null circle off the slabs

Let `k` cut the other side of `h = 0` along a disc system and let `D` be a system of `h` with rims
off the slabs.  A circle of `k = 0` off the rims that bounds a disc in `k = 0` with the discs of
`D` bounds an embedded disc of that surface cut along `D`.  This disc, collapsed into the surface
with the discs, has no component less the rims inside it, so a level move fixed on the discs
carries it off the slabs, and the circle is then null in `h = 0` with the discs.

## Main results

* `WaldhausenSphere.exists_levelMove_null`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Near a point on the rim of an embedded disc a regular zero set is not inside the disc. -/
private theorem not_inter_zeros_subset_range {k : N → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N} (hf : IsEmbedding f)
    {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hq : ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1) {V : Set N} (hV : IsOpen V) (hqV : f q ∈ V)
    (hq0 : k (f q) = 0) : ¬ V ∩ {x | k x = 0} ⊆ range f := by
  classical
  intro hsub
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (f q) v ≠ (0 : ℝ) := by
    by_contra! hall
    exact hreg _ hq0 (ContinuousLinearMap.ext hall)
  obtain ⟨e, hqe, heV, hes, -, -⟩ := exists_levelCoordinates hV hk.contMDiffOn hqV hv
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  set P : Set (EuclideanSpace ℝ (Fin 2)) := {w | (L w, (0 : ℝ)) ∈ e.target}
  have hP : IsOpen P := e.open_target.preimage (by fun_prop)
  have hmem : ∀ w : P, ∃ a, f a = e.symm (L w, 0) := fun w => hsub ⟨heV (e.map_target w.2), by
    show k _ = 0
    rw [← hes _ (e.map_target w.2), e.right_inv w.2]⟩
  choose a ha using hmem
  have hac : Continuous a := hf.isInducing.continuous_iff.2 (by
    rw [show f ∘ a = fun w : P => e.symm (L w, 0) from funext ha]
    exact e.continuousOn_symm.comp_continuous (by fun_prop) fun w => w.2)
  set ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w =>
    if hw : w ∈ P then (a ⟨w, hw⟩ : EuclideanSpace ℝ (Fin 2)) else 0
  have hψc : ContinuousOn ψ P := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp hac).congr fun w => by simp [ψ]
  have hψi : InjOn ψ P := fun v hv w hw he => by
    simp only [ψ, dif_pos hv, dif_pos hw] at he
    have h1 : e.symm (L v, 0) = e.symm (L w, 0) := by
      rw [← ha ⟨v, hv⟩, ← ha ⟨w, hw⟩, Subtype.ext he]
    exact L.injective (Prod.mk.injEq _ _ _ _ ▸ e.symm.injOn hv hw h1).1
  have heq : (L (L.symm (e (f q)).1), (0 : ℝ)) = e (f q) :=
    Prod.ext (L.apply_symm_apply _) ((hes _ hqe).trans hq0).symm
  have hqP : L.symm (e (f q)).1 ∈ P := by
    show _ ∈ e.target
    rw [heq]
    exact e.map_source hqe
  have hsubball : ψ '' P ⊆ interior (closedBall 0 1) := interior_maximal (by
    rintro _ ⟨w, hw, rfl⟩
    simp only [ψ, dif_pos hw]
    exact (a _).2) (isOpen_image_of_continuousOn_injOn hP hψc hψi)
  have hψq : ψ (L.symm (e (f q)).1) = q := by
    simp only [ψ, dif_pos hqP]
    refine congrArg Subtype.val (hf.injective ?_)
    rw [ha, heq, e.left_inv hqe]
  have h1 := hsubball ⟨_, hqP, hψq⟩
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hq] at h1
  exact lt_irrefl _ h1

variable [T2Space N] {h h₂ g₂ k : N → ℝ}

/-- Let an embedded disc be collapsed and a closed set miss a point of its rim.  No component of
the surface less the rims at a point of the collapsed disc lies in the union of the two. -/
private theorem not_component_subset (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) (E : DiscSystem k) {κ : N → N}
    (hκid : EqOn κ id (E.zeros \ E.slabs))
    (hκside : ∀ i, ∀ p ∈ caps (E.height i), ∃ q ∈ spokes (E.height i),
      κ (E.chart i p) = E.chart i q ∧ 0 ≤ p.2 * q.2)
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N} (hf : IsEmbedding f)
    (hfA : range f ⊆ E.zeros) {L : Set N} (hL : IsClosed L)
    {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hq : ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1) (hqs : f q ∉ E.slabs) (hqL : f q ∉ L)
    {x : N} (hxκ : x ∈ κ '' range f) (hx : x ∈ {y | k y = 0} \ E.rims) :
    ¬ connectedComponentIn ({y | k y = 0} \ E.rims) x ⊆
      κ '' range f ∩ {y | k y = 0} ∪ L := by
  intro hsub
  set S' : Set N := {y | k y = 0} \ E.rims
  set Q := connectedComponentIn S' x
  set R := range f
  have hrims : IsClosed E.rims := isClosed_iUnion_of_finite fun i =>
    ((isCompact_sphere 0 1).image_of_continuousOn ((E.chart i).continuousOn.comp (by fun_prop)
      fun z hz => E.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)).isClosed
  obtain ⟨W, hW, -, hWQ⟩ := exists_isOpen_inter_eq_component hk hreg hrims.isOpen_compl x
  change W ∩ {y | k y = 0} = Q at hWQ
  have hQcl : ∀ y ∈ closure Q, y ∈ S' → y ∈ Q := fun y hy hyS =>
    (isPreconnected_connectedComponentIn.subset_closure (subset_insert y Q)
      (insert_subset hy subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem _ (mem_connectedComponentIn hx))
        (insert_subset hyS (connectedComponentIn_subset _ _)) (mem_insert y Q)
  -- the half bands
  let H : Fin E.card × Bool → Set N := fun j =>
    (fun z : ℂ × ℝ => E.chart j.1 (sheet j.2 z)) '' (sphere (0 : ℂ) 1 ×ˢ Ioc 0 (E.height j.1))
  have hHmem : ∀ i (b : Bool) (p : ℂ × ℝ), ‖p.1‖ = 1 → 0 < (sheet b p).2 →
      |p.2| ≤ E.height i → E.chart i p ∈ H (i, b) := fun i b p h1 h2 h3 => by
    refine ⟨sheet b p, ⟨mem_sphere_zero_iff_norm.2 h1, h2, ?_⟩, by simp only [sheet_sheet]⟩
    cases b <;> simp [sheet] <;> linarith [abs_le.1 h3]
  have hHS : ∀ j, H j ⊆ S' := by
    rintro ⟨i, b⟩ _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hz1' : ‖(sheet b z).1‖ = 1 := mem_sphere_zero_iff_norm.1 hz1
    have hsl : sheet b z ∈ slab (E.height i) := spokes_subset_slab (E.height_pos i)
      ⟨by cases b <;> simp [sheet, abs_of_pos hz2.1, hz2.2], Or.inl hz1'⟩
    refine ⟨((E.isMeridianChart i).eq_zero_iff _ (E.slab_subset i hsl)).2 hz1', fun hr => ?_⟩
    obtain ⟨j, u, hu, he⟩ := mem_iUnion.1 hr
    have husl : ((u, (0 : ℝ)) : ℂ × ℝ) ∈ slab (E.height j) :=
      ⟨closedBall_subset_closedBall (by linarith [E.height_pos j]) (sphere_subset_closedBall hu),
        by simp [(E.height_pos j).le]⟩
    obtain ⟨rfl, he'⟩ := E.chart_eq husl hsl he
    have h2 : (sheet b z).2 = 0 := (congrArg Prod.snd he').symm
    cases b <;> simp [sheet] at h2 <;> linarith [hz2.1]
  have hHQ : ∀ j, ∀ y ∈ H j, y ∈ Q → H j ⊆ Q := fun j y hy hyQ => by
    refine ((((isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).prod
      (convex_Ioc 0 (E.height j.1)).isPreconnected).image _ ?_).subset_connectedComponentIn hy
        (hHS j)).trans (connectedComponentIn_eq hyQ).symm.subset
    refine (E.chart j.1).continuousOn.comp (contDiff_sheet j.2).continuous.continuousOn ?_
    rintro z ⟨hz1, hz2⟩
    refine E.slab_subset _ (spokes_subset_slab (E.height_pos _) ⟨?_, Or.inl ?_⟩)
    · cases j.2 <;> simp [sheet, abs_of_pos hz2.1, hz2.2]
    · exact mem_sphere_zero_iff_norm.1 hz1
  have hR : IsCompact R := isCompact_range hf.continuous
  set A : Set N := closure (R \ E.slabs)
  have hAR : A ⊆ R := closure_minimal sdiff_subset hR.isClosed
  have hAband : ∀ y ∈ A, k y = 0 ∧ ∀ i, ∀ p ∈ slab (E.height i), E.chart i p = y →
      ‖p.1‖ = 1 ∧ |p.2| = E.height i := fun y hy => by
    have hy0 : k y = 0 := by
      refine closure_minimal ?_ (isClosed_eq hk.continuous continuous_const) hy
      rintro z ⟨hz, hzn⟩
      rcases hfA hz with ⟨h0, -⟩ | h1
      · exact h0
      · obtain ⟨i, p, hp, hpz⟩ := mem_iUnion.1 h1
        exact absurd (hpz ▸ E.mem_slabs hp.1) hzn
    refine ⟨hy0, fun i p hp he => ?_⟩
    have h1 : ‖p.1‖ = 1 :=
      ((E.isMeridianChart i).eq_zero_iff p (E.slab_subset i hp)).1 (he.symm ▸ hy0)
    refine ⟨h1, (abs_le.2 hp.2).antisymm (not_lt.1 fun hlt => ?_)⟩
    obtain ⟨z, ⟨r, hr, rfl⟩, -, hzn⟩ := mem_closure_iff.1 hy _
      ((E.chart i).isOpen_image_of_subset_source ((E.chart i).open_source.inter
        (isOpen_ball.prod isOpen_Ioo)) inter_subset_left :
        IsOpen (E.chart i '' ((E.chart i).source ∩
          (ball 0 (1 + E.height i) ×ˢ Ioo (-E.height i) (E.height i)))))
      ⟨p, ⟨E.slab_subset i hp, mem_ball_zero_iff.2 (by linarith [E.height_pos i]),
        abs_lt.1 hlt⟩, he⟩
    exact hzn (E.mem_slabs ⟨ball_subset_closedBall hr.2.1, Ioo_subset_Icc_self hr.2.2⟩)
  have hAS : A ⊆ S' := fun y hy => ⟨(hAband y hy).1, fun hr => by
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hr
    have h1 := ((hAband _ hy).2 i (u, 0) ⟨closedBall_subset_closedBall
      (by linarith [E.height_pos i]) (sphere_subset_closedBall hu),
        by simp [(E.height_pos i).le]⟩ rfl).2
    rw [abs_zero] at h1
    exact (E.height_pos i).ne h1⟩
  have hcapc : ∀ j : Fin E.card × Bool, IsClosed (E.cap j.1 j.2) := fun j => by
    have he : E.cap j.1 j.2 = E.chart j.1 '' (slab (E.height j.1) ∩
        {p | handleModel (E.height j.1) p = 0 ∧ 0 ≤ (sheet j.2 p).2}) := by
      refine congrArg _ (Set.ext fun p => and_congr_right fun hp => and_congr_right fun hm => ?_)
      refine ⟨le_of_lt, fun h0 => h0.lt_of_ne fun e => ?_⟩
      have h2 : p = (p.1, 0) := Prod.ext rfl
        (by obtain ⟨i, b⟩ := j; cases b <;> simpa [sheet] using e.symm)
      exact (handleModel_neg p.1).ne (h2 ▸ hm)
    rw [he]
    exact ((((isCompact_slab _).inter_right ((isClosed_eq (contDiff_handleModel _).continuous
      continuous_const).inter (isClosed_le continuous_const
        (contDiff_sheet j.2).continuous.snd)))).image_of_continuousOn
      ((E.chart j.1).continuousOn.mono fun p hp => E.slab_subset _ hp.1)).isClosed
  -- a point in both a cap and the closed rest is in the half band
  have hAcap : ∀ j : Fin E.card × Bool, ∀ y ∈ A, y ∈ E.cap j.1 j.2 → y ∈ H j := by
    rintro ⟨i, b⟩ y hy ⟨p, ⟨hp, -, hb⟩, rfl⟩
    exact hHmem i b p ((hAband _ hy).2 i p hp rfl).1 hb (abs_le.2 hp.2)
  set P₁ : Set N := (A \ Wᶜ) ∪ ⋃ j ∈ {j | H j ⊆ Q}, R ∩ E.cap j.1 j.2
  set P₂ : Set N := (A \ W) ∪ ⋃ j ∈ {j | ¬ H j ⊆ Q}, R ∩ E.cap j.1 j.2
  have hAW : ∀ y ∈ A, (y ∈ W ↔ y ∈ Q) := fun y hy =>
    ⟨fun hyW => hWQ.subset ⟨hyW, (hAS hy).1⟩, fun hyQ => (hWQ.superset hyQ).1⟩
  have hclosed : ∀ J : Set (Fin E.card × Bool), IsClosed (⋃ j ∈ J, R ∩ E.cap j.1 j.2) :=
    fun J => (toFinite J).isClosed_biUnion fun j _ => hR.isClosed.inter (hcapc j)
  have hP₁ : IsClosed P₁ := by
    refine IsClosed.union ?_ (hclosed _)
    rw [show A \ Wᶜ = A ∩ closure Q from Subset.antisymm
      (fun y hy => ⟨hy.1, subset_closure ((hAW y hy.1).1 (not_not.1 hy.2))⟩)
      fun y hy => ⟨hy.1, not_not.2 ((hAW y hy.1).2 (hQcl y hy.2 (hAS hy.1)))⟩]
    exact isClosed_closure.inter isClosed_closure
  have hP₂ : IsClosed P₂ := (isClosed_closure.sdiff hW).union (hclosed _)
  have hcover : R ⊆ P₁ ∪ P₂ := fun y hy => by
    by_cases hys : y ∈ E.slabs
    · obtain ⟨i, b, hb⟩ := mem_iUnion₂.1 (E.iUnion_cap.superset ⟨hfA hy, hys⟩)
      by_cases hj : H (i, b) ⊆ Q
      exacts [Or.inl (Or.inr (mem_iUnion₂.2 ⟨(i, b), hj, hy, hb⟩)),
        Or.inr (Or.inr (mem_iUnion₂.2 ⟨(i, b), hj, hy, hb⟩))]
    · by_cases hyW : y ∈ W
      exacts [Or.inl (Or.inl ⟨subset_closure ⟨hy, hys⟩, not_not.2 hyW⟩),
        Or.inr (Or.inl ⟨subset_closure ⟨hy, hys⟩, hyW⟩)]
  have hw : f q ∈ Q := by
    by_contra hn
    have hwA : f q ∈ A := subset_closure ⟨mem_range_self q, hqs⟩
    have hne : (R ∩ P₁).Nonempty := by
      obtain ⟨r, hr, hrx⟩ := hxκ
      refine ⟨r, hr, ?_⟩
      by_cases hrs : r ∈ E.slabs
      · obtain ⟨i, b, p, ⟨hp, hm, hb⟩, rfl⟩ := mem_iUnion₂.1 (E.iUnion_cap.superset ⟨hfA hr, hrs⟩)
        obtain ⟨s, hs, hκs, hsign⟩ := hκside i p ⟨hp, hm⟩
        rw [hκs] at hrx
        have hsl := spokes_subset_slab (E.height_pos i) hs
        have h1 : ‖s.1‖ = 1 :=
          ((E.isMeridianChart i).eq_zero_iff s (E.slab_subset i hsl)).1 (hrx.symm ▸ hx.1)
        have h2 : s.2 ≠ 0 := fun h0 => hx.2 (hrx ▸ mem_iUnion.2 ⟨i, s.1,
          mem_sphere_zero_iff_norm.2 h1, congrArg _ (Prod.ext rfl h0.symm)⟩)
        have hxH : x ∈ H (i, b) := by
          refine hrx ▸ hHmem i b s h1 ?_ hs.1
          cases b <;> simp [sheet] at hb ⊢
          · exact lt_of_le_of_ne (by nlinarith) h2
          · exact lt_of_le_of_ne (by nlinarith) h2.symm
        exact Or.inr (mem_iUnion₂.2
          ⟨(i, b), hHQ _ x hxH (mem_connectedComponentIn hx), hr, p, ⟨hp, hm, hb⟩, rfl⟩)
      · have hxr : r = x := (hκid ⟨hfA hr, hrs⟩).symm.trans hrx
        exact Or.inl ⟨subset_closure ⟨hr, hrs⟩, not_not.2 (hxr ▸
          (hWQ.superset (mem_connectedComponentIn hx)).1)⟩
    obtain ⟨y, -, hy₁, hy₂⟩ := (isPreconnected_closed_iff.1
      (have := Subtype.preconnectedSpace
          (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected;
        isPreconnected_range hf.continuous)) P₁ P₂ hP₁ hP₂ hcover hne
      ⟨f q, mem_range_self q, Or.inl ⟨hwA, fun hW' => hn ((hAW _ hwA).1 hW')⟩⟩
    have hjQ : ∀ j, ∀ y' ∈ A, y' ∈ E.cap j.1 j.2 → (y' ∈ W ↔ H j ⊆ Q) := fun j y' hA' hc' =>
      (hAW y' hA').trans ⟨hHQ j y' (hAcap j y' hA' hc'),
        fun hs => hs (hAcap j y' hA' hc')⟩
    rcases hy₁ with ⟨hyA, hyW⟩ | hy₁ <;> rcases hy₂ with ⟨hyA', hyW'⟩ | hy₂
    · exact hyW hyW'
    · obtain ⟨j, hj, -, hc⟩ := mem_iUnion₂.1 hy₂
      exact hj ((hjQ j y hyA hc).1 (not_not.1 hyW))
    · obtain ⟨j, hj, -, hc⟩ := mem_iUnion₂.1 hy₁
      exact hyW' ((hjQ j y hyA' hc).2 hj)
    · obtain ⟨⟨i, b⟩, hj, -, p, ⟨hp, -, hb⟩, hpy⟩ := mem_iUnion₂.1 hy₁
      obtain ⟨⟨i', b'⟩, hj', -, p', ⟨hp', -, hb'⟩, hpy'⟩ := mem_iUnion₂.1 hy₂
      obtain ⟨rfl, rfl⟩ := E.chart_eq hp hp' (hpy.trans hpy'.symm)
      cases b <;> cases b' <;> first
        | exact hj' hj
        | (simp [sheet] at hb hb'; linarith)
  have hslabs : IsClosed E.slabs := isClosed_iUnion_of_finite E.isClosed_slab
  refine not_inter_zeros_subset_range hk hreg hf hq
    (V := W ∩ E.slabsᶜ ∩ Lᶜ) ((hW.inter hslabs.isOpen_compl).inter hL.isOpen_compl)
    ⟨⟨(hWQ.superset hw).1, hqs⟩, hqL⟩ (connectedComponentIn_subset _ _ hw).1 ?_
  rintro y ⟨⟨⟨hyW, hys⟩, hyL⟩, hy0⟩
  obtain ⟨r, hr, rfl⟩ := ((hsub (hWQ.subset ⟨hyW, hy0⟩)).resolve_right hyL).1
  by_cases hrs : r ∈ E.slabs
  · obtain ⟨i, b, p, ⟨hp, hm, -⟩, rfl⟩ := mem_iUnion₂.1 (E.iUnion_cap.superset ⟨hfA hr, hrs⟩)
    obtain ⟨s, hs, hκs, -⟩ := hκside i p ⟨hp, hm⟩
    exact absurd (hκs ▸ E.mem_slabs (spokes_subset_slab (E.height_pos i) hs)) hys
  · rw [hκid ⟨hfA hr, hrs⟩]
    exact hr

variable [CompactSpace N] {D₂ : DiscSystem h₂}

/-- A circle of the surgered surface off the rims that is null in it with the discs, and a closed
set of it off the slabs missing one of its points, are carried off the slabs by a level move fixed
on the discs; the circle is then null in the old surface with the discs. -/
theorem exists_levelMove_null (hh : Continuous h) (hneg : ∀ x, h₂ x = -h x)
    (hg₂ : D₂.IsCut g₂) (hk : ∀ x, k x = -g₂ x) (D : DiscSystem h)
    (hD : Disjoint D.rims D₂.slabs) {u : ℂ → N}
    (hu0 : ∀ z ∈ sphere (0 : ℂ) 1, k (u z) = 0) (huD : Disjoint (u '' sphere 0 1) D.rims)
    (hui : InjOn u (sphere 0 1)) {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFA : MapsTo F (closedBall 0 1) ({x | k x = 0} ∪ D.discs))
    (hFu : EqOn F u (sphere 0 1)) {L : Set N} (hL : IsClosed L) (hLS : L ⊆ {x | k x = 0})
    (hL₂ : Disjoint L D₂.slabs) (huL : ∃ z ∈ sphere (0 : ℂ) 1, u z ∉ L) :
    ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsLevelMove k D.discsᶜ Φ ∧
      Disjoint (Φ '' (u '' sphere 0 1 ∪ L)) D₂.slabs ∧
      ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧
        MapsTo G (closedBall 0 1) ({x | h x = 0} ∪ D.discs) ∧
        ∀ z ∈ sphere (0 : ℂ) 1, G z = Φ (u z) := by
  have hk' : k = fun x => -g₂ x := funext hk
  have hkc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := hk' ▸ hg₂.contMDiff.neg
  have hkreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0 := fun x hx hd => by
    rw [hk'] at hd
    exact hg₂.regular x (neg_eq_zero.1 ((hk x).symm.trans hx))
      (neg_eq_zero.1 ((mfderiv_neg (f := g₂) (x := x)).symm.trans hd))
  have hs := signsAgree_of_isCut hneg hg₂ hk
  have hslabs₂ : IsClosed D₂.slabs := isClosed_iUnion_of_finite D₂.isClosed_slab
  have hγ : IsCompact (u '' sphere 0 1) :=
    (isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      ((hF.mono sphere_subset_closedBall).congr hFu.symm)
  have hW₀ : IsOpen (({x | 0 < h x} ∪ D₂.slabsᶜ) ∩ (u '' sphere 0 1)ᶜ) :=
    ((isOpen_lt continuous_const hh).union hslabs₂.isOpen_compl).inter hγ.isClosed.isOpen_compl
  obtain ⟨τ, hτ, hle, hτW⟩ := D.exists_withHeights_subset hW₀ fun x hx => by
    rcases D.mem_rims_or_pos hx with hr | hp
    · exact ⟨Or.inr (disjoint_left.1 hD hr), disjoint_right.1 huD hr⟩
    · exact ⟨Or.inl hp, fun ⟨z, hz, hzx⟩ => (hs.pos_of_pos x hp).ne' (hzx ▸ hu0 z hz)⟩
  set E : DiscSystem k := (D.withHeights τ hτ hle).transfer hW₀ hτW
    fun x hx => hs.iff_of_mem hx.1
  have hEd : E.discs = D.discs := rfl
  have hEr : E.rims = D.rims := rfl
  have hEs : E.slabs ⊆ (u '' sphere 0 1)ᶜ := hτW.trans inter_subset_right
  -- an embedded disc of the cut surface
  obtain ⟨f, hf, hfA, hrim⟩ := E.boundsDiscIn_of_disc_discs hkc hkreg hF (hEd ▸ hFA)
    (hui.congr hFu.symm) fun z hz hzs => hEs hzs (hFu hz ▸ mem_image_of_mem u hz)
  rw [hFu.image_eq] at hrim
  obtain ⟨G₀, hG₀, hG₀R, hG₀u⟩ := exists_disc_of_boundsDiscIn (A := range f)
    ⟨f, hf, subset_rfl, hrim⟩ ((hF.mono sphere_subset_closedBall).congr hFu.symm)
    (mapsTo_image u _)
  obtain ⟨κ, hκ, hκA, hκid, hκside⟩ := E.exists_collapseCaps_sided hkc.continuous
  have hκu : ∀ z ∈ sphere (0 : ℂ) 1, κ (u z) = u z ∧ u z ∈ range f := fun z hz => by
    obtain ⟨q, -, hq⟩ := hrim.superset (mem_image_of_mem u hz)
    exact ⟨hκid ⟨hq ▸ hfA (mem_range_self q),
      fun hzs => hEs hzs (mem_image_of_mem u hz)⟩, hq ▸ mem_range_self q⟩
  set C := κ '' range f ∩ {x | k x = 0} ∪ L
  have hC : IsClosed C := (((isCompact_range hf.continuous).image_of_continuousOn
    (hκ.mono hfA)).isClosed.inter (isClosed_eq hkc.continuous continuous_const)).union hL
  obtain ⟨Φ, hΦ, hΦC⟩ := exists_levelMove_off hneg hg₂ hk D hD hC
    (union_subset inter_subset_right hLS) fun x hx => by
      obtain ⟨z₀, hz₀, hz₀L⟩ := huL
      obtain ⟨q, hq1, hq⟩ := hrim.superset (mem_image_of_mem u hz₀)
      rw [← hEr]
      rcases hx.1 with hxC | hxL
      · exact not_component_subset hkc hkreg E hκid hκside hf hfA hL hq1
          (fun hqs => hEs hqs (hq ▸ mem_image_of_mem u hz₀)) (hq ▸ hz₀L) hxC.1
          ⟨hxC.2, fun hr => disjoint_left.1 hD hr hx.2⟩
      · exact absurd hx.2 (disjoint_left.1 hL₂ hxL)
  refine ⟨Φ, hΦ, hΦC.mono_left (image_mono (union_subset ?_ subset_union_right)),
    Φ ∘ κ ∘ G₀, Φ.continuous.comp_continuousOn (hκ.comp hG₀ (hG₀R.mono_right hfA)),
    fun z hz => ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact Or.inl ⟨⟨u z, (hκu z hz).2, (hκu z hz).1⟩, hu0 z hz⟩
  · rcases hκA (hfA (hG₀R hz)) with h0 | h0
    · refine Or.inl ((hs.eq_zero_iff _ fun hsl => disjoint_left.1 hΦC
        (mem_image_of_mem Φ (Or.inl ⟨mem_image_of_mem κ (hG₀R hz), h0⟩)) hsl).1 ?_)
      exact (hΦ.apply_eq _).trans h0
    · rw [hEd] at h0
      refine Or.inr ?_
      rwa [comp_apply, comp_apply, hΦ.eq_self (not_not.2 h0)]
  · rw [comp_apply, comp_apply, hG₀u hz, (hκu z hz).1]

end WaldhausenSphere
