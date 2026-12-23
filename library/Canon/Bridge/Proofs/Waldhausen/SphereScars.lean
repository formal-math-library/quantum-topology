import Canon.Bridge.Proofs.Waldhausen.ConsBand
import Canon.Bridge.Proofs.Waldhausen.EnclosingPatch
import Canon.Bridge.Proofs.Waldhausen.SystemTransfer

/-!
# Spheres with scars of both kinds

When a connected surface is surgered on both sides along systems that lower its weight, and every
loop of the surgered surface is null there, it consists of spheres and one of them has caps of
essential rims of both sides.  A circle in it that parts the caps of the two sides bounds discs in
the two sides and is essential.

* `WaldhausenSphere.exists_band_of_mixed_sphere`: the circle, for one such component;
* `WaldhausenSphere.isReducible_of_loops_null`: the surface is reducible.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h h₂ g : N → ℝ}

/-- The slabs of two systems as one family. -/
private abbrev slabFamily {h' : N → ℝ} (D₁ : DiscSystem h) (D₂ : DiscSystem h') :
    Fin D₁.card ⊕ Fin D₂.card → Set N :=
  Sum.elim (fun i => D₁.chart i '' slab (D₁.height i)) fun i => D₂.chart i '' slab (D₂.height i)

/-- The walls of two systems as one family. -/
private abbrev wallFamily {h' : N → ℝ} (D₁ : DiscSystem h) (D₂ : DiscSystem h') :
    Fin D₁.card ⊕ Fin D₂.card → Set N :=
  Sum.elim D₁.wall D₂.wall

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
private theorem slabs_eq_iUnion {h' : N → ℝ} (D₁ : DiscSystem h) (D₂ : DiscSystem h') :
    D₁.slabs ∪ D₂.slabs = ⋃ j, slabFamily D₁ D₂ j := by
  rw [iUnion_sum]
  rfl

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
private theorem pairwise_disjoint_slabFamily {h' : N → ℝ} {D₁ : DiscSystem h} {D₂ : DiscSystem h'}
    (hd : Disjoint D₁.slabs D₂.slabs) : Pairwise (Disjoint on slabFamily D₁ D₂) := by
  rintro (i | i) (j | j) hij
  · exact D₁.pairwise_disjoint fun e => hij (congrArg _ e)
  · exact hd.mono (subset_iUnion (fun i => D₁.chart i '' slab (D₁.height i)) i)
      (subset_iUnion (fun i => D₂.chart i '' slab (D₂.height i)) j)
  · exact (hd.mono (subset_iUnion (fun i => D₁.chart i '' slab (D₁.height i)) j)
      (subset_iUnion (fun i => D₂.chart i '' slab (D₂.height i)) i)).symm
  · exact D₂.pairwise_disjoint fun e => hij (congrArg _ e)

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
private theorem wallFamily_eq (D₁ : DiscSystem h) (D₂ : DiscSystem fun x => -h x) :
    ∀ j, wallFamily D₁ D₂ j = {x | h x = 0} ∩ slabFamily D₁ D₂ j := by
  rintro (i | i)
  · exact D₁.wall_eq i
  · exact (D₂.wall_eq i).trans
      (congrArg (· ∩ slabFamily D₁ D₂ (.inr i)) (Set.ext fun x => neg_eq_zero))

omit [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A rim bounding no singular disc in a set lies in no embedded disc of the set. -/
private theorem not_rim_subset_disc {f : N → ℝ} (D : DiscSystem f) {i : Fin D.card} {S : Set N}
    (he : ∀ F : ℂ → N, ContinuousOn F (closedBall 0 1) → MapsTo F (closedBall 0 1) S →
      ∃ z ∈ sphere (0 : ℂ) 1, F z ≠ D.chart i (z, 0))
    {G : ℂ → N} (hG : IsDiscMap G) (hGS : G '' closedBall 0 1 ⊆ S) :
    ¬ D.rim i ⊆ G '' closedBall 0 1 := fun hrG => by
  obtain ⟨F, hF, hFG, hFa⟩ := exists_disc_of_mapsTo_disc hG
    (a := fun z => D.chart i (z, 0)) ((D.chart i).continuousOn.comp (by fun_prop) fun z hz =>
      D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)
    fun z hz => hrG (mem_image_of_mem _ hz)
  obtain ⟨z, hz, hne⟩ := he F hF (hFG.mono_right hGS)
  exact hne (hFa hz)

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- The caps lie in the surgered surface. -/
private theorem cap_subset_surgered {D₁ : DiscSystem h} {D₂ : DiscSystem fun x => -h x}
    (hgT : {x | g x = 0} = ({x | h x = 0} \ (D₁.slabs ∪ D₂.slabs)) ∪
      (D₁.zeros ∩ D₁.slabs) ∪ (D₂.zeros ∩ D₂.slabs)) :
    (∀ i b, D₁.cap i b ⊆ {x | g x = 0}) ∧ ∀ i b, D₂.cap i b ⊆ {x | g x = 0} :=
  ⟨fun i b _ hx => hgT.ge (Or.inl (Or.inr (D₁.iUnion_cap.le (mem_iUnion₂.2 ⟨i, b, hx⟩)))),
    fun i b _ hx => hgT.ge (Or.inr (D₂.iUnion_cap.le (mem_iUnion₂.2 ⟨i, b, hx⟩)))⟩

open DiscSystem in
/-- A sphere of the surgered surface with caps of essential rims of both sides gives an essential
band of the surface that is null on either side, and on the first within the surface and the
slabs. -/
theorem exists_band_of_mixed_sphere (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (D₁ : DiscSystem h)
    (D₂ : DiscSystem fun x => -h x) (hd : Disjoint D₁.slabs D₂.slabs)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hgreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hgT : {x | g x = 0} = ({x | h x = 0} \ (D₁.slabs ∪ D₂.slabs)) ∪
      (D₁.zeros ∩ D₁.slabs) ∪ (D₂.zeros ∩ D₂.slabs))
    {x₀ : N} (hx₀ : g x₀ = 0) (φ : connectedComponentIn {x | g x = 0} x₀ ≃ₜ TwoSphere)
    {i₁ : Fin D₁.card} {i₂ : Fin D₂.card} {b₁ b₂ : Bool}
    (hC₁ : D₁.cap i₁ b₁ ⊆ connectedComponentIn {x | g x = 0} x₀)
    (hC₂ : D₂.cap i₂ b₂ ⊆ connectedComponentIn {x | g x = 0} x₀)
    (he₁ : ∀ F : ℂ → N, ContinuousOn F (closedBall 0 1) →
      MapsTo F (closedBall 0 1) {x | h x = 0} →
        ∃ z ∈ sphere (0 : ℂ) 1, F z ≠ D₁.chart i₁ (z, 0))
    (he₂ : ∀ F : ℂ → N, ContinuousOn F (closedBall 0 1) →
      MapsTo F (closedBall 0 1) {x | -h x = 0} →
        ∃ z ∈ sphere (0 : ℂ) 1, F z ≠ D₂.chart i₂ (z, 0)) :
    ∃ β : Band h, β.IsEssential ∧
      β.IsNullIn (({x | h x = 0} ∪ D₁.slabs) ∩ {x | 0 ≤ h x}) ∧ β.IsNullIn {x | h x ≤ 0} := by
  classical
  have hS₂ : {x | -h x = 0} = {x | h x = 0} := Set.ext fun x => neg_eq_zero
  set S := {x | h x = 0}
  set T := {x | g x = 0}
  have hT : ∀ {x}, x ∈ T ↔
      x ∈ (S \ (D₁.slabs ∪ D₂.slabs)) ∪ (D₁.zeros ∩ D₁.slabs) ∪ (D₂.zeros ∩ D₂.slabs) :=
    fun {x} => by rw [hgT]
  have hSc : IsClosed S := isClosed_eq hh.continuous continuous_const
  obtain ⟨hCT₁, hCT₂⟩ := cap_subset_surgered hgT
  have hslabL := (slabs_eq_iUnion D₁ D₂).le
  have hLslab := fun j => (subset_iUnion (slabFamily D₁ D₂) j).trans (slabs_eq_iUnion D₁ D₂).ge
  set K := connectedComponentIn T x₀
  have hKT : K ⊆ T := connectedComponentIn_subset T x₀
  -- the patches of the caps in the component
  have hSlab₁ : IsClosed D₁.slabs := isClosed_iUnion_of_finite fun i => D₁.isClosed_slab i
  have hSlab₂ : IsClosed D₂.slabs := isClosed_iUnion_of_finite fun i => D₂.isClosed_slab i
  obtain ⟨c, hc, hci, hcl, hcU, hcd, hcc, -⟩ :=
    D₁.exists_capPatches hSlab₂.isOpen_compl (subset_compl_iff_disjoint_right.2 hd)
  obtain ⟨d, hdc, hdi, -, hdU, hdd, hdcap, -⟩ :=
    D₂.exists_capPatches hSlab₁.isOpen_compl (subset_compl_iff_disjoint_right.2 hd.symm)
  have hh1 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have hcT : ∀ q, MapsTo (c q) (ball 0 2) T := fun q z hz => by
    have hx := hcU q (mem_image_of_mem _ hz)
    by_cases hs : c q z ∈ D₁.slabs
    · exact hT.2 (Or.inl (Or.inr ⟨hx.2, hs⟩))
    · rcases hx.2 with ⟨h0, -⟩ | hm
      · exact hT.2 (Or.inl (Or.inl ⟨h0, fun h' => h'.elim hs hx.1⟩))
      · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hm
        exact absurd (he ▸ D₁.mem_slabs hp.1) hs
  let ι := {q : Fin D₁.card × Bool // D₁.cap q.1 q.2 ⊆ K}
  let κ := {q : Fin D₂.card × Bool // D₂.cap q.1 q.2 ⊆ K}
  have hcK : ∀ q : ι, MapsTo (c q.1) (ball 0 2) K := fun q => by
    have h0 : c q.1 0 ∈ K :=
      q.2 ((hcc q.1).le (mem_image_of_mem _ (mem_closedBall_self zero_le_one)))
    exact mapsTo_iff_image_subset.2 ((((convex_ball (0 : ℂ) 2).isPreconnected.image _
      (hc q.1).continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_ball_self two_pos)) (hcT q.1).image_subset).trans
          (connectedComponentIn_eq h0).ge)
  have hdK : ∀ q : κ, MapsTo (d q.1) (closedBall 0 1) K := fun q =>
    mapsTo_iff_image_subset.2 ((hdcap q.1).le.trans q.2)
  obtain ⟨q, hq, hqi, hql, hqK, hqd, hqc⟩ := exists_enclosingPatch hg hgreg hx₀ φ
    (ι := ι) (κ := κ) (fun q => c q.1) (fun q => hc q.1) (fun q => hci q.1) (fun q => hcl q.1)
    hcK (fun i j hij => hcd fun e => hij (Subtype.ext e)) (fun q => d q.1)
    (fun q => ⟨(hdc q.1).continuousOn.mono hh1, (hdi q.1).mono hh1⟩) hdK
    (fun i j hij => (hdd fun e => hij (Subtype.ext e)).mono (image_mono hh1) (image_mono hh1))
    (fun i j => disjoint_left.2 fun x hx hx' => (hcU i.1 hx).1
      (D₂.cap_subset_slabs _ _ ((hdcap j.1).le hx'))) ⟨(i₁, b₁), hC₁⟩
  have hQ : IsDiscMap q := ⟨hq.continuousOn.mono hh1, hqi.mono hh1⟩
  have hQK : MapsTo q (closedBall 0 1) K := hqK.mono_left hh1
  obtain ⟨G, hG, hGs, hGb⟩ := exists_compl_disc φ hQ hQK
  -- caps in the component
  have hcap₁ : ∀ x ∈ K, x ∈ D₁.slabs → x ∈ q '' ball 0 1 := fun x hx hs => by
    obtain ⟨i, b, hib⟩ := mem_iUnion₂.1 (D₁.iUnion_cap.ge ⟨by
      rcases hT.1 (hKT hx) with (h | h) | h
      · exact absurd (Or.inl hs) h.2
      · exact h.1
      · exact absurd h.2 (disjoint_left.1 hd hs), hs⟩)
    have hsub : D₁.cap i b ⊆ K := by
      rw [show K = connectedComponentIn T x from connectedComponentIn_eq hx]
      exact (D₁.isPreconnected_cap i b).subset_connectedComponentIn hib (hCT₁ i b)
    exact hqc ⟨(i, b), hsub⟩ ((hcc (i, b)).ge hib)
  have hcap₂ : ∀ x ∈ K, x ∈ D₂.slabs → x ∉ q '' ball 0 2 := fun x hx hs => by
    obtain ⟨i, b, hib⟩ := mem_iUnion₂.1 (D₂.iUnion_cap.ge ⟨by
      rcases hT.1 (hKT hx) with (h | h) | h
      · exact absurd (Or.inr hs) h.2
      · exact absurd hs (disjoint_left.1 hd h.2)
      · exact h.1, hs⟩)
    have hsub : D₂.cap i b ⊆ K := by
      rw [show K = connectedComponentIn T x from connectedComponentIn_eq hx]
      exact (D₂.isPreconnected_cap i b).subset_connectedComponentIn hib (hCT₂ i b)
    exact disjoint_right.1 (hqd ⟨(i, b), hsub⟩) ((hdcap (i, b)).ge hib)
  have hZ : ∀ x ∈ K, x ∉ D₁.slabs → x ∉ D₂.slabs → h x = 0 := fun x hx h1 h2 => by
    rcases hT.1 (hKT hx) with (h | h) | h
    exacts [h.1, absurd h.2 h1, absurd h.2 h2]
  have hoff : ∀ z ∈ sphere (0 : ℂ) 1, q z ∉ D₁.slabs ∪ D₂.slabs := by
    intro z hz hs
    have hz1 := hh1 (sphere_subset_closedBall hz)
    rcases hs with hs | hs
    · obtain ⟨w, hw, he⟩ := hcap₁ _ (hqK hz1) hs
      rw [hqi (ball_subset_ball one_le_two hw) hz1 he] at hw
      exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hz)
    · exact hcap₂ _ (hqK hz1) hs (mem_image_of_mem q hz1)
  -- the band
  have hann : {z : ℂ | ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} ⊆ ball 0 2 := fun z hz =>
    mem_ball_zero_iff.2 hz.2
  let A : Band g :=
    { toFun := q
      contMDiffOn := hq.mono hann
      injOn := hqi.mono hann
      exists_leftInverse := fun z hz => hql z (hann hz)
      map_eq_zero := fun z hz => hKT (hqK (hann hz)) }
  obtain ⟨β, hβ, -⟩ := A.exists_of_isOpen (h' := h) (hSlab₁.union hSlab₂).isOpen_compl
    (by rintro _ ⟨z, hz, rfl⟩; exact hoff z hz) fun x hx h0 => by
      rcases hT.1 h0 with (h' | h') | h'
      exacts [h'.1, absurd (Or.inl h'.2) hx, absurd (Or.inr h'.2) hx]
  replace hβ : EqOn β.toFun q (sphere 0 1) := hβ
  refine ⟨β, fun hn => ?_, ⟨q, hQ.continuousOn, fun z hz => ?_, hβ.symm⟩, ?_⟩
  · -- a null core would bound a disc swallowing the wall of an essential rim
    obtain ⟨F, hF, hFS, hFβ⟩ := (nullhomotopic_iff_exists_disc (Z := S) β.loop).1 hn
    replace hFβ : EqOn F q (sphere 0 1) := fun z hz =>
      (hFβ ⟨z, hz⟩).trans (hβ hz)
    obtain ⟨E, hE, hES, hEs, O, hO, hOS⟩ := exists_isDiscMap_level
      (hasPlaneCharts_regularLevel hh hreg) hF hFS
      fun v hv w hw e => hqi (hh1 (sphere_subset_closedBall hv))
        (hh1 (sphere_subset_closedBall hw)) (by rw [← hFβ hv, e, hFβ hw])
    rw [hEs, hFβ.image_eq] at hOS
    obtain ⟨OK, hOKo, hOK⟩ := exists_isOpen_component hg hgreg hx₀
    -- a point inside it near the core
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ sphere (0 : ℂ) 1, E u = q 1 := by
      obtain ⟨u, hu, e⟩ := (hEs.trans hFβ.image_eq).ge
        (mem_image_of_mem q (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp))
      exact ⟨u, hu, e⟩
    obtain ⟨_, ⟨hyO, hys⟩, w, hw, rfl⟩ := mem_closure_iff.1
      (hE.mem_closure_image_ball (mem_sphere_zero_iff_norm.1 hu).le)
      (OK ∩ (D₁.slabs ∪ D₂.slabs)ᶜ) (hOKo.inter (hSlab₁.union hSlab₂).isOpen_compl)
      (hu'.symm ▸ ⟨(hOK.ge (hqK (hh1 (by simp)))).1, hoff 1 (by simp)⟩)
    have hyS : E w ∈ S := hES (ball_subset_closedBall hw)
    have hyK : E w ∈ K := hOK.le ⟨hyO, hT.2 (Or.inl (Or.inl ⟨hyS, hys⟩))⟩
    have hyc : E w ∉ q '' sphere 0 1 := by
      rw [← hFβ.image_eq, ← hEs]
      rintro ⟨v, hv, e⟩
      rw [hE.injOn (sphere_subset_closedBall hv) (ball_subset_closedBall hw) e] at hv
      exact (mem_ball_zero_iff.1 hw).ne (mem_sphere_zero_iff_norm.1 hv)
    have key : ∀ (j : Fin D₁.card ⊕ Fin D₂.card) (r V : Set N),
        r ⊆ wallFamily D₁ D₂ j → ¬ r ⊆ E '' closedBall 0 1 → IsPreconnected V → V ⊆ K →
        Disjoint V (q '' sphere 0 1) → E w ∈ V → (V ∩ slabFamily D₁ D₂ j).Nonempty → False := by
      intro j r V hr hj hV hVK hVc hwV hVL
      refine hj (hr.trans ((wallFamily_eq D₁ D₂ j).le.trans
        (subset_of_side hSc hE.isCompact_image.isClosed ⟨O, hO, hOS⟩ ?_
          (pairwise_disjoint_slabFamily hd) (fun k => ?_) (fun k => disjoint_left.2 ?_) ?_ hV
          (hVK.trans hKT) hVc ⟨E w, hwV, mem_image_of_mem E (ball_subset_closedBall hw)⟩ hVL)))
      · rintro (i | i)
        exacts [D₁.isClosed_slab i, D₂.isClosed_slab i]
      · rw [← wallFamily_eq D₁ D₂ k]
        rcases k with i | i
        exacts [D₁.isPreconnected_wall i, D₂.isPreconnected_wall i]
      · rintro _ hk ⟨z, hz, rfl⟩
        exact hoff z hz (hLslab k hk)
      · intro x hx
        rcases hT.1 hx with (h' | h') | h'
        exacts [Or.inl h'.1, Or.inr (hslabL (Or.inl h'.2)), Or.inr (hslabL (Or.inr h'.2))]
    have hsplit : E w ∈ q '' ball 0 1 ∨ E w ∈ G '' ball 0 1 := by
      rw [hGb]
      by_cases hm : E w ∈ q '' closedBall 0 1
      · rw [← ball_union_sphere, image_union] at hm
        exact Or.inl (hm.resolve_right hyc)
      · exact Or.inr ⟨hyK, hm⟩
    rcases hsplit with hm | hm
    · refine key (.inl i₁) (D₁.rim i₁) _ (D₁.rim_subset_wall i₁)
        (not_rim_subset_disc D₁ he₁ hE hES.image_subset) ((convex_ball (0 : ℂ) 1).isPreconnected.image _
        (hQ.continuousOn.mono ball_subset_closedBall))
        ((hQK.mono_left ball_subset_closedBall).image_subset) (disjoint_left.2 ?_) hm ?_
      · rintro _ ⟨v, hv, rfl⟩ ⟨z, hz, e⟩
        rw [hQ.injOn (sphere_subset_closedBall hz) (ball_subset_closedBall hv) e] at hz
        exact (mem_ball_zero_iff.1 hv).ne (mem_sphere_zero_iff_norm.1 hz)
      · obtain ⟨x, hx⟩ := D₁.cap_nonempty i₁ b₁
        exact ⟨x, hcap₁ x (hC₁ hx) (D₁.cap_subset_slabs _ _ hx), D₁.cap_subset_slab i₁ b₁ hx⟩
    · refine key (.inr i₂) (D₂.rim i₂) _ (D₂.rim_subset_wall i₂)
        (not_rim_subset_disc D₂ he₂ hE (hES.image_subset.trans hS₂.ge)) ((convex_ball (0 : ℂ) 1).isPreconnected.image _
        (hG.continuousOn.mono ball_subset_closedBall))
        (hGb.le.trans sdiff_subset) ?_ hm ?_
      · rw [hGb]
        exact disjoint_sdiff_left.mono_right (image_mono sphere_subset_closedBall)
      · obtain ⟨x, hx⟩ := D₂.cap_nonempty i₂ b₂
        refine ⟨x, hGb.ge ⟨hC₂ hx, fun hxq => ?_⟩, D₂.cap_subset_slab i₂ b₂ hx⟩
        exact hcap₂ x (hC₂ hx) (D₂.cap_subset_slabs _ _ hx) (image_mono hh1 hxq)
  · -- the disc of the patch lies in the first side
    have hxK : q z ∈ K := hQK hz
    by_cases h1 : q z ∈ D₁.slabs
    · obtain ⟨i, b, hib⟩ := mem_iUnion₂.1 (D₁.iUnion_cap.ge ⟨by
        rcases hT.1 (hKT hxK) with (h' | h') | h'
        · exact absurd (Or.inl h1) h'.2
        · exact h'.1
        · exact absurd h'.2 (disjoint_left.1 hd h1), h1⟩)
      exact ⟨Or.inr h1, D₁.cap_subset_nonneg i b hib⟩
    · have h0 := hZ _ hxK h1 fun h2 => hcap₂ _ hxK h2 (mem_image_of_mem q (hh1 hz))
      exact ⟨Or.inl h0, h0.ge⟩
  · -- and the complementary disc in the second
    have hm : MapsTo q (sphere 0 1) (G '' closedBall 0 1) := fun z hz =>
      image_mono sphere_subset_closedBall (hGs.ge (mem_image_of_mem q hz))
    obtain ⟨F, hF, hFG, hFq⟩ := exists_disc_of_mapsTo_disc hG
      (hQ.continuousOn.mono sphere_subset_closedBall) hm
    refine ⟨F, hF, fun z hz => ?_, hFq.trans hβ.symm⟩
    have hx := hFG hz
    rw [← ball_union_sphere, image_union, hGb, hGs] at hx
    show h (F z) ≤ 0
    rcases hx with ⟨hxK, hn⟩ | ⟨v, hv, e⟩
    · by_cases h2 : F z ∈ D₂.slabs
      · obtain ⟨i, b, hib⟩ := mem_iUnion₂.1 (D₂.iUnion_cap.ge ⟨by
          rcases hT.1 (hKT hxK) with (h' | h') | h'
          · exact absurd (Or.inr h2) h'.2
          · exact absurd h2 (disjoint_left.1 hd h'.2)
          · exact h'.1, h2⟩)
        have h' := D₂.cap_subset_nonneg i b hib
        exact neg_nonneg.1 h'
      · exact (hZ _ hxK (fun h1 => hn (image_mono ball_subset_closedBall (hcap₁ _ hxK h1))) h2).le
    · have hs := hoff v hv
      rw [mem_union, not_or, e] at hs
      exact (hZ _ (e ▸ hQK (sphere_subset_closedBall hv)) hs.1 hs.2).le

open DiscSystem in
/-- A connected surface that has essential rims on both sides and is surgered along both systems
into a surface all whose loops are null is reducible. -/
theorem isReducible_of_loops_null (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hconn : IsPreconnected {x | h x = 0}) (D₁ : DiscSystem h) (D₂ : DiscSystem h₂)
    (hneg : ∀ x, h₂ x = -h x) (hd : Disjoint D₁.slabs D₂.slabs)
    (hw₁ : D₁.weight < (empty h).weight) (hw₂ : D₂.weight < (empty h₂).weight)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hgreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hgT : {x | g x = 0} = ({x | h x = 0} \ (D₁.slabs ∪ D₂.slabs)) ∪
      (D₁.zeros ∩ D₁.slabs) ∪ (D₂.zeros ∩ D₂.slabs))
    (hnull : ∀ γ : C(Circle, {x // g x = 0}), γ.Nullhomotopic) : IsReducible h := by
  classical
  obtain rfl : h₂ = fun x => -h x := funext hneg
  have hreg₂ : ∀ x, -h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => -h x) x ≠ 0 := fun x hx hd' =>
    hreg x (neg_eq_zero.1 hx) (neg_eq_zero.1 ((mfderiv_neg (f := h) (x := x)).symm.trans hd'))
  have hS₂ : {x | -h x = 0} = {x | h x = 0} := Set.ext fun x => neg_eq_zero
  set S := {x | h x = 0}
  set T := {x | g x = 0}
  set Z := S \ (D₁.slabs ∪ D₂.slabs)
  have hT : ∀ {x}, x ∈ T ↔ x ∈ Z ∪ (D₁.zeros ∩ D₁.slabs) ∪ (D₂.zeros ∩ D₂.slabs) :=
    fun {x} => by rw [hgT]
  have hTc : IsClosed T := isClosed_eq hg.continuous continuous_const
  -- the two systems as one family
  let J := Fin D₁.card ⊕ Fin D₂.card
  let a : J → ℂ → N := Sum.elim (fun i z => D₁.chart i (z, 0)) fun i z => D₂.chart i (z, 0)
  let r : J → Set N := Sum.elim D₁.rim D₂.rim
  let L : J → Set N := slabFamily D₁ D₂
  let W : J → Set N := wallFamily D₁ D₂
  let C : J → Bool → Set N := Sum.elim D₁.cap D₂.cap
  let H : J → Bool → Set N := Sum.elim D₁.half D₂.half
  let ess : J → Prop := fun j => ∀ F : ℂ → N, ContinuousOn F (closedBall 0 1) →
    MapsTo F (closedBall 0 1) S → ∃ z ∈ sphere (0 : ℂ) 1, F z ≠ a j z
  have hWL : ∀ j, W j = S ∩ L j := wallFamily_eq D₁ D₂
  have hWS : ∀ j, W j ⊆ S := fun j => (hWL j).le.trans inter_subset_left
  have hLd : Pairwise (Disjoint on L) := pairwise_disjoint_slabFamily hd
  have hWd : Pairwise (Disjoint on W) := fun i j hij => (hLd hij).mono
    ((hWL i).le.trans inter_subset_right) ((hWL j).le.trans inter_subset_right)
  have hslabL : D₁.slabs ∪ D₂.slabs ⊆ ⋃ j, L j := (slabs_eq_iUnion D₁ D₂).le
  have hCT : ∀ j b, C j b ⊆ T := by
    rintro (i | i) b
    exacts [(cap_subset_surgered hgT).1 i b, (cap_subset_surgered hgT).2 i b]
  have hCp : ∀ j b, IsPreconnected (C j b) := by
    rintro (i | i) b
    exacts [D₁.isPreconnected_cap i b, D₂.isPreconnected_cap i b]
  have hess : ∀ j, ess j → ∀ G : ℂ → N, IsDiscMap G → G '' closedBall 0 1 ⊆ S →
      ¬ r j ⊆ G '' closedBall 0 1 := by
    rintro (i | i) hj G hG hGS
    exacts [not_rim_subset_disc D₁ hj hG hGS, not_rim_subset_disc D₂ hj hG hGS]
  -- a component with caps of essential rims of both sides
  obtain ⟨k₁, hk₁⟩ := D₁.exists_essential_rim hh hreg hw₁
  obtain ⟨k₂, hk₂⟩ := D₂.exists_essential_rim hh.neg hreg₂ hw₂
  obtain ⟨x₀, hx₀, j₁, j₂, b₁, b₂, hj₁, hl₁, hj₂, hl₂, hC₁, hC₂⟩ :=
    exists_mixed_component (S := S) (T := T) (Z := Z) (r := r) (W := W) (H := H) (C := C)
      hconn hTc (fun x hx => exists_isOpen_component hg hgreg hx) ess Sum.isLeft
      (closure_minimal (fun x hx => hT.2 (Or.inl (Or.inl hx))) hTc)
      (fun x hx => by
        by_cases hxs : x ∈ D₁.slabs ∪ D₂.slabs
        · obtain ⟨j, hj⟩ := mem_iUnion.1 (hslabL hxs)
          exact Or.inr (mem_iUnion.2 ⟨j, (hWL j).ge ⟨hx, hj⟩⟩)
        · exact Or.inl (subset_closure ⟨hx, hxs⟩))
      (by rintro (i | i); exacts [D₁.isClosed_wall i, D₂.isClosed_wall i])
      hWS hWd
      (by rintro (i | i); exacts [D₁.rim_subset_wall i, D₂.rim_subset_wall i])
      (by
        rintro (i | i) <;>
          exact ⟨_, mem_image_of_mem _ (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp)⟩)
      (by rintro (i | i); exacts [D₁.isPreconnected_rim i, D₂.isPreconnected_rim i])
      hCT hCp (by rintro (i | i) b; exacts [D₁.cap_nonempty i b, D₂.cap_nonempty i b])
      (by
        rintro (i | i) x ⟨hx, hcl⟩
        · exact D₁.exists_cap_of_wall (disjoint_sdiff_left.mono_right subset_union_left) hx hcl
        · exact D₂.exists_cap_of_wall (disjoint_sdiff_left.mono_right subset_union_right) hx hcl)
      (by
        intro j hj
        simp only [ess, not_forall, not_exists, not_and, not_not] at hj
        obtain ⟨F, hF, hFS, hFa⟩ := hj
        obtain ⟨G, b, hG, hGS, hrG, hO, hH⟩ : ∃ (G : ℂ → N) (b : Bool), IsDiscMap G ∧
            G '' closedBall 0 1 ⊆ S ∧ r j ⊆ G '' closedBall 0 1 ∧
            (∃ O, IsOpen O ∧ O ∩ S = G '' closedBall 0 1 \ r j) ∧
            H j b ⊆ G '' closedBall 0 1 \ r j := by
          rcases j with i | i
          · exact D₁.exists_rim_disc hh hreg hF hFS hFa
          · have h2 := D₂.exists_rim_disc hh.neg hreg₂ hF (hS₂.symm ▸ hFS) hFa
            rwa [hS₂] at h2
        refine ⟨_, b, hG.isCompact_image.isClosed, hrG, hGS, hO, hH, fun k hk => ?_⟩
        refine disjoint_left.2 fun x hxk hxE => hess k hk G hG hGS ?_
        have hkj : k ≠ j := by
          rintro rfl
          obtain ⟨z, hz, hne⟩ := hk F hF hFS
          exact hne (hFa z hz)
        have hrW : ∀ j, r j ⊆ W j := by
          rintro (i | i)
          exacts [D₁.rim_subset_wall i, D₂.rim_subset_wall i]
        refine (subset_diff_of_meets hG.isCompact_image.isClosed hO ?_
          ((hrW k).trans (hWS k)) ((hWd hkj).mono (hrW k) (hrW j))
          ⟨x, hxk, hxE⟩).trans sdiff_subset
        rcases k with i | i
        exacts [D₁.isPreconnected_rim i, D₂.isPreconnected_rim i])
      (k₁ := .inl k₁) (k₂ := .inr k₂) hk₁ rfl
      (fun F hF hFS => hk₂ F hF (hS₂.symm ▸ hFS)) rfl
  obtain ⟨i₁, rfl⟩ := Sum.isLeft_iff.1 hl₁
  obtain ⟨i₂, rfl⟩ := Sum.isRight_iff.1 (by simpa using hl₂)
  obtain ⟨φ⟩ := nonempty_homeomorph_component_sphere hg hgreg hnull hx₀
  obtain ⟨β, hβ, ⟨F, hF, hFm, hFe⟩, hβ₂⟩ := exists_band_of_mixed_sphere hh hreg D₁ D₂ hd hg hgreg
    hgT hx₀ φ hC₁ hC₂ hj₁ fun F hF hFS => hj₂ F hF (hS₂ ▸ hFS)
  exact ⟨β, hβ, ⟨F, hF, fun z hz => (hFm hz).2, hFe⟩, hβ₂⟩

end WaldhausenSphere
