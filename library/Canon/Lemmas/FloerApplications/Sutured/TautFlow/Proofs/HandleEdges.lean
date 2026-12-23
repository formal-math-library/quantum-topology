/-
Connected edges of components pass back along a disc cut.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Compress
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.ConnectedEdges
import Canon.Other.Proofs.Lemmas.Topology.ClosedUnionConnected

/-!
# Connected edges along a disc cut

The edge of the cut side is the old edge off the band, capped by two discs with connected rims.
So if each component of the cut side has connected edge, so has each component of the side.

## Main results

* `FarFloer.Sutured.TautFlow.HasConnectedEdges.of_cut`
-/

noncomputable section

open Set Metric Filter Function Topology
open Canon Canon.Chartwise
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {k h₁ : N → ℝ} {τ : ℝ}

/-- The point of the chart over a point of the disc at the height of the handle, on one side. -/
def capPoint (τ s : ℝ) (w : ℂ) : ℂ × ℝ := (w, s * handleHeight τ w)

/-- A cap lies in the chart. -/
theorem capPoint_mem_cylinder (hτ : 0 < τ) {s : ℝ} (hs : |s| = 1) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) :
    capPoint τ s w ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ := by
  obtain ⟨h0, h1⟩ := handleHeight_mem hτ (mem_closedBall_zero_iff.1 hw)
  exact ⟨hw, abs_le.1 (by rw [capPoint, abs_mul, hs, one_mul, abs_of_pos h0]; exact h1)⟩

omit [T2Space N] in
/-- The caps are in the cut edge. -/
theorem eq_zero_capPoint (hc : IsHandleCut k e τ h₁) {s : ℝ} (hs : |s| = 1) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) : h₁ (e (capPoint τ s w)) = 0 := by
  have hτ := hc.pos
  have hw1 := mem_closedBall_zero_iff.1 hw
  obtain ⟨hθ0, hθ1⟩ := handleHeight_mem hτ hw1
  have hp := closedBall_prod_subset_source hc (capPoint_mem_cylinder hτ hs hw)
  have hge : 0 ≤ h₁ (e (capPoint τ s w)) :=
    (nonneg_cut_iff_height hc hp hw1).2 (le_of_eq (by
      rw [capPoint, abs_mul, hs, one_mul, abs_of_pos hθ0]))
  refine le_antisymm ?_ hge
  have hcont : ContinuousAt (fun t : ℝ => h₁ (e (w, t * (s * handleHeight τ w)))) 1 := by
    refine hc.contMDiff.continuous.continuousAt.comp
      (ContinuousAt.comp ?_ (continuousAt_const.prodMk (continuousAt_id.mul continuousAt_const)))
    simpa [capPoint] using e.continuousAt hp
  have hlim := hcont.continuousWithinAt (s := Iio 1)
  have hle := le_of_tendsto hlim (b := (0 : ℝ)) ?_
  · simpa [capPoint] using hle
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hlt : |t * (s * handleHeight τ w)| < handleHeight τ w := by
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hθ0, abs_of_pos ht.1]
    exact mul_lt_of_lt_one_left hθ0 ht.2
  have hpt : (w, t * (s * handleHeight τ w)) ∈ e.source :=
    closedBall_prod_subset_source hc ⟨hw, abs_le.1 (hlt.le.trans hθ1)⟩
  exact (not_le.1 fun h => hlt.not_ge ((nonneg_cut_iff_height hc hpt hw1).1 h)).le

variable [IsManifold (𝓡 3) ∞ N]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The cut edge is in the old edge off the caps. -/
theorem eq_zero_or_mem_cap (hc : IsHandleCut k e τ h₁) (he : IsMeridianChart k e)
    (hh₁ : IsCompactSide h₁) {y : N} (hy : h₁ y = 0) :
    k y = 0 ∨ ∃ s, |s| = 1 ∧ y ∈ e '' (capPoint τ s '' closedBall 0 1) := by
  by_cases hys : y ∈ e '' slab τ
  swap
  · exact .inl ((hc.eq_zero_iff y hys).1 hy)
  obtain ⟨p, hp, rfl⟩ := hys
  have hps := hc.slab_subset hp
  have hw1 : ‖p.1‖ ≤ 1 := (he.nonneg_iff hps).1 (hc.nonneg_of_nonneg he hy.ge)
  rcases hw1.lt_or_eq with hlt | heq
  swap
  · exact .inl ((he.eq_zero_iff p hps).2 heq)
  have hθ := handleHeight_mem hc.pos hw1
  rcases ((nonneg_cut_iff_height hc hps hw1).1 hy.ge).lt_or_eq with hgt | heq
  · -- above the cap the cut side has interior points only
    exfalso
    have hO : {q : ℂ × ℝ | q ∈ e.source ∧ ‖q.1‖ < 1 ∧ handleHeight τ q.1 < |q.2|} ∈ 𝓝 p := by
      have hcw : ContinuousAt (fun q : ℂ × ℝ => handleHeight τ q.1) p :=
        ((continuousOn_handleHeight (τ := τ)).continuousAt (mem_of_superset
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) ball_subset_closedBall)).comp
          continuousAt_fst
      exact inter_mem (e.open_source.mem_nhds hps) (inter_mem
        ((continuous_fst.norm.continuousAt (x := p)).eventually_lt continuousAt_const hlt)
        (hcw.eventually_lt continuous_snd.abs.continuousAt hgt))
    have hpos : e p ∈ interior {x | 0 ≤ h₁ x} := by
      rw [mem_interior_iff_mem_nhds, ← e.map_nhds_eq hps]
      exact mem_map.2 (mem_of_superset hO fun q hq =>
        (nonneg_cut_iff_height hc hq.1 hq.2.1.le).2 hq.2.2.le)
    exact (show 0 < h₁ (e p) from hh₁.interior_eq.le hpos).ne' hy
  · refine .inr ?_
    rcases le_total 0 p.2 with h | h
    · exact ⟨1, abs_one, p, ⟨p.1, mem_closedBall_zero_iff.2 hw1, Prod.ext rfl (by
        simp [capPoint, heq, abs_of_nonneg h])⟩, rfl⟩
    · exact ⟨-1, by simp, p, ⟨p.1, mem_closedBall_zero_iff.2 hw1, Prod.ext rfl (by
        simp [capPoint, heq, abs_of_nonpos h])⟩, rfl⟩

/-- The components of the side have connected edges if those of the cut side have. -/
theorem HasConnectedEdges.of_cut (H : HasConnectedEdges h₁) (hc : IsHandleCut k e τ h₁)
    (he : IsMeridianChart k e) (hk : IsCompactSide k) : HasConnectedEdges k := by
  have hτ := hc.pos
  have hh₁ : IsCompactSide h₁ := hc.isCompactSide he hk
  set X := {y | 0 ≤ k y}
  set X₁ := {y | 0 ≤ h₁ y}
  have hX₁ : X₁ ⊆ X := fun y hy => hc.nonneg_of_nonneg he hy
  set Bd := e '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ)
  have hsrc := closedBall_prod_subset_source hc
  have hcont : ContinuousOn e (closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ) := e.continuousOn.mono hsrc
  have hBdX : Bd ⊆ X := by
    rintro _ ⟨p, hp, rfl⟩
    exact (he.nonneg_iff (hsrc hp)).2 (mem_closedBall_zero_iff.1 hp.1)
  have hBdc : IsPreconnected Bd :=
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.prod isPreconnected_Icc).image e hcont
  have hBdk : IsClosed Bd :=
    (((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).image_of_continuousOn hcont).isClosed
  have hsph : IsPreconnected (sphere (0 : ℂ) 1) :=
    (isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_one).isPreconnected
  set Z := e '' (sphere (0 : ℂ) 1 ×ˢ Icc (-τ) τ)
  have hZs : sphere (0 : ℂ) 1 ×ˢ Icc (-τ) τ ⊆ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ :=
    Set.prod_mono sphere_subset_closedBall subset_rfl
  have hZc : IsPreconnected Z := (hsph.prod isPreconnected_Icc).image e (hcont.mono hZs)
  have hZk : Z ⊆ {y | k y = 0} := by
    rintro _ ⟨p, hp, rfl⟩
    exact (he.eq_zero_iff p (hsrc (hZs hp))).2 (mem_sphere_zero_iff_norm.1 hp.1)
  have hoff : ∀ y, k y = 0 → y ∉ Z → h₁ y = 0 := fun y hy hyZ => by
    refine (hc.eq_zero_iff y fun ⟨p, hp, hpy⟩ => hyZ ?_).2 hy
    subst hpy
    exact ⟨p, ⟨mem_sphere_zero_iff_norm.2 ((he.eq_zero_iff p (hc.slab_subset hp)).1 hy), hp.2⟩,
      rfl⟩
  -- the caps and their rims
  set cap : ℝ → Set N := fun s => e '' (capPoint τ s '' closedBall 0 1)
  have hcapc : ∀ s, ContinuousOn (capPoint τ s) (closedBall (0 : ℂ) 1) := fun s =>
    continuousOn_id.prodMk (continuousOn_const.mul continuousOn_handleHeight)
  have hcm : ∀ {s : ℝ}, |s| = 1 →
      capPoint τ s '' closedBall 0 1 ⊆ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ := fun hs =>
    image_subset_iff.2 fun w hw => capPoint_mem_cylinder hτ hs hw
  have hcapB : ∀ {s : ℝ}, |s| = 1 → cap s ⊆ Bd := fun hs => image_mono (hcm hs)
  have hcappre : ∀ {s : ℝ}, |s| = 1 → IsPreconnected (cap s) := fun hs =>
    (((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (hcapc _)).image e
      (hcont.mono (hcm hs)))
  have hcap0 : ∀ {s : ℝ}, |s| = 1 → cap s ⊆ {y | h₁ y = 0} := fun hs => by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact eq_zero_capPoint hc hs hw
  have hrim : ∀ {s : ℝ}, |s| = 1 →
      cap s ∩ {y | k y = 0} = e '' (capPoint τ s '' sphere 0 1) := fun {s} hs => by
    ext y
    constructor
    · rintro ⟨⟨_, ⟨w, hw, rfl⟩, rfl⟩, hy⟩
      exact ⟨_, ⟨w, mem_sphere_zero_iff_norm.2
        ((he.eq_zero_iff _ (hsrc (capPoint_mem_cylinder hτ hs hw))).1 hy), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨⟨_, ⟨w, sphere_subset_closedBall hw, rfl⟩, rfl⟩,
        (he.eq_zero_iff _ (hsrc (capPoint_mem_cylinder hτ hs (sphere_subset_closedBall hw)))).2
          (mem_sphere_zero_iff_norm.1 hw)⟩
  have hrimc : ∀ {s : ℝ}, |s| = 1 → IsPreconnected (cap s ∩ {y | k y = 0}) := fun hs => by
    rw [hrim hs]
    exact (hsph.image _ ((hcapc _).mono sphere_subset_closedBall)).image e
      (hcont.mono ((image_mono sphere_subset_closedBall).trans (hcm hs)))
  have hrimZ : ∀ {s : ℝ}, |s| = 1 → (cap s ∩ {y | k y = 0} ∩ Z).Nonempty := fun {s} hs => by
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    refine ⟨e (capPoint τ s 1), (hrim hs).ge ⟨_, ⟨1, h1, rfl⟩, rfl⟩, ?_⟩
    exact ⟨_, ⟨h1, (capPoint_mem_cylinder hτ hs (sphere_subset_closedBall h1)).2⟩, rfl⟩
  have hcapk : ∀ {s : ℝ}, |s| = 1 → IsClosed (cap s) := fun hs =>
    (((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hcapc _)).image_of_continuousOn
      (hcont.mono (hcm hs))).isClosed
  have hcapd : Disjoint (cap 1) (cap (-1)) := disjoint_left.2 <| by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨_, ⟨w', hw', rfl⟩, hee⟩
    have := e.injOn (hsrc (capPoint_mem_cylinder hτ (by simp) hw'))
      (hsrc (capPoint_mem_cylinder hτ abs_one hw)) hee
    simp only [capPoint, Prod.mk.injEq, one_mul, neg_mul] at this
    obtain ⟨rfl, h2⟩ := this
    linarith [(handleHeight_mem hτ (mem_closedBall_zero_iff.1 hw)).1]
  -- a component of the cut side: its old edge is preconnected
  have hkk : IsClosed {y | k y = 0} := isClosed_eq hk.contMDiff.continuous continuous_const
  have hold : ∀ z ∈ X₁, IsPreconnected
      (connectedComponentIn X₁ z ∩ {y | h₁ y = 0} ∩ {y | k y = 0}) := by
    intro z hz
    set E₁ := connectedComponentIn X₁ z ∩ {y | h₁ y = 0} with hE₁def
    have hE₁ : IsPreconnected E₁ := H z hz
    have hE₁k : IsClosed E₁ := by
      refine (closure_subset_iff_isClosed.1 ?_).inter
        (isClosed_eq hh₁.contMDiff.continuous continuous_const)
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hz))
        (closure_minimal (connectedComponentIn_subset _ _) hh₁.isCompact.isClosed)
    have hmeet : ∀ {s : ℝ}, |s| = 1 →
        IsPreconnected (E₁ ∩ cap s ∩ {y | k y = 0}) := fun {s} hs => by
      by_cases hne : (E₁ ∩ cap s).Nonempty
      · obtain ⟨y, hy, hys⟩ := hne
        have hsub : cap s ⊆ E₁ := fun x hx => ⟨connectedComponentIn_eq hy.1 ▸
          (hcappre hs).subset_connectedComponentIn hys (fun v hv => (hcap0 hs hv).ge) hx,
          hcap0 hs hx⟩
        rw [inter_eq_right.2 hsub]
        exact hrimc hs
      · rw [not_nonempty_iff_eq_empty.1 hne, empty_inter]
        exact isPreconnected_empty
    have hcover : E₁ ⊆ {y | k y = 0} ∪ cap (-1) ∪ cap 1 := fun y hy => by
      rcases eq_zero_or_mem_cap hc he hh₁ hy.2 with h | ⟨s, hs, h⟩
      · exact .inl (.inl h)
      · rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
        exacts [.inr h, .inl (.inr h)]
    have hm : |(-1 : ℝ)| = 1 := by simp
    have h₁' : IsPreconnected (E₁ ∩ ({y | k y = 0} ∪ cap (-1))) := by
      refine isPreconnected_of_union_of_inter (hE₁k.inter (hkk.union (hcapk hm)))
        (hE₁k.inter (hcapk abs_one)) ?_ ?_
      · rwa [← inter_union_distrib_left, inter_eq_left.2 hcover]
      · convert hmeet abs_one using 1
        ext y
        simp only [mem_inter_iff, mem_union]
        exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, h4⟩, h2.resolve_right fun h =>
          disjoint_left.1 hcapd h4 h⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, .inl h3⟩, h1, h2⟩⟩
    refine isPreconnected_of_union_of_inter (hE₁k.inter hkk) (hE₁k.inter (hcapk hm)) ?_ ?_
    · rwa [← inter_union_distrib_left]
    · convert hmeet hm using 1
      ext y
      simp only [mem_inter_iff]
      tauto
  intro x hx
  set C := connectedComponentIn X x
  by_cases hCB : (C ∩ Bd).Nonempty
  · -- the band lies in the component, and every edge point is joined to it
    obtain ⟨b, hbC, hbB⟩ := hCB
    have hBC : Bd ⊆ C := fun y hy => by
      rw [show C = connectedComponentIn X b from connectedComponentIn_eq hbC]
      exact hBdc.subset_connectedComponentIn hbB hBdX hy
    have hZE : Z ⊆ C ∩ {y | k y = 0} := fun y hy => ⟨hBC (image_mono hZs hy), hZk hy⟩
    have hz₀ : e ((1 : ℂ), τ) ∈ Z := ⟨_, ⟨by simp, by linarith, le_rfl⟩, rfl⟩
    refine isPreconnected_of_forall (e ((1 : ℂ), τ)) fun y hy => ?_
    by_cases hyZ : y ∈ Z
    · exact ⟨Z, hZE, hz₀, hyZ, hZc⟩
    have hy₁ : h₁ y = 0 := hoff y hy.2 hyZ
    set C₁ := connectedComponentIn X₁ y
    have hyC₁ : y ∈ C₁ := mem_connectedComponentIn hy₁.ge
    have hC₁C : C₁ ⊆ C := fun v hv => by
      rw [show C = connectedComponentIn X y from connectedComponentIn_eq hy.1]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hyC₁
        ((connectedComponentIn_subset _ _).trans hX₁) hv
    obtain ⟨s, hs, hsub⟩ : ∃ s, |s| = 1 ∧ cap s ⊆ C₁ := by
      by_contra! hno
      have hdisj : Disjoint C₁ Bd := disjoint_left.2 fun v hv hvB => by
        obtain ⟨p, hp, rfl⟩ := hvB
        have hw1 := mem_closedBall_zero_iff.1 hp.1
        have hθ := handleHeight_mem hτ hw1
        have ht := (nonneg_cut_iff_height hc (hsrc hp) hw1).1
          (connectedComponentIn_subset X₁ y hv :)
        obtain ⟨s, hs, hsp⟩ : ∃ s : ℝ, |s| = 1 ∧ p.2 = s * |p.2| := by
          rcases le_total 0 p.2 with h | h
          · exact ⟨1, abs_one, by rw [abs_of_nonneg h, one_mul]⟩
          · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
        refine hno s hs fun u hu => ?_
        set seg := e '' ((fun t : ℝ => ((p.1, s * t) : ℂ × ℝ)) '' Icc (handleHeight τ p.1) |p.2|)
        have hin : ∀ t ∈ Icc (handleHeight τ p.1) |p.2|,
            ((p.1, s * t) : ℂ × ℝ) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ := fun t ht' =>
          ⟨hp.1, abs_le.1 (by
            rw [abs_mul, hs, one_mul, abs_of_nonneg (hθ.1.le.trans ht'.1)]
            exact ht'.2.trans (abs_le.2 hp.2))⟩
        have hseg : seg ⊆ X₁ := by
          rintro _ ⟨_, ⟨t, ht', rfl⟩, rfl⟩
          exact (nonneg_cut_iff_height hc (hsrc (hin t ht')) hw1).2 (by
            rw [abs_mul, hs, one_mul, abs_of_nonneg (hθ.1.le.trans ht'.1)]
            exact ht'.1)
        have hsegc : IsPreconnected seg := (isPreconnected_Icc.image _ (by fun_prop)).image e
          (hcont.mono (image_subset_iff.2 hin))
        have hfoot : e (capPoint τ s p.1) ∈ C₁ := by
          rw [show C₁ = connectedComponentIn X₁ (e p) from connectedComponentIn_eq hv]
          refine hsegc.subset_connectedComponentIn ⟨_, ⟨|p.2|, ⟨ht, le_rfl⟩, rfl⟩, ?_⟩ hseg
            ⟨_, ⟨handleHeight τ p.1, ⟨le_rfl, ht⟩, rfl⟩, rfl⟩
          show e (p.1, s * |p.2|) = e p
          rw [← hsp]
        rw [show C₁ = connectedComponentIn X₁ (e (capPoint τ s p.1)) from
          connectedComponentIn_eq hfoot]
        exact (hcappre hs).subset_connectedComponentIn
          ⟨_, ⟨p.1, hp.1, rfl⟩, rfl⟩ (fun v hv => (hcap0 hs hv).ge) hu
      have := hh₁.locallyPathConnectedSpace
      obtain ⟨O, hO, hOC⟩ : ∃ O, IsOpen O ∧ O ∩ X₁ = C₁ := by
        obtain ⟨O, hO, hOc⟩ :=
          isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨y, hy₁.ge⟩ : X₁)))
        exact ⟨O, hO, by
          rw [show C₁ = connectedComponentIn X₁ y from rfl,
            connectedComponentIn_eq_image (show y ∈ X₁ from hy₁.ge), ← hOc,
            Subtype.image_preimage_coe, inter_comm]⟩
      have hC₁k : IsClosed C₁ := closure_subset_iff_isClosed.1
        (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure hyC₁)
          (closure_minimal (connectedComponentIn_subset _ _) hh₁.isCompact.isClosed))
      have hcov : C ⊆ (O \ Bd) ∪ C₁ᶜ := fun v hv => by
        by_cases hvC : v ∈ C₁
        · exact .inl ⟨(hOC.ge hvC).1, disjoint_left.1 hdisj hvC⟩
        · exact .inr hvC
      obtain ⟨v, hv, ⟨hvO, hvB⟩, hvC⟩ := isPreconnected_connectedComponentIn (O \ Bd) C₁ᶜ
        (hO.sdiff hBdk) hC₁k.isOpen_compl hcov
        ⟨y, hy.1, (hOC.ge hyC₁).1, disjoint_left.1 hdisj hyC₁⟩
        ⟨b, hbC, fun h => disjoint_left.1 hdisj h hbB⟩
      exact hvC (hOC.le ⟨hvO,
        ((nonneg_iff_cut hc he v).1 (connectedComponentIn_subset X x hv :)).resolve_right hvB⟩)
    obtain ⟨r, ⟨hr1, hr2⟩, hrZ⟩ := hrimZ hs
    refine ⟨Z ∪ (C₁ ∩ {v | h₁ v = 0} ∩ {v | k v = 0}), union_subset hZE
      fun v hv => ⟨hC₁C hv.1.1, hv.2⟩, .inl hz₀, .inr ⟨⟨hyC₁, hy₁⟩, hy.2⟩, ?_⟩
    exact hZc.union r hrZ ⟨⟨hsub hr1, hcap0 hs hr1⟩, hr2⟩ (hold y hy₁.ge)
  · -- the cut leaves the component alone
    rw [not_nonempty_iff_eq_empty] at hCB
    have hnB : ∀ v ∈ C, v ∉ Bd := fun v hv hvB => (hCB.subset ⟨hv, hvB⟩ : v ∈ (∅ : Set N))
    have hCX₁ : C ⊆ X₁ := fun v hv =>
      ((nonneg_iff_cut hc he v).1 (connectedComponentIn_subset X x hv :)).resolve_right (hnB v hv)
    have hC : C = connectedComponentIn X₁ x := Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx) hCX₁)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hCX₁ (mem_connectedComponentIn hx)))
        ((connectedComponentIn_subset _ _).trans hX₁))
    convert H x (hCX₁ (mem_connectedComponentIn hx)) using 1
    rw [← show C = connectedComponentIn {y | 0 ≤ h₁ y} x from hC]
    ext v
    refine ⟨fun hv => ⟨hv.1, hoff v hv.2 fun hvZ => hnB v hv.1 (image_mono hZs hvZ)⟩,
      fun hv => ⟨hv.1, ?_⟩⟩
    rcases eq_zero_or_mem_cap hc he hh₁ hv.2 with h | ⟨s, hs, h⟩
    · exact h
    · exact absurd (hcapB hs h) (hnB v hv.1)

end FarFloer.Sutured.TautFlow

end
