/-
A cut along a disc keeps the decomposition given by a system up to equivalence.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Caps
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Systems

/-!
# The step of surgery

Let the spheres of a system decompose a manifold.  A parallel copy of the sphere at the rim of a
meridian disc is put on the side away from the disc in place of that sphere, the spheres of the cut
system are added, and the copy is removed again: this is allowed as the piece between the copy and
the caps is trivial, for otherwise both outer pieces at the caps would be trivial, the piece cut by
the disc would be planar and hence trivial itself.

* `KneserMilnor.isEquivalent_handleCut`.
-/

open Set Metric Filter Function Topology TopManifold Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

universe u

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

private theorem isPreconnected_univ_S2 : IsPreconnected (univ : Set S2) := by
  rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
  exact isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1

/-- The line goes into a short interval about a point, keeping the sides. -/
private theorem exists_squeeze (a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∃ ψ : ℝ → ℝ, IsOpenEmbedding ψ ∧ ψ 0 = a ∧ (∀ t, |ψ t - a| < |r|) ∧
      (∀ t, 0 < t → 0 < (ψ t - a) / r) ∧ (∀ t, t < 0 → (ψ t - a) / r < 0) ∧
        range ψ = {s | |s - a| < |r|} := by
  set φ := orderIsoIooNegOneOne ℝ
  have h0 : (φ 0 : ℝ) = 0 := by simp [φ, orderIsoIooNegOneOne, Set.codRestrict]
  refine ⟨fun t => a + r * φ t, ?_, by simp [h0], fun t => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · exact ((Homeomorph.mulLeft₀ r hr).trans (Homeomorph.addLeft a)).isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp φ.toHomeomorph.isOpenEmbedding)
  · simp only [add_sub_cancel_left, abs_mul]
    exact mul_lt_of_lt_one_right (abs_pos.2 hr) (abs_lt.2 (φ t).2)
  · simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hr]
    exact h0 ▸ φ.strictMono ht
  · simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hr]
    exact h0 ▸ φ.strictMono ht
  · ext s
    constructor
    · rintro ⟨t, rfl⟩
      simp only [mem_ofPred_eq, add_sub_cancel_left, abs_mul]
      exact mul_lt_of_lt_one_right (abs_pos.2 hr) (abs_lt.2 (φ t).2)
    · intro hs
      have hmem : (s - a) / r ∈ Ioo (-1 : ℝ) 1 :=
        abs_lt.1 (by rw [abs_div, div_lt_one (abs_pos.2 hr)]; exact hs)
      refine ⟨φ.symm ⟨_, hmem⟩, ?_⟩
      simp only [OrderIso.apply_symm_apply]
      rw [mul_div_cancel₀ _ hr, add_sub_cancel]

/-- A collar squeezed about one of its levels is a bicollar. -/
private theorem isOpenEmbedding_squeeze {X : Type*} [TopologicalSpace X] {c : S2 × ℝ → X}
    (hc : IsOpenEmbedding c) {ψ : ℝ → ℝ} (hψ : IsOpenEmbedding ψ) :
    IsOpenEmbedding fun q : S2 × ℝ => c (q.1, ψ q.2) :=
  hc.comp (IsOpenEmbedding.id.prodMap hψ)

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- On the axis the cut function is negative between the centres of the caps and positive beyond
them. -/
private theorem sign_axis (hc : IsHandleCut h e τ h₁) {s : ℝ} (hs : |s| ≤ τ) :
    (handleHeight τ 0 < |s| → 0 < h₁ (e (0, s))) ∧
      (|s| < handleHeight τ 0 → h₁ (e (0, s)) < 0) := by
  have hτ := hc.pos
  set f : ℝ → ℝ := fun r => handleModel τ (0, r)
  have hf : Continuous f :=
    (contDiff_handleModel τ).continuous.comp (continuous_const.prodMk continuous_id)
  have hf0 : ∀ r, f r = 0 → |r| = handleHeight τ 0 := fun r hr =>
    ((handleModel_eq_zero_iff hτ (by simp)).1 hr).resolve_right fun h' => by simp at h'
  have hneg : f 0 < 0 := handleModel_neg 0
  have hpos : ∀ r, |r| = τ → 0 < f r := fun r hr => by
    simp [f, handleModel_of_le hτ (p := ((0 : ℂ), r)) hr.ge]
  have hsrc : ((0 : ℂ), s) ∈ e.source :=
    hc.slab_subset ⟨mem_closedBall_zero_iff.2 (by simpa using by linarith), abs_le.1 hs⟩
  have hiff := hc.pos_iff_chart _ hsrc
  have hiff0 := hc.eq_zero_iff_chart _ hsrc
  refine ⟨fun hσ => hiff.2 (show 0 < f s from ?_), fun hσ => ?_⟩
  · by_contra hle
    obtain ⟨r, hr, hr0⟩ : ∃ r, |s| ≤ |r| ∧ f r = 0 := by
      rcases le_total 0 s with h0 | h0
      · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (le_of_abs_le hs) hf.continuousOn
          ⟨not_lt.1 hle, (hpos τ (abs_of_pos hτ)).le⟩
        exact ⟨r, by rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hr.1)]; exact hr.1, hr0⟩
      · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (neg_le_of_abs_le hs) hf.continuousOn
          ⟨not_lt.1 hle, (hpos (-τ) (by rw [abs_neg, abs_of_pos hτ])).le⟩
        exact ⟨r, by rw [abs_of_nonpos h0, abs_of_nonpos (hr.2.trans h0)]; linarith [hr.2], hr0⟩
    linarith [hf0 r hr0]
  · have hlt : f s < 0 := by
      by_contra hle
      obtain ⟨r, hr, hr0⟩ : ∃ r, |r| ≤ |s| ∧ f r = 0 := by
        rcases le_total 0 s with h0 | h0
        · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc h0 hf.continuousOn
            ⟨hneg.le, not_lt.1 hle⟩
          exact ⟨r, by rw [abs_of_nonneg h0, abs_of_nonneg hr.1]; exact hr.2, hr0⟩
        · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' h0 hf.continuousOn
            ⟨hneg.le, not_lt.1 hle⟩
          exact ⟨r, by rw [abs_of_nonpos h0, abs_of_nonpos hr.2]; linarith [hr.1], hr0⟩
      linarith [hf0 r hr0]
    exact lt_of_le_of_ne (not_lt.1 fun hp => lt_asymm hlt (hiff.1 hp))
      fun hz => hlt.ne (hiff0.1 hz)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The new side is in the inside of the old one. -/
private theorem pos_of_cut_pos (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) {x : N}
    (hx : 0 < h₁ x) : 0 < h x := by
  by_cases hs : x ∈ e '' slab τ
  · obtain ⟨p, hp, rfl⟩ := hs
    refine (he.pos_iff p (hc.slab_subset hp)).2 ?_
    nlinarith [handleModel_le τ p, (hc.pos_iff_chart p (hc.slab_subset hp)).1 hx, norm_nonneg p.1]
  · exact (hc.pos_iff x hs).1 hx

/-- A sphere of the system off the rim is a sphere of the cut system. -/
private theorem component_cut_eq (hh : IsSphereSystem h) (he : IsMeridianChart h e)
    (hc : IsHandleCut h e τ h₁) {y : N} (hy : h y = 0)
    (hyS : y ∉ connectedComponentIn {z | h z = 0} (e (1, 0))) :
    connectedComponentIn {z | h₁ z = 0} y = connectedComponentIn {z | h z = 0} y := by
  set C := connectedComponentIn {z | h z = 0} y
  have hoff : ∀ z ∈ C, z ∉ e '' slab τ := by
    rintro _ hzC ⟨p, hp, rfl⟩
    refine hyS ?_
    rw [connectedComponentIn_eq (mem_sphere_of_mem_slab he hc hp
      (connectedComponentIn_subset {z | h z = 0} _ hzC)), ← connectedComponentIn_eq hzC]
    exact mem_connectedComponentIn hy
  have hCz : C ⊆ {z | h₁ z = 0} := fun z hz =>
    (hc.eq_zero_iff z (hoff z hz)).2 (connectedComponentIn_subset {z | h z = 0} _ hz)
  refine subset_antisymm (fun z hz => by_contra fun hzC => ?_)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hy) hCz)
  have hCc : IsClosed C := by
    refine closure_subset_iff_isClosed.1 (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hy)) ?_)
    exact (isClosed_eq hh.contMDiff.continuous continuous_const).closure_subset_iff.2
      (connectedComponentIn_subset _ _)
  have hslab : IsClosed (e '' slab τ) :=
    ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hc.slab_subset)).isClosed
  set U := interior {w | h w = 0 → w ∈ C} ∩ (e '' slab τ)ᶜ
  have hCU : ∀ w ∈ C, w ∈ U := fun w hw => ⟨mem_interior_iff_mem_nhds.2 (by
    rw [show C = connectedComponentIn {v | h v = 0} w from connectedComponentIn_eq hw]
    exact hh.eventually_mem_zeros (connectedComponentIn_subset {v | h v = 0} _ hw)), hoff w hw⟩
  obtain ⟨w, hwC₁, hwU, hwC⟩ := (isPreconnected_connectedComponentIn
    (x := y) (F := {v | h₁ v = 0})) U Cᶜ (isOpen_interior.inter hslab.isOpen_compl) hCc.isOpen_compl
    (fun w _ => by by_cases hw : w ∈ C <;> [exact .inl (hCU w hw); exact .inr hw])
    ⟨y, mem_connectedComponentIn (hCz (mem_connectedComponentIn hy)),
      hCU y (mem_connectedComponentIn hy)⟩ ⟨z, hz, hzC⟩
  exact hwC (interior_subset hwU.1 ((hc.eq_zero_iff w hwU.2).1
    (connectedComponentIn_subset {v | h₁ v = 0} _ hwC₁)))

variable {M : OrientedManifold.{u} 3} [CompactSpace M.carrier] [ConnectedSpace M.carrier]
  [SigmaCompactSpace N]

/-- The spheres of a cut system decompose the manifold as those of the system do. -/
theorem isEquivalent_handleCut {ι : N → M.carrier} (hι : IsOpenEmbedding ι)
    (hrange : range ι = manifoldInterior 3 M.carrier) (hh : IsSphereSystem h)
    (hG : IsDecomposition (spheresOf ι h)) (he : IsMeridianChart h e)
    (hc : IsHandleCut h e τ h₁) :
    IsDecomposition (spheresOf ι h₁) ∧ IsEquivalent (spheresOf ι h) (spheresOf ι h₁) := by
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.locallyPathConnectedSpace
  have : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace E3 N
  have hh₁ := hh.handleCut he hc
  have hτ := hc.pos
  obtain ⟨hσ0, hστ⟩ := handleHeight_mem hτ (show ‖(0 : ℂ)‖ ≤ 1 by simp)
  set σ := handleHeight τ 0
  set G := spheresOf ι h
  have hslab : ∀ (w : ℂ) (s : ℝ), ‖w‖ ≤ 1 + τ → |s| ≤ τ → (w, s) ∈ slab τ := fun w s hw hs =>
    ⟨mem_closedBall_zero_iff.2 hw, abs_le.1 hs⟩
  have hsrc : ∀ (w : ℂ) (s : ℝ), ‖w‖ ≤ 1 + τ → |s| ≤ τ → (w, s) ∈ e.source := fun w s hw hs =>
    hc.slab_subset (hslab w s hw hs)
  have haxis : ∀ s : ℝ, |s| ≤ τ → ((0 : ℂ), s) ∈ e.source ∧ 0 < h (e (0, s)) := fun s hs =>
    ⟨hsrc 0 s (by simp [hτ.le, add_nonneg]) hs,
      (he.pos_iff _ (hsrc 0 s (by simp [hτ.le, add_nonneg]) hs)).2 (by simp)⟩
  -- signs on connected parts
  have hpre : ∀ Z : Set M.carrier, IsOpen Z → IsPreconnected Z → IsPreconnected (Z ∩ range ι) :=
    fun Z hZo hZc =>
      hrange ▸ isPreconnected_inter_manifoldInterior M.isTopologicalManifold hZo hZc
  have hcut : ∀ (f : N → ℝ) (z : N), ι z ∈ cut (spheresOf ι f) ↔ f z ≠ 0 := fun f z => by
    rw [cut, mem_compl_iff, sUnion_spheresOf, hι.injective.mem_set_image]
    rfl
  -- the rim sphere, its collar, the parallel copy and the slab
  set S := connectedComponentIn {z | h z = 0} (e (1, 0))
  have hx₀ : h (e (1, 0)) = 0 :=
    (he.eq_zero_iff _ (hsrc 1 0 (by simp [hτ.le]) (by simp [hτ.le]))).2 (by simp)
  obtain ⟨c, hcc, hmid, hcs⟩ := hh.exists_collar_univ hx₀
  have hcneg : ∀ v t, 0 < t → h (c (v, t)) < 0 := fun v t ht =>
    not_le.1 fun hle => not_le.2 ht ((hcs v t).1.1 hle)
  have hcpos : ∀ v t, t < 0 → 0 < h (c (v, t)) := fun v t ht =>
    lt_of_le_of_ne ((hcs v t).1.2 ht.le) fun h0 => ht.ne ((hcs v t).2.1 h0.symm)
  have hcS : ∀ v, c (v, 0) ∈ S := fun v => hmid.subset ⟨v, rfl⟩
  obtain ⟨ψS, hψS, hψS0, hψSr, hψSp, hψSm, hψSrange⟩ :=
    exists_squeeze 0 (show (-1 : ℝ) ≠ 0 by norm_num)
  obtain ⟨ψT, hψT, hψT0, hψTr, hψTp, hψTm, hψTrange⟩ :=
    exists_squeeze 1 (show (1 : ℝ) ≠ 0 by norm_num)
  obtain ⟨ψL, hψL, hψL0, hψLr, -, -, hψLrange⟩ :=
    exists_squeeze (1 / 2) (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  simp only [sub_zero, abs_neg, abs_one, div_neg, div_one, neg_pos, Left.neg_neg_iff] at hψSr hψSp hψSm
  simp only [abs_one, div_one, sub_pos, sub_neg] at hψTr hψTp hψTm
  set T := ι '' range fun v => c (v, 1)
  set L := range fun q : S2 × ℝ => ι (c (q.1, ψL q.2))
  have hcL : IsOpenEmbedding fun q : S2 × ℝ => ι (c (q.1, ψL q.2)) :=
    hι.comp (isOpenEmbedding_squeeze hcc hψL)
  have hLeq : L = ι '' (c '' univ ×ˢ Ioo 0 1) := by
    refine subset_antisymm (range_subset_iff.2 fun q => ⟨_, ⟨(q.1, ψL q.2), ⟨trivial, ?_⟩, rfl⟩,
      rfl⟩) ?_
    · have := abs_lt.1 (hψLr q.2)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      exact ⟨by linarith, by linarith⟩
    · rintro _ ⟨_, ⟨⟨v, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩
      obtain ⟨r, hr⟩ : s ∈ range ψL := hψLrange.superset (by
        show |s - 1 / 2| < |(1 / 2 : ℝ)|
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      exact ⟨(v, r), by rw [← hr]⟩
  have hT : IsBicollared T := ⟨fun q => ι (c (q.1, ψT q.2)),
    hι.comp (isOpenEmbedding_squeeze hcc hψT), by
      simp only [hψT0]
      exact range_comp ι fun v => c (v, (1 : ℝ))⟩
  have hTneg : ∀ z, ι z ∈ T → h z < 0 := by
    rintro z ⟨_, ⟨v, rfl⟩, hv⟩
    exact hι.injective hv ▸ hcneg v 1 one_pos
  have hTι : T ⊆ range ι := image_subset_range _ _
  have hTd : ∀ R ∈ G, Disjoint T R := by
    rintro R ⟨x, -, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ hT' ⟨z, hz, rfl⟩
    exact (hTneg z hT').ne (connectedComponentIn_subset {z | h z = 0} _ hz)
  obtain ⟨hGp, heqp⟩ := hG.insert hT hTd
  have hGpc : ∀ z, ι z ∈ cut (Insert.insert T G) ↔ ι z ∉ T ∧ h z ≠ 0 := fun z => by
    rw [cut, sUnion_insert, compl_union, mem_inter_iff, mem_compl_iff]
    exact and_congr_right fun _ => hcut h z
  -- the piece at the disc
  set o := e (0, 0)
  have ho : 0 < h o := (haxis 0 (by simp [hτ.le])).2
  set P := connectedComponentIn (cut G) (ι o)
  have hPm : P ∈ cutComponents G := ⟨_, (hcut h o).2 ho.ne', rfl⟩
  obtain ⟨hPc, hPn, hPcut⟩ := cutComponents_spec hPm
  have hPo := hG.isSphereFamily.isOpen_of_mem hPm
  have hoP : ι o ∈ P := mem_connectedComponentIn ((hcut h o).2 ho.ne')
  have hPpos : ∀ z, ι z ∈ P → 0 < h z := fun z hz => pos_of_isPreconnected_preimage hι.isEmbedding
    hh.contMDiff.continuous (hpre P hPo hPc) (fun w hw => (hcut h w).1 (hPcut hw)) hoP hz ho
  have hsubP : ∀ C : Set N, IsPreconnected C → (∀ z ∈ C, 0 < h z) → (∃ z ∈ C, ι z ∈ P) →
      ι '' C ⊆ P := fun C hC hCpos ⟨z, hz, hzP⟩ => subset_of_mem_cutComponents hPm
    (hC.image ι hι.continuous.continuousOn)
    (by rintro _ ⟨w, hw, rfl⟩; exact (hcut h w).2 (hCpos w hw).ne') ⟨_, ⟨z, hz, rfl⟩, hzP⟩
  have hcyl : ι '' (e '' ball (0 : ℂ) 1 ×ˢ Icc (-τ) τ) ⊆ P := by
    have hs : ball (0 : ℂ) 1 ×ˢ Icc (-τ) τ ⊆ e.source := fun p hp =>
      hsrc p.1 p.2 (by linarith [mem_ball_zero_iff.1 hp.1]) (abs_le.2 hp.2)
    refine hsubP _ (((convex_ball _ _).isPreconnected.prod isPreconnected_Icc).image e
      (e.continuousOn.mono hs)) ?_ ⟨o, ⟨(0, 0), ⟨mem_ball_self one_pos, by simp [hτ.le]⟩, rfl⟩, hoP⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (he.pos_iff p (hs hp)).2 (mem_ball_zero_iff.1 hp.1)
  -- points of the plane of the disc in the collar
  have hev : ∀ᶠ r : ℝ in 𝓝 1, |r| ≤ 1 + τ ∧ e ((r : ℂ), 0) ∈ c '' univ ×ˢ Ioo (-1) 1 := by
    have hrad : ∀ᶠ r : ℝ in 𝓝 1, |r| ≤ 1 + τ :=
      continuous_abs.continuousAt.eventually (Iic_mem_nhds (by simp [hτ]))
    refine hrad.and (ContinuousAt.eventually_mem ?_ ((hcc.isOpenMap _
      (isOpen_univ.prod isOpen_Ioo)).mem_nhds ?_))
    · refine ContinuousAt.comp (g := e) ?_
        (Complex.continuous_ofReal.prodMk continuous_const).continuousAt
      exact e.continuousAt (by simpa using hsrc 1 0 (by simp [hτ.le]) (by simp [hτ.le]))
    · obtain ⟨v, hv⟩ := hmid.superset (mem_connectedComponentIn hx₀)
      exact ⟨(v, 0), ⟨trivial, by norm_num⟩, by simpa using hv⟩
  have hhalf : ∀ v s, s < 0 → ι (c (v, s)) ∈ P := by
    obtain ⟨r, hr, ⟨hrτ, ⟨v₀, s₀⟩, ⟨-, -⟩, hrc⟩⟩ :=
      ((show ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhdsLT zero_lt_one).and
        (nhdsWithin_le_nhds hev)).exists
    have hr1 : ‖((r : ℂ))‖ < 1 := by simp [abs_of_pos hr.1, hr.2]
    have hrP : ι (e ((r : ℂ), 0)) ∈ P := hcyl ⟨_, ⟨((r : ℂ), 0),
      ⟨mem_ball_zero_iff.2 hr1, by simp [hτ.le]⟩, rfl⟩, rfl⟩
    have hs₀ : s₀ < 0 := by
      have hp : 0 < h (c (v₀, s₀)) := hrc ▸ hPpos _ hrP
      exact lt_of_le_of_ne ((hcs v₀ s₀).1.1 hp.le) fun h0 => hp.ne' ((hcs v₀ s₀).2.2 h0)
    intro v s hs
    refine hsubP (c '' univ ×ˢ Iio 0)
      ((isPreconnected_univ_S2.prod isPreconnected_Iio).image c hcc.continuous.continuousOn) ?_
      ⟨_, ⟨(v₀, s₀), ⟨trivial, hs₀⟩, rfl⟩, hrc ▸ hrP⟩ ⟨_, ⟨(v, s), ⟨trivial, hs⟩, rfl⟩, rfl⟩
    rintro _ ⟨⟨w, r'⟩, ⟨-, hr'⟩, rfl⟩
    exact hcpos w r' hr'
  have hLs : ∀ v s, 0 < s → s < 1 → ι (c (v, s)) ∈ L := fun v s h0 h1 =>
    hLeq.superset ⟨_, ⟨(v, s), ⟨trivial, h0, h1⟩, rfl⟩, rfl⟩
  have hLpt : ∀ y ∈ L, ∃ v s, 0 < s ∧ s < 1 ∧ ι (c (v, s)) = y := by
    intro y hy
    obtain ⟨_, ⟨⟨v, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩ := hLeq.subset hy
    exact ⟨v, s, hs.1, hs.2, rfl⟩
  have hTs : ∀ v s, ι (c (v, s)) ∈ T → s = 1 := by
    rintro v s ⟨_, ⟨w, rfl⟩, hw⟩
    exact (congrArg Prod.snd (hcc.injective (hι.injective hw))).symm
  have hLc : IsPreconnected L := isPreconnected_range hcL.continuous
  have hLt : IsTrivialPiece L := isTrivialPiece_range hcL
  have hGpP : P ∈ cutComponents (Insert.insert T G) := by
    refine mem_cutComponents_of_closure_subset hPo hPc hPn (fun y hy => ?_)
      ((closure_subset_of_mem_cutComponents hG.isSphereFamily hPm).trans
        (union_subset_union_right _ (sUnion_mono (subset_insert _ _))))
    rw [cut, sUnion_insert, compl_union]
    exact ⟨fun hyT => by
      obtain ⟨z, rfl⟩ := hTι hyT
      exact lt_asymm (hPpos z hy) (hTneg z hyT), hPcut hy⟩
  have hclL : closure L ⊆ L ∪ (ι '' S ∪ T) := by
    refine (closure_minimal ?_ (((isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
      hcc.continuous).image hι.continuous).isClosed).trans ?_
    · exact hLeq.subset.trans (image_mono (image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)))
    rintro _ ⟨_, ⟨⟨v, s⟩, ⟨-, hs0, hs1⟩, rfl⟩, rfl⟩
    rcases hs0.eq_or_lt with rfl | hs0
    · exact .inr (.inl ⟨_, hcS v, rfl⟩)
    rcases hs1.eq_or_lt with rfl | hs1
    · exact .inr (.inr ⟨_, ⟨v, rfl⟩, rfl⟩)
    · exact .inl (hLs v s hs0 hs1)
  have hSG : ι '' S ∈ G := ⟨_, hx₀, rfl⟩
  have hLcut : L ⊆ cut (Insert.insert T G) := fun y hy => by
    obtain ⟨v, s, h0, h1, rfl⟩ := hLpt y hy
    exact (hGpc _).2 ⟨fun h' => h1.ne (hTs v s h'), (hcneg v s h0).ne⟩
  obtain ⟨v₁⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hLn : L.Nonempty := ⟨_, hLs v₁ (1 / 2) (by norm_num) (by norm_num)⟩
  have hLm : L ∈ cutComponents (Insert.insert T G) :=
    mem_cutComponents_of_closure_subset hcL.isOpen_range hLc hLn hLcut
      (hclL.trans (union_subset_union_right _ (union_subset
        (subset_sUnion_of_mem (mem_insert_of_mem _ hSG))
        (subset_sUnion_of_mem (mem_insert _ _)))))
  have hPL : P ≠ L := fun hPL => by
    obtain ⟨v, s, h0, h1, hvs⟩ := hLpt _ (hPL ▸ hoP)
    exact lt_asymm (hcneg v s h0) (hι.injective hvs ▸ ho)
  set cS : S2 × ℝ → M.carrier := fun q => ι (c (q.1, ψS q.2))
  have hcSe : IsOpenEmbedding cS := hι.comp (isOpenEmbedding_squeeze hcc hψS)
  have hcS0 : (range fun v => cS (v, 0)) = ι '' S := by
    rw [show S = range fun v => c (v, 0) from hmid.symm, ← range_comp]
    simp [cS, hψS0, Function.comp_def]
  have hcSs : ∀ y ∈ range cS, ∃ v s, |s| < 1 ∧ ι (c (v, s)) = y := by
    rintro _ ⟨q, rfl⟩
    exact ⟨q.1, _, hψSr q.2, rfl⟩
  have hGp' : range cS ⊆ cut (Insert.insert T G \ {ι '' S}) := by
    intro y hy hmem
    obtain ⟨v, s, hs, rfl⟩ := hcSs y hy
    obtain ⟨R, ⟨rfl | ⟨x, hx, rfl⟩, hne⟩, hR⟩ := hmem
    · have := hTs v s hR
      simp [this] at hs
    · have hR' := hι.injective.mem_set_image.1 hR
      obtain rfl := (hcs v s).2.1 (connectedComponentIn_subset {z | h z = 0} _ hR')
      exact hne (congrArg (ι '' ·)
        ((connectedComponentIn_eq hR').trans (connectedComponentIn_eq (hcS v)).symm))
  have hcSP : ∀ v t, 0 < t → cS (v, t) ∈ P := fun v t ht => hhalf v _ (hψSp t ht)
  have hcSL : ∀ v t, t < 0 → cS (v, t) ∈ L := fun v t ht =>
    hLs v _ (hψSm t ht) (lt_of_le_of_lt (le_abs_self _) (hψSr t))
  obtain ⟨hG', heq'⟩ := hGp.remove (mem_insert_of_mem _ hSG) hcSe hcS0 hGp' hGpP hLm hPL hcSP hcSL
    hLt
  set G' := Insert.insert T G \ {ι '' S}
  -- the piece of the new family at the disc
  set W := P ∪ L ∪ range cS
  have hWo : IsOpen W := (hPo.union hcL.isOpen_range).union hcSe.isOpen_range
  have hoff : ∀ R ∈ cutComponents (Insert.insert T G), Disjoint R (range fun v => cS (v, 0)) :=
    fun R hR => disjoint_left.2 fun y hyR hy =>
      (cutComponents_spec hR).2.2 hyR ⟨_, mem_insert_of_mem _ hSG, hcS0.subset hy⟩
  have hWc : IsPreconnected W := by
    rw [show W = P ∪ range cS ∪ L from union_right_comm P L (range cS)]
    exact IsPreconnected.union' ⟨cS (v₁, -1), .inr ⟨_, rfl⟩, hcSL _ _ (by norm_num)⟩
      (hPc.union' ⟨cS (v₁, 1), hcSP _ _ one_pos, ⟨_, rfl⟩⟩ (isPreconnected_range hcSe.continuous))
      hLc
  have hGsub : cut (Insert.insert T G) ⊆ cut G' := compl_subset_compl.2 (sUnion_mono sdiff_subset)
  have hTS : T ≠ ι '' S := fun h' => (hTd _ hSG).ne_of_mem ((h' ▸ (⟨_, hcS v₁, rfl⟩ : ι (c (v₁, 0)) ∈ ι '' S)))
    ⟨_, hcS v₁, rfl⟩ rfl
  have hTG' : T ∈ G' := ⟨mem_insert _ _, hTS⟩
  have hWm : W ∈ cutComponents G' := by
    refine mem_cutComponents_of_closure_subset hWo hWc ⟨_, .inl (.inl hoP)⟩
      (union_subset (union_subset ((cutComponents_spec hGpP).2.2.trans hGsub)
        (hLcut.trans hGsub)) hGp') ?_
    have hS' : ι '' S ⊆ range cS := by
      rw [← hcS0]
      exact range_subset_iff.2 fun v => mem_range_self _
    have hT' : T ⊆ ⋃₀ G' := subset_sUnion_of_mem hTG'
    rw [closure_union, closure_union]
    refine union_subset (union_subset ?_ ?_) ?_
    · refine (closure_subset_of_mem_cutComponents hG.isSphereFamily hPm).trans (union_subset
        (fun y hy => .inl (.inl (.inl hy))) (sUnion_subset fun R hR => ?_))
      by_cases hRS : R = ι '' S
      · exact hRS ▸ fun y hy => .inl (.inr (hS' hy))
      · exact fun y hy => .inr ⟨R, ⟨mem_insert_of_mem _ hR, hRS⟩, hy⟩
    · exact hclL.trans (union_subset (fun y hy => .inl (.inl (.inr hy)))
        (union_subset (fun y hy => .inl (.inr (hS' hy))) (hT'.trans subset_union_right)))
    · refine (closure_minimal ?_ (((isCompact_univ.prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image hcc.continuous).image
          hι.continuous).isClosed).trans ?_
      · intro y hy
        obtain ⟨v, s, hs, rfl⟩ := hcSs y hy
        exact ⟨_, ⟨(v, s), ⟨trivial, abs_le.1 hs.le⟩, rfl⟩, rfl⟩
      rintro _ ⟨_, ⟨⟨v, s⟩, ⟨-, hs0, hs1⟩, rfl⟩, rfl⟩
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · exact .inl (.inl (.inl (hhalf v s hs)))
      · exact .inl (.inr (hS' ⟨_, hcS v, rfl⟩))
      rcases hs1.eq_or_lt with rfl | hs1
      · exact .inr (hT' ⟨_, ⟨v, rfl⟩, rfl⟩)
      · exact .inl (.inl (.inr (hLs v s hs hs1)))
  have hWtriv : IsTrivialPiece P → IsTrivialPiece W := fun ⟨g, hg⟩ => by
    obtain ⟨g', hg', -⟩ := exists_merge (Y := S3) .of_chartedSpace_euclideanSpace hPo
      hcL.isOpen_range (pairwiseDisjoint_cutComponents hGpP hLm hPL) hg hLt hcSe hcSP hcSL
      (hoff P hGpP) (hoff L hLm)
    exact ⟨g', hg'⟩
  -- the spheres of the cut are added
  have hold : ∀ R ∈ G', R ≠ T → R ∈ spheresOf ι h₁ := by
    rintro R ⟨hR, hRS⟩ hRT
    obtain ⟨x, hx, rfl⟩ := hR.resolve_left hRT
    have hxS : x ∉ S := fun hxS => hRS (by rw [mem_singleton_iff, ← connectedComponentIn_eq hxS])
    refine ⟨x, ?_, congrArg (ι '' ·) (component_cut_eq hh he hc hx hxS)⟩
    exact connectedComponentIn_subset {z | h₁ z = 0} x
      (component_cut_eq hh he hc hx hxS ▸ mem_connectedComponentIn hx)
  have hfam₁ := hh₁.isSphereFamily hι
  have hT₁ : ∀ R ∈ spheresOf ι h₁, Disjoint R T := by
    rintro R ⟨x, -, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hT'
    exact not_le.2 (hTneg z hT')
      (nonneg_of_cut_eq_zero he hc (connectedComponentIn_subset {z | h₁ z = 0} _ hz))
  obtain ⟨hF₁, heq₁⟩ := hG'.union hfam₁ fun R hR R' hR' hne => by
    by_cases hR'T : R' = T
    · exact hR'T ▸ hT₁ R hR
    · exact hfam₁.pairwiseDisjoint hR (hold R' hR' hR'T) hne
  have hset : G' ∪ spheresOf ι h₁ = Insert.insert T (spheresOf ι h₁) := by
    refine subset_antisymm (union_subset (fun R hR => ?_) (subset_insert _ _))
      (insert_subset (.inl hTG') subset_union_right)
    by_cases hRT : R = T
    exacts [hRT ▸ mem_insert _ _, mem_insert_of_mem _ (hold R hR hRT)]
  rw [hset] at hF₁ heq₁
  set F₁ := Insert.insert T (spheresOf ι h₁)
  have hcut₁ : ∀ z, ι z ∈ cut F₁ ↔ ι z ∉ T ∧ h₁ z ≠ 0 := fun z => by
    rw [cut, sUnion_insert, compl_union, mem_inter_iff, mem_compl_iff]
    exact and_congr_right fun _ => hcut h₁ z
  have hG'cut : cut F₁ ⊆ cut G' :=
    compl_subset_compl.2 (sUnion_mono fun R hR => hset.subset (.inl hR))
  have hrest : cutComponents G' \ {W} ⊆ cutComponents F₁ := by
    rintro C ⟨hC, hCW⟩
    obtain ⟨hCc, hCn, hCcut⟩ := cutComponents_spec hC
    refine mem_cutComponents_of_closure_subset (hG'.isSphereFamily.isOpen_of_mem hC) hCc hCn
      (fun y hy => ?_) ((closure_subset_of_mem_cutComponents hG'.isSphereFamily hC).trans
        (union_subset_union_right _ (sUnion_mono fun R hR => hset.subset (.inl hR))))
    have hyW : y ∉ W := fun hyW => hCW (pairwiseDisjoint_cutComponents.elim hC hWm
      (not_disjoint_iff.2 ⟨y, hy, hyW⟩))
    rw [cut, sUnion_insert, compl_union]
    refine ⟨fun hyT => hCcut hy ⟨T, hTG', hyT⟩, ?_⟩
    rw [mem_compl_iff, sUnion_spheresOf]
    rintro ⟨z, hz, rfl⟩
    rcases (nonneg_of_cut_eq_zero he hc hz).lt_or_eq with hlt | heq
    · obtain ⟨p, hp, rfl⟩ : z ∈ e '' slab τ :=
        by_contra fun hs => hlt.ne' ((hc.eq_zero_iff z hs).1 hz)
      exact hyW (.inl (.inl (hcyl ⟨_, ⟨p, ⟨mem_ball_zero_iff.2
        ((he.pos_iff p (hc.slab_subset hp)).1 hlt), hp.2⟩, rfl⟩, rfl⟩)))
    · by_cases hzS : z ∈ S
      · exact hyW (.inr (by
          obtain ⟨v, rfl⟩ := hmid.superset hzS
          exact ⟨(v, 0), by simp [cS, hψS0]⟩))
      · refine hCcut hy ⟨_, ⟨mem_insert_of_mem _ ⟨z, heq.symm, rfl⟩, fun h' => hzS ?_⟩,
          mem_image_of_mem ι (mem_connectedComponentIn heq.symm)⟩
        exact (image_injective.2 hι.injective h').subset (mem_connectedComponentIn heq.symm)
  have hinner : ∀ y ∈ cut F₁, y ∈ W →
      connectedComponentIn (cut F₁) y ∈ cutComponents F₁ ∧
        connectedComponentIn (cut F₁) y ∉ cutComponents G' \ {W} := fun y hy hyW =>
    ⟨⟨y, hy, rfl⟩, fun h' => h'.2 (pairwiseDisjoint_cutComponents.elim h'.1 hWm
      (not_disjoint_iff.2 ⟨y, mem_connectedComponentIn hy, hyW⟩))⟩
  -- the piece between the copy and the caps
  have ho₁ : h₁ o < 0 := (sign_axis hc (by simp [hτ.le])).2 (by simpa using hσ0)
  have hnT : ∀ z, 0 ≤ h z → ι z ∉ T := fun z hz hT' => not_le.2 (hTneg z hT') hz
  have hocut : ι o ∈ cut F₁ := (hcut₁ o).2 ⟨hnT o ho.le, ho₁.ne⟩
  set R := connectedComponentIn (cut F₁) (ι o)
  obtain ⟨hRm, hRW⟩ := hinner _ hocut (.inl (.inl hoP))
  have hRo := hF₁.isSphereFamily.isOpen_of_mem hRm
  have hLR : L ⊆ R := by
    obtain ⟨δ, hδ, hδsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)) hev)
    set r := (1 + δ) / 2
    have hr1 : 1 < r ∧ r < δ := ⟨by simp [r]; linarith [show 1 < δ from hδ],
      by simp [r]; linarith [show 1 < δ from hδ]⟩
    have hrho : ∀ s ∈ Icc (0 : ℝ) r, ((s : ℂ), (0 : ℝ)) ∈ slab τ := fun s hs => by
      refine hslab _ _ ?_ (by simp [hτ.le])
      rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
      rcases le_or_gt s 1 with h' | h'
      · linarith
      · exact (le_abs_self s).trans (hδsub ⟨h', hs.2.trans_lt hr1.2⟩).1
    have hout : ∀ s, 1 < s → s ≤ r → ∃ v t, 0 < t ∧ t < 1 ∧ c (v, t) = e ((s : ℂ), 0) := by
      intro s hs1 hsr
      obtain ⟨-, ⟨v, t⟩, ⟨-, -, ht⟩, hvt⟩ := hδsub ⟨hs1, hsr.trans_lt hr1.2⟩
      refine ⟨v, t, not_le.1 fun ht0 => ?_, ht, hvt⟩
      have := (he.nonneg_iff (hc.slab_subset (hrho s ⟨by linarith, hsr⟩))).1
        (hvt ▸ (hcs v t).1.2 ht0)
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ s)] at this
      linarith
    set seg := (fun s : ℝ => ι (e ((s : ℂ), 0))) '' Icc 0 r
    have hseg : seg ⊆ cut F₁ := by
      rintro _ ⟨s, hs, rfl⟩
      refine (hcut₁ _).2 ⟨?_, fun h0 => (handleModel_neg (τ := τ) (s : ℂ)).ne
        ((hc.eq_zero_iff_chart _ (hc.slab_subset (hrho s hs))).1 h0)⟩
      rcases le_or_gt s 1 with h' | h'
      · refine hnT _ ((he.nonneg_iff (hc.slab_subset (hrho s hs))).2 ?_)
        rwa [Complex.norm_real, Real.norm_of_nonneg hs.1]
      · obtain ⟨v, t, -, ht, hvt⟩ := hout s h' hs.2
        intro hT'
        rw [← hvt] at hT'
        exact ht.ne (hTs v t hT')
    have hsR : seg ⊆ R := (isPreconnected_Icc.image _ (hι.continuous.comp_continuousOn
      ((e.continuousOn.comp (Complex.continuous_ofReal.prodMk continuous_const).continuousOn
        fun s hs => hc.slab_subset (hrho s hs))))).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 (by linarith [hr1.1]), by simp [o]⟩ hseg
    obtain ⟨v, t, ht0, ht1, hvt⟩ := hout r hr1.1 le_rfl
    refine subset_of_mem_cutComponents hRm hLc (fun y hy => ?_)
      ⟨_, hLs v t ht0 ht1, hsR ⟨r, right_mem_Icc.2 (by linarith [hr1.1]), by rw [hvt]⟩⟩
    obtain ⟨v', s', h0, h1, rfl⟩ := hLpt y hy
    exact (hcut₁ _).2 ⟨fun h' => h1.ne (hTs v' s' h'),
      fun hz => not_le.2 (hcneg v' s' h0) (nonneg_of_cut_eq_zero he hc hz)⟩
  have hRt : IsTrivialPiece R := by
    by_contra hR
    have hPnt : ¬ IsTrivialPiece P := fun hPt => hR
      (hG'.isTrivialPiece_of_inner hF₁ heq₁ hrest (hWtriv hPt) hRm hRW)
    -- the outer pieces at the caps are trivial
    have hend : ∀ s, |s| = τ → 0 < h₁ (e (0, s)) ∧ ι (e (0, s)) ∈ cut F₁ ∧
        IsTrivialPiece (connectedComponentIn (cut F₁) (ι (e (0, s)))) := by
      intro s hs
      have hpos : 0 < h₁ (e (0, s)) := (hc.pos_iff_chart _ (haxis s hs.le).1).2 (by
        rw [handleModel_of_le hτ (p := ((0 : ℂ), s)) hs.ge]
        simp)
      have hscut : ι (e (0, s)) ∈ cut F₁ :=
        (hcut₁ _).2 ⟨hnT _ (haxis s hs.le).2.le, hpos.ne'⟩
      obtain ⟨hm, hW'⟩ := hinner _ hscut (.inl (.inl (hcyl ⟨_, ⟨(0, s),
        ⟨mem_ball_self one_pos, abs_le.1 hs.le⟩, rfl⟩, rfl⟩)))
      refine ⟨hpos, hscut, (hG'.isTrivialPiece_or_of_inner hF₁ heq₁ hWm hrest hm hRm ?_ hW'
        hRW).resolve_right hR⟩
      intro heqR
      refine lt_asymm ho₁ (pos_of_isPreconnected_preimage hι.isEmbedding
        hh₁.contMDiff.continuous (hpre R hRo (cutComponents_spec hRm).1)
        (fun w hw => ((hcut₁ w).1 ((cutComponents_spec hRm).2.2 hw)).2)
        (heqR.subset (mem_connectedComponentIn hscut)) (mem_connectedComponentIn hocut) hpos)
    -- their pieces are planar and have compact closures
    have hpl : ∀ s, |s| = τ → IsPlanar (piece h₁ (e (0, s))) ∧
        ι '' piece h₁ (e (0, s)) ⊆ closure (connectedComponentIn (cut F₁) (ι (e (0, s)))) ∧
        closure (connectedComponentIn (cut F₁) (ι (e (0, s)))) ⊆ range ι := by
      intro s hs
      obtain ⟨hpos, hscut, htriv⟩ := hend s hs
      set Z := connectedComponentIn (cut F₁) (ι (e (0, s)))
      have hZm : Z ∈ cutComponents F₁ := ⟨_, hscut, rfl⟩
      have hZo := hF₁.isSphereFamily.isOpen_of_mem hZm
      have hOZ : ∀ z ∈ connectedComponentIn {w | 0 < h₁ w} (e (0, s)), ι z ∈ Z := by
        intro z hz
        refine subset_of_mem_cutComponents hZm
          (isPreconnected_connectedComponentIn.image ι hι.continuous.continuousOn) ?_
          ⟨_, ⟨_, mem_connectedComponentIn hpos, rfl⟩, mem_connectedComponentIn hscut⟩
          ⟨z, hz, rfl⟩
        rintro _ ⟨w, hw, rfl⟩
        have hw' : 0 < h₁ w := connectedComponentIn_subset {w | 0 < h₁ w} _ hw
        exact (hcut₁ w).2 ⟨hnT w (pos_of_cut_pos he hc hw').le, hw'.ne'⟩
      obtain ⟨f, hf⟩ := htriv.exists_openEmbedding_space hZo fun g hg huniv => by
        have hcpt : IsCompact Z := by
          rw [isCompact_iff_compactSpace]
          exact ((Equiv.ofBijective (Z.domRestrict g) ⟨hg.1.injective, fun y => by
            obtain ⟨x, hx, rfl⟩ := huniv.superset (mem_univ y)
            exact ⟨⟨x, hx⟩, rfl⟩⟩).toHomeomorphOfIsInducing hg.1.isInducing).symm.compactSpace
        have hall : Z = univ := (isClopen_iff.1 ⟨hcpt.isClosed, hZo⟩).resolve_left
          (cutComponents_spec hZm).2.1.ne_empty
        exact (cutComponents_spec hZm).2.2 (hall ▸ mem_univ (ι (c (v₁, 1))))
          ⟨T, mem_insert _ _, _, ⟨v₁, rfl⟩, rfl⟩
      set O := connectedComponentIn {w | 0 < h₁ w} (e (0, s))
      have hO : IsOpen O := (isOpen_lt continuous_const hh₁.contMDiff.continuous).connectedComponentIn
      have hfi := injOn_iff_injective.2 hf.injective
      have hfO : IsOpenEmbedding (O.domRestrict (f ∘ ι)) := isOpenEmbedding_domRestrict hO
        ((continuousOn_iff_continuous_domRestrict.2 hf.continuous).comp hι.continuous.continuousOn
          hOZ) (hfi.comp hι.injective.injOn hOZ) fun V hV hVo => by
          rw [image_comp]
          exact isOpen_image_of_domRestrict hf (image_subset_iff.2 fun z hz => hOZ z (hV hz))
            (hι.isOpenMap V hVo)
      refine ⟨hh₁.isPlanar_piece hpos hfO, ?_, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        have hposZ : ∀ w ∈ piece h₁ (e (0, s)), 0 < h₁ w → ι w ∈ Z := fun w hw hw0 =>
          hOZ w ((hh₁.connectedComponentIn_pos_eq hpos hw hw0).subset (mem_connectedComponentIn hw0))
        have hz0 : 0 ≤ h₁ z := connectedComponentIn_subset {w | 0 ≤ h₁ w} _ hz
        rcases hz0.lt_or_eq with h0 | h0
        · exact subset_closure (hposZ z hz h0)
        obtain ⟨d, hd, hdmid, hds⟩ := hh₁.exists_collar_univ h0.symm
        obtain ⟨v, hv⟩ := hdmid.superset (mem_connectedComponentIn h0.symm)
        have hhalf' : ∀ t ≤ 0, d (v, t) ∈ piece h₁ (e (0, s)) := fun t ht => by
          rw [piece, connectedComponentIn_eq hz]
          refine ((isPreconnected_singleton.prod isPreconnected_Iic).image d
            hd.continuous.continuousOn).subset_connectedComponentIn
            ⟨(v, 0), ⟨rfl, le_rfl⟩, hv⟩ ?_ ⟨(v, t), ⟨rfl, ht⟩, rfl⟩
          rintro _ ⟨⟨w, t'⟩, ⟨-, ht'⟩, rfl⟩
          exact (hds w t').1.2 ht'
        have hlim : Tendsto (fun t => ι (d (v, t))) (𝓝[<] 0) (𝓝 (ι z)) :=
          hv ▸ ((hι.continuous.comp (hd.continuous.comp (continuous_const.prodMk
            continuous_id))).tendsto 0).mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hposZ _ (hhalf' t (le_of_lt ht)) (lt_of_le_of_ne ((hds v t).1.2 (le_of_lt ht))
          fun h' => ht.ne ((hds v t).2.1 h'.symm))
      · refine (closure_subset_of_mem_cutComponents hF₁.isSphereFamily hZm).trans
          (union_subset (fun y hy => ?_) ?_)
        · have : Nonempty Z := ⟨⟨y, hy⟩⟩
          rw [hrange]
          exact fun {_} => notMem_boundary_of_mem_source
            ((hZo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans
              (hf.toOpenPartialHomeomorph _)) (by simp [hy])
        · rw [sUnion_insert, sUnion_spheresOf]
          exact union_subset hTι (image_subset_range _ _)
    -- the sphere of the upper cap separates
    have hne : piece h₁ (e (0, τ)) ≠ piece h₁ (e (0, -τ)) := by
      intro hpieces
      have hzero : ∀ s, |s| = σ → h₁ (e (0, s)) = 0 := fun s hs =>
        (hc.eq_zero_iff_chart _ (haxis s (hs.le.trans hστ)).1).2
          ((handleModel_eq_zero_iff hτ (by simp)).2 (.inl hs))
      set a := e (0, σ)
      set S₁ := connectedComponentIn {z | h₁ z = 0} a
      obtain ⟨d, hd, hdmid, hds⟩ := hh₁.exists_collar_univ (hzero σ (abs_of_pos hσ0))
      -- a collar of that sphere in the cut space of the new family
      have hVo : IsOpen (ι ⁻¹' cut G') := hG'.isSphereFamily.isOpen_cut.preimage hι.continuous
      have hS₁V : ∀ v, ι (d (v, 0)) ∈ cut G' := by
        intro v
        have hz : d (v, 0) ∈ S₁ := hdmid.subset ⟨v, rfl⟩
        have hz0 : h₁ (d (v, 0)) = 0 := connectedComponentIn_subset {z | h₁ z = 0} _ hz
        rintro ⟨R', hR', hzR'⟩
        by_cases hR'T : R' = T
        · exact hnT _ (nonneg_of_cut_eq_zero he hc hz0) (hR'T ▸ hzR')
        obtain ⟨x, hx, rfl⟩ := hR'.1.resolve_left hR'T
        have hxS : x ∉ S := fun hxS =>
          hR'.2 (by rw [mem_singleton_iff, ← connectedComponentIn_eq hxS])
        have hzx := hι.injective.mem_set_image.1 hzR'
        rw [← component_cut_eq hh he hc hx hxS] at hzx
        have haS : a ∈ connectedComponentIn {z | h z = 0} x := by
          rw [← component_cut_eq hh he hc hx hxS, connectedComponentIn_eq hzx,
            ← connectedComponentIn_eq hz]
          exact mem_connectedComponentIn (hzero σ (abs_of_pos hσ0))
        exact ((haxis σ ((abs_of_pos hσ0).le.trans hστ)).2).ne'
          (connectedComponentIn_subset {z | h z = 0} _ haS)
      obtain ⟨u', v', -, hv'o, hu', hv'0, huv'⟩ := generalized_tube_lemma isCompact_univ
        (isCompact_singleton (x := (0 : ℝ))) (hVo.preimage hd.continuous)
        (fun q hq => by
          show ι (d q) ∈ cut G'
          rw [show q = (q.1, 0) from Prod.ext rfl hq.2]
          exact hS₁V q.1)
      obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 (hv'o.mem_nhds (hv'0 rfl))
      obtain ⟨ψ, hψ, hψ0, hψr, hψp, hψm, hψrange⟩ := exists_squeeze 0 hε.ne'
      set d' : S2 × ℝ → M.carrier := fun q => ι (d (q.1, ψ q.2))
      have hd' : IsOpenEmbedding d' := hι.comp (isOpenEmbedding_squeeze hd hψ)
      have hd'cut : range d' ⊆ cut G' := range_subset_iff.2 fun q =>
        huv' ⟨hu' trivial, hεv (by simpa [abs_of_pos hε] using hψr q.2)⟩
      have hd'0 : (range fun v => d' (v, 0)) = ι '' S₁ := by
        rw [show S₁ = range fun v => d (v, 0) from hdmid.symm, ← range_comp]
        simp [d', hψ0, Function.comp_def]
      set C := cut (Insert.insert (ι '' S₁) G')
      have hC : ∀ z, 0 < h z → z ∉ S₁ → ι z ∈ C := by
        intro z hz hzS
        rintro ⟨R', hR', hzR'⟩
        rcases hR' with rfl | hR'
        · exact hzS (hι.injective.mem_set_image.1 hzR')
        · obtain rfl | ⟨x, -, rfl⟩ := hR'.1
          · exact hnT z hz.le hzR'
          · exact hz.ne' (connectedComponentIn_subset {z | h z = 0} _
              (hι.injective.mem_set_image.1 hzR'))
      -- joining along the axis
      have hjoin : ∀ s₁ s₂, s₁ ≤ s₂ → -τ ≤ s₁ → s₂ ≤ τ →
          (∀ s ∈ Icc s₁ s₂, e (0, s) ∉ S₁) →
          connectedComponentIn C (ι (e (0, s₁))) = connectedComponentIn C (ι (e (0, s₂))) := by
        intro s₁ s₂ hs h₁τ h₂τ havoid
        refine connectedComponentIn_eq ?_
        refine (isPreconnected_Icc.image (fun s => ι (e (0, s))) ?_).subset_connectedComponentIn
          ⟨s₁, left_mem_Icc.2 hs, rfl⟩ ?_ ⟨s₂, right_mem_Icc.2 hs, rfl⟩
        · exact hι.continuous.comp_continuousOn (e.continuousOn.comp
            (continuous_const.prodMk continuous_id).continuousOn fun s hs' =>
              (haxis s (abs_le.2 ⟨h₁τ.trans hs'.1, hs'.2.trans h₂τ⟩)).1)
        · rintro _ ⟨s, hs', rfl⟩
          exact hC _ (haxis s (abs_le.2 ⟨h₁τ.trans hs'.1, hs'.2.trans h₂τ⟩)).2 (havoid s hs')
      have haS₁ : ∀ s, |s| ≤ τ → s ≠ σ → e (0, s) ∉ S₁ := fun s hs hsσ hsS => by
        have h0 : h₁ (e (0, s)) = 0 := connectedComponentIn_subset {z | h₁ z = 0} _ hsS
        rcases lt_trichotomy |s| σ with h' | h' | h'
        · exact ((sign_axis hc hs).2 h').ne h0
        · rcases eq_or_eq_neg_of_abs_eq h' with rfl | rfl
          exacts [hsσ rfl, lowerCentre_notMem hh he hc hsS]
        · exact ((sign_axis hc hs).1 h').ne' h0
      obtain ⟨v₀, hv₀⟩ := hdmid.superset (mem_connectedComponentIn (hzero σ (abs_of_pos hσ0)))
      have hnear : ∀ᶠ s in 𝓝 σ, e (0, s) ∈ d '' univ ×ˢ {r | |r| < ε} :=
        ContinuousAt.eventually_mem ((e.continuousAt (haxis σ ((abs_of_pos hσ0).le.trans hστ)).1).comp
          (continuous_const.prodMk continuous_id).continuousAt)
          ((hd.isOpenMap _ (isOpen_univ.prod (isOpen_lt continuous_abs continuous_const))).mem_nhds
            ⟨(v₀, 0), ⟨trivial, by simpa using hε⟩, hv₀⟩)
      obtain ⟨s₁, hs₁, ⟨x₁, r₁⟩, ⟨-, hr₁⟩, hxr₁⟩ :=
        ((show ∀ᶠ s in 𝓝[<] σ, s ∈ Ioo 0 σ from Ioo_mem_nhdsLT hσ0).and
          (nhdsWithin_le_nhds hnear)).exists
      have hστ' : σ < τ := lt_of_le_of_ne hστ fun h' => by
        refine ((hc.pos_iff_chart _ (haxis τ (abs_of_pos hτ).le).1).2 ?_).ne'
          (hzero τ (by rw [abs_of_pos hτ, h']))
        rw [handleModel_of_le hτ (p := ((0 : ℂ), τ)) (abs_of_pos hτ).ge]
        simp
      obtain ⟨s₂, hs₂, ⟨x₂, r₂⟩, ⟨-, hr₂⟩, hxr₂⟩ :=
        ((show ∀ᶠ s in 𝓝[>] σ, s ∈ Ioc σ τ from Ioc_mem_nhdsGT hστ').and
          (nhdsWithin_le_nhds hnear)).exists
      have hr₁' : 0 < r₁ := by
        have hneg := (sign_axis hc (s := s₁) (abs_le.2 ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩)).2
          (by rw [abs_of_pos hs₁.1]; exact hs₁.2)
        exact not_le.1 fun hle => not_le.2 hneg (hxr₁ ▸ (hds x₁ r₁).1.2 hle)
      have hr₂' : r₂ < 0 := by
        have hs0 : 0 < s₂ := hσ0.trans hs₂.1
        have hp := (sign_axis hc (s := s₂) (by rw [abs_of_pos hs0]; exact hs₂.2)).1
          (by rw [abs_of_pos hs0]; exact hs₂.1)
        exact lt_of_le_of_ne ((hds x₂ r₂).1.1 (hxr₂ ▸ hp.le)) fun h0 =>
          hp.ne' (hxr₂ ▸ (hds x₂ r₂).2.2 h0)
      obtain ⟨t₁, ht₁⟩ : r₁ ∈ range ψ := hψrange.superset (by simpa [abs_of_pos hε] using hr₁)
      obtain ⟨t₂, ht₂⟩ : r₂ ∈ range ψ := hψrange.superset (by simpa [abs_of_pos hε] using hr₂)
      have hψ0' : ∀ t, t ≤ 0 → ψ t ≤ 0 := fun t ht => by
        rcases ht.lt_or_eq with h' | rfl
        · have := hψm t h'
          rw [sub_zero, div_neg_iff] at this
          rcases this with h'' | h'' <;> linarith [h''.1, h''.2]
        · exact hψ0.le
      have hψ1' : ∀ t, 0 ≤ t → 0 ≤ ψ t := fun t ht => by
        rcases ht.lt_or_eq with h' | rfl
        · have := hψp t h'
          rw [sub_zero, div_pos_iff] at this
          rcases this with h'' | h'' <;> linarith [h''.1, h''.2]
        · exact hψ0.ge
      have ht₁' : 0 < t₁ := not_le.1 fun h' => not_le.2 hr₁' (ht₁ ▸ hψ0' t₁ h')
      have ht₂' : t₂ < 0 := not_le.1 fun h' => not_le.2 hr₂' (ht₂ ▸ hψ1' t₂ h')
      refine (hd'0 ▸ hG'.ne_of_sides hd' hd'cut (u := x₁) (v := x₂) ht₁' ht₂') ?_
      show connectedComponentIn C (ι (d (x₁, ψ t₁))) = connectedComponentIn C (ι (d (x₂, ψ t₂)))
      rw [ht₁, ht₂, hxr₁, hxr₂, hjoin s₂ τ hs₂.2 (by linarith [hs₂.1]) le_rfl
          fun s hs => haS₁ s (abs_le.2 ⟨by linarith [hs.1, hs₂.1], hs.2⟩)
            (by linarith [hs.1, hs₂.1] : σ < s).ne',
        ← hjoin 0 s₁ hs₁.1.le (by linarith) (by linarith [hs₁.2])
          fun s hs => haS₁ s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2, hs₁.2]⟩)
            (by linarith [hs.2, hs₁.2] : s < σ).ne,
        ← hjoin (-τ) 0 (by linarith) le_rfl hτ.le
          fun s hs => haS₁ s (abs_le.2 ⟨hs.1, by linarith [hs.2]⟩)
            (by linarith [hs.2] : s < σ).ne]
      obtain ⟨hpt, -, -⟩ := hend τ (abs_of_pos hτ)
      obtain ⟨hpb, -, -⟩ := hend (-τ) (by rw [abs_neg, abs_of_pos hτ])
      have hOeq := hh₁.connectedComponentIn_pos_eq hpt
        (hpieces.superset (mem_piece_self hpb.le)) hpb
      symm
      refine connectedComponentIn_eq ((isPreconnected_connectedComponentIn.image ι
        hι.continuous.continuousOn).subset_connectedComponentIn
        ⟨_, mem_connectedComponentIn (F := {w | 0 < h₁ w}) hpt, rfl⟩ ?_
        ⟨_, hOeq.subset (mem_connectedComponentIn (F := {w | 0 < h₁ w}) hpb), rfl⟩)
      rintro _ ⟨z, hz, rfl⟩
      have hz' : 0 < h₁ z := connectedComponentIn_subset {w | 0 < h₁ w} _ hz
      exact hC z (pos_of_cut_pos he hc hz') fun hzS =>
        hz'.ne' (connectedComponentIn_subset {z | h₁ z = 0} _ hzS)
    -- so the piece at the disc is planar
    obtain ⟨hplt, hsubt, hranget⟩ := hpl τ (abs_of_pos hτ)
    obtain ⟨hplb, hsubb, hrangeb⟩ := hpl (-τ) (by rw [abs_neg, abs_of_pos hτ])
    have hK := isPlanar_piece_of_handleCut hh hh₁ he hc hne hplt hplb
    set K := piece h o
    have hcylc : IsCompact (e '' closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ) :=
      ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
        (e.continuousOn.mono fun p hp =>
          hsrc p.1 p.2 (by linarith [mem_closedBall_zero_iff.1 hp.1]) (abs_le.2 hp.2))
    have hKc : IsCompact K := by
      refine (((hι.isInducing.isCompact_preimage' isClosed_closure.isCompact hranget).union
        (hι.isInducing.isCompact_preimage' isClosed_closure.isCompact hrangeb)).union
          hcylc).of_isClosed_subset (isClosed_piece hh.contMDiff.continuous o) fun z hz => ?_
      by_cases hz₁ : 0 ≤ h₁ z
      · rcases mem_piece_top_or_bottom hh₁ he hc hz hz₁ with h' | h'
        exacts [.inl (.inl (hsubt ⟨z, h', rfl⟩)), .inl (.inr (hsubb ⟨z, h', rfl⟩))]
      · by_cases hzs : z ∈ e '' slab τ
        · obtain ⟨p, hp, rfl⟩ := hzs
          exact .inr ⟨p, ⟨mem_closedBall_zero_iff.2 ((he.nonneg_iff (hc.slab_subset hp)).1
            (connectedComponentIn_subset {z | 0 ≤ h z} _ hz)), hp.2⟩, rfl⟩
        · exact absurd ((nonneg_iff_of_notMem hc hzs).2
            (connectedComponentIn_subset {z | 0 ≤ h z} _ hz)) hz₁
    have hιK : IsClosed (ι '' K) := (hKc.image hι.continuous).isClosed
    have hPK : P ⊆ ι '' K := by
      intro y hy
      by_contra hyK
      have hU : IsOpen (ι '' interior K) := hι.isOpenMap _ isOpen_interior
      have hint : ∀ z ∈ K, 0 < h z → z ∈ interior K := fun z hz hz0 => by
        refine mem_interior_iff_mem_nhds.2 ?_
        filter_upwards [hh.eventually_mem_piece hz,
          (isOpen_lt continuous_const hh.contMDiff.continuous).mem_nhds hz0] with w hw hw0
        exact hw (le_of_lt hw0)
      obtain ⟨w, -, ⟨z, hz, rfl⟩, hwK⟩ := hPc _ _ hU hιK.isOpen_compl
        (fun w hw => by
          by_cases hwK : w ∈ ι '' K
          · obtain ⟨z, hz, rfl⟩ := hwK
            exact .inl ⟨z, hint z hz (hPpos z hw), rfl⟩
          · exact .inr hwK)
        ⟨_, hoP, o, hint o (mem_piece_self ho.le) ho, rfl⟩ ⟨y, hy, hyK⟩
      exact hwK ⟨z, interior_subset hz, rfl⟩
    have hclP : closure P ⊆ ι '' K := closure_minimal hPK hιK
    exact hPnt (isTrivialPiece_of_isPlanar hG.isSphereFamily hPm
      ((hKc.image hι.continuous).of_isClosed_subset isClosed_closure hclP)
      ((hK.image_openEmbedding hι).mono hclP))
  -- the copy is removed
  set cT : S2 × ℝ → M.carrier := fun q => ι (c (q.1, ψT q.2))
  have hcTe : IsOpenEmbedding cT := hι.comp (isOpenEmbedding_squeeze hcc hψT)
  have hcT0 : (range fun v => cT (v, 0)) = T := by
    simp only [cT, hψT0]
    exact range_comp ι fun v => c (v, (1 : ℝ))
  have hTn : T ∉ spheresOf ι h₁ := fun h' => (hT₁ T h').ne_of_mem
    (a := ι (c (v₁, 1))) ⟨_, ⟨v₁, rfl⟩, rfl⟩ ⟨_, ⟨v₁, rfl⟩, rfl⟩ rfl
  have hdel : F₁ \ {T} = spheresOf ι h₁ :=
    insert_sdiff_self_of_notMem hTn
  have hψpos : ∀ t, 0 < ψT t ∧ ψT t < 2 := fun t => by
    have := abs_lt.1 (hψTr t)
    exact ⟨by linarith, by linarith⟩
  have hcTF : range cT ⊆ cut (F₁ \ {T}) := by
    rw [hdel]
    rintro _ ⟨q, rfl⟩
    exact (hcut h₁ _).2 fun h0 => not_le.2 (hcneg q.1 _ (hψpos q.2).1)
      (nonneg_of_cut_eq_zero he hc h0)
  have hout : ∀ v s, 1 < s → ι (c (v, s)) ∈ cut F₁ ∧ ι (c (v, s)) ∉ W := fun v s hs => by
    refine ⟨(hcut₁ _).2 ⟨fun h' => hs.ne' (hTs v s h'), fun h0 =>
      not_le.2 (hcneg v s (by linarith)) (nonneg_of_cut_eq_zero he hc h0)⟩, ?_⟩
    rintro ((h' | h') | h')
    · exact lt_asymm (hPpos _ h') (hcneg v s (by linarith))
    · obtain ⟨v', s', -, h1, h2⟩ := hLpt _ h'
      obtain rfl := congrArg Prod.snd (hcc.injective (hι.injective h2))
      linarith
    · obtain ⟨v', s', h1, h2⟩ := hcSs _ h'
      obtain rfl := congrArg Prod.snd (hcc.injective (hι.injective h2))
      linarith [(abs_lt.1 h1).2]
  set Q := connectedComponentIn (cut F₁) (ι (c (v₁, 2)))
  have hQm : Q ∈ cutComponents F₁ := ⟨_, (hout v₁ 2 one_lt_two).1, rfl⟩
  have hQR : Q ≠ R := fun hQR => (hout v₁ 2 one_lt_two).2
    (subset_of_mem_cutComponents hWm (cutComponents_spec hRm).1
      ((cutComponents_spec hRm).2.2.trans hG'cut)
      ⟨_, mem_connectedComponentIn hocut, .inl (.inl hoP)⟩
      (hQR.subset (mem_connectedComponentIn (hout v₁ 2 one_lt_two).1)))
  have hcTQ : ∀ v t, 0 < t → cT (v, t) ∈ Q := fun v t ht =>
    subset_of_mem_cutComponents hQm
      (((isPreconnected_univ_S2.prod isPreconnected_Ioi).image c
        hcc.continuous.continuousOn).image ι hι.continuous.continuousOn)
      (by rintro _ ⟨_, ⟨⟨w, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩; exact (hout w s hs).1)
      ⟨_, ⟨_, ⟨(v₁, 2), ⟨trivial, mem_Ioi.2 one_lt_two⟩, rfl⟩, rfl⟩,
        mem_connectedComponentIn (hout v₁ 2 one_lt_two).1⟩
      ⟨_, ⟨(v, ψT t), ⟨trivial, mem_Ioi.2 (hψTp t ht)⟩, rfl⟩, rfl⟩
  have hcTR : ∀ v t, t < 0 → cT (v, t) ∈ R := fun v t ht =>
    hLR (hLs v _ (hψpos t).1 (hψTm t ht))
  obtain ⟨hfin, heqf⟩ := hF₁.remove (mem_insert _ _) hcTe hcT0 hcTF hQm hRm hQR hcTQ hcTR hRt
  rw [hdel] at hfin heqf
  exact ⟨hfin, heqp.trans (heq'.trans (heq₁.trans heqf))⟩

end KneserMilnor
