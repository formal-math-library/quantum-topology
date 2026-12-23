/-
Parametrisations of gluing cobordisms that follow the collars at the marked points.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingUnique.EndPush

/-!
# Parametrisations following the collars at the marked points

A parametrisation of a gluing cobordism is changed, by pushes supported near the marked points of
the two ends, to one which near these points is given by the collars.  The marked points of the
outgoing end lie below marked points off the closed caps.

## Main results

* `DefectTQFT.FRS.IsGluingParam.exists_mark_over`: the marked points below.
* `DefectTQFT.FRS.IsGluingParam.exists_product_near_marks`: the change.
-/

open CategoryTheory DGGPR RibbonGraphB Set Filter
  Topology Manifold Function
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T} {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier}
  {δ : ℝ}

namespace IsGluingParam

variable (h : IsGluingParam P glue N q δ)

include h

/-- A marked point of the outgoing surface is the image of one off the closed caps. -/
theorem exists_mark_over (hmarks : ∀ p ∈ S.marks, p.pt ∈ P.closedCaps → p.pt ∈ P.centres)
    {p : MarkedPoint C T.surface} (hp : p ∈ T.marks) :
    ∃ m ∈ S.marks, m.pt ∉ P.closedCaps ∧ glue m.pt = p.pt := by
  obtain ⟨ε, hε, hstr⟩ := N.graph.exists_isStraightBelow_outCollar
  obtain ⟨s₀, hs₀, hs₀p⟩ := h.surj_glue p.pt
  set Z : Set (Icc (0 : ℝ) 1 × S.surface.carrier) := univ ×ˢ (MarkedPoint.pt '' S.marks)
  have hZ : IsClosed (q '' Z) :=
    ((isCompact_univ.prod (S.finite_marks.image _).isCompact).image h.continuous).isClosed
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      N.toBordismB.outCollar (halfLineMk s, p.pt) ∈ q '' Z := by
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    have hσs : -outward true * (-outward true * s) = s := outward_mul_self true s
    have hz := (hstr.2.1.ge.trans (sep_subset _ _)) (mem_ribbonsOver_iff.2
      ⟨p, hp, -outward true * s, by
        show -outward true * (-outward true * s) ∈ Ioo 0 ε
        rw [hσs]; exact hs, ⟨1, one_pos, 1, one_pos, 0, rfl⟩⟩)
    rw [h.figure_fst_eq] at hz
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨m, hm, v, -, α, -, β, -, c, hzeq⟩ := hz
    refine ⟨(projIcc (0 : ℝ) 1 zero_le_one v, m.pt), ⟨mem_univ _, m, hm, rfl⟩, ?_⟩
    have e := congrArg Sigma.fst hzeq
    rw [show N.toBordismB.outCollar (halfLineMk s, p.pt) =
      collarLine N.toBordismB.outCollar true (-outward true * s, p.pt) by
        simp only [collarLine, hσs]]
    exact e.symm
  have hlim : Tendsto (fun s : ℝ => N.toBordismB.outCollar (halfLineMk s, p.pt)) (𝓝[>] (0 : ℝ))
      (𝓝 (N.toBordismB.outEnd p.pt)) :=
    ((N.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
      (continuous_halfLineMk.prodMk continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨a, ⟨-, m, hm, hma⟩, ha⟩ := hZ.mem_of_tendsto hlim hev
  rw [← hs₀p, ← h.outEnd s₀ hs₀] at ha
  have hcentre : ∀ y ∈ P.centres, y ∈ P.openCaps := by
    rintro _ ⟨⟨i, b⟩, rfl⟩
    exact mem_iUnion₂.2 ⟨i, b, pole b, ⟨pole_mem b, by cases b <;> simp [pole]⟩, rfl⟩
  rcases (h.eq_iff _ _).1 ha with e | ⟨-, -, e⟩
  · rw [e] at hma
    replace hma : m.pt = s₀ := hma
    exact ⟨m, hm, fun hc => hs₀ (hcentre s₀ (hma ▸ hmarks m hm hc)),
      (congrArg glue hma).trans hs₀p⟩
  · rw [← hma] at e
    obtain ⟨⟨j, b⟩, hjb⟩ := hmarks m hm (ArcPairs.Identified.mem_closedCaps e)
    obtain ⟨i, z, hz, e⟩ := e
    refine absurd ?_ hs₀
    rcases e with ⟨e1, rfl⟩ | ⟨rfl, e1⟩
    · obtain ⟨-, rfl, e2⟩ := P.cap_injective j i b true _ _ (pole_mem b) hz (hjb.trans e1)
      exact mem_iUnion₂.2 ⟨i, false, flipZ z,
        ⟨flipZ_mem hz, by simp [← e2, flipZ, pole]⟩, rfl⟩
    · obtain ⟨-, rfl, e2⟩ :=
        P.cap_injective j i b false _ _ (pole_mem b) (flipZ_mem hz) (hjb.trans e1)
      exact mem_iUnion₂.2 ⟨i, true, z, ⟨hz, fun h0 => by
        simp [Prod.ext_iff, flipZ, pole, h0] at e2⟩, rfl⟩

/-- Off the closed caps the gluing map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_glue {s : S.surface.carrier} (hs : s ∉ P.closedCaps) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ glue s := by
  have h₀ : IsFoldedCobordism P glue ({ N with weight := 0 } : DecoratedCobordism S T) :=
    ⟨rfl, q, h.continuous, h.surjective, h.eq_iff, h.inEnd, h.outEnd, h.surj_glue, h.smooth,
      h.figure_fst, δ, h.width, h.figure_snd⟩
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    ((P.isClosed_closedCaps.isOpen_compl.eventually_mem hs).mono fun y hy => (h₀.glue_germ hy).1) ?_
  obtain ⟨-, hi⟩ := h₀.glue_germ hs
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) glue s
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hi⟩

omit h

/-- **Parametrisations following the collars at the marked points.** -/
theorem exists_product_near_marks (h : IsGluingParam P glue N q δ)
    (hmarks : ∀ p ∈ S.marks, p.pt ∈ P.closedCaps → p.pt ∈ P.centres) :
    ∃ q', IsGluingParam P glue N q' δ ∧
      (∀ p ∈ S.marks, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < r →
        q' (t, y) = N.toBordismB.inCollar (halfLineMk (t : ℝ), y)) ∧
      ∀ p ∈ T.marks, ∃ r > (0 : ℝ), ∀ᶠ z in 𝓝 p.pt, ∃ y, y ∉ P.closedCaps ∧ glue y = z ∧
        ∀ t : Icc (0 : ℝ) 1, 1 - r < t →
          q' (t, y) = N.toBordismB.outCollar (halfLineMk (1 - (t : ℝ)), z) := by
  obtain ⟨εi, hεi, -, hfi, -⟩ := N.graph.exists_isStraightBelow_inCollar
  obtain ⟨εo, hεo, -, hfo, -⟩ := N.graph.exists_isStraightBelow_outCollar
  -- the incoming end
  obtain ⟨q₁, hq₁, hin⟩ : ∃ q', IsGluingParam P glue N q' δ ∧
      ∀ p ∈ S.marks, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < r →
        q' (t, y) = N.toBordismB.inCollar (halfLineMk (t : ℝ), y) := by
    suffices ∀ A, A.Finite → A ⊆ S.marks → ∃ q', IsGluingParam P glue N q' δ ∧
        ∀ p ∈ A, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < r →
          q' (t, y) = N.toBordismB.inCollar (halfLineMk (t : ℝ), y) from
      this _ S.finite_marks Subset.rfl
    intro A hA
    induction A, hA using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨q, h, fun p hp => absurd hp (notMem_empty p)⟩
    | @insert m A hmA _ ih =>
      intro hsub
      obtain ⟨hmS, hAS⟩ := insert_subset_iff.1 hsub
      obtain ⟨q₀, h₀, hold⟩ := ih hAS
      have hpr : projIcc (0 : ℝ) 1 zero_le_one (level false) = ⟨0, left_mem_Icc.2 zero_le_one⟩ :=
        projIcc_of_mem _ (left_mem_Icc.2 zero_le_one)
      obtain ⟨q', hq', ⟨r, hr, hnew⟩, hkeep, -⟩ := h₀.exists_end_push
        N.toBordismB.isLocalDiffeomorph_inCollar (γ := id)
        ((Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).isLocalDiffeomorph m.pt) hmS
        (fun e => Bool.noConfusion e) (p := m) rfl
        ⟨1, one_pos, by rw [mfderiv_id, one_smul]; rfl⟩
        (Eventually.of_forall fun y => by rw [hpr]; exact h₀.inEnd y)
        (fun a ha => ((h₀.eq_of_lt_one (a := (⟨0, left_mem_Icc.2 zero_le_one⟩, m.pt))
          zero_lt_one ((h₀.inEnd m.pt).trans ha.symm)).symm.trans (by rw [hpr])))
        ⟨εi, hεi, fun v hv => subset_trans (fun z hz => mem_ribbonsOver_iff.2 ⟨m, hmS, v, hv, hz⟩)
          (hfi.ge.trans (sep_subset _ _))⟩
      refine ⟨q', hq', fun p hp => ?_⟩
      rcases mem_insert_iff.1 hp with rfl | hpA
      · refine ⟨min r 1, lt_min hr one_pos, hnew.mono fun y hy t ht => ?_⟩
        have := hy (t : ℝ) t.2.1 (ht.trans_le (min_le_left _ _))
        simpa [level, outward, projIcc_val] using this
      · obtain ⟨r', hr', hev⟩ := hold p hpA
        refine ⟨r', hr', (hev.and (hkeep p (hAS hpA) fun e => hmA (e ▸ hpA))).mono
          fun y hy t ht => (hy.2 t).trans (hy.1 t ht)⟩
  -- the outgoing end
  obtain ⟨q₂, hq₂, hin₂, hout⟩ : ∃ q', IsGluingParam P glue N q' δ ∧
      (∀ p ∈ S.marks, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < r →
        q' (t, y) = N.toBordismB.inCollar (halfLineMk (t : ℝ), y)) ∧
      ∀ p ∈ T.marks, ∃ m ∈ S.marks, m.pt ∉ P.closedCaps ∧ glue m.pt = p.pt ∧
        ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 m.pt, ∀ t : Icc (0 : ℝ) 1, 1 - r < t →
          q' (t, y) = N.toBordismB.outCollar (halfLineMk (1 - (t : ℝ)), glue y) := by
    suffices ∀ A, A.Finite → A ⊆ T.marks → ∃ q', IsGluingParam P glue N q' δ ∧
        (∀ p ∈ S.marks, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < r →
          q' (t, y) = N.toBordismB.inCollar (halfLineMk (t : ℝ), y)) ∧
        ∀ p ∈ A, ∃ m ∈ S.marks, m.pt ∉ P.closedCaps ∧ glue m.pt = p.pt ∧
          ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 m.pt, ∀ t : Icc (0 : ℝ) 1, 1 - r < t →
            q' (t, y) = N.toBordismB.outCollar (halfLineMk (1 - (t : ℝ)), glue y) from
      this _ T.finite_marks Subset.rfl
    intro A hA
    induction A, hA using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨q₁, hq₁, hin, fun p hp => absurd hp (notMem_empty p)⟩
    | @insert p A hpA _ ih =>
      intro hsub
      obtain ⟨hpT, hAT⟩ := insert_subset_iff.1 hsub
      obtain ⟨q₀, h₀, hin₀, hold⟩ := ih hAT
      obtain ⟨m, hm, hmc, hmp⟩ := h₀.exists_mark_over hmarks hpT
      obtain ⟨c, hc, hvec⟩ := IsFoldedCobordism.exists_pos_vec
        (N := ({ N with weight := 0 } : DecoratedCobordism S T))
        ⟨rfl, q₀, h₀.continuous, h₀.surjective, h₀.eq_iff, h₀.inEnd, h₀.outEnd, h₀.surj_glue,
          h₀.smooth, h₀.figure_fst, δ, h₀.width, h₀.figure_snd⟩ hm hmc hpT hmp.symm
      have hpr : projIcc (0 : ℝ) 1 zero_le_one (level true) = ⟨1, right_mem_Icc.2 zero_le_one⟩ :=
        projIcc_of_mem _ (right_mem_Icc.2 zero_le_one)
      obtain ⟨q', hq', ⟨r, hr, hnew⟩, hkeep, hfar⟩ := h₀.exists_end_push (top := true)
        N.toBordismB.isLocalDiffeomorph_outCollar (h₀.isLocalDiffeomorphAt_glue hmc) hm
        (fun _ => hmc) (p := p) hmp
        ⟨c⁻¹, inv_pos.2 hc, ((congrArg (c⁻¹ • ·) hvec).trans (inv_smul_smul₀ hc.ne' _)).symm⟩
        ((h₀.outEnd_eventuallyEq hmc).mono fun y hy => by rw [hpr]; exact hy.symm)
        (fun a ha => by
          rw [hpr]
          rcases (h₀.eq_iff _ _).1 (ha.trans
            (h₀.outEnd m.pt fun h' => hmc (P.openCaps_subset_closedCaps h')).symm)
            with e | ⟨-, -, e⟩
          · exact e
          · obtain ⟨i, z, hz, e⟩ := e
            exact absurd (ArcPairs.Identified.mem_closedCaps ⟨i, z, hz, e.symm⟩) hmc)
        ⟨εo, hεo, fun v hv => subset_trans (fun z hz => mem_ribbonsOver_iff.2 ⟨p, hpT, v, hv, hz⟩)
          (hfo.ge.trans (sep_subset _ _))⟩
      refine ⟨q', hq', fun m' hm' => ?_, fun p' hp' => ?_⟩
      · obtain ⟨r', hr', hev⟩ := hin₀ m' hm'
        refine ⟨min r' (3 / 4), lt_min hr' (by norm_num), hev.mono fun y hy t ht => ?_⟩
        refine (hfar (t, y) ?_).trans (hy t (ht.trans_le (min_le_left _ _)))
        show (1 / 4 : ℝ) ≤ |(t : ℝ) - 1|
        rw [abs_sub_comm]
        exact (by linarith [ht.trans_le (min_le_right r' (3 / 4))] : (1 / 4 : ℝ) ≤ 1 - t).trans
          (le_abs_self _)
      rcases mem_insert_iff.1 hp' with rfl | hp'A
      · refine ⟨m, hm, hmc, hmp, min r 1, lt_min hr one_pos, hnew.mono fun y hy t ht => ?_⟩
        have := hy (1 - (t : ℝ)) (by linarith [t.2.2]) (by linarith [min_le_left r 1])
        simpa [level, outward, projIcc_val] using this
      · obtain ⟨m', hm', hmc', hmp', r', hr', hev⟩ := hold p' hp'A
        refine ⟨m', hm', hmc', hmp', r', hr', (hev.and (hkeep m' hm' fun e => hpA ?_)).mono
          fun y hy t ht => (hy.2 t).trans (hy.1 t ht)⟩
        rw [T.injOn_pt hpT (hAT hp'A) (hmp.symm.trans (e ▸ hmp'))]
        exact hp'A
  refine ⟨q₂, hq₂, hin₂, fun p hp => ?_⟩
  obtain ⟨m, -, hmc, hmp, r, hr, hev⟩ := hout p hp
  refine ⟨r, hr, ?_⟩
  obtain ⟨Φ, hmΦ, hΦ⟩ := hq₂.isLocalDiffeomorphAt_glue hmc
  rw [← hmp, hΦ hmΦ]
  refine ((Φ.toOpenPartialHomeomorph.map_nhds_eq hmΦ).ge) (mem_map.2 ?_)
  filter_upwards [hev, Φ.open_source.mem_nhds hmΦ, P.isClosed_closedCaps.isOpen_compl.mem_nhds hmc]
    with y hy hyΦ hyc
  exact ⟨y, hyc, hΦ hyΦ, fun t ht => by rw [hy t ht, hΦ hyΦ]; rfl⟩

end IsGluingParam

end DefectTQFT.FRS

end
