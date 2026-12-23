/-
The discs after one finger move in a small chart.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Family
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.SelfCount

/-!
# The discs after a finger move

The pushed family is brought into plumbing normal form near its two new double points only: the
old pairs keep their signs, the signed numbers of self pairs stay, and the thickenings keep their
orientations.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_pushed`: the moved discs.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff
open SimplyConnectedFour.Finger (box openBox plane graph isOpen_openBox openBox_subset_box
  isCompact_box)

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D : PlumbedDiscs J M ι} {W T : Set M}

variable [FiniteDimensional ℝ EM] [T2Space M] [IsManifold J ∞ M] [Finite ι]

/-- **The moved discs.**  The discs after the finger move are moved inside the box, preserve
orientation, and in the chart they are the first plane and the graph. -/
theorem exists_pushed [IsManifold J 1 M]
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
    {o : Manifold.Orientation J M} (hD : D.PreservesOrientation ν o) {e : ℂ × ℂ → M}
    (he : D.IsChartMissing W T e) (hsupp : ∀ z, e z ∈ D.support ↔ z.1 = 0 ∨ z ∈ plane) :
    ∃ D' : PlumbedDiscs J M ι, D.IsMovedIn D' (e '' box) ∧ D'.PreservesOrientation ν o ∧
      (∀ i, D'.selfCount i = D.selfCount i) ∧ ∀ z, e z ∈ D'.support ↔ z.1 = 0 ∨ z ∈ graph := by
  obtain ⟨r₁, hr₁D, h, H, hsame, ⟨ρ, hρ, hρsame⟩, hcore, hco, hpush, hsupp'⟩ :=
    exists_pushedFamily hD he hsupp
  set old : ι × ℂ → M := fun a => D.toFun a.1 (a.2, 0)
  have hbc : IsClosed (e '' box) :=
    (isCompact_box.image he.isOpenEmbedding.continuous).isClosed
  have hob : e '' openBox ⊆ e '' box := image_mono openBox_subset_box
  have holdc : ∀ j, ContinuousOn (fun y => old (j, y)) (ball 0 2) := fun j =>
    (D.contMDiffOn j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => ⟨hy, mem_ball_self D.radius_pos⟩
  have hcont : ∀ j (x : ℂ), ‖x‖ ≤ 1 → ContinuousAt (D.toFun j) (x, 0) := fun j x hx =>
    (D.contMDiffOn j).continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self D.radius_pos⟩)
  have hfin := H.finite_coincidences
  have hP₀ : ∀ z ∈ D.pairs, z ∈ Plumbing.coincidences h ∧ (z.2, z.1) ∉ D.pairs := fun z hz => by
    obtain ⟨hne, n₁, n₂, hp, hm⟩ := he.notMem_range_of_mem_pairs hz
    have hs : ∀ a : ι × ℂ, old a ∉ range e → h a.1 (a.2, 0) = old a := fun a ha =>
      hsame _ _ fun hb => ha (image_subset_range _ _ hb)
    have hm₂ : D.toFun z.2.1 (z.2.2, 0) ∉ range e := hp ▸ hm
    refine ⟨⟨hne, n₁.le, n₂.le, (hs _ hm).trans (hp.trans (hs _ hm₂).symm)⟩, fun hz' => ?_⟩
    have := (D.separated z hz _ hz').2.2 rfl
    simp at this
    linarith [D.radius_pos]
  have hbox : ∀ᶠ q : ℂ × ℂ in 𝓝 0, ∀ z ∈ D.pairs, ∀ k : Bool,
      let a := if k then z.1 else z.2
      h a.1 (a.2 + q.1, q.2) = D.toFun a.1 (a.2 + q.1, q.2) := by
    refine (Finset.eventually_all _).2 fun z hz => eventually_all.2 fun k => ?_
    obtain ⟨-, n₁, n₂, hp, hm⟩ := he.notMem_range_of_mem_pairs hz
    have key : ∀ a : ι × ℂ, ‖a.2‖ ≤ 1 → old a ∉ range e → ∀ᶠ q : ℂ × ℂ in 𝓝 0,
        h a.1 (a.2 + q.1, q.2) = D.toFun a.1 (a.2 + q.1, q.2) := fun a ha hma =>
      ((by fun_prop : Continuous fun q : ℂ × ℂ => (a.2 + q.1, q.2)).tendsto' 0 (a.2, 0)
        (by simp)).eventually (eventually_of_mem ((hcont a.1 a.2 ha).preimage_mem_nhds
          (hbc.isOpen_compl.mem_nhds fun hb => hma (image_subset_range _ _ hb)))
            fun q hq => hsame _ q fun hb => hq (hob hb))
    cases k
    exacts [key z.2 n₂.le (show D.toFun z.2.1 (z.2.2, 0) ∉ range e from hp ▸ hm),
      key z.1 n₁.le hm]
  obtain ⟨η, hη, hηbox⟩ := Metric.eventually_nhds_iff.1 hbox
  have hnearnew : ∀ᶠ c : ℂ in 𝓝 0, ∀ z ∈ hfin.toFinset, z ∉ D.pairs → (z.2, z.1) ∉ D.pairs →
      old (z.1.1, z.1.2 + c) ∈ e '' openBox := by
    refine (Finset.eventually_all _).2 fun ⟨a, b⟩ hz => ?_
    have hz' := hfin.mem_toFinset.1 hz
    have ha : ‖a.2‖ ≤ 1 := hz'.2.1
    rcases hco _ hz' with hp | hp | hin
    · exact Eventually.of_forall fun c h1 _ => absurd hp h1
    · exact Eventually.of_forall fun c _ h2 => absurd hp h2
    have hc : ContinuousAt (fun c => old (a.1, a.2 + c)) 0 :=
      ContinuousAt.comp (g := fun y => old (a.1, y))
        ((holdc a.1).continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by
          simp only [add_zero]; linarith))))
        (continuous_const.add continuous_id).continuousAt
    exact eventually_of_mem (hc.preimage_mem_nhds
      ((he.isOpenEmbedding.isOpenMap _ isOpen_openBox).mem_nhds (by simpa using hin)))
        fun c hc _ _ => hc
  obtain ⟨ε₀, hε₀, hnear⟩ := Metric.eventually_nhds_iff.1 hnearnew
  obtain ⟨D', hD'r, hD'core, ⟨r', hr', hD'rim⟩, hD'far, hold, hD'co, -⟩ :=
    Plumbing.exists_plumbedDiscs_rel H D.pairs D.sign hP₀ (lt_min hη D.radius_pos)
      (fun z hz a b ha hb => by
        rw [lt_min_iff] at ha hb
        have h1 := hηbox (y := (a, b))
          (by simpa [Prod.norm_def] using And.intro ha.1 hb.1) z hz true
        have h2 := hηbox (y := (sheetFlip (D.sign z) b, sheetFlip (D.sign z) a))
          (by simpa [Prod.norm_def, norm_sheetFlip] using And.intro hb.1 ha.1) z hz false
        exact h1.trans ((D.plumbed z hz a b ha.2 hb.2).trans h2.symm)) hε₀
  have hfar : ∀ i x, old (i, x) ∉ e '' openBox → ∀ v, D'.toFun i (x, v) = h i (x, v) :=
    fun i x hx v => hD'far i x v fun z hz h1 h2 hi => by
      by_contra hlt
      refine hx ?_
      have := hnear (y := x - z.1.2) (by simpa [dist_eq_norm] using not_le.1 hlt) z
        (hfin.mem_toFinset.2 hz) h1 h2
      rwa [add_sub_cancel, hi] at this
  have hor : D'.PreservesOrientation ν o := fun i p hp => by
    refine hD.of_eventuallyEq (i := i) D'.radius_pos (D'.contMDiffOn i) (D'.bijective_mfderiv i)
      ?_ hp
    filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
      (show max r' ρ < ‖((3 / 2 : ℂ), (0 : ℂ)).1‖ by
        norm_num; exact ⟨by linarith, by linarith⟩)] with q hq
    rw [show D'.toFun i q = h i q from hD'rim i q.1 q.2 ((le_max_left r' ρ).trans hq.le)]
    exact hρsame i q ((le_max_right r' ρ).trans_lt hq)
  have hcount : ∀ i, D'.selfCount i = D.selfCount i := fun i => by
    refine selfCount_eq_of_finger hor he hsupp hold (fun z hz => ?_) (fun a ha => ?_) i
    · rcases hco z (hD'co z hz) with hp | hp | hb
      · exact Or.inl hp
      · rw [← D'.pairs_eq_of_preimages (hold _ hp).1 hz (Or.inr ⟨rfl, rfl⟩)]
        exact Or.inl hp
      · exact Or.inr (image_subset_range _ _ hb)
    · rw [hD'core]
      exact hpush a ha
  refine ⟨D', ⟨hD'r.trans hr₁D, fun i x hx hK => ?_, fun i x hx => ?_,
    1 - max r' ρ, by simpa using And.intro hr' hρ, fun i x v hxv => ?_⟩, hor, hcount,
    fun z => ?_⟩
  · -- near a core point off the box
    have hc : ∀ᶠ q : ℂ × ℂ in 𝓝 (x, 0), old (i, q.1) ∉ e '' box :=
      (((holdc i).continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))).comp
        (f := Prod.fst) (x := (x, (0 : ℂ))) continuousAt_fst).preimage_mem_nhds
          (hbc.isOpen_compl.mem_nhds hK)
    filter_upwards [hc, (hcont i x hx).preimage_mem_nhds
      (hbc.isOpen_compl.mem_nhds hK)] with q hq hq'
    rw [show D'.toFun i q = h i q from hfar i q.1 (fun hm => hq (hob hm)) q.2,
      hsame i q fun hm => hq' (hob hm)]
  · -- a core point
    rw [hD'core]
    exact (hcore i x hx).imp_right fun hb => ⟨hob hb.1, hob hb.2⟩
  · -- near the rim
    rw [sub_sub_cancel] at hxv
    rw [hD'rim i x v ((le_max_left r' ρ).trans hxv.le)]
    exact hρsame i (x, v) ((le_max_right r' ρ).trans_lt hxv)
  · refine Iff.trans ?_ (hsupp' z)
    simp only [support, disc, hD'core, mem_iUnion, mem_image, mem_closedBall_zero_iff, Prod.exists]

end DiscEmbedding.PlumbedDiscs
