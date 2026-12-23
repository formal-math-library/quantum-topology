/-
The transverse family of thickened discs after one finger move.
-/
import Canon.Lemmas.DiscEmbedding.Good.TraceSign
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.Crossing
import Canon.Lemmas.DiscEmbedding.Plumbing.Normal
import Canon.Lemmas.SimplyConnectedFour.Position.FingerShift

/-!
# Pushing thickened discs along a finger

In a chart in which plumbed discs are the two planes of the model finger, the sheet on the second
plane is pushed onto the graph of the profile by the implanted diffeomorphism, cut off over small
open sets about its preimages.  The new family is transverse, with two new double points.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_pushedFamily`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff
open SimplyConnectedFour.Finger (box openBox plane graph pt setX fingerProfile exists_push
  openBox_subset_box isCompact_box fingerProfile_eq_zero fingerProfile_near)

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D : PlumbedDiscs J M ι} {W T : Set M}

variable [FiniteDimensional ℝ EM] [T2Space M] [Finite ι]

open Classical in
/-- **The pushed family.**  Thickened discs, transverse, equal to the old ones off the open box and
near the rims, whose cores are the first plane and the graph in the chart. -/
theorem exists_pushedFamily [IsManifold J 1 M]
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
    {o : Manifold.Orientation J M} (hD : D.PreservesOrientation ν o) {e : ℂ × ℂ → M}
    (he : D.IsChartMissing W T e) (hsupp : ∀ z, e z ∈ D.support ↔ z.1 = 0 ∨ z ∈ plane) :
    ∃ r₁ ≤ D.radius, ∃ h : ι → ℂ × ℂ → M, Plumbing.IsTransverseFamily J h r₁ ∧
      (∀ j p, D.toFun j p ∉ e '' openBox → h j p = D.toFun j p) ∧
      (∃ ρ < (1 : ℝ), ∀ j p, ρ < ‖p.1‖ → h j p = D.toFun j p) ∧
      (∀ i (x : ℂ), ‖x‖ ≤ 1 → h i (x, 0) = D.toFun i (x, 0) ∨
        D.toFun i (x, 0) ∈ e '' openBox ∧ h i (x, 0) ∈ e '' openBox) ∧
      (∀ z ∈ Plumbing.coincidences h, z ∈ D.pairs ∨ (z.2, z.1) ∈ D.pairs ∨
        D.toFun z.1.1 (z.1.2, 0) ∈ e '' openBox) ∧
      (∀ a : ι × ℂ, ‖a.2‖ ≤ 1 →
        (∃ w ∈ plane, D.toFun a.1 (a.2, 0) = e w ∧
          h a.1 (a.2, 0) = e (setX w (fingerProfile w.1.im w.2.im))) ∨
        (h a.1 (a.2, 0) = D.toFun a.1 (a.2, 0) ∧
          ∀ z, D.toFun a.1 (a.2, 0) = e z → z.1 = 0)) ∧
      ∀ z, (∃ a : ι × ℂ, ‖a.2‖ ≤ 1 ∧ h a.1 (a.2, 0) = e z) ↔ z.1 = 0 ∨ z ∈ graph := by
  obtain ⟨Θ, hΘ, hΘimg, hΘpl⟩ := exists_push
  obtain ⟨C, hC, -, hCid⟩ := hΘ.2.2.2
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hinj : InjOn e univ := he.injective.injOn
  have hq : ∀ z ∈ (univ : Set (ℂ × ℂ)), IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ e z :=
    fun z _ => he.isLocalDiffeomorph z
  -- the push, implanted
  set Φ := Manifold.implantOn e univ (Θ 1)
  have hΦe : ∀ z, Φ (e z) = e (Θ 1 z) := fun z =>
    Manifold.implantOn_apply hinj _ (mem_univ z)
  have hΦid : ∀ x, x ∉ e '' openBox → Φ x = x := fun x hx =>
    Manifold.implantOn_of_notMem_image hinj (fun z hz => hΘ.eq_of_notMem 1 hz) hx
  have hΦl : ∀ x, IsLocalDiffeomorphAt J J ∞ Φ x :=
    Manifold.isLocalDiffeomorphAt_implantOn isOpen_univ hq hinj hC (subset_univ _)
      (fun z => ((⟨⟨Θ 1, Θ' 1, fun y => (hinv 1 y).1, fun y => (hinv 1 y).2⟩,
        (hΘ.contDiff 1).contMDiff, (hΘ'.contDiff 1).contMDiff⟩ :
          Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) ∞).isLocalDiffeomorph z))
      (hCid 1) (mapsTo_univ _ _)
  have hbc : IsClosed (e '' box) :=
    (isCompact_box.image he.isOpenEmbedding.continuous).isClosed
  have hob : e '' openBox ⊆ e '' box := image_mono openBox_subset_box
  set old : ι × ℂ → M := fun a => D.toFun a.1 (a.2, 0)
  set S : Set (ℂ × ℂ) := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius
  have hS : IsOpen S := isOpen_ball.prod isOpen_ball
  have holdc : ∀ j, ContinuousOn (fun y => old (j, y)) (ball 0 2) := fun j =>
    (D.contMDiffOn j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => ⟨hy, mem_ball_self D.radius_pos⟩
  have holde : ∀ a : ι × ℂ, ‖a.2‖ ≤ 1 → ∀ z, old a = e z →
      D.IsSimple a.1 a.2 ∧ (z.1 = 0 ∨ z ∈ plane) := fun a ha z hz =>
    ⟨he.isSimple a.1 a.2 (mem_closedBall_zero_iff.2 ha) ⟨z, hz.symm⟩,
      (hsupp z).1 (mem_iUnion.2 ⟨a.1, a.2, mem_closedBall_zero_iff.2 ha, hz⟩)⟩
  have hpl : ∀ {z : ℂ × ℂ}, z.1 = 0 → z ∉ plane := fun h hp => by simpa [h] using hp.2
  -- the zones about the moved sheets
  have hcl : ∀ Q : Set (ℂ × ℂ), IsClosed Q → ∀ j,
      IsCompact (closedBall (0 : ℂ) 1 ∩ (fun y => old (j, y)) ⁻¹' (e '' (Q ∩ box))) := fun Q hQ j =>
    (isCompact_closedBall _ _).of_isClosed_subset
      (((holdc j).mono (closedBall_subset_ball one_lt_two)).preimage_isClosed_of_isClosed
        isClosed_closedBall
        ((isCompact_box.inter_left hQ).image he.isOpenEmbedding.continuous).isClosed)
      inter_subset_left
  have hplane : IsClosed plane :=
    (isClosed_eq (Complex.continuous_re.comp continuous_snd) continuous_const).inter
      (isClosed_eq (Complex.continuous_re.comp continuous_fst) continuous_const)
  have hzone : ∀ j, ∃ U : Set ℂ, IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ ball 0 1 ∧
      (∀ y, ‖y‖ ≤ 1 → ∀ z ∈ box, old (j, y) = e z → z ∈ plane → y ∈ U) ∧
      ∀ y ∈ closure U, ∀ z ∈ box, old (j, y) = e z → z.1 ≠ 0 := fun j => by
    set Kp := closedBall (0 : ℂ) 1 ∩ (fun y => old (j, y)) ⁻¹' (e '' (plane ∩ box))
    set Kf := closedBall (0 : ℂ) 1 ∩ (fun y => old (j, y)) ⁻¹' (e '' ({z | z.1 = 0} ∩ box))
    have hsub : Kp ⊆ ball 0 1 \ Kf := by
      rintro y ⟨hy, z, hz, hzy⟩
      refine ⟨mem_ball_zero_iff.2
        (holde (j, y) (mem_closedBall_zero_iff.1 hy) z hzy.symm).1.1, ?_⟩
      rintro ⟨-, z', hz', hz'y⟩
      obtain rfl := he.injective (hzy.trans hz'y.symm)
      exact hpl hz'.1 hz.1
    obtain ⟨U, hUo, hKU, hUsub, hUc⟩ := exists_open_between_and_isCompact_closure (hcl _ hplane j)
      (isOpen_ball.sdiff (hcl _ (isClosed_eq continuous_fst continuous_const) j).isClosed) hsub
    refine ⟨U, hUo, hUc, hUsub.trans sdiff_subset, fun y hy z hz hyz hzp =>
      hKU ⟨mem_closedBall_zero_iff.2 hy, z, ⟨hzp, hz⟩, hyz.symm⟩, fun y hy z hz hyz h0 => ?_⟩
    exact (hUsub hy).2 ⟨ball_subset_closedBall (hUsub hy).1, z, ⟨h0, hz⟩, hyz.symm⟩
  choose U hUo hUc hU1 hUin hUout using hzone
  have hfr : ∀ j, ∀ y ∈ frontier (U j), old (j, y) ∉ e '' box := fun j y hy ⟨z, hz, hzy⟩ => by
    have hy1 : ‖y‖ ≤ 1 := (mem_ball_zero_iff.1 (hU1 j (frontier_subset_closure hy))).le
    rcases (holde (j, y) hy1 z hzy.symm).2 with h0 | hp
    · exact hUout j y (frontier_subset_closure hy) z hz hzy.symm h0
    · exact disjoint_left.1 (disjoint_frontier_iff_isOpen.2 (hUo j)) hy
        (hUin j y hy1 z hz hzy.symm hp)
  have htube : ∀ j, ∃ δ > (0 : ℝ), ∀ x ∈ frontier (U j), ∀ v : ℂ, ‖v‖ < δ →
      D.toFun j (x, v) ∉ e '' box := fun j => by
    obtain ⟨δ, hδ, hsub⟩ := (((hUc j).of_isClosed_subset isClosed_frontier
      frontier_subset_closure).prod
        (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open
      ((D.contMDiffOn j).continuousOn.isOpen_inter_preimage hS hbc.isOpen_compl)
      (fun p ⟨hp1, hp2⟩ => by
        obtain ⟨x, v⟩ := p
        obtain rfl : v = 0 := hp2
        exact ⟨⟨ball_subset_ball one_le_two (hU1 j (frontier_subset_closure hp1)),
          mem_ball_self D.radius_pos⟩, hfr j x hp1⟩)
    exact ⟨δ, hδ, fun x hx v hv => (hsub (mem_thickening_iff.2
      ⟨(x, 0), ⟨hx, rfl⟩, by simp [Prod.dist_eq, hv]⟩)).2⟩
  choose δ hδ hδout using htube
  obtain ⟨r₁, hr₁, hr₁D, hr₁δ⟩ := Plumbing.exists_radius_le δ hδ D.radius_pos
  set S₁ : Set (ℂ × ℂ) := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₁
  have hS₁ : IsOpen S₁ := isOpen_ball.prod isOpen_ball
  have hS₁S : S₁ ⊆ S := prod_mono subset_rfl (ball_subset_ball hr₁D)
  have hcont : ∀ j, ∀ p ∈ S₁, ContinuousAt (D.toFun j) p := fun j p hp =>
    (D.contMDiffOn j).continuousOn.continuousAt (hS.mem_nhds (hS₁S hp))
  -- the pushed maps
  let h : ι → ℂ × ℂ → M := fun j p => if p.1 ∈ U j then Φ (D.toFun j p) else D.toFun j p
  have hsame : ∀ j p, D.toFun j p ∉ e '' openBox → h j p = D.toFun j p := fun j p hp => by
    simp only [h]
    split_ifs
    exacts [hΦid _ hp, rfl]
  have hsameU : ∀ j p, p.1 ∉ closure (U j) → h j p = D.toFun j p := fun j p hp =>
    if_neg fun hU => hp (subset_closure hU)
  have hloc : ∀ j, ∀ p ∈ S₁,
      h j =ᶠ[𝓝 p] Φ ∘ D.toFun j ∨ h j =ᶠ[𝓝 p] D.toFun j := fun j p hp => by
    by_cases hin : p.1 ∈ U j
    · exact Or.inl (eventually_of_mem (((hUo j).preimage continuous_fst).mem_nhds hin)
        fun q hq => if_pos hq)
    refine Or.inr ?_
    by_cases hc : p.1 ∈ closure (U j)
    · have hout : D.toFun j p ∉ e '' box := hδout j p.1
        ((hUo j).frontier_eq.symm ▸ ⟨hc, hin⟩) p.2 ((mem_ball_zero_iff.1 hp.2).trans_le (hr₁δ j))
      filter_upwards [(hcont j p hp).preimage_mem_nhds (hbc.isOpen_compl.mem_nhds hout)] with q hq
      exact hsame j q fun hm => hq (hob hm)
    · exact eventually_of_mem
        ((isClosed_closure.isOpen_compl.preimage continuous_fst).mem_nhds hc) fun q hq =>
          hsameU j q hq
  have hhs : ∀ j, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (h j) S₁ := fun j p hp => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h0 := (D.contMDiffOn j).contMDiffAt (hS.mem_nhds (hS₁S hp))
    rcases hloc j p hp with e1 | e1
    · exact ((hΦl _).contMDiffAt.comp p h0).congr_of_eventuallyEq e1
    · exact h0.congr_of_eventuallyEq e1
  have hhb : ∀ j, ∀ p ∈ S₁, Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (h j) p) := fun j p hp => by
    rcases hloc j p hp with e1 | e1
    · rw [e1.mfderiv_eq, mfderiv_comp p ((hΦl _).contMDiffAt.mdifferentiableAt (by simp))
        (((D.contMDiffOn j).contMDiffAt (hS.mem_nhds (hS₁S hp))).mdifferentiableAt (by simp))]
      exact ((hΦl (D.toFun j p)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
        (D.bijective_mfderiv j p (hS₁S hp))
    · rw [e1.mfderiv_eq]
      exact D.bijective_mfderiv j p (hS₁S hp)
  have hhi : ∀ j, ∀ p ∈ S₁, h j p ∈ J.interior M := fun j p hp => by
    rcases hloc j p hp with e1 | e1
    · rw [e1.eq_of_nhds]
      exact ((hΦl _).isInteriorPoint_iff (by simp)).1 (D.mem_interior j p (hS₁S hp))
    · rw [e1.eq_of_nhds]
      exact D.mem_interior j p (hS₁S hp)
  have hho : ∀ j, ∀ p ∈ S₁,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (h j) p := fun j p hp =>
    hD.of_eventuallyEq hr₁ (hhs j) (hhb j) (eventually_of_mem
      ((isClosed_closure.isOpen_compl.preimage continuous_fst).mem_nhds
        (show (3 / 2 : ℂ) ∉ closure (U j) from fun hm => by
          have := mem_ball_zero_iff.1 (hU1 j hm)
          norm_num at this)) fun q hq => hsameU j q hq) hp
  -- the new cores
  set new : ι × ℂ → M := fun a => h a.1 (a.2, 0)
  have hmem : ∀ a : ι × ℂ, ‖a.2‖ ≤ 1 → (a.2, (0 : ℂ)) ∈ S₁ := fun a ha =>
    ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self hr₁⟩
  have hcases : ∀ a : ι × ℂ, ‖a.2‖ ≤ 1 → (∃ w ∈ plane, old a = e w ∧ new a = e (Θ 1 w)) ∨
      (new a = old a ∧ ∀ z, old a = e z → z.1 = 0) := fun a ha => by
    by_cases hr : ∃ w ∈ plane, old a = e w
    · obtain ⟨w, hw, hwa⟩ := hr
      refine Or.inl ⟨w, hw, hwa, ?_⟩
      by_cases hb : w ∈ openBox
      · show h a.1 (a.2, 0) = _
        simp only [h, if_pos (hUin a.1 a.2 ha w (openBox_subset_box hb) hwa hw)]
        rw [show D.toFun a.1 (a.2, 0) = e w from hwa, hΦe]
      · rw [hΘ.eq_of_notMem 1 hb, ← hwa]
        exact hsame _ _ fun ⟨z, hz, hza⟩ => hb (he.injective (hza.trans hwa) ▸ hz)
    · have h0 : ∀ z, old a = e z → z.1 = 0 := fun z hz =>
        ((holde a ha z hz).2).resolve_right fun hp => hr ⟨z, hp, hz⟩
      refine Or.inr ⟨?_, h0⟩
      by_cases hb : old a ∈ e '' openBox
      · obtain ⟨z, hz, hza⟩ := hb
        exact if_neg fun hU => hUout a.1 a.2 (subset_closure hU) z (openBox_subset_box hz)
          hza.symm (h0 z hza.symm)
      · exact hsame _ _ hb
  have hΘg : ∀ {w}, w ∈ plane → Θ 1 w ∈ graph := fun hw => hΘimg ▸ mem_image_of_mem _ hw
  have hsupp' : ∀ z, (∃ a : ι × ℂ, ‖a.2‖ ≤ 1 ∧ new a = e z) ↔ z.1 = 0 ∨ z ∈ graph := fun z => by
    refine ⟨fun ⟨a, ha, haz⟩ => ?_, fun hz => ?_⟩
    · rcases hcases a ha with ⟨w, hw, -, hwn⟩ | ⟨hn, h0⟩
      · exact Or.inr (he.injective (hwn.symm.trans haz) ▸ hΘg hw)
      · exact Or.inl (h0 z (hn ▸ haz))
    · obtain ⟨w, hw, hwz⟩ : ∃ w, (w.1 = 0 ∨ w ∈ plane) ∧
          (w.1 = 0 ∧ z = w ∨ w ∈ plane ∧ z = Θ 1 w) := by
        rcases hz with h0 | hg
        · exact ⟨z, Or.inl h0, Or.inl ⟨h0, rfl⟩⟩
        · obtain ⟨w, hw, hwz⟩ := hΘimg.symm ▸ hg
          exact ⟨w, Or.inr hw, Or.inr ⟨hw, hwz.symm⟩⟩
      obtain ⟨i, x, hx, hxw⟩ := mem_iUnion.1 ((hsupp w).2 hw)
      refine ⟨(i, x), mem_closedBall_zero_iff.1 hx, ?_⟩
      rcases hcases (i, x) (mem_closedBall_zero_iff.1 hx) with ⟨w', hw', hwo, hwn⟩ | ⟨hn, h0⟩
      · obtain rfl := he.injective ((show old (i, x) = e w from hxw).symm.trans hwo)
        rcases hwz with ⟨h0, -⟩ | ⟨-, rfl⟩
        exacts [absurd hw' (hpl h0), hwn]
      · rcases hwz with ⟨-, rfl⟩ | ⟨hwp, -⟩
        exacts [hn.trans hxw, absurd hwp (hpl (h0 w hxw))]
  -- the crossings
  have hcross : ∀ {w}, w ∈ plane → (Θ 1 w).1 = 0 → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Θ 1 w = pt 0 0 0 (2 * s) := fun {w} hw h0 => by
    obtain ⟨h2, h1⟩ := hΘg hw
    rw [h0] at h1
    have h3 : (Θ 1 w).2.im = 2 ∨ (Θ 1 w).2.im = -2 := fingerProfile_eq_zero h1.symm
    rcases h3 with h3 | h3
    · exact ⟨1, Or.inl rfl, Prod.ext (by rw [h0]; rfl) (Complex.ext h2 (by simpa [pt] using h3))⟩
    · exact ⟨-1, Or.inr rfl, Prod.ext (by rw [h0]; rfl) (Complex.ext h2 (by simpa [pt] using h3))⟩
  have holdcases : ∀ a b : ι × ℂ, ‖a.2‖ ≤ 1 → ‖b.2‖ ≤ 1 → old a = old b →
      a = b ∨ (a, b) ∈ D.pairs ∨ (b, a) ∈ D.pairs := fun a b ha hb hab => by
    rcases D.eq_cases (mem_closedBall_zero_iff.2 ha) (mem_closedBall_zero_iff.2 hb)
        (v := 0) (w := 0) (by simpa using D.radius_pos) (by simpa using D.radius_pos) hab with
      ⟨h1, h2, -⟩ | ⟨q, hqm, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
    · exact Or.inl (Prod.ext h1 h2)
    · rw [sheetFlip_zero, add_zero] at h3 h4
      obtain rfl : q = (a, b) := Prod.ext (Prod.ext h1 h3.symm) (Prod.ext h2 h4.symm)
      exact Or.inr (Or.inl hqm)
    · rw [sheetFlip_zero, add_zero] at h3 h4
      obtain rfl : q = (b, a) := Prod.ext (Prod.ext h2 h3.symm) (Prod.ext h1 h4.symm)
      exact Or.inr (Or.inr hqm)
  have holdpair : ∀ z ∈ D.pairs, z.1 ≠ z.2 ∧ ‖z.1.2‖ < 1 ∧ ‖z.2.2‖ < 1 ∧ old z.1 = old z.2 ∧
      old z.1 ∉ range e := fun z hz => he.notMem_range_of_mem_pairs hz
  have hrange : ∀ a b : ι × ℂ, ‖a.2‖ ≤ 1 → ‖b.2‖ ≤ 1 → old a = old b → old a ∈ range e → a = b :=
    fun a b ha hb hab ⟨z, hz⟩ =>
      let h1 := (holde a ha z hz.symm).1.eq_of_toFun_eq (mem_closedBall_zero_iff.2 hb) hab.symm
      Prod.ext h1.1.symm h1.2.symm
  -- a coincidence is an old pair or one of the two new ones
  have hco : ∀ a b : ι × ℂ, a ≠ b → ‖a.2‖ ≤ 1 → ‖b.2‖ ≤ 1 → new a = new b →
      ((new a = old a ∧ new b = old b ∧ new a ∉ range e ∧ ((a, b) ∈ D.pairs ∨ (b, a) ∈ D.pairs)) ∨
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ new a = e (pt 0 0 0 (2 * s)) ∧
        ((∃ w ∈ plane, old a = e w ∧ old b = e (Θ 1 w) ∧ Θ 1 w = pt 0 0 0 (2 * s)) ∨
          (∃ w ∈ plane, old b = e w ∧ old a = e (Θ 1 w) ∧ Θ 1 w = pt 0 0 0 (2 * s)))) := by
    intro a b hne ha hb hab
    rcases hcases a ha with ⟨w, hw, hao, han⟩ | ⟨han, ha0⟩ <;>
      rcases hcases b hb with ⟨w', hw', hbo, hbn⟩ | ⟨hbn, hb0⟩
    · obtain rfl := (hΘ.bijective 1).1 (he.injective (han.symm.trans (hab.trans hbn)))
      exact absurd (hrange a b ha hb (hao.trans hbo.symm) ⟨w, hao.symm⟩) hne
    · have hbw : old b = e (Θ 1 w) := hbn.symm.trans (hab.symm.trans han)
      obtain ⟨s, hs, hsw⟩ := hcross hw (hb0 _ hbw)
      exact Or.inr ⟨s, hs, hsw ▸ han, Or.inl ⟨w, hw, hao, hbw, hsw⟩⟩
    · have haw : old a = e (Θ 1 w') := han.symm.trans (hab.trans hbn)
      obtain ⟨s, hs, hsw⟩ := hcross hw' (ha0 _ haw)
      exact Or.inr ⟨s, hs, hsw ▸ (hab.trans hbn), Or.inr ⟨w', hw', hbo, haw, hsw⟩⟩
    · have hab' : old a = old b := han.symm.trans (hab.trans hbn)
      exact Or.inl ⟨han, hbn, fun hm => hne (hrange a b ha hb hab' (han ▸ hm)),
        (holdcases a b ha hb hab').resolve_left hne⟩
  have hne0 : ∀ {w}, w ∈ plane → (Θ 1 w).1 = 0 → w ∈ openBox := fun {w} hw h0 => by
    by_contra hb
    rw [hΘ.eq_of_notMem 1 hb] at h0
    exact hpl h0 hw
  -- the transverse family
  have hpairnear : ∀ a : ι × ℂ, ‖a.2‖ ≤ 1 → old a ∉ range e →
      h a.1 =ᶠ[𝓝 (a.2, 0)] D.toFun a.1 := fun a ha hm => by
    filter_upwards [(hcont a.1 _ (hmem a ha)).preimage_mem_nhds (hbc.isOpen_compl.mem_nhds
      fun hb => hm (image_subset_range _ _ hb))] with q hq
    exact hsame _ q fun hm' => hq (hob hm')
  have hpush : ∀ a b : ι × ℂ, ‖a.2‖ ≤ 1 → ‖b.2‖ ≤ 1 → ‖a.2‖ < 1 ∧ ‖b.2‖ < 1 →
      ∀ w ∈ plane, ∀ s : ℝ, (s = 1 ∨ s = -1) → old a = e w → Θ 1 w = pt 0 0 0 (2 * s) →
      new a = e (pt 0 0 0 (2 * s)) → old b = e (pt 0 0 0 (2 * s)) → new b = new a → ∀ u v : ℂ,
        (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J (h a.1) (a.2, 0) (u, 0)) =
          mfderiv 𝓘(ℝ, ℂ × ℂ) J (h b.1) (b.2, 0) (v, 0) → u = 0 ∧ v = 0 := by
    intro a b ha hb hlt w hw s hs hao hsw han hbo hba u v huv
    have hd : ∀ k : ι × ℂ, ‖k.2‖ ≤ 1 → MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J (h k.1) (k.2, 0) :=
      fun k hk => ((hhs k.1).contMDiffAt (hS₁.mem_nhds (hmem k hk))).mdifferentiableAt (by simp)
    have hnewc : ∀ k : ι × ℂ, ‖k.2‖ ≤ 1 → ContinuousAt (fun y => new (k.1, y)) k.2 := fun k hk =>
      (hd k hk).continuousAt.comp (f := fun y : ℂ => (y, (0 : ℂ)))
        (continuous_id.prodMk continuous_const).continuousAt
    have holdc' : ∀ k : ι × ℂ, ‖k.2‖ ≤ 1 → ContinuousAt (fun y => old (k.1, y)) k.2 := fun k hk =>
      (holdc k.1).continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))
    have hball : ∀ k : ι × ℂ, ‖k.2‖ < 1 → ∀ᶠ y in 𝓝 k.2, ‖y‖ ≤ 1 := fun k hk =>
      eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hk)
        fun y (hy : ‖y‖ < 1) => hy.le
    have hregion : ∀ z : ℂ × ℂ, ∀ P : Set (ℂ × ℂ), IsOpen P → z ∈ P → ∀ (f : ℂ → M) (c : ℂ),
        ContinuousAt f c → f c = e z → ∀ᶠ y in 𝓝 c, ∃ z' ∈ P, e z' = f y :=
      fun z P hP hz f c hf hfc => hf.preimage_mem_nhds
        ((he.isOpenEmbedding.isOpenMap P hP).mem_nhds ⟨z, hz, hfc.symm⟩)
    have hcre : Continuous fun z : ℂ × ℂ => z.1.re := Complex.continuous_re.comp continuous_fst
    refine eq_zero_of_crossing he.isLocalDiffeomorph he.injective hs (hd a ha)
      (hhb a.1 _ (hmem a ha)).1 (hd b hb) (hhb b.1 _ (hmem b hb)).1 han (hba.trans han) ?_ ?_ huv
    · -- the pushed sheet lies in the graph
      filter_upwards [hball a hlt.1, hregion w {z | 1 / 2 < z.1.re}
          (isOpen_lt continuous_const hcre)
          (by show (1 : ℝ) / 2 < w.1.re; rw [hw.2]; norm_num) _ a.2 (holdc' a ha) hao,
        hregion (pt 0 0 0 (2 * s)) {z | |z.1.im| < 1 ∧ |s * z.2.im - 2| < 1 / 2}
          ((isOpen_lt (f := fun z : ℂ × ℂ => |z.1.im|) (by fun_prop) continuous_const).inter
            (isOpen_lt (f := fun z : ℂ × ℂ => |s * z.2.im - 2|) (by fun_prop) continuous_const))
          (by rcases hs with rfl | rfl <;> norm_num [pt]) _ a.2 (hnewc a ha) han]
        with y hy ⟨z, hz, hzy⟩ ⟨z', ⟨hz1, hz2⟩, hzy'⟩
      rcases hcases (a.1, y) hy with ⟨w', hw', -, hwn⟩ | ⟨-, h0⟩
      · obtain ⟨g2, g1⟩ := hΘg hw'
        rw [he.injective (hwn.symm.trans hzy'.symm)] at g1 g2
        rw [fingerProfile_near hz1.le hs ⟨by linarith [(abs_lt.1 hz2).1],
          by linarith [(abs_lt.1 hz2).2]⟩] at g1
        exact ⟨z', hzy'.symm, g2, g1⟩
      · have : z.1 = 0 := h0 z hzy.symm
        norm_num [this] at hz
    · -- the sheet which stays lies in the first plane
      filter_upwards [hball b hlt.2, hregion (pt 0 0 0 (2 * s)) {z | z.1.re < 1 / 2}
        (isOpen_lt hcre continuous_const) (by norm_num [pt]) _ b.2 (holdc' b hb) hbo]
        with y hy ⟨z, hz, hzy⟩
      rcases hcases (b.1, y) hy with ⟨w', hw', hwo, -⟩ | ⟨hn, h0⟩
      · obtain rfl := he.injective (hzy.trans hwo)
        norm_num [hw'.2] at hz
      · exact ⟨z, hn.trans hzy.symm, h0 z hzy.symm⟩
  have H : Plumbing.IsTransverseFamily J h r₁ := by
    refine ⟨hr₁, hhs, hhb, hhi, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨hne, ha, hb, hab⟩
      rcases hco a b hne ha hb hab with ⟨-, -, -, hp | hp⟩ | ⟨s, -, -, hw | hw⟩
      exacts [(holdpair _ hp).2.1, (holdpair _ hp).2.2.1,
        (hw.elim fun w hw => (holde a ha w hw.2.1).1.1),
        (hw.elim fun w hw => (holde a ha _ hw.2.2.1).1.1)]
    · rintro ⟨a, b⟩ ⟨hne, ha, hb, hab⟩ u v huv
      rcases hco a b hne ha hb hab with ⟨hao, hbo, hm, hp⟩ | ⟨s, hs, han, hw | hw⟩
      · rw [(hpairnear a ha (hao ▸ hm)).mfderiv_eq,
          (hpairnear b hb
            (hbo ▸ fun h' => hm ((show new a = new b from hab).symm ▸ h'))).mfderiv_eq]
          at huv
        rcases hp with hp | hp
        · exact D.eq_zero_of_mfderiv_eq hp huv
        · exact (D.eq_zero_of_mfderiv_eq hp huv.symm).symm
      · obtain ⟨w, hw, hao, hbo, hsw⟩ := hw
        exact hpush a b ha hb ⟨(holde a ha w hao).1.1, (holde b hb _ hbo).1.1⟩ w hw s hs hao hsw
          han (hsw ▸ hbo) hab.symm u v huv
      · obtain ⟨w, hw, hbo, hao, hsw⟩ := hw
        exact (hpush b a hb ha ⟨(holde b hb w hbo).1.1, (holde a ha _ hao).1.1⟩ w hw s hs hbo hsw
          ((show new a = new b from hab) ▸ han) (hsw ▸ hao) hab v u huv.symm).symm
    · rintro ⟨a, b⟩ ⟨-, ha, hb, hab⟩ A hA
      exact det_pos_of_preservesAt (hho a.1 _ (hmem a ha)) (hho b.1 _ (hmem b hb)) hab hA
    · rintro ⟨a, b⟩ ⟨hne, ha, hb, hab⟩ ⟨a', b'⟩ ⟨hne', -, hb', hab'⟩ (rfl : a = a')
      by_contra hbb
      change new a = new b at hab
      change new a = new b' at hab'
      have hbb' : new b = new b' := hab.symm.trans hab'
      rcases hco a b hne ha hb hab with ⟨hao, hbo, hm, hp⟩ | ⟨s, -, han, hw⟩
      · rcases hco a b' hne' ha hb' hab' with ⟨-, hbo', -, hp'⟩ | ⟨s, -, han, -⟩
        · rcases hco b b' hbb hb hb' hbb' with ⟨-, -, -, hp''⟩ | ⟨s, -, hbn, -⟩
          · have key : ∀ {x y y' : ι × ℂ}, (x, y) ∈ D.pairs ∨ (y, x) ∈ D.pairs →
                (x, y') ∈ D.pairs ∨ (y', x) ∈ D.pairs → y = y' := by
              intro x y y' h1 h2
              by_contra hy
              have hr := D.radius_pos
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · have := (D.separated _ h1 _ h2).1 rfl fun h' => hy (congrArg Prod.snd h')
                simp at this; linarith
              · have := (D.separated _ h1 _ h2).2.2 rfl
                simp at this; linarith
              · have := (D.separated _ h2 _ h1).2.2 rfl
                simp at this; linarith
              · have := (D.separated _ h1 _ h2).2.1 rfl fun h' => hy (congrArg Prod.fst h')
                simp at this; linarith
            exact hbb (key hp hp')
          · exact hm ⟨_, hbn.symm.trans hab.symm⟩
        · exact hm ⟨_, han.symm⟩
      -- exactly one sheet at a new crossing is pushed
      have honly : ∀ k : ι × ℂ, ‖k.2‖ ≤ 1 → new k = e (pt 0 0 0 (2 * s)) → ∀ k' : ι × ℂ,
          ‖k'.2‖ ≤ 1 → new k' = e (pt 0 0 0 (2 * s)) → k ≠ k' →
            (old k = e (pt 0 0 0 (2 * s)) ↔ old k' ≠ e (pt 0 0 0 (2 * s))) := by
        intro k hk hkn k' hk' hkn' hkk
        rcases hco k k' hkk hk hk' (hkn.trans hkn'.symm) with ⟨-, -, hm, -⟩ | ⟨t, -, ht, h'⟩
        · exact absurd ⟨_, hkn.symm⟩ hm
        · have hst : pt 0 0 0 (2 * t) = pt 0 0 0 (2 * s) := he.injective (ht.symm.trans hkn)
          rw [hst] at h'
          have hnp : ∀ {x : ι × ℂ} {w}, w ∈ plane → old x = e w →
              old x ≠ e (pt 0 0 0 (2 * s)) := fun hw hx hx' =>
            hpl (z := pt 0 0 0 (2 * s)) rfl (he.injective (hx'.symm.trans hx) ▸ hw)
          rcases h' with ⟨w, hw, ho, ho', hw'⟩ | ⟨w, hw, ho', ho, hw'⟩
          · exact iff_of_false (hnp hw ho) (not_not.2 (hw' ▸ ho'))
          · exact iff_of_true (hw' ▸ ho) (hnp hw ho')
      have h1 := honly a ha han b hb (hab ▸ han) hne
      have h2 := honly a ha han b' hb' (hab' ▸ han) hne'
      have h3 := honly b hb (hab ▸ han) b' hb' (hab' ▸ han) hbb
      tauto
  refine ⟨r₁, hr₁D, h, H, hsame, ?_, fun i x hx => ?_, fun z hz => ?_, fun a ha =>
    (hcases a ha).imp_left fun ⟨w, hw, hwo, hwn⟩ => ⟨w, hw, hwo, hΘpl w hw ▸ hwn⟩, hsupp'⟩
  · obtain ⟨ρ, hρ, hρsub⟩ := exists_lt_subset_ball
      (isCompact_iUnion hUc).isClosed (iUnion_subset hU1)
    exact ⟨ρ, hρ, fun j p hp => hsameU j p fun hm =>
      (mem_ball_zero_iff.1 (hρsub (mem_iUnion.2 ⟨j, hm⟩))).not_gt hp⟩
  · by_cases hb : old (i, x) ∈ e '' openBox
    · rcases hcases (i, x) hx with ⟨w, -, hwo, hwn⟩ | ⟨hn, -⟩
      · obtain ⟨w', hw', hw'e⟩ := hb
        obtain rfl := he.injective (hw'e.trans hwo)
        exact Or.inr ⟨⟨_, hw', hwo.symm⟩, ⟨_, (hΘ.mem_iff 1 _).2 hw', hwn.symm⟩⟩
      · exact Or.inl hn
    · exact Or.inl (hsame i _ hb)
  · obtain ⟨a, b⟩ := z
    obtain ⟨hne, ha, hb, hab⟩ := hz
    rcases hco a b hne ha hb hab with ⟨-, -, -, hp⟩ | ⟨s, -, -, hw⟩
    · exact hp.imp_right Or.inl
    refine Or.inr (Or.inr ?_)
    rcases hw with ⟨w, hw, hao, -, hsw⟩ | ⟨w, hw, -, hao, hsw⟩
    · exact ⟨w, hne0 hw (by rw [hsw]; rfl), hao.symm⟩
    · exact ⟨_, (hΘ.mem_iff 1 w).2 (hne0 hw (by rw [hsw]; rfl)), hao.symm⟩

end DiscEmbedding.PlumbedDiscs
