/-
Lemmas only: motions of a surface that straighten the sheets of a family of maps.
-/
import Canon.Lemmas.Analysis.HalfPlaneInverse
import Canon.Lemmas.BareCurves.Node.SheetCharts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Motions of the sheets

In a smooth family of surfaces near a curve with sheets the first coordinates of the sheets are near
the points of the disc.  A smooth family of diffeomorphisms makes them equal.

## Main results

* `BareCurves.exists_inverse_family_of_near_id`: smooth families of maps near the identity have
  smooth families of inverses.
* `BareCurves.HasSheets.exists_motion`: the motions of the surface.
-/

open Complex Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Families of maps** of the plane or of the closed half plane near the identity have smooth
families of inverses. -/
theorem exists_inverse_family_of_near_id {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] {O : Set P} (hO : IsOpen O) {H : Set ℂ} (hH : H = univ ∨ H = {z | 0 ≤ z.im})
    {f : P → ℂ → ℂ} (hf : ContDiffOn ℝ ∞ (fun q : P × ℂ => f q.1 q.2) (O ×ˢ H))
    (hd : ∀ e ∈ O, ∀ z ∈ H, ‖fderivWithin ℝ (f e) H z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (hb : ∀ e ∈ O, MapsTo (f e) (frontier H) (frontier H)) :
    ∃ g : P → ℂ → ℂ, ContDiffOn ℝ ∞ (fun q : P × ℂ => g q.1 q.2) (O ×ˢ H) ∧
      ∀ e ∈ O, BijOn (f e) H H ∧ InvOn (g e) (f e) H H := by
  have hc : Convex ℝ H := by
    rcases hH with rfl | rfl
    · exact convex_univ
    · exact convex_halfSpace_im_ge 0
  have hu : UniqueDiffOn ℝ H := by
    rcases hH with rfl | rfl
    · exact uniqueDiffOn_univ
    · refine uniqueDiffOn_convex hc ?_
      rw [interior_setOfPred_le_im]
      exact ⟨I, by simp⟩
  have hfe (e) (he : e ∈ O) : ContDiffOn ℝ ∞ (f e) H :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨he, hz⟩
  have key (e) (he : e ∈ O) := exists_inverse_of_near_id hH (hfe e he) (hd e he) (hb e he)
  choose! g hg hbij hinv using key
  refine ⟨g, ?_, fun e he => ⟨hbij e he, hinv e he⟩⟩
  have hg' (e) (he : e ∈ O) : MapsTo (g e) H H := fun a ha => by
    obtain ⟨z, hz, rfl⟩ := (hbij e he).surjOn ha
    rwa [(hinv e he).1 hz]
  have hi (e) (he : e ∈ O) (z) (hz : z ∈ H) (w) (hw : w ∈ H) : ‖z - w‖ ≤ 2 * ‖f e z - f e w‖ := by
    have h1 := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z => f e z - z)
      (fun z hz => ((hfe e he).differentiableOn (by simp) z hz).hasFDerivWithinAt.sub
        (hasFDerivWithinAt_id z H)) (hd e he) hw hz
    have h2 := norm_sub_norm_le (z - w) (f e z - f e w)
    have h3 : z - w - (f e z - f e w) = -(f e z - z - (f e w - w)) := by ring
    rw [h3, norm_neg] at h2
    linarith
  have hF : ContDiffOn ℝ ∞ (fun q : P × ℂ => (q.1, f q.1 q.2)) (O ×ˢ H) :=
    contDiff_fst.contDiffOn.prodMk hf
  refine (ContDiffOn.of_leftInverse hF (.prod hO.uniqueDiffOn hu) (fun q hq => ?_)
    (g := fun q => (q.1, g q.1 q.2)) (t := O ×ˢ H) (continuousOn_fst.prodMk fun q hq => ?_)
      (fun q hq => ⟨hq.1, hg' q.1 hq.1 hq.2⟩)
        fun q hq => Prod.ext rfl ((hinv q.1 hq.1).2 hq.2)).snd
  · have h1 := (hf.differentiableOn (by simp) q hq).hasFDerivWithinAt
    set D := fderivWithin ℝ (fun q : P × ℂ => f q.1 q.2) (O ×ˢ H) q
    have h2 : HasFDerivWithinAt (f q.1) (D.comp (.inr ℝ P ℂ)) H q.2 :=
      HasFDerivWithinAt.comp (f := fun z => (q.1, z)) q.2 h1
        (hasFDerivAt_prodMk_right q.1 q.2).hasFDerivWithinAt fun z hz => ⟨hq.1, hz⟩
    obtain ⟨u, hu'⟩ := isUnit_one_sub_of_norm_lt_one
      (x := ContinuousLinearMap.id ℝ ℂ - D.comp (.inr ℝ P ℂ)) (by
        rw [norm_sub_rev, ← h2.fderivWithin (hu q.2 hq.2)]
        exact (hd q.1 hq.1 q.2 hq.2).trans_lt (by norm_num))
    let B := ContinuousLinearEquiv.unitsEquiv ℝ ℂ u
    have hB : (B : ℂ →L[ℝ] ℂ) = D.comp (.inr ℝ P ℂ) := hu'.trans (sub_sub_cancel _ _)
    refine ⟨(ContinuousLinearEquiv.refl ℝ P).skewProd B (D.comp (.inl ℝ P ℂ)), ?_⟩
    refine (hasFDerivWithinAt_fst.prodMk h1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have h3 : B v.2 = D (0, v.2) := congrArg (fun L : ℂ →L[ℝ] ℂ => L v.2) hB
    refine Prod.ext rfl ?_
    show D v = B v.2 + D (v.1, 0)
    rw [h3, ← map_add]
    simp
  · have h1 : ContinuousWithinAt (fun r : P × ℂ => f r.1 (g q.1 q.2)) (O ×ˢ H) q :=
      (hf.continuousOn (q.1, g q.1 q.2) ⟨hq.1, hg' q.1 hq.1 hq.2⟩).comp (f := fun r : P × ℂ =>
        (r.1, g q.1 q.2)) (by fun_prop) fun r hr => ⟨hr.1, hg' q.1 hq.1 hq.2⟩
    have h2 : Tendsto (fun r : P × ℂ => 2 * ‖r.2 - f r.1 (g q.1 q.2)‖) (𝓝[O ×ˢ H] q) (𝓝 0) := by
      have h3 := ((continuousWithinAt_snd.sub h1).norm.const_mul 2).tendsto
      simp only [Pi.sub_apply] at h3
      rwa [(hinv q.1 hq.1).2 hq.2, sub_self, norm_zero, mul_zero] at h3
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ?_ h2)
    filter_upwards [self_mem_nhdsWithin] with r hr
    have h3 := hi r.1 hr.1 _ (hg' r.1 hr.1 hr.2) _ (hg' q.1 hq.1 hq.2)
    rwa [(hinv r.1 hr.1).2 hr.2] at h3


/-- **Motions of a disc** or a half disc that undo a small change of the coordinate. -/
theorem exists_disc_motion {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {Ω : Set ℂ} (hΩ : Ω = halfDisc 2 ∨ Ω = ball 0 2) {e₀ : P} {O : Set P} (hO : O ∈ 𝓝 e₀)
    {g : P → ℂ → ℂ}
    (hg : ContDiffOn ℝ ∞ (fun q : P × ℂ => g q.1 q.2) (O ×ˢ (Ω ∩ ball 0 (39 / 20))))
    (hg₀ : ∀ a ∈ Ω, g e₀ a = a)
    (hgb : ∀ e ∈ O, ∀ a ∈ Ω, ‖a‖ < 39 / 20 → a ∉ interior Ω → (g e a).im = 0) :
    ∃ O' ∈ 𝓝 e₀, ∃ η h : P → ℂ → ℂ, ContDiffOn ℝ ∞ (fun q : P × ℂ => η q.1 q.2) (O' ×ˢ Ω) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℂ => h q.1 q.2) (O' ×ˢ Ω) ∧ (∀ a ∈ Ω, h e₀ a = a) ∧
      ∀ e ∈ O', MapsTo (η e) Ω Ω ∧ MapsTo (h e) Ω Ω ∧ InvOn (h e) (η e) Ω Ω ∧
        ∀ a ∈ Ω, (77 / 40 ≤ ‖a‖ → η e a = a) ∧ (‖a‖ < 15 / 8 → g e (h e a) = a) := by
  obtain ⟨H, hH, hHc, hΩH, hHb⟩ : ∃ H : Set ℂ, (H = univ ∨ H = {z | 0 ≤ z.im}) ∧ IsClosed H ∧
      Ω = H ∩ ball 0 2 ∧ ∀ a ∈ frontier H, a ∉ interior Ω := by
    rcases hΩ with rfl | rfl
    · refine ⟨_, .inr rfl, isClosed_le continuous_const continuous_im, Series.halfDisc_eq 2,
        fun a ha ha' => ?_⟩
      rw [frontier_setOfPred_le_im] at ha
      rw [Series.interior_halfDisc] at ha'
      exact ha'.1.ne' ha
    · exact ⟨univ, .inl rfl, isClosed_univ, (univ_inter _).symm, by simp⟩
  have hu : UniqueDiffOn ℝ H := by
    rcases hH with rfl | rfl
    · exact uniqueDiffOn_univ
    · refine uniqueDiffOn_convex (convex_halfSpace_im_ge 0) ?_
      rw [interior_setOfPred_le_im]
      exact ⟨I, by simp⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨19 / 10, 77 / 40, by norm_num, by norm_num⟩
  have hχ {z : ℂ} (hz : 77 / 40 ≤ ‖z‖) : χ z = 0 := χ.zero_of_le_dist (by simpa using hz)
  let f (e : P) (z : ℂ) : ℂ := z + χ z • (g e z - z)
  have hf0 (e : P) {z : ℂ} (hz : 77 / 40 ≤ ‖z‖) : f e z = z := by simp only [f, hχ hz]; simp
  have hf₀ {z : ℂ} (hz : z ∈ H) : f e₀ z = z := by
    rcases le_or_gt (77 / 40) ‖z‖ with h | h
    · exact hf0 e₀ h
    · have h1 : z ∈ Ω := hΩH ▸ ⟨hz, mem_ball_zero_iff.2 (h.trans (by norm_num))⟩
      simp only [f, hg₀ z h1, sub_self, smul_zero, add_zero]
  have hf : ContDiffOn ℝ ∞ (fun q : P × ℂ => f q.1 q.2) (interior O ×ˢ H) := by
    intro q hq
    rcases lt_or_ge ‖q.2‖ (39 / 20) with h | h
    · have h1 : O ×ˢ (Ω ∩ ball 0 (39 / 20)) ∈ 𝓝[interior O ×ˢ H] q := by
        refine mem_nhdsWithin.2 ⟨{r | ‖r.2‖ < 39 / 20},
          isOpen_lt continuous_snd.norm continuous_const, h, fun r hr => ?_⟩
        refine ⟨interior_subset hr.2.1, hΩH ▸ ⟨hr.2.2, ?_⟩, mem_ball_zero_iff.2 hr.1⟩
        exact mem_ball_zero_iff.2 (hr.1.trans (by norm_num))
      have h2 := (hg q (mem_of_mem_nhdsWithin hq h1)).mono_of_mem_nhdsWithin h1
      exact contDiffWithinAt_snd.add
        ((χ.contDiff.comp_contDiffWithinAt contDiffWithinAt_snd).smul (h2.sub contDiffWithinAt_snd))
    · have h1 : ∀ᶠ r : P × ℂ in 𝓝 q, f r.1 r.2 = r.2 := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds
          (show 77 / 40 < ‖q.2‖ from lt_of_lt_of_le (by norm_num) h)] with r hr using hf0 _ hr.le
      exact contDiffWithinAt_snd.congr_of_eventuallyEq (h1.filter_mono nhdsWithin_le_nhds)
        h1.self_of_nhds
  have hD (e) (he : e ∈ interior O) (z) (hz : z ∈ H) : fderivWithin ℝ (f e) H z =
      (fderivWithin ℝ (fun q : P × ℂ => f q.1 q.2) (interior O ×ˢ H) (e, z)).comp (.inr ℝ P ℂ) := by
    refine HasFDerivWithinAt.fderivWithin ?_ (hu z hz)
    exact HasFDerivWithinAt.comp (f := fun z => (e, z)) z
      (hf.differentiableOn (by simp) (e, z) ⟨he, hz⟩).hasFDerivWithinAt
        (hasFDerivAt_prodMk_right e z).hasFDerivWithinAt fun w hw => ⟨he, hw⟩
  have hnear : ∀ᶠ e in 𝓝 e₀, ∀ z ∈ H, ‖fderivWithin ℝ (f e) H z - .id ℝ ℂ‖ ≤ 1 / 2 ∧
      ‖f e z - z‖ < 1 / 40 := by
    have hs := UniqueDiffOn.prod (𝕜 := ℝ) (isOpen_interior (s := O)).uniqueDiffOn hu
    have h1 : ∀ᶠ e in 𝓝 e₀, ∀ z ∈ H ∩ closedBall 0 2, e ∈ interior O → z ∈ H →
        ‖fderivWithin ℝ (f e) H z - .id ℝ ℂ‖ < 1 / 2 ∧ ‖f e z - z‖ < 1 / 40 := by
      have hK : IsCompact (H ∩ closedBall 0 2) := (isCompact_closedBall 0 2).inter_left hHc
      refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
      have hq : (e₀, z) ∈ interior O ×ˢ H := ⟨mem_interior_iff_mem_nhds.2 hO, hz.1⟩
      have h2 := ((((hf.continuousOn_fderivWithin hs (by simp)).clm_comp continuousOn_const).sub
        continuousOn_const).norm (e₀, z) hq).tendsto.eventually_lt_const (u := 1 / 2) (by
          simp only [Pi.sub_apply]
          rw [← hD e₀ hq.1 z hq.2, fderivWithin_congr (fun w hw => hf₀ hw) (hf₀ hq.2),
            fderivWithin_fun_id (hu z hq.2), sub_self, norm_zero]
          norm_num)
      have h3 := ((hf.continuousOn.sub continuousOn_snd).norm
        (e₀, z) hq).tendsto.eventually_lt_const (u := 1 / 40) (by
          simp only [Pi.sub_apply]
          rw [hf₀ hq.2, sub_self, norm_zero]
          norm_num)
      filter_upwards [eventually_nhdsWithin_iff.1 (h2.and h3)] with q hq h4 h5
      rw [hD q.1 h4 q.2 h5]
      exact hq ⟨h4, h5⟩
    filter_upwards [h1, interior_mem_nhds.2 hO] with e he he' z hz
    rcases le_or_gt ‖z‖ 2 with h | h
    · have h2 := he z ⟨hz, mem_closedBall_zero_iff.2 h⟩ he' hz
      exact ⟨h2.1.le, h2.2⟩
    · have h2 : f e =ᶠ[𝓝[H] z] id := by
        refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
          using hf0 e ((by norm_num : (77 / 40 : ℝ) ≤ 2).trans hw.le)
      rw [h2.fderivWithin_eq (h2.self_of_nhdsWithin hz), fderivWithin_id (hu z hz), sub_self,
        norm_zero, h2.self_of_nhdsWithin hz, id, sub_self, norm_zero]
      norm_num
  obtain ⟨O', hO', hO'o, he₀⟩ := _root_.mem_nhds_iff.1
    (Filter.Eventually.and (interior_mem_nhds.2 hO : ∀ᶠ e in 𝓝 e₀, e ∈ interior O) hnear)
  obtain ⟨h, hh, hfh⟩ := exists_inverse_family_of_near_id hO'o hH
    (hf.mono (prod_mono_left fun e he => (hO' he).1)) (fun e he z hz => ((hO' he).2 z hz).1)
      fun e he z hz => by
        rcases hH with rfl | rfl
        · simp at hz
        · rcases le_or_gt (77 / 40) ‖z‖ with h | h
          · rwa [hf0 e h]
          · have h1 := hHb z hz
            rw [frontier_setOfPred_le_im, mem_ofPred_eq] at hz ⊢
            have h2 := hgb e (interior_subset (hO' he).1) z (hΩH ▸ ⟨hz.ge, mem_ball_zero_iff.2
              (h.trans (by norm_num))⟩) (h.trans (by norm_num)) h1
            simp [f, hz, h2]
  have hΩ' : Ω ⊆ H := hΩH ▸ inter_subset_left
  have hm (e) (he : e ∈ O') (a) (ha : a ∈ Ω) : h e a ∈ Ω := by
    obtain ⟨z, hz, rfl⟩ := (hfh e he).1.surjOn (hΩ' ha)
    rw [(hfh e he).2.1 hz, hΩH]
    refine ⟨hz, not_not.1 fun hz' => ?_⟩
    rw [mem_ball_zero_iff, not_lt] at hz'
    rw [hf0 e ((by norm_num : (77 / 40 : ℝ) ≤ 2).trans hz'), hΩH, mem_inter_iff,
      mem_ball_zero_iff] at ha
    exact ha.2.not_ge hz'
  refine ⟨O', hO'o.mem_nhds he₀, f, h, ?_, hh.mono (prod_mono_right hΩ'), fun a ha => ?_,
    fun e he => ⟨fun a ha => ?_, hm e he, ?_, fun a ha => ⟨hf0 e, fun ha' => ?_⟩⟩⟩
  · exact hf.mono (prod_mono (fun e he => (hO' he).1) hΩ')
  · exact (congrArg (h e₀) (hf₀ (hΩ' ha))).symm.trans ((hfh e₀ he₀).2.1 (hΩ' ha))
  · have h1 := (hfh e he).1.mapsTo (hΩ' ha)
    rw [hΩH]
    refine ⟨h1, not_not.1 fun h2 => ?_⟩
    rw [mem_ball_zero_iff, not_lt] at h2
    have h3 := (hfh e he).1.injOn h1 (hΩ' ha) (hf0 e ((by norm_num : (77 / 40 : ℝ) ≤ 2).trans h2))
    rw [hΩH, ← h3, mem_inter_iff, mem_ball_zero_iff] at ha
    exact ha.2.not_ge h2
  · exact ⟨(hfh e he).2.1.mono hΩ', (hfh e he).2.2.mono hΩ'⟩
  · have h1 : f e (h e a) = a := (hfh e he).2.2 (hΩ' ha)
    have h2 := ((hO' he).2 (h e a) (hΩ' (hm e he a ha))).2
    rw [h1] at h2
    have h3 : χ (h e a) = 1 := χ.one_of_mem_closedBall (by
      have := norm_sub_norm_le (h e a) a
      rw [norm_sub_rev] at this
      rw [mem_closedBall_zero_iff]
      show ‖h e a‖ ≤ 19 / 10
      linarith)
    simp only [f, h3, one_smul, add_sub_cancel] at h1
    exact h1


namespace HasSheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Set P}

/-- Motions of the discs are motions of the surface. -/
theorem exists_implant (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    {η : Fin n → P → ℂ → ℂ} (hO : IsOpen O)
    (hη : ∀ k, ContDiffOn ℝ ∞ (fun q : P × ℂ => η k q.1 q.2) (O ×ˢ Ω))
    (hm : ∀ k, ∀ e ∈ O, MapsTo (η k e) Ω Ω) {R : ℝ} (hR : R < 2)
    (hη' : ∀ k, ∀ e ∈ O, ∀ a ∈ Ω, R ≤ ‖a‖ → η k e a = a) :
    ∃ ρ : P → S → S, ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : P × S => ρ q.1 q.2)
        (O ×ˢ univ) ∧ (∀ e k, ∀ a ∈ Ω, ρ e (κ k a) = κ k (η k e a)) ∧
      ∀ e p, (∀ k, ∀ a ∈ Ω, p ≠ κ k a) → ρ e p = p := by
  have key (e : P) (p : S) : ∃ p', (∀ k, ∀ a ∈ Ω, p = κ k a → p' = κ k (η k e a)) ∧
      ((∀ k, ∀ a ∈ Ω, p ≠ κ k a) → p' = p) := by
    by_cases hp : ∀ k, ∀ a ∈ Ω, p ≠ κ k a
    · exact ⟨p, fun k a ha h => absurd h (hp k a ha), fun _ => rfl⟩
    · push Not at hp
      obtain ⟨k, a, ha, rfl⟩ := hp
      refine ⟨κ k (η k e a), fun l b hb hab => ?_, fun h => absurd rfl (h k a ha)⟩
      obtain rfl : k = l := by_contra fun hkl => disjoint_left.1 (h.disjoint k l hkl)
        (mem_image_of_mem _ ha) (hab ▸ mem_image_of_mem _ hb)
      have h1 := h.apply_zero k a ha
      rw [hab, h.apply_zero k b hb] at h1
      rw [h1]
  choose ρ hρ hρ' using key
  refine ⟨ρ, fun q hq => ?_, fun e k a ha => hρ e _ k a ha rfl, hρ'⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hp : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ R → q.2 ≠ κ k a
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hO.prod (h.isOpen_off hR)).mem_nhds ⟨hq.1, hp⟩] with r hr
    by_cases hr' : ∀ k, ∀ a ∈ Ω, r.2 ≠ κ k a
    · exact hρ' r.1 r.2 hr'
    · push Not at hr'
      obtain ⟨k, a, ha, hra⟩ := hr'
      rw [hρ r.1 r.2 k a ha hra, hη' k r.1 hr.1 a ha (le_of_not_ge fun h => hr.2 k a ha h hra), hra]
  · push Not at hp
    obtain ⟨k, a, ha, -, hqa⟩ := hp
    obtain ⟨e, _⟩ := q
    obtain rfl := hqa
    let T : P × S → P × ℂ := fun q => (q.1, φ t₀ (u q.2) 0)
    have hT : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, P × ℂ) ∞ T (e, κ k a) :=
      contMDiffAt_fst.prodMk_space
        ((h.contMDiffAt_apply_zero hu k ha).comp (e, κ k a) contMDiffAt_snd)
    have h1 : ∀ᶠ q : P × S in 𝓝 (e, κ k a), T q ∈ O ×ˢ Ω ∧ κ k (T q).2 = q.2 := by
      filter_upwards [(hO.preimage continuous_fst).mem_nhds hq.1,
        (continuous_snd.tendsto (e, κ k a)).eventually (h.eventually_eq k ha)] with q hq hq'
        using ⟨⟨hq, hq'.1⟩, hq'.2⟩
    have h2 := ((h.contMDiffOn k).comp (hη k).contMDiffOn fun q hq => hm k q.1 hq.1 hq.2)
      (T (e, κ k a)) h1.self_of_nhds.1
    have h3 := h2.comp (e, κ k a) (hT.contMDiffWithinAt (s := {q | T q ∈ O ×ˢ Ω})) fun q hq => hq
    exact (h3.contMDiffAt (h1.mono fun q hq => hq.1)).congr_of_eventuallyEq
      (h1.mono fun q hq => hρ q.1 q.2 k _ hq.1.2 hq.2.symm)

/-- **Motions of the surface** after which the first coordinates of the sheets are the points of the
disc. -/
theorem exists_motion [CompleteSpace P] (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {e₀ : P} (hO : O ∈ 𝓝 e₀) {g : Fin n → P → ℂ → ℂ}
    (hg : ∀ k, ContDiffOn ℝ ∞ (fun q : P × ℂ => g k q.1 q.2) (O ×ˢ (Ω ∩ ball 0 (39 / 20))))
    (hg₀ : ∀ k, ∀ a ∈ Ω, g k e₀ a = a)
    (hgb : ∀ k, ∀ e ∈ O, ∀ a ∈ Ω, ‖a‖ < 39 / 20 → a ∉ interior Ω → (g k e a).im = 0) :
    ∃ O' ∈ 𝓝 e₀, ∃ ρ : P → S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        (fun q : P × S => ρ q.1 q.2) (O' ×ˢ univ) ∧ (∀ p, ρ e₀ p = p) ∧
      ∀ e ∈ O', ∀ k, ∀ a ∈ Ω, ‖a‖ < 15 / 8 → ∃ b ∈ Ω, ρ e (κ k a) = κ k b ∧ g k e b = a := by
  choose O₁ hO₁ η f hη hf hf₀ hηf using fun k =>
    exists_disc_motion h.domain hO (hg k) (hg₀ k) (hgb k)
  obtain ⟨O', hO', hO'o, he₀⟩ := _root_.mem_nhds_iff.1 (iInter_mem.2 hO₁)
  have hO'k (k) : O' ⊆ O₁ k := hO'.trans (iInter_subset _ k)
  obtain ⟨ρ, hρ, hρ₁, hρ₂⟩ := h.exists_implant hu hO'o (η := f)
    (fun k => (hf k).mono (prod_mono_left (hO'k k))) (fun k e he => (hηf k e (hO'k k he)).2.1)
    (R := 77 / 40) (by norm_num) fun k e he a ha ha' => by
      have h1 := hηf k e (hO'k k he)
      conv_lhs => rw [← (h1.2.2.2 a ha).1 ha']
      exact h1.2.2.1.1 ha
  obtain ⟨ρ', hρ', hρ'₁, hρ'₂⟩ := h.exists_implant hu hO'o (η := η)
    (fun k => (hη k).mono (prod_mono_left (hO'k k))) (fun k e he => (hηf k e (hO'k k he)).1)
    (R := 77 / 40) (by norm_num) fun k e he a ha => ((hηf k e (hO'k k he)).2.2.2 a ha).1
  have hinv {e} (he : e ∈ O') (p : S) : ρ' e (ρ e p) = p ∧ ρ e (ρ' e p) = p := by
    by_cases hp : ∀ k, ∀ a ∈ Ω, p ≠ κ k a
    · exact ⟨by rw [hρ₂ e p hp, hρ'₂ e p hp], by rw [hρ'₂ e p hp, hρ₂ e p hp]⟩
    · push Not at hp
      obtain ⟨k, a, ha, rfl⟩ := hp
      obtain ⟨h1, h2, h3, -⟩ := hηf k e (hO'k k he)
      rw [hρ₁ e k a ha, hρ'₁ e k _ (h2 ha), hρ'₁ e k a ha, hρ₁ e k _ (h1 ha), h3.1 ha, h3.2 ha]
      exact ⟨rfl, rfl⟩
  have hs {ρ : P → S → S} (hρ : ContMDiffOn (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun q : P × S => ρ q.1 q.2) (O' ×ˢ univ)) {e} (he : e ∈ O') :
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (ρ e) := fun p =>
    (hρ.contMDiffAt (x := (e, p)) ((hO'o.prod isOpen_univ).mem_nhds ⟨he, mem_univ p⟩)).comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have key (e : P) : ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S, e ∈ O' → ∀ p, Φ p = ρ e p := by
    by_cases he : e ∈ O'
    · exact ⟨⟨⟨ρ e, ρ' e, fun p => (hinv he p).1, fun p => (hinv he p).2⟩, hs hρ he, hs hρ' he⟩,
        fun _ _ => rfl⟩
    · exact ⟨.refl _ _ _, fun h => absurd h he⟩
  choose Φ hΦ using key
  refine ⟨O', hO'o.mem_nhds he₀, Φ, hρ.congr fun q hq => hΦ q.1 hq.1 q.2, fun p => ?_,
    fun e he k a ha ha' => ?_⟩
  · rw [hΦ e₀ he₀]
    by_cases hp : ∀ k, ∀ a ∈ Ω, p ≠ κ k a
    · exact hρ₂ e₀ p hp
    · push Not at hp
      obtain ⟨k, a, ha, rfl⟩ := hp
      rw [hρ₁ e₀ k a ha, hf₀ k a ha]
  · obtain ⟨-, h2, -, h3⟩ := hηf k e (hO'k k he)
    exact ⟨f k e a, h2 ha, (hΦ e he _).trans (hρ₁ e k a ha), (h3 a ha).2 ha'⟩

end HasSheets

end BareCurves
