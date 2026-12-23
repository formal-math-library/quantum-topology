/-
The preimage of a convex set with one branch point deforms onto the fibre over that point.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Hausdorff

/-!
# Radial deformation of a branched cover

A map of a compact Hausdorff space to a set in a normed space that is a covering over a convex
set `L` less one of its points `b`, with finitely many points over `b`, can have branching over
`b` only.  The segments towards `b` lift uniquely and the lift of each has one limit, so the
preimage of `L` deforms onto the fibre over `b`.

## Main result

* `BranchedCover.exists_deformation_onto_fibre`
-/

open Set Metric Filter Topology
open scoped unitInterval

noncomputable section

namespace BranchedCover

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {G : Y → K}

/-- **Radial deformation.** If `G` covers a convex set less its point `b`, the preimage of the
set deforms onto the fibre over `b`, which stays fixed. -/
theorem exists_deformation_onto_fibre (hG : Continuous G) {L : Set E} (hLK : L ⊆ K)
    (hL : Convex ℝ L) {b : E} (hb : b ∈ L)
    (hcov : IsCoveringMapOn G (Subtype.val ⁻¹' (L \ {b})))
    (hfin : {y | (G y : E) = b}.Finite) :
    ∃ H : C({y | (G y : E) ∈ L} × I, {y | (G y : E) ∈ L}), (∀ a, H (a, 0) = a) ∧
      (∀ a, (G (H (a, 1) : Y) : E) = b) ∧
      ∀ a : {y | (G y : E) ∈ L}, (G (a : Y) : E) = b → ∀ t, H (a, t) = a := by
  classical
  set g : Y → E := fun y => (G y : E)
  have hg : Continuous g := continuous_subtype_val.comp hG
  set s : Set K := Subtype.val ⁻¹' (L \ {b})
  have hp : IsCoveringMap (s.restrictPreimage G) := hcov.isCoveringMap_restrictPreimage
  -- the segment towards `b`, and its distance from `b`
  let seg : E → ℝ → E := fun w t => (1 - t) • w + t • b
  have hseg : ∀ w t, seg w t - b = (1 - t) • (w - b) := fun w t => by
    simp only [seg, smul_sub, sub_smul, one_smul]
    abel
  have hmem : ∀ w ∈ L, ∀ t ∈ Icc (0 : ℝ) 1, seg w t ∈ L := fun w hw t ht =>
    hL hw hb (by linarith [ht.2]) ht.1 (by ring)
  have hne : ∀ w, w ≠ b → ∀ t : ℝ, t < 1 → seg w t ≠ b := fun w hw t ht h => by
    have := hseg w t
    rw [h, sub_self, eq_comm, smul_eq_zero, sub_eq_zero, sub_eq_zero] at this
    exact this.elim (fun h' => ht.ne h'.symm) hw
  let T : Set I := Iio 1
  have hlt : ∀ t : T, ((t : I) : ℝ) < 1 := fun t => t.2
  let P := G ⁻¹' s
  have hP : ∀ e : P, g e ∈ L ∧ g e ≠ b := fun e => e.2
  have hut : ∀ (u : I) (t : T), (u : ℝ) * (t : I) ∈ Ico (0 : ℝ) 1 := fun u t =>
    ⟨mul_nonneg u.2.1 t.1.2.1, (mul_le_of_le_one_left t.1.2.1 u.2.2).trans_lt (hlt t)⟩
  let H₀ : C(I × (P × T), s) :=
    ⟨fun x => ⟨⟨seg (g x.2.1) (x.1 * (x.2.2 : I)),
        hLK (hmem _ (hP _).1 _ (Ico_subset_Icc_self (hut _ _)))⟩,
      hmem _ (hP _).1 _ (Ico_subset_Icc_self (hut _ _)), hne _ (hP _).2 _ (hut _ _).2⟩, by
      refine (Continuous.subtype_mk ?_ _).subtype_mk _
      fun_prop⟩
  have h0 : ∀ a : P × T, H₀ (0, a) = s.restrictPreimage G a.1 := fun a => by
    refine Subtype.ext (Subtype.ext ?_)
    show seg (g a.1) ((0 : ℝ) * _) = g a.1
    simp [seg]
  set lift := hp.liftHomotopy H₀ ⟨Prod.fst, continuous_fst⟩ h0
  let Λ : C(P × T, P) := lift.comp ⟨fun a => ((1 : I), a), by fun_prop⟩
  have hΛg : ∀ e t, g (Λ (e, t) : P) = seg (g e) (t : I) := fun e t => by
    have := congrFun (hp.liftHomotopy_lifts H₀ ⟨Prod.fst, continuous_fst⟩ h0) ((1 : I), (e, t))
    have h1 := congrArg (fun w : s => ((w : K) : E)) this
    refine h1.trans ?_
    show seg (g e) ((1 : ℝ) * _) = _
    rw [one_mul]
  let zero : T := ⟨0, show (0 : I) < 1 from zero_lt_one⟩
  have hΛ0 : ∀ e, Λ (e, zero) = e := fun e => by
    have hc : Continuous fun u : I => lift (u, (e, zero)) := by fun_prop
    refine (hp.const_of_comp hc (fun u u' => ?_) 1 0).trans
      (hp.liftHomotopy_zero H₀ ⟨Prod.fst, continuous_fst⟩ h0 (e, zero))
    refine ((congrFun (hp.liftHomotopy_lifts H₀ _ h0) (u, (e, zero))).trans ?_).trans
      (congrFun (hp.liftHomotopy_lifts H₀ _ h0) (u', (e, zero))).symm
    refine Subtype.ext (Subtype.ext ?_)
    show seg (g e) ((u : ℝ) * 0) = seg (g e) ((u' : ℝ) * 0)
    rw [mul_zero, mul_zero]
  -- the lifts stay in one open piece of the preimage of a ball
  have hdist : ∀ w (t t' : T), (t : I) ≤ (t' : I) → ∀ r, seg w (t : I) ∈ ball b r →
      seg w (t' : I) ∈ ball b r := fun w t t' h r hr => by
    have h' : ((t : I) : ℝ) ≤ (t' : I) := h
    rw [mem_ball, dist_eq_norm, hseg, norm_smul, Real.norm_eq_abs] at hr ⊢
    rw [abs_of_pos (by linarith [hlt t])] at hr
    rw [abs_of_pos (by linarith [hlt t'])]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hr
  have hstay : ∀ W₁ W₂ : Set Y, IsOpen W₁ → IsOpen W₂ → Disjoint W₁ W₂ → ∀ r,
      g ⁻¹' ball b r ⊆ W₁ ∪ W₂ → ∀ (e : P) (t₁ t : T), (t₁ : I) ≤ (t : I) →
        seg (g e) (t₁ : I) ∈ ball b r → (Λ (e, t₁) : Y) ∈ W₁ → (Λ (e, t) : Y) ∈ W₁ := by
    intro W₁ W₂ h1 h2 hd r hsub e t₁ t hle hr hW
    have hle' : ((t₁ : I) : ℝ) ≤ (t : I) := hle
    have hm : ∀ u : I, ((t₁ : I) : ℝ) + u * (((t : I) : ℝ) - (t₁ : I)) ∈
        Icc ((t₁ : I) : ℝ) (t : I) := fun u =>
      ⟨le_add_of_nonneg_right (mul_nonneg u.2.1 (sub_nonneg.2 hle')), by
        nlinarith [u.2.1, u.2.2]⟩
    let φ : I → T := fun u => ⟨⟨_, (t₁ : I).2.1.trans (hm u).1, ((hm u).2.trans (t : I).2.2)⟩,
      show (_ : ℝ) < 1 from (hm u).2.trans_lt (hlt t)⟩
    have hφ : Continuous φ := by
      refine (Continuous.subtype_mk ?_ _).subtype_mk _
      fun_prop
    have hcont : Continuous fun u : I => (Λ (e, φ u) : Y) :=
      continuous_subtype_val.comp (Λ.continuous.comp (continuous_const.prodMk hφ))
    have h0' : φ 0 = t₁ := Subtype.ext (Subtype.ext (by simp [φ]))
    have h1' : φ 1 = t := Subtype.ext (Subtype.ext (by simp [φ]))
    have key := (isPreconnected_range hcont).subset_left_of_subset_union h1 h2 hd
      (by
        rintro _ ⟨u, rfl⟩
        refine hsub ?_
        rw [mem_preimage, hΛg]
        exact hdist _ t₁ (φ u) (hm u).1 r hr)
      ⟨(Λ (e, φ 0) : Y), mem_range_self (0 : I), by rwa [h0']⟩
    simpa only [h1'] using key (mem_range_self (1 : I))
  -- separated neighbourhoods of the points over `b`, and balls under them
  set F := {y | g y = b}
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  have hball : ∀ q ∈ F, ∀ N : Set Y, IsOpen N → q ∈ N → ∃ r > 0, ∃ W, IsOpen W ∧
      Disjoint (U q) W ∧ g ⁻¹' ball b r ⊆ (N ∩ U q) ∪ W := fun q hq N hN hqN => by
    set W := ⋃ q' ∈ F \ {q}, U q'
    have hWo : IsOpen W := isOpen_biUnion fun q' _ => (hU q').2
    have hcl : IsClosed (g '' ((N ∩ U q) ∪ W)ᶜ) :=
      ((hN.inter (hU q).2).union hWo).isClosed_compl.isCompact.image hg |>.isClosed
    have hnot : b ∉ g '' ((N ∩ U q) ∪ W)ᶜ := by
      rintro ⟨y, hy, hyb⟩
      by_cases hyq : y = q
      · exact hy (.inl ⟨hyq ▸ hqN, hyq ▸ (hU q).1⟩)
      · exact hy (.inr (mem_biUnion ⟨hyb, hyq⟩ (hU y).1))
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (hcl.isOpen_compl.mem_nhds hnot)
    refine ⟨r, hr, W, hWo, ?_, fun y hy => by_contra fun h => hrs hy ⟨y, h, rfl⟩⟩
    exact disjoint_iUnion₂_right.2 fun q' hq' => hdisj hq hq'.1 (Ne.symm hq'.2)
  have hclose : ∀ (t : T) (w : E) (r : ℝ), 0 < r →
      ∃ t' : T, (t : I) ≤ (t' : I) ∧ seg w (t' : I) ∈ ball b r := fun t w r hr => by
    set δ := min (1 - ((t : I) : ℝ)) (r / (‖w - b‖ + 1)) with hδ
    have hn := norm_nonneg (w - b)
    have hδ0 : 0 < δ := lt_min (by linarith [hlt t]) (by positivity)
    have hδ1 : δ ≤ 1 - ((t : I) : ℝ) := min_le_left _ _
    refine ⟨⟨⟨1 - δ, by linarith [(t : I).2.1], by linarith⟩,
      show (1 - δ : ℝ) < 1 by linarith⟩, show ((t : I) : ℝ) ≤ 1 - δ by linarith, ?_⟩
    rw [mem_ball, dist_eq_norm]
    show ‖seg w (1 - δ) - b‖ < r
    rw [hseg, norm_smul, Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hδ0]
    calc δ * ‖w - b‖ ≤ r / (‖w - b‖ + 1) * ‖w - b‖ := by gcongr; exact min_le_right _ _
      _ < r / (‖w - b‖ + 1) * (‖w - b‖ + 1) := by
        have : 0 < r / (‖w - b‖ + 1) := by positivity
        nlinarith
      _ = r := div_mul_cancel₀ r (by positivity)
  -- the limit of each lift
  have hlim : ∀ e : P, ∃ q ∈ F, ∀ N : Set Y, IsOpen N → q ∈ N →
      ∃ t₁ : T, ∀ t : T, (t₁ : I) ≤ (t : I) → (Λ (e, t) : Y) ∈ N ∩ U q := fun e => by
    have hUo : IsOpen (⋃ q ∈ F, U q) := isOpen_biUnion fun q _ => (hU q).2
    have hnot : b ∉ g '' (⋃ q ∈ F, U q)ᶜ := by
      rintro ⟨y, hy, hyb⟩
      exact hy (mem_biUnion hyb (hU y).1)
    obtain ⟨r₀, hr₀, hrs₀⟩ := Metric.mem_nhds_iff.1
      ((hUo.isClosed_compl.isCompact.image hg).isClosed.isOpen_compl.mem_nhds hnot)
    obtain ⟨t₁, -, ht₁⟩ := hclose zero (g e) r₀ hr₀
    obtain ⟨q, hq, hqm⟩ : ∃ q ∈ F, (Λ (e, t₁) : Y) ∈ U q := by
      have : (Λ (e, t₁) : Y) ∈ ⋃ q ∈ F, U q := by_contra fun h =>
        hrs₀ (show g (Λ (e, t₁) : Y) ∈ ball b r₀ by rw [hΛg]; exact ht₁) ⟨_, h, rfl⟩
      simpa using this
    refine ⟨q, hq, fun N hN hqN => ?_⟩
    obtain ⟨r, hr, W, hW, hd, hsub⟩ := hball q hq N hN hqN
    obtain ⟨t₂, ht12, ht₂⟩ := hclose t₁ (g e) r hr
    set W₂ := ⋃ q' ∈ F \ {q}, U q'
    have hin : (Λ (e, t₂) : Y) ∈ U q :=
      hstay (U q) W₂ (hU q).2 (isOpen_biUnion fun q' _ => (hU q').2)
        (disjoint_iUnion₂_right.2 fun q' hq' => hdisj hq hq'.1 (Ne.symm hq'.2)) r₀
        (fun y hy => by
          obtain ⟨q', hq', hyq'⟩ : ∃ q' ∈ F, y ∈ U q' := by
            have : y ∈ ⋃ q ∈ F, U q := by_contra fun h => hrs₀ hy ⟨y, h, rfl⟩
            simpa using this
          by_cases h : q' = q
          · exact .inl (h ▸ hyq')
          · exact .inr (mem_biUnion ⟨hq', h⟩ hyq'))
        e t₁ t₂ ht12 ht₁ hqm
    have hin' : (Λ (e, t₂) : Y) ∈ N ∩ U q :=
      (hsub (show g (Λ (e, t₂) : Y) ∈ ball b r by rw [hΛg]; exact ht₂)).resolve_right
        fun h => disjoint_left.1 hd hin h
    exact ⟨t₂, fun t ht => hstay (N ∩ U q) W (hN.inter (hU q).2) hW
      (hd.mono_left inter_subset_right) r hsub e t₂ t ht ht₂ hin'⟩
  choose R hRF hR using hlim
  set A := {y | g y ∈ L}
  let toP : ∀ a : A, g a ≠ b → P := fun a h => ⟨a, a.2, h⟩
  let F' : A × I → Y := fun x =>
    if h : g x.1 = b then x.1 else
      if ht : x.2 < 1 then Λ (toP x.1 h, ⟨x.2, ht⟩) else R (toP x.1 h)
  have hF' : ∀ x, g (F' x) ∈ L := fun x => by
    simp only [F']
    split_ifs with h ht
    · exact x.1.2
    · rw [hΛg]
      exact hmem _ (toP x.1 h).2.1 _ ⟨x.2.2.1, x.2.2.2⟩
    · rw [show g (R (toP x.1 h)) = b from hRF _]
      exact hb
  have hFb : ∀ x : A × I, g x.1 = b → F' x = x.1 := fun x h => dif_pos h
  have hFlt : ∀ (x : A × I) (h : g x.1 ≠ b) (ht : x.2 < 1),
      F' x = Λ (toP x.1 h, ⟨x.2, ht⟩) := fun x h ht => by simp only [F', dif_neg h, dif_pos ht]
  have hFone : ∀ (a : A) (h : g a ≠ b), F' (a, 1) = R (toP a h) := fun a h => by
    simp only [F', dif_neg h, dif_neg (lt_irrefl (1 : I))]
  have hopen : IsOpen {a : A | g a ≠ b} :=
    isOpen_ne_fun (hg.comp continuous_subtype_val) continuous_const
  -- late times at a point whose lift has come near the point `q` over `b`
  have hlate : ∀ q ∈ F, ∀ (N W : Set Y) (r : ℝ), IsOpen N → q ∈ N → IsOpen W → Disjoint (U q) W →
      g ⁻¹' ball b r ⊆ (N ∩ U q) ∪ W → ∀ (a : A) (h : g a ≠ b) (τ : T),
        seg (g a) (τ : I) ∈ ball b r → (Λ (toP a h, τ) : Y) ∈ N ∩ U q →
        ∀ t : I, (τ : I) ≤ t → F' (a, t) ∈ N := by
    intro q hq N W r hN hqN hW hd hsub a h τ hr hm t ht
    have hrun := fun (t : T) (ht : (τ : I) ≤ (t : I)) => hstay (N ∩ U q) W (hN.inter (hU q).2) hW
      (hd.mono_left inter_subset_right) r hsub (toP a h) τ t ht hr hm
    rcases lt_or_eq_of_le (show t ≤ 1 from t.2.2) with ht1 | rfl
    · rw [hFlt (a, t) h ht1]
      exact (hrun ⟨t, ht1⟩ ht).1
    · rw [hFone a h]
      obtain ⟨t₁, ht₁⟩ := hR (toP a h) univ isOpen_univ (mem_univ _)
      obtain ⟨t', ht', ht''⟩ : ∃ t' : T, (τ : I) ≤ (t' : I) ∧ (t₁ : I) ≤ (t' : I) :=
        ⟨max τ t₁, le_max_left _ _, le_max_right _ _⟩
      by_contra hN'
      have hne' : R (toP a h) ≠ q := fun h' => hN' (h' ▸ hqN)
      exact disjoint_left.1 (hdisj (hRF _) hq hne') (ht₁ t' ht'').2 (hrun t' ht').2
  have hcont : Continuous F' := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : g x.1 = b
    · rw [ContinuousAt, hFb x hx, (nhds_basis_opens _).tendsto_right_iff]
      rintro N ⟨hqN, hN⟩
      obtain ⟨r, hr, W, hW, hd, hsub⟩ := hball x.1 hx N hN hqN
      have hc : Continuous fun x' : A × I => (x'.1 : Y) := by fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds
        (inter_mem ((hN.inter (hU x.1).2).mem_nhds ⟨hqN, (hU _).1⟩)
          (hg.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball.2
            (by rw [hx, dist_self]; exact hr)))))] with ⟨a, t⟩ ⟨ha, har⟩
      by_cases h : g a = b
      · rw [hFb _ h]
        exact ha.1
      · refine hlate x.1 hx N W r hN hqN hW hd hsub a h zero ?_ ?_ t t.2.1
        · show seg (g a) 0 ∈ ball b r
          simpa [seg] using har
        · rw [hΛ0]
          exact ha
    · by_cases ht : x.2 < 1
      · set O := {x : A × I | g x.1 ≠ b ∧ x.2 < 1}
        have hO : IsOpen O := (hopen.preimage continuous_fst).inter
          (isOpen_lt (by fun_prop) continuous_const)
        refine ContinuousOn.continuousAt ?_ (hO.mem_nhds ⟨hx, ht⟩)
        rw [continuousOn_iff_continuous_domRestrict]
        have hc : Continuous fun z : O => ((toP z.1.1 z.2.1, ⟨z.1.2, z.2.2⟩) : P × T) := by
          refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _) <;>
            fun_prop
        exact (continuous_subtype_val.comp (Λ.continuous.comp hc)).congr fun z =>
          (hFlt z.1 z.2.1 z.2.2).symm
      · obtain ⟨a, t⟩ := x
        obtain rfl : t = 1 := le_antisymm t.2.2 (not_lt.1 ht)
        rw [ContinuousAt, hFone a hx, (nhds_basis_opens _).tendsto_right_iff]
        rintro N ⟨hqN, hN⟩
        obtain ⟨r, hr, W, hW, hd, hsub⟩ := hball _ (hRF (toP a hx)) N hN hqN
        obtain ⟨t₁, ht₁⟩ := hR (toP a hx) N hN hqN
        obtain ⟨τ, hτ, hτr⟩ := hclose t₁ (g a) r hr
        set O := {a : A | g a ≠ b}
        have hc1 : Continuous fun z : O => seg (g z.1) (τ : I) := by
          simp only [seg]
          fun_prop
        have hc2 : Continuous fun z : O => (Λ (toP z.1 z.2, τ) : Y) :=
          continuous_subtype_val.comp (Λ.continuous.comp
            ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const))
        have hnear := hopen.isOpenMap_subtype_val _
          (((isOpen_ball (x := b) (ε := r)).preimage hc1).inter
          ((hN.inter (hU (R (toP a hx))).2).preimage hc2))
        have hev := hnear.mem_nhds (x := a) ⟨⟨a, hx⟩, ⟨hτr, ht₁ τ hτ⟩, rfl⟩
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (x := (a, (1 : I))) hev,
          (isOpen_lt continuous_const continuous_snd).mem_nhds
            (show (τ : I) < ((a, (1 : I)) : A × I).2 from τ.2)]
          with ⟨a₂, t'⟩ ⟨⟨a', ha'⟩, ⟨hr', hm'⟩, heq⟩ ht'
        obtain rfl : a' = a₂ := heq
        exact hlate _ (hRF _) N W r hN hqN hW hd hsub a' ha' τ hr' hm' t' (le_of_lt ht')
  refine ⟨⟨fun x => ⟨F' x, hF' x⟩, hcont.subtype_mk _⟩, fun a => Subtype.ext ?_, fun a => ?_,
    fun a h t => Subtype.ext (hFb (a, t) h)⟩
  · show F' (a, 0) = a
    by_cases h : g a = b
    · exact hFb (a, 0) h
    · rw [hFlt (a, 0) h (zero_lt_one (α := I))]
      exact congrArg Subtype.val (hΛ0 (toP a h))
  · show g (F' (a, 1)) = b
    by_cases h : g a = b
    · rw [hFb (a, 1) h]
      exact h
    · rw [hFone a h]
      exact hRF _

end BranchedCover
