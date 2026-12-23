/-
Transported signs are stable under norm small changes of the path of realised maps.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Nearby paths transport alike

Realised Fredholm maps that are norm close to a given one are framed by its framings, with the
same relative signs.  So norm continuous paths of realised Fredholm maps that are uniformly close
to a given path have its transported signs.

## Main results

* `FarFloer.Signs.eventually_isFraming_of_realises`: framings of nearby maps.
* `FarFloer.Signs.eventually_relSign_eq`: their relative signs.
* `FarFloer.Signs.exists_transportSign_nearby`: the transported signs of nearby paths.
-/

open Set Filter Topology SingularInstanton FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FarFloer.Signs

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {R : Realisation U0 T0 Q0 W E}

/-- Maps realised by one operator agree on the good unknowns. -/
theorem eqOn_of_realises {D D' : U → T} {L : W →L[ℝ] E} (h : R.Realises D L)
    (h' : R.Realises D' L) : ∀ u ∈ (U0 : Set U), D u = D' u := fun u hu =>
  congrArg Subtype.val (R.tgt_injective ((h.comm ⟨u, hu⟩).symm.trans (h'.comm ⟨u, hu⟩)))

variable [CompleteSpace W] [CompleteSpace E] {D₀ : U → T} {L₀ : W →L[ℝ] E}

/-- A framing frames all realised Fredholm maps near the given one. -/
theorem eventually_isFraming_of_realises (hR : R.Realises D₀ L₀) (hL : IsFredholm L₀)
    {b : Border U T} (hb : b.IsFraming D₀ U0 T0 Q0) :
    ∀ᶠ L in 𝓝 L₀, IsFredholm L → ∀ D, R.Realises D L → b.IsFraming D U0 T0 Q0 := by
  classical
  set S : Set (W →L[ℝ] E) := {L | (∃ D, R.Realises D L) ∧ IsFredholm L}
  choose! Dp hDp using fun L (hL : L ∈ S) => hL.1
  have hS : L₀ ∈ S := ⟨⟨D₀, hR⟩, hL⟩
  have h := R.eventually_isFraming (Dp := Dp) (Lp := id) (S := S) hDp (fun L hL => hL.2)
    continuousOn_id hS ((isFraming_congr (eqOn_of_realises hR (hDp _ hS)) b).1 hb)
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with L hLb hLF D hD
  have hLS : L ∈ S := ⟨⟨D, hD⟩, hLF⟩
  exact (isFraming_congr (eqOn_of_realises (hDp _ hLS) hD) b).1 (hLb hLS)

/-- Two framings have one relative sign at all realised Fredholm maps near the given one. -/
theorem eventually_relSign_eq (hR : R.Realises D₀ L₀) (hL : IsFredholm L₀) {f g : Border U T}
    (hf : f.IsFraming D₀ U0 T0 Q0) (hg : g.IsFraming D₀ U0 T0 Q0) :
    ∀ᶠ L in 𝓝 L₀, IsFredholm L → ∀ D, R.Realises D L →
      relSign D (U0 : Set U) T0 Q0 f g = relSign D₀ (U0 : Set U) T0 Q0 f g := by
  classical
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = f.m + g.m := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = f.n + g.m := ⟨_, rfl⟩
  have hν' : ν = g.n + f.m := hν.trans (hf.index_eq hR.isLinearMap hg)
  have hμ' : μ = g.m + f.m := by omega
  -- the padded borders, whose forms may vanish
  let R' : Realisation U0 T0 (Q0 ∪ {fun _ => 0}) W E :=
    { R with
      exists_form := fun q hq => by
        rcases hq with hq | hq
        · exact R.exists_form q hq
        · exact ⟨0, fun u => by rw [mem_singleton_iff.1 hq]; simp⟩
      forms_separate := fun u hu => R.forms_separate u fun q hq => hu q (Or.inl hq) }
  have hpadQ : ∀ (b : Border U T), (∀ i, (fun u => b.Q u i) ∈ Q0) → ∀ i : Fin ν,
      (fun u => b.padQ ν u i) ∈ Q0 ∪ {fun _ => 0} := fun b hb i => by
    unfold Border.padQ
    split
    · exact Or.inl (hb _)
    · exact Or.inr rfl
  set S : Set (W →L[ℝ] E) :=
    {L | ∃ D, R.Realises D L ∧ IsFredholm L ∧ g.IsFraming D U0 T0 Q0}
  choose! Dp hDp using fun L (hL : L ∈ S) => hL
  have hS : L₀ ∈ S := ⟨D₀, hR, hL, hg⟩
  have hR' : ∀ L ∈ S, R'.Realises (Dp L) L := fun L hL =>
    ⟨(hDp L hL).1.isLinearMap, (hDp L hL).1.mapsTo, (hDp L hL).1.comm, (hDp L hL).1.regular⟩
  have hg' : ∀ L ∈ S, Border.IsFraming
      (⟨μ, ν, g.padψ μ, g.padQ ν, g.padM μ ν⟩ : Border U T) (Dp L) U0 T0
      (Q0 ∪ {fun _ => 0}) := fun L hL => by
    have H := (hDp L hL).2.2.isUniquelySolvable_pad f.m hμ' hν'
    exact ⟨H.mem, hpadQ g (hDp L hL).2.2.2.1,
      fun u hu v hv => H.isLinearMap.map_add ⟨u, hu⟩ ⟨v, hv⟩,
      fun c u hu => H.isLinearMap.map_smul c ⟨u, hu⟩, H.existsUnique⟩
  -- the determinant
  set M : (U → T) → Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ := fun D =>
    Border.compMatrix D (U0 : Set U) (f.padψ μ) (g.padψ μ) (f.padQ ν) (g.padQ ν) (f.padM μ ν)
      (g.padM μ ν) with hM
  have hsign : ∀ {D : U → T}, IsLinearMap ℝ (fun u : U0 => D u) →
      f.IsFraming D U0 T0 Q0 → g.IsFraming D U0 T0 Q0 →
      relSign D (U0 : Set U) T0 Q0 f g = (SignType.sign (M D).det : ℤ) := fun hD hf hg =>
    relSign_eq hD hf hg hμ hν hμ' hν'
  have hcont : ContinuousWithinAt (fun L => (M (Dp L)).det) S L₀ := by
    refine (Continuous.comp_continuousOn (continuous_id.matrix_det) ?_) L₀ hS
    refine continuousOn_pi.2 fun l => continuousOn_pi.2 fun k => ?_
    have hsolve := fun (w : T) (hw : w ∈ T0) (y : Fin ν → ℝ) => R'.continuousOn_solve
      (g := ⟨μ, ν, g.padψ μ, g.padQ ν, g.padM μ ν⟩) (Dp := Dp) (Lp := id) (S := S) hR'
      (fun L hL => (hDp L hL).2.1) continuousOn_id hg' w hw y
    obtain ⟨w, y, hw, hk⟩ : ∃ w y, w ∈ T0 ∧
        Sum.elim (fun j => (f.padψ μ j - g.padψ μ j, (0 : Fin ν → ℝ)))
          (fun i => ((0 : T), Pi.single i (1 : ℝ))) k = (w, y) := by
      rcases k with j | i
      · exact ⟨_, _, T0.sub_mem (hf.padψ_mem T0.zero_mem μ j) (hg.padψ_mem T0.zero_mem μ j), rfl⟩
      · exact ⟨_, _, T0.zero_mem, rfl⟩
    obtain ⟨hp, hq⟩ := hsolve w hw y
    refine continuousOn_const.add ?_
    simp only [hk]
    rcases l with j | i
    · exact continuousOn_pi.1 hp j
    · refine ContinuousOn.add ((hq _ (hpadQ f hf.2.1 i)).sub (hq _ (hpadQ g hg.2.1 i))) ?_
      exact (continuous_apply i).comp_continuousOn
        ((continuous_const.matrix_mulVec continuous_id).comp_continuousOn hp)
  have h0 : (M (Dp L₀)).det ≠ 0 ∧
      relSign D₀ (U0 : Set U) T0 Q0 f g = (SignType.sign (M (Dp L₀)).det : ℤ) := by
    have e := eqOn_of_realises hR (hDp _ hS).1
    have h := hsign (hDp _ hS).1.isLinearMap ((isFraming_congr e f).1 hf)
      ((isFraming_congr e g).1 hg)
    refine ⟨fun hz => ?_, (relSign_congr e f g).trans h⟩
    have := (isUnit_relSign (hDp _ hS).1.isLinearMap ((isFraming_congr e f).1 hf)
      ((isFraming_congr e g).1 hg)).ne_zero
    rw [h, hz] at this
    simp at this
  have hnear : ∀ᶠ L in 𝓝[S] L₀,
      SignType.sign (M (Dp L)).det = SignType.sign (M (Dp L₀)).det := by
    rcases lt_or_gt_of_ne h0.1 with h | h
    · filter_upwards [hcont.eventually_lt continuousWithinAt_const h] with L hL
      rw [sign_neg h, sign_neg hL]
    · filter_upwards [continuousWithinAt_const.eventually_lt hcont h] with L hL
      rw [sign_pos h, sign_pos hL]
  rw [eventually_nhdsWithin_iff] at hnear
  filter_upwards [hnear, eventually_isFraming_of_realises hR hL hf,
    eventually_isFraming_of_realises hR hL hg] with L hLd hLf hLg hLF D hD
  have hLS : L ∈ S := ⟨D, hD, hLF, hLg hLF D hD⟩
  have e := eqOn_of_realises hD (hDp _ hLS).1
  rw [relSign_congr e, hsign (hDp _ hLS).1.isLinearMap ((isFraming_congr e f).1 (hLf hLF D hD))
    (hDp _ hLS).2.2, h0.2, hLd hLS]

/-- **Nearby paths transport alike.**  Two framings of the ends of a path of realised Fredholm
maps have its transported sign along all paths that are uniformly near it. -/
theorem exists_transportSign_nearby {D₀ : ℝ → U → T} {L₀ : ℝ → W →L[ℝ] E}
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D₀ t) (L₀ t))
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L₀ t)) (hc : ContinuousOn L₀ (Icc 0 1))
    {f₀ f₁ : Border U T} (h₀ : f₀.IsFraming (D₀ 0) U0 T0 Q0)
    (h₁ : f₁.IsFraming (D₀ 1) U0 T0 Q0) {s : ℤ}
    (hs : TransportSign D₀ (U0 : Set U) T0 Q0 f₀ f₁ s) :
    ∃ ε > 0, ∀ (D : ℝ → U → T) (L : ℝ → W →L[ℝ] E),
      (∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t)) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L t)) → ContinuousOn L (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖L t - L₀ t‖ < ε) →
        f₀.IsFraming (D 0) U0 T0 Q0 ∧ f₁.IsFraming (D 1) U0 T0 Q0 ∧
          TransportSign D (U0 : Set U) T0 Q0 f₀ f₁ s := by
  obtain ⟨-, N, r, g, r0, r1, hm, hfr, -, rfl⟩ := hs
  have hr : ∀ i, r i ∈ Icc (0 : ℝ) 1 := mem_Icc_of_subdivision r0 r1 hm
  have hsub : ∀ i : Fin (N + 1), Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 := fun i =>
    Icc_subset_Icc (hr _).1 (hr _).2
  have h0I := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1I := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hg0 : (g 0).IsFraming (D₀ 0) U0 T0 Q0 := hfr 0 0 ⟨by simp [r0], (hr _).1⟩
  have hg1 : (g (Fin.last N)).IsFraming (D₀ 1) U0 T0 Q0 :=
    hfr _ 1 ⟨(hr _).2, by rw [Fin.succ_last, r1]⟩
  -- near each end and each node the signs agree
  have near : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {u v : Border U T},
      u.IsFraming (D₀ t) U0 T0 Q0 → v.IsFraming (D₀ t) U0 T0 Q0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ L, ‖L - L₀ t‖ < ε → IsFredholm L → ∀ D, R.Realises D L →
        u.IsFraming D U0 T0 Q0 ∧
          relSign D (U0 : Set U) T0 Q0 u v = relSign (D₀ t) (U0 : Set U) T0 Q0 u v := by
    intro t ht u v hu hv
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      ((eventually_isFraming_of_realises (hR t ht) (hL t ht) hu).and
        (eventually_relSign_eq (hR t ht) (hL t ht) hu hv))
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε L hLt hLF D hD
    have h := hball (y := L) (by rw [dist_eq_norm]; linarith [hε.2])
    exact ⟨h.1 hLF D hD, h.2 hLF D hD⟩
  have piece : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (r (Fin.castSucc i)) (r i.succ), ∀ L,
      ‖L - L₀ t‖ < ε → IsFredholm L → ∀ D, R.Realises D L →
        (g i).IsFraming D U0 T0 Q0 := by
    intro i
    set O := interior {L : W →L[ℝ] E | IsFredholm L → ∀ D, R.Realises D L →
      (g i).IsFraming D U0 T0 Q0}
    have hsubO : L₀ '' Icc (r (Fin.castSucc i)) (r i.succ) ⊆ O := by
      rintro _ ⟨t, ht, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (eventually_isFraming_of_realises (hR t (hsub i ht))
        (hL t (hsub i ht)) (hfr i t ht))
    obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.image_of_continuousOn
      (hc.mono (hsub i))).exists_thickening_subset_open isOpen_interior hsubO
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε t ht L hLt
    exact interior_subset (hthick (Metric.mem_thickening_iff.2
      ⟨L₀ t, mem_image_of_mem _ ht, by rw [dist_eq_norm]; linarith [hε.2]⟩))
  have hnode : ∀ i : Fin N, (g i.castSucc).IsFraming (D₀ (r i.succ.castSucc)) U0 T0 Q0 ∧
      (g i.succ).IsFraming (D₀ (r i.succ.castSucc)) U0 T0 Q0 := fun i =>
    ⟨hfr _ _ ⟨hm.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_succ i)),
      le_of_eq (by rw [Fin.succ_castSucc])⟩,
      hfr _ _ ⟨le_rfl, hm.monotone (Fin.castSucc_le_succ _)⟩⟩
  obtain ⟨ε, ⟨⟨hp, hn⟩, hz, ho, ho'⟩, hε⟩ := ((((eventually_all.2 piece).and
    (eventually_all.2 fun i => near (hr _) (hnode i).1 (hnode i).2)).and
    ((near h0I h₀ hg0).and ((near h1I hg1 h₁).and (near h1I h₁ hg1)))).and
    self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun D L hDR hLF hLc hnear => ⟨(hz _ (hnear 0 h0I) (hLF 0 h0I) _ (hDR 0 h0I)).1,
    (ho' _ (hnear 1 h1I) (hLF 1 h1I) _ (hDR 1 h1I)).1, fun t ht => R.isLinearOn (hDR t ht), N, r,
    g, r0, r1, hm, fun i t ht => hp i t ht _ (hnear t (hsub i ht)) (hLF t (hsub i ht)) _
      (hDR t (hsub i ht)), fun i w hw y => ?_, ?_⟩⟩
  · exact R.continuousOn_solve (fun t ht => hDR t (hsub i ht)) (fun t ht => hLF t (hsub i ht))
      (hLc.mono (hsub i)) (fun t ht => hp i t ht _ (hnear t (hsub i ht)) (hLF t (hsub i ht)) _
        (hDR t (hsub i ht))) w hw y
  · rw [(hz _ (hnear 0 h0I) (hLF 0 h0I) _ (hDR 0 h0I)).2,
      (ho _ (hnear 1 h1I) (hLF 1 h1I) _ (hDR 1 h1I)).2,
      Finset.prod_congr rfl fun i _ =>
        (hn i _ (hnear _ (hr _)) (hLF _ (hr _)) _ (hDR _ (hr _))).2]

end FarFloer.Signs

end
