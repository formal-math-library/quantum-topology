import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveBlend
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveGlue
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveSmooth

/-!
# A move extends over the simplex

Over a compact neighbourhood of the simplex in the simplex and its hyperplanes the doubles form a
banded family, which has a banded defect.  Near the hyperplanes the feet along it lead to the
doubles over the points pushed out to them, so a move over the hyperplanes extends over the
simplex.

## Main results

* `CobordismSingularities.StrataSmoothing.IsMove.exists_extend`
-/

open Set Filter HigherBord HigherBord.ExtSimplex Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ}

/-- The points near the simplex form a compact set. -/
theorem isCompact_nearSimplex : IsCompact (nearSimplex l) := by
  have hclosed : IsClosed (nearSimplex l) := by
    refine isClosed_simplexAndHyperplanes.inter ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun j ↦
      isClosed_le continuous_const ((continuous_apply j).comp continuous_subtype_val)
  refine ((isCompact_Icc (a := fun _ : Fin l ↦ (-1 : ℝ)) (b := fun _ ↦ (l : ℝ) + 1)).image
    (ExtSimplex.chart l).symm.continuous).of_isClosed_subset hclosed fun s hs ↦
      ⟨ExtSimplex.chart l s, ⟨fun i ↦ hs.2 i.succ, fun i ↦ ?_⟩, Homeomorph.symm_apply_apply _ s⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ.erase i.succ) fun j _ ↦ hs.2 j
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    s.2] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  show s.1 i.succ ≤ (l : ℝ) + 1
  push_cast at hsum
  linarith

variable {X : StructuredSingularityDatum n (k + 1)} {u : ExtSimplex l → X.topBundle.Base}
  {N M : ℕ}

/-- Near a compact set of parameters the doubles lie in finitely many coordinates. -/
theorem exists_isOpen_superset_forall_doublePoints (hu : Continuous u) {K : Set (ExtSimplex l)}
    (hK : IsCompact K) :
    ∃ (U : Set (ExtSimplex l)) (M : ℕ), IsOpen U ∧ K ⊆ U ∧ k ≤ M ∧
      ∀ s ∈ U, ∀ j, ∀ e ∈ doublePoints X j (u s), ∃ e', e = extendZero M e' := by
  choose U M hU hsU hkM hdom using exists_isOpen_forall_doublePoints (X := X) hu
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover U fun s _ ↦ (hU s).mem_nhds (hsU s)
  refine ⟨⋃ s ∈ t, U s, max k (t.sup M), isOpen_biUnion fun s _ ↦ hU s, ht, le_max_left _ _,
    fun s hs j e he ↦ ?_⟩
  obtain ⟨s', hs', hss'⟩ := mem_iUnion₂.1 hs
  obtain ⟨e', rfl⟩ := hdom s' s hss' j e he
  exact ⟨_, (extendZero_padTo_of_le ((Finset.le_sup hs').trans (le_max_right _ _)) e').symm⟩

/-- The feet in `ℝ^M` along a defect of the doubles, on sequences. -/
noncomputable def seqFoot (M : ℕ)
    (g : Fin (k + 1) → (Fin M → ℝ) × (Fin l → ℝ) → (Fin M → ℝ)) (j : Fin (k + 1))
    (t : ExtSimplex l) (x : ℕ → ℝ) : ℕ → ℝ :=
  extendZero M ((fun p : Fin M ↦ x p) -
    g j ((fun p : Fin M ↦ x p), ExtSimplex.chart l t))

/-- The foot of a point of `ℝ^M`. -/
theorem seqFoot_extendZero (g : Fin (k + 1) → (Fin M → ℝ) × (Fin l → ℝ) → (Fin M → ℝ))
    (j : Fin (k + 1)) (t : ExtSimplex l) (e : Fin M → ℝ) :
    seqFoot M g j t (extendZero M e) = extendZero M (e - g j (e, ExtSimplex.chart l t)) := by
  simp [seqFoot, extendZero]

/-- The feet along a banded defect of the doubles, within a depth in which it is small, are feet
for blending. -/
theorem exists_isFootData (hkM : k ≤ M) {D : Set (Fin l → ℝ)} {ε : (Fin l → ℝ) → ℝ}
    (hb : (standardCoords hkM ∅ fun _ h ↦ h.elim).IsBanded (fun j : Fin (k + 1) ↦ k - (j : ℕ))
      (doubleFamily X u M D) D ε)
    (hD : ∀ s ∈ nearSimplex l, ExtSimplex.chart l s ∈ D)
    (hdom : ∀ s ∈ nearSimplex l, ∀ j, ∀ e ∈ doublePoints X j (u s), ∃ e', e = extendZero M e')
    {w : (Fin l → ℝ) → ℝ} {g : Fin (k + 1) → (Fin M → ℝ) × (Fin l → ℝ) → (Fin M → ℝ)}
    {W : Fin (k + 1) → Set ((Fin M → ℝ) × (Fin l → ℝ))}
    (hg : (standardCoords hkM ∅ fun _ h ↦ h.elim).IsBandedDefect (∅ : Set ((Fin l → ℝ) → _))
      (doubleFamily X u M D) (fun q ↦ w q.2) g W)
    {c : ℝ} (hc : 0 < c) (hcw : ∀ s ∈ nearSimplex l, c ≤ w (ExtSimplex.chart l s))
    (hcε : ∀ s ∈ nearSimplex l, c ≤ ε (ExtSimplex.chart l s)) :
    ∃ δ, IsFootData X u M c δ (seqFoot M g) := by
  set ch := ExtSimplex.chart l
  set S := doubleFamily X u M D
  set B := standardCoords hkM (∅ : Set ℕ) fun _ h ↦ h.elim
  set K : Set (Fin l → ℝ) := ch '' nearSimplex l
  have hKc : IsCompact K := isCompact_nearSimplex.image ch.continuous
  have hKD : K ⊆ D := by
    rintro _ ⟨s, hs, rfl⟩
    exact hD s hs
  have hmem : ∀ {s} {j} {e : Fin M → ℝ}, ch s ∈ D →
      ((e, ch s) ∈ S j ↔ extendZero M e ∈ doublePoints X j (u s)) := fun {s j e} hs ↦ by
    show (ch s ∈ D ∧ extendZero M e ∈ doublePoints X j (u (ch.symm (ch s)))) ↔ _
    rw [Homeomorph.symm_apply_apply]
    exact and_iff_right hs
  set d₀ : ℝ := 1 / (2 * ((l : ℝ) + 1))
  have hd₀ : 0 < d₀ := by positivity
  have hld₀ : ((l : ℝ) + 1) * d₀ < 1 := by
    simp only [d₀]
    field_simp
    norm_num
  have hpush : ∀ s : ExtSimplex l, depth s ≤ d₀ → ((l : ℝ) + 1) * depth s < 1 := fun s hs ↦
    (mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt hld₀
  let P : (Fin M → ℝ) × (Fin l → ℝ) → (Fin M → ℝ) × (Fin l → ℝ) :=
    fun x ↦ (x.1, ch (pushOut (ch.symm x.2)))
  set K₀ : Fin (k + 1) → Set ((Fin M → ℝ) × (Fin l → ℝ)) :=
    fun j ↦ (S j ∩ Prod.snd ⁻¹' K) ∩ {x | depth (ch.symm x.2) ≤ d₀}
  have hdepth : Continuous fun x : (Fin M → ℝ) × (Fin l → ℝ) ↦ depth (ch.symm x.2) :=
    continuous_depth.comp (ch.symm.continuous.comp continuous_snd)
  have hK₀ : ∀ j, IsCompact (K₀ j) := fun j ↦
    (hb.compact j K hKD hKc).inter_right (isClosed_le hdepth continuous_const)
  have hP : ∀ j, ContinuousOn P (K₀ j) := fun j ↦ continuousOn_fst.prodMk
    (ch.continuous.comp_continuousOn (continuousOn_pushOut.comp
      (ch.symm.continuous.comp continuous_snd).continuousOn fun x hx ↦ hpush _ hx.2))
  set O : Fin (k + 1) → Set ((Fin M → ℝ) × (Fin l → ℝ)) :=
    fun j ↦ W j ∩ g j ⁻¹' Metric.ball 0 (c / 2)
  have hO : ∀ j, IsOpen (O j) := fun j ↦
    (hg.controlled j).smooth.continuousOn.isOpen_inter_preimage (hg.isOpen j) Metric.isOpen_ball
  -- within a small depth the feet are defined and near
  have hex : ∀ j, ∃ δ > (0 : ℝ), ∀ x ∈ K₀ j, depth (ch.symm x.2) ≤ δ → P x ∈ O j := fun j ↦ by
    obtain ⟨V, hV, hVeq⟩ := continuousOn_iff_isClosed.1 (hP j) (O j)ᶜ (hO j).isClosed_compl
    have hbad : IsCompact (P ⁻¹' (O j)ᶜ ∩ K₀ j) := hVeq ▸ (hK₀ j).inter_left hV
    obtain ⟨a, ha, hle⟩ := hbad.exists_forall_le' hdepth.continuousOn (a := (0 : ℝ))
      fun x hx ↦ by
      refine (depth_nonneg _).lt_of_ne fun h0 ↦ hx.1 ?_
      have hxx : P x = x := Prod.ext rfl (by
        show ch (pushOut (ch.symm x.2)) = x.2
        rw [pushOut_eq_self h0.symm, Homeomorph.apply_symm_apply])
      rw [hxx]
      refine ⟨hg.subset j hx.2.1.1, ?_⟩
      show g j x ∈ Metric.ball 0 (c / 2)
      rw [hg.eq_zero j x hx.2.1.1]
      exact Metric.mem_ball_self (half_pos hc)
    refine ⟨a / 2, half_pos ha, fun x hx hd ↦ by_contra fun hn ↦ ?_⟩
    linarith [hle x ⟨hn, hx⟩]
  choose δj hδj hgood using hex
  set δ := min d₀ (Finset.univ.inf' Finset.univ_nonempty δj)
  have hδ : 0 < δ := lt_min hd₀ ((Finset.lt_inf'_iff _).2 fun j _ ↦ hδj j)
  -- what the depth gives
  have hfeet : ∀ {s}, s ∈ nearSimplex l → depth s < δ → ∀ j (e : Fin M → ℝ),
      extendZero M e ∈ doublePoints X j (u s) →
        pushOut s ∈ nearSimplex l ∧ (e, ch (pushOut s)) ∈ W j ∧
          ‖g j (e, ch (pushOut s))‖ < c / 2 ∧ (e, ch s) ∈ K₀ j ∧
          P (e, ch s) = (e, ch (pushOut s)) := by
    intro s hs hd j e he
    have hd' : depth s ≤ d₀ := (hd.trans_le (min_le_left _ _)).le
    have hK : (e, ch s) ∈ K₀ j := ⟨⟨(hmem (hD s hs)).2 he, ⟨s, hs, rfl⟩⟩, by
      show depth (ch.symm (ch s)) ≤ d₀
      rwa [Homeomorph.symm_apply_apply]⟩
    have hPe : P (e, ch s) = (e, ch (pushOut s)) := by
      show (e, ch (pushOut (ch.symm (ch s)))) = _
      rw [Homeomorph.symm_apply_apply]
    have := hgood j _ hK (by
      show depth (ch.symm (ch s)) ≤ δj j
      rw [Homeomorph.symm_apply_apply]
      exact (hd.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))).le)
    rw [hPe] at this
    exact ⟨⟨Or.inr (pushOut_mem hs.1 (hpush s hd')), pushOut_ge_neg_one hs.1 (hpush s hd') hs.2⟩,
      this.1, mem_ball_zero_iff.1 this.2, hK, hPe⟩
  have hradial : ∀ (i : Fin k) (e : Fin M → ℝ),
      B.radial i e = extendZero M e (radialCoord k i) := fun i e ↦ by
    rw [standardCoords_radial, extendZero_radialCoord hkM]
  refine ⟨δ, hkM, hc, hδ, ?_, fun s hs j x hx ↦ ?_, ?_, fun s hs i j hji x hx hr ↦ ?_, fun j ↦ ?_,
    fun s hs hd j x hx ↦ ?_, fun s hs hH j x hx ↦ ?_, fun s hs hd j x hx p hp ↦ ?_,
    fun s hs hd i j hji x hx ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_lt hld₀
  · obtain ⟨e, rfl⟩ := hdom s hs j x hx
    exact ⟨⟨e, rfl⟩, fun p hp ↦ extendZero_eq_zero_of_proj_eq_self hkM (fun _ h ↦ h.elim) j
      (hb.support j _ ((hmem (hD s hs)).2 hx)) (fun h ↦ hp h.1)⟩
  · have hex : ∀ j, ∃ R : ℝ, ∀ q ∈ S j ∩ Prod.snd ⁻¹' K, ‖q.1‖ ≤ R := fun j ↦
      (hb.compact j K hKD hKc).exists_bound_of_continuousOn continuousOn_fst
    choose R hR using hex
    refine ⟨∑ j, |R j|, fun s hs j x hx p ↦ ?_⟩
    obtain ⟨e, rfl⟩ := hdom s hs j x hx
    have h0 : |R j| ≤ ∑ j, |R j| := Finset.single_le_sum (f := fun j ↦ |R j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    refine le_trans ?_ h0
    simp only [extendZero]
    split_ifs with hp
    · exact ((norm_le_pi_norm e _).trans
        (hR j _ ⟨(hmem (hD s hs)).2 hx, ⟨s, hs, rfl⟩⟩)).trans (le_abs_self _)
    · simp
  · obtain ⟨e, rfl⟩ := hdom s hs j x hx
    have he := (hmem (hD s hs)).2 hx
    have hr' : |B.radial i e| < ε (ch s) := by
      rw [hradial]
      exact hr.trans_le (hcε s hs)
    refine ⟨?_, fun a ha ↦ ?_⟩
    · have := (hmem (hD s hs)).1 (hb.proj_mem i j hji _ he hr')
      rwa [extendZero_proj hkM (fun _ h ↦ h.elim) i.succ (fun _ h ↦ h.elim)] at this
    · have := (hmem (hD s hs)).1 (hb.slide_mem i j hji _ he hr' a (ha.trans_le (hcε s hs)))
      rwa [extendZero_slide hkM] at this
  · set K' : Set ((Fin M → ℝ) × (Fin l → ℝ)) :=
      P '' (K₀ j ∩ {x | depth (ch.symm x.2) ≤ δ})
    have hK'c : IsCompact K' := ((hK₀ j).inter_right
      (isClosed_le hdepth continuous_const)).image_of_continuousOn
        ((hP j).mono inter_subset_left)
    have hK'W : K' ⊆ W j := by
      rintro _ ⟨x, ⟨hx, hxd⟩, rfl⟩
      exact (hgood j x hx (le_trans hxd
        ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))))).1
    obtain ⟨g', hg', hgg⟩ :=
      exists_isSmoothAlongFibres_extend (hg.isOpen j) (hg.controlled j).smooth hK'c hK'W
    refine ⟨fun t e ↦ e + (-ContinuousLinearMap.id ℝ (Fin M → ℝ)) (g' (e, ch t)),
      (IsSmoothFamily.of_contDiff (f := fun e : Fin M → ℝ ↦ e) contDiff_id).add
        (IsSmoothFamily.comp_left (Ψ := fun t e ↦ g' (e, ch t)) ?_ _),
      fun s hs hd e he ↦ ?_⟩
    · exact isSmoothFamily_iff.2 ((hg'.pullback ch.continuous).mono fun q _ ↦ mem_univ _)
    · obtain ⟨-, -, -, hK, hPe⟩ := hfeet hs hd j e he
      have hin : (e, ch (pushOut s)) ∈ K' := hPe ▸ mem_image_of_mem P ⟨hK, by
        show depth (ch.symm (ch s)) ≤ δ
        rw [Homeomorph.symm_apply_apply]
        exact hd.le⟩
      rw [seqFoot_extendZero]
      show _ = extendZero M (e + _)
      rw [hgg.self_of_nhdsSet hin, neg_apply, ContinuousLinearMap.id_apply, sub_eq_add_neg]
  · obtain ⟨e, rfl⟩ := hdom s hs j x hx
    obtain ⟨hq, hW, -⟩ := hfeet hs hd j e hx
    rw [seqFoot_extendZero]
    exact (hmem (hD _ hq)).1 (hg.foot_mem j _ hW)
  · obtain ⟨e, rfl⟩ := hdom s hs j x hx
    rw [seqFoot_extendZero, hg.eq_zero j _ ((hmem (hD s hs)).2 hx), sub_zero]
  · obtain ⟨e, rfl⟩ := hdom s hs j x hx
    obtain ⟨i, hji, rfl⟩ := exists_radialCoord_eq hp
    have he := (hmem (hD s hs)).2 hx
    have hflip := (hmem (hD s hs)).1 (hb.flip_mem i j hji _ he)
    obtain ⟨-, hW, -⟩ := hfeet hs hd j e hx
    obtain ⟨-, hW', -⟩ := hfeet hs hd j _ hflip
    rw [← extendZero_flip hkM (T := ∅) (fun _ h ↦ h.elim), seqFoot_extendZero, seqFoot_extendZero,
      hg.flip i j hji (e, ch (pushOut s)) hW hW', ← map_sub, extendZero_flip hkM]
  · obtain ⟨e, rfl⟩ := hdom s hs j x hx
    obtain ⟨hq, hW, hsmall, -, -⟩ := hfeet hs hd j e hx
    set q : (Fin M → ℝ) × (Fin l → ℝ) := (e, ch (pushOut s))
    have hg0 : |extendZero M e (radialCoord k i)| < w (ch (pushOut s)) →
        B.radial i (g j q) = 0 := fun hr ↦
      hg.radial_eq_zero i j hji q hW (by rwa [hradial])
    have hfr : seqFoot M g j (pushOut s) (extendZero M e) (radialCoord k i) =
        extendZero M e (radialCoord k i) - B.radial i (g j q) := by
      rw [seqFoot_extendZero, ← hradial, map_sub, hradial]
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · have hrw : |extendZero M e (radialCoord k i)| < w (ch (pushOut s)) :=
        hr.trans_le (hcw _ hq)
      have hrε : |B.radial i e| < ε (ch s) := by
        rw [hradial]
        exact hr.trans_le (hcε s hs)
      have he := (hmem (hD s hs)).2 hx
      refine ⟨?_, fun a ha ↦ ?_, by rw [hfr, hg0 hrw, sub_zero]⟩
      · have hp := (hmem (hD s hs)).1 (hb.proj_mem i j hji _ he hrε)
        obtain ⟨-, hWp, -⟩ := hfeet hs hd i.succ _ hp
        have hgp := hg.proj i j hji q hW (by rwa [hradial]) hWp
        have hproj : ∀ v : Fin M → ℝ, extendZero M (B.proj i.succ v) =
            (stratumCoords k ((i : ℕ) + 1)).indicator (extendZero M v) := fun v ↦
          extendZero_proj hkM (fun _ h ↦ h.elim) i.succ fun _ h ↦ h.elim
        rw [seqFoot_extendZero, ← hproj, seqFoot_extendZero, ← hproj, map_sub, hgp]
      · have hsl := (hmem (hD s hs)).1 (hb.slide_mem i j hji _ he hrε a
          (ha.trans_le (hcε s hs)))
        obtain ⟨-, hWs, -⟩ := hfeet hs hd j _ hsl
        rw [seqFoot_extendZero, ← extendZero_slide hkM (T := ∅) (fun _ h ↦ h.elim),
          seqFoot_extendZero, hg.slide i j hji q hW (by rwa [hradial]) a
            (ha.trans_le (hcw _ hq)) hWs, ← extendZero_slide hkM (T := ∅) (fun _ h ↦ h.elim)]
        congr 1
        have h0 : B.radial i (g j q) = 0 := hg0 hrw
        show B.slide i a e - g j q = B.slide i a (e - g j q)
        simp only [StrataCoords.slide, map_sub, h0, sub_zero]
        abel
    · rw [hfr]
      by_cases hrw : |extendZero M e (radialCoord k i)| < w (ch (pushOut s))
      · rw [hg0 hrw, sub_zero]
        refine ⟨by linarith, mul_self_pos.2 fun hz ↦ ?_⟩
        rw [hz, abs_zero] at hr
        linarith
      · have hb' : |B.radial i (g j q)| < c / 2 := by
          rw [standardCoords_radial]
          exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (g j q) _).trans_lt hsmall
        obtain ⟨hb1, hb2⟩ := abs_lt.1 hb'
        set a := extendZero M e (radialCoord k i)
        rcases le_total 0 a with ha | ha
        · rw [abs_of_nonneg ha] at hr
          exact ⟨le_abs.2 (Or.inl (by linarith)), mul_pos (by linarith) (by linarith)⟩
        · rw [abs_of_nonpos ha] at hr
          exact ⟨le_abs.2 (Or.inr (by linarith)),
            mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩

variable {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}

/-- **A move over the hyperplanes extends over the simplex.** -/
theorem IsMove.exists_extend (h : IsMove X u (hyperplanes l) N σ) (hu : Continuous u)
    (hA : HasBandedDoubles X u) :
    ∃ N' σ', IsMove X u (simplexAndHyperplanes l) N' σ' ∧
      ∀ j, ∀ s ∈ hyperplanes l, ∀ x ∈ doublePoints X j (u s), σ' j s x = σ j s x := by
  set ch := ExtSimplex.chart l
  obtain ⟨U, M, hU, hKU, hkM, hdom⟩ :=
    exists_isOpen_superset_forall_doublePoints (X := X) hu (isCompact_nearSimplex (l := l))
  set D : Set (Fin l → ℝ) := ch.symm ⁻¹' U
  have hKD : ∀ s ∈ nearSimplex l, ch s ∈ D := fun s hs ↦ by
    show ch.symm (ch s) ∈ U
    rw [Homeomorph.symm_apply_apply]
    exact hKU hs
  obtain ⟨ε, hb⟩ := hA M hkM D (hU.preimage ch.symm.continuous) fun s hs ↦ hdom _ hs
  have hΓ : StrataCoords.IsSmoothAlong (fun j : Fin (k + 1) ↦ k - (j : ℕ))
      (doubleFamily X u M D) (Prod.snd ⁻¹' D) (fun q : (Fin M → ℝ) × (Fin l → ℝ) ↦ ε q.2)
      (∅ : Set ((Fin l → ℝ) → Fin l → ℝ)) := fun ψ hψ ↦ hψ.elim
  obtain ⟨c₀, W₀, C, hc₀, hc₁, hC⟩ :=
    StrataCoords.exists_bandedField hb.toIsBandedStrata hb.isWidthOn hΓ
  obtain ⟨g, W, hg, -⟩ := StrataCoords.exists_bandedDefect _ hb.toIsBandedStrata hΓ
    (hb.isWidthOn.const_mul hc₀)
    (fun q hq ↦ mul_le_of_le_one_left (hb.width_pos q.2 hq).le hc₁) hC
  obtain ⟨ε₀, hε₀c, hε₀, hbands⟩ := h.bands
  change IsBandWidth X u (hyperplanes l) σ ε₀ at hbands
  have hKc : IsCompact (ch '' nearSimplex l) := isCompact_nearSimplex.image ch.continuous
  have hsub : ch '' nearSimplex l ⊆ D := image_subset_iff.2 hKD
  obtain ⟨a, ha, hale⟩ := hKc.exists_forall_le' (hb.continuous_width.mono hsub) (a := (0 : ℝ))
    fun v hv ↦ hb.width_pos v (hsub hv)
  have hclosed : IsClosed (hyperplanes l) := by
    rw [hyperplanes, ofPred_exists]
    exact isClosed_iUnion_of_finite fun j ↦
      isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
  obtain ⟨b, hb0, hble⟩ := (isCompact_nearSimplex.inter_right hclosed).exists_forall_le'
    (hε₀c.mono inter_subset_right) (a := (0 : ℝ)) fun s hs ↦ hε₀ s hs.2
  have hw : ∀ s ∈ nearSimplex l, min (c₀ * a / 2) b ≤ c₀ * ε (ch s) / 2 := fun s hs ↦ by
    refine (min_le_left _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (hale _ (mem_image_of_mem _ hs)) hc₀.le
    linarith
  obtain ⟨δ, hf⟩ := exists_isFootData hkM hb hKD (fun s hs ↦ hdom s (hKU hs))
    (w := fun v ↦ c₀ * ε v / 2) hg
    (lt_min (half_pos (mul_pos hc₀ ha)) hb0) hw fun s hs ↦ by
      refine (hw s hs).trans ?_
      have := hb.width_pos _ (hKD s hs)
      nlinarith
  exact hf.exists_move h hε₀c hε₀ hbands fun s hs hH ↦
    (min_le_right _ _).trans (hble s ⟨hs, hH⟩)

end CobordismSingularities.StrataSmoothing
