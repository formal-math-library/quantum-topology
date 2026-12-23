/-
Changes of a field with kept lower graph, and cancellations away from a closed set.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CancelIteration
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.Basic
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BranchAvoidance

/-!
# Branches and cancellations relative to a closed set

A gradient-like field gets branches to extrema by a change off a closed set, and a source and a
saddle can be cancelled without changing the field on a closed set.

## Main results

* `Bridge.exists_branches_of_keeps`: the change of the field;
* `Bridge.exists_cancel_eqOn`: the cancellation.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Bridge

open Canon Canon.LinearZeroFlow Canon.MorseDynamics

variable {M : Canon.ClosedOrientedManifold 3}

/-- An orbit of a changed field tending to a point where nothing is changed is eventually one of
the given field. -/
private theorem exists_tendsto_of_eventuallyEq {X Y : M.carrier → EuclideanSpace ℝ (Fin 3)}
    {φ ψ : ℝ → M.carrier → M.carrier} {p x : M.carrier} (hφ : IsFlowOf φ X) (hψ : IsFlowOf ψ Y)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hXY : ∀ᶠ z in 𝓝 p, Y z = X z) (hlim : Tendsto (fun t => ψ t x) atTop (𝓝 p)) :
    ∃ T, Tendsto (fun t => φ t (ψ T x)) atTop (𝓝 p) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually hXY)
  refine ⟨T + 1, (hlim.comp (tendsto_atTop_add_const_right _ (T + 1) tendsto_id)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  have h := hψ.eqOn_of_forall_eq hφ hX (x := ψ (T + 1) x) (a := -1) (b := t + 1)
    ⟨by linarith, by linarith⟩ (fun u hu => ?_) ⟨by linarith, by linarith⟩
  · simpa [← hψ.map_add] using h.symm
  · rw [← hψ.map_add]
    exact (hT _ (by linarith [hu.1])).symm

/-- A gradient-like field can be changed off a closed set without saddles of index two, and off a
neighbourhood of the critical points, so that the flow has branches to extrema, if for every field
agreeing with it on the set the branches into the saddles of index one in the set come from
sources. -/
theorem exists_branches_of_keeps {f : M.carrier → ℝ} {X : M.carrier → EuclideanSpace ℝ (Fin 3)}
    (h : IsGradientLike f X) (hf : IsMorseFunction (𝓡 3) f) {K₀ : Set M.carrier}
    (hK₀ : IsClosed K₀) (hK₀c : ∀ p ∈ K₀, ¬IsLinearZero X p 2)
    (hK₀b : ∀ p, IsLinearZero X p 1 → p ∈ K₀ → ∀ Y ψ, IsGradientLike f Y → EqOn Y X K₀ →
      IsFlowOf ψ Y → ∀ x, x ≠ p → Tendsto (fun t => ψ t x) atTop (𝓝 p) →
        ∃ q, IsLinearZero Y q 0 ∧ Tendsto (fun t => ψ t x) atBot (𝓝 q)) :
    ∃ (X' : M.carrier → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → M.carrier → M.carrier)
      (_ : IsGradientLike f X') (_ : IsFlowOf φ X'), EqOn X' X K₀ ∧
      (∀ q, IsCriticalPoint (𝓡 3) f q → ∀ᶠ z in 𝓝 q, X' z = X z) ∧
      (∀ x q, IsLinearZero X' q 1 → x ≠ q → Tendsto (fun t => φ t x) atTop (𝓝 q) →
        ∃ p, IsLinearZero X' p 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p)) ∧
      ∀ x q, IsLinearZero X' q 2 → x ≠ q → Tendsto (fun t => φ t x) atBot (𝓝 q) →
        ∃ p, IsLinearZero X' p 3 ∧ Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  obtain ⟨Y, hY, hYK, hYc, hlow⟩ : ∃ Y, IsGradientLike f Y ∧ EqOn Y X K₀ ∧
      (∀ q, IsCriticalPoint (𝓡 3) f q → ∀ᶠ z in 𝓝 q, Y z = X z) ∧
      ∀ ψ, IsFlowOf ψ Y → ∀ p, IsLinearZero Y p 1 → ∀ x, x ≠ p →
        Tendsto (fun t => ψ t x) atTop (𝓝 p) →
        ∃ q, IsLinearZero Y q 0 ∧ Tendsto (fun t => ψ t x) atBot (𝓝 q) := by
    have hzero : ∀ {Z : M.carrier → EuclideanSpace ℝ (Fin 3)} {i q}, IsGradientLike f Z →
        IsLinearZero Z q i → IsCriticalPoint (𝓡 3) f q := fun {Z i q} hZ hq =>
      hZ.isCriticalPoint_of_field_eq_zero hq.field_eq_zero
    have hfin : {p | IsLinearZero X p 1}.Finite :=
      hf.finite_setOf_isCriticalPoint.subset fun p hp => hzero h hp
    suffices H : ∀ Q ⊆ {p | IsLinearZero X p 1} \ K₀, Q.Finite → ∃ Y, IsGradientLike f Y ∧ EqOn Y X K₀ ∧
        (∀ q, IsCriticalPoint (𝓡 3) f q → ∀ᶠ z in 𝓝 q, Y z = X z) ∧
        ∀ ψ, IsFlowOf ψ Y → ∀ p ∈ Q, ∀ x, x ≠ p → Tendsto (fun t => ψ t x) atTop (𝓝 p) →
          ∃ q, IsLinearZero Y q 0 ∧ Tendsto (fun t => ψ t x) atBot (𝓝 q) by
      obtain ⟨Y, hY, hYK, hYc, hb⟩ := H _ subset_rfl hfin.sdiff
      refine ⟨Y, hY, hYK, hYc, fun ψ hψ p hp => ?_⟩
      have hpX : IsLinearZero X p 1 := hp.congr ((hYc p (hzero hY hp)).mono fun z hz => hz.symm)
      by_cases hpK : p ∈ K₀
      exacts [hK₀b p hpX hpK Y ψ hY hYK hψ, hb ψ hψ p ⟨hpX, hpK⟩]
    intro Q hQ hQfin
    induction Q, hQfin using Set.Finite.induction_on with
    | empty => exact ⟨X, h, fun _ _ => rfl, fun q _ => Eventually.of_forall fun _ => rfl, by simp⟩
    | @insert a D ha hD ih =>
      obtain ⟨Y, hY, hYK, hYc, hb⟩ := ih ((subset_insert _ _).trans hQ)
      obtain ⟨φ, hφ⟩ := exists_isFlowOf hY.1
      have hto : ∀ {q i}, IsLinearZero X q i → IsLinearZero Y q i := fun {q i} hq =>
        hq.congr (hYc q (hzero h hq))
      have ha1 : IsLinearZero Y a 1 := hto (hQ (mem_insert a D)).1
      have hD1 : ∀ q ∈ D, IsLinearZero Y q 1 := fun q hq => hto (hQ (mem_insert_of_mem a hq)).1
      set G₀ := {p | IsCriticalPoint (𝓡 3) f p ∧ IsLinearZero Y p 0} ∪
        {x | ∃ q ∈ D, Tendsto (fun t => φ t x) atTop (𝓝 q)} with hG₀
      have hG₀c : IsCompact G₀ :=
        hY.isCompact_branches hf hφ hD hD1 fun x q hq hne hlim => hb φ hφ q hq x hne hlim
      have haG : a ∉ K₀ ∪ G₀ := by
        rintro (hK' | ⟨-, h0⟩ | ⟨q, hq, hlim⟩)
        · exact (hQ (mem_insert a D)).2 hK'
        · exact zero_ne_one (h0.unique ha1)
        · have : a = q := tendsto_nhds_unique
            (by simp [hY.flow_eq_self hφ (hzero hY ha1)]) hlim
          exact ha (this ▸ hq)
      obtain ⟨Y', hY', hY'G, hY'c, hb'⟩ :=
        hY.exists_branch_push hf ha1 (hK₀.union hG₀c.isClosed) haG
      refine ⟨Y', hY', fun z hz => (hY'G (Or.inl hz)).trans (hYK hz), fun q hq => ?_,
        fun ψ hψ p hp x hne hlim => ?_⟩
      · filter_upwards [hYc q hq, hY'c q hq] with z h₁ h₂
        exact h₂.trans h₁
      rcases hp with rfl | hp
      · exact hb' ψ hψ x hne hlim
      · have hpc := hzero hY (hD1 p hp)
        obtain ⟨T, hT⟩ := exists_tendsto_of_eventuallyEq hφ hψ hY.1 (hY'c p hpc) hlim
        have heq : ∀ t, ψ t (ψ T x) = φ t (ψ T x) := hφ.eq_of_forall_eq hψ hY'.1 fun t =>
          hY'G (Or.inr (Or.inr ⟨p, hp, (hT.comp
            (tendsto_atTop_add_const_right _ t tendsto_id)).congr fun u => hφ.map_add u t _⟩))
        have hne' : ψ T x ≠ p := fun he => hne <| by
          have := congrArg (ψ (-T)) he
          rwa [hψ.neg_apply, hY'.flow_eq_self hψ hpc] at this
        obtain ⟨q, hq, hq'⟩ := hb φ hφ p hp _ hne' hT
        refine ⟨q, hq.congr (hY'c q (hzero hY hq)), ?_⟩
        refine ((hq'.congr fun t => (heq t).symm).comp
          (tendsto_atBot_add_const_right _ (-T) tendsto_id)).congr fun t => ?_
        simp [← hψ.map_add]
  obtain ⟨ψ, hψ⟩ := exists_isFlowOf hY.1
  have hcrit : ∀ {p i}, IsLinearZero Y p i → IsCriticalPoint (𝓡 3) f p := fun hp =>
    hY.isCriticalPoint_of_field_eq_zero hp.field_eq_zero
  set Q := {q | IsLinearZero Y q 1}
  set G := {p | IsCriticalPoint (𝓡 3) f p ∧ IsLinearZero Y p 0} ∪
    {x | ∃ q ∈ Q, Tendsto (fun t => ψ t x) atTop (𝓝 q)}
  have hG : IsClosed G := (hY.isCompact_branches hf hψ
    (hf.finite_setOf_isCriticalPoint.subset fun q hq => hcrit hq) (fun q hq => hq)
    fun x q hq hne hlim => hlow ψ hψ q hq x hne hlim).isClosed
  obtain ⟨W, hW, hWK, hWc, hhigh⟩ := hY.neg.exists_branches_push hf.neg (hG.union hK₀)
    fun p hp hpK => by
    have hpn : IsLinearZero Y p 2 := by simpa using hp.neg
    rcases hpK with (⟨-, h0⟩ | ⟨q, hq, hlim⟩) | hpK
    · exact absurd (h0.unique hpn) (by omega)
    · have : p = q := tendsto_nhds_unique
        (by simp [hY.flow_eq_self hψ (hcrit hpn)]) hlim
      exact absurd (hpn.unique (this ▸ hq)) (by omega)
    · exact hK₀c p hpK (hpn.congr ((hYc p (hcrit hpn)).mono fun z hz => hz.symm))
  have hX' : IsGradientLike f fun z => -W z := by simpa using hW.neg
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX'.1
  have hcq : ∀ {p}, IsCriticalPoint (𝓡 3) f p → ∀ᶠ z in 𝓝 p, -W z = Y z := fun {p} hp =>
    (hWc p (isCriticalPoint_neg_iff.2 hp)).mono fun z hz => by rw [hz, neg_neg]
  refine ⟨_, φ, hX', hφ, fun z hz => by simp [hWK (.inr hz), hYK hz], fun q hq => ?_,
    fun x q hq hne hlim => ?_, fun x q hq hne hlim => ?_⟩
  · filter_upwards [hYc q hq, hcq hq] with z h₁ h₂
    exact h₂.trans h₁
  · -- branches into index one: nothing changed on the lower graph
    have hc : IsCriticalPoint (𝓡 3) f q :=
      hX'.isCriticalPoint_of_field_eq_zero hq.field_eq_zero
    have hq1 : IsLinearZero Y q 1 := hq.congr ((hcq hc).mono fun z hz => hz.symm)
    obtain ⟨T, hT⟩ := exists_tendsto_of_eventuallyEq hψ hφ hY.1 (hcq hc) hlim
    have heq : ∀ t, φ t (φ T x) = ψ t (φ T x) := hψ.eq_of_forall_eq hφ hX'.1 fun t => by
      rw [hWK (.inl (Or.inr ⟨q, hq1, (hT.comp
        (tendsto_atTop_add_const_right _ t tendsto_id)).congr fun u => hψ.map_add u t _⟩)),
        neg_neg]
    have hne' : φ T x ≠ q := fun he => hne <| by
      have := congrArg (φ (-T)) he
      rwa [hφ.neg_apply, hX'.flow_eq_self hφ hc] at this
    obtain ⟨p, hp, hp'⟩ := hlow ψ hψ q hq1 _ hne' hT
    refine ⟨p, hp.congr (hcq (hcrit hp)), ?_⟩
    refine ((hp'.congr fun t => (heq t).symm).comp
      (tendsto_atBot_add_const_right _ (-T) tendsto_id)).congr fun t => ?_
    simp [← hφ.map_add]
  · have hq1 : IsLinearZero W q 1 := by simpa using hq.neg
    obtain ⟨p, hp, hp'⟩ := hhigh (fun t => φ (-t)) (by simpa using hφ.reverse) q hq1 x hne
      (hlim.comp tendsto_neg_atTop_atBot)
    refine ⟨p, by simpa using hp.neg, ?_⟩
    simpa [Function.comp_def] using hp'.comp tendsto_neg_atTop_atBot

open Classical in
/-- A source and a saddle joined to another source can be cancelled without changing the field on
a closed set which misses the saddle and the points coming from the source. -/
theorem exists_cancel_eqOn {H : LinearZeroFlow M} (hH : H.HasBranchesToExtrema) {p p' q x y : M.carrier}
    (hp : p ∈ H.zeros 0) (hp' : p' ∈ H.zeros 0) (hne : p ≠ p') (hq : q ∈ H.zeros 1)
    (hxp : Tendsto (fun t => H.flow t x) atBot (𝓝 p))
    (hxq : Tendsto (fun t => H.flow t x) atTop (𝓝 q))
    (hyp : Tendsto (fun t => H.flow t y) atBot (𝓝 p'))
    (hyq : Tendsto (fun t => H.flow t y) atTop (𝓝 q)) {C : Set M.carrier} (hC : IsClosed C)
    (hqC : q ∉ C) (hpC : ∀ z ∈ C, ¬Tendsto (fun t => H.flow t z) atBot (𝓝 p)) :
    ∃ H' : LinearZeroFlow M, H'.HasBranchesToExtrema ∧ EqOn H'.field H.field C ∧
      H'.zeros 0 = (H.zeros 0).erase p ∧ H'.zeros 1 = (H.zeros 1).erase q ∧
      ∀ i, 2 ≤ i → H'.zeros i = H.zeros i := by
  classical
  obtain ⟨P⟩ := exists_cancellingChart hp hp' hne hq hxp hxq hyp hyq
  have hη := P.radius_pos
  have hline₀ : ∀ u ∈ Icc (0 : ℝ) 4, (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 3)) ∈
      P.chart.target ∩ P.chart.symm ⁻¹' Cᶜ := fun u hu => by
    have hu' := P.single_mem_tube (u := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨P.tube_subset hu', ?_⟩
    rcases hu.2.eq_or_lt with rfl | hlt
    · simpa [P.symm_saddle] using hqC
    exact fun hw => hpC _ hw (P.tendsto_axis _ hu' (perp_single u) (by simpa using hlt))
  obtain ⟨ε, hε, hline⟩ : ∃ ε > 0, ∀ u ∈ Icc (-ε) (4 + ε),
      (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 3)) ∈
        P.chart.target ∩ P.chart.symm ⁻¹' Cᶜ := by
    have hWo : IsOpen {u : ℝ | (EuclideanSpace.single 0 u : EuclideanSpace ℝ (Fin 3)) ∈
        P.chart.target ∩ P.chart.symm ⁻¹' Cᶜ} :=
      (P.chart.isOpen_inter_preimage_symm hC.isOpen_compl).preimage
        (((continuous_id (X := ℝ)).smul (continuous_const
          (y := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))).congr fun u => by
            ext l; fin_cases l <;> simp)
    obtain ⟨ε, hε, hsub⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_cthickening_subset_open
      hWo fun u hu => hline₀ u hu
    refine ⟨ε, hε, fun u hu => hsub ?_⟩
    rw [show Icc (0 : ℝ) 4 = Metric.closedBall 2 2 by
      rw [Real.closedBall_eq_Icc]; norm_num, cthickening_closedBall hε.le zero_le_two,
      Real.closedBall_eq_Icc]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨r, hrW, hr, hrε⟩ := ((exists_tube_subset (P.chart.isOpen_inter_preimage_symm
    hC.isOpen_compl) hline).and (eventually_mem_nhdsWithin.and
      (nhdsWithin_le_nhds (Iic_mem_nhds (lt_min hη hε))))).exists
  rw [mem_Ioi] at hr
  set P' := P.thin hr (hrε.trans (min_le_left _ _))
  obtain ⟨H', hH', heq, h0, h1, h2⟩ := P'.exists_cancel hp hq hp' hne hH
  refine ⟨H', hH', fun z hz => heq fun ⟨y, hy, hyz⟩ =>
    (hrW y ⟨by linarith [hy.1.1, show P'.radius = r from rfl, min_le_right P.radius ε],
      by linarith [hy.1.2, show P'.radius = r from rfl, min_le_right P.radius ε]⟩ hy.2).2
      (hyz ▸ hz), h0, h1, h2⟩

end Bridge

end
