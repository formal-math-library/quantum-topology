/-
The multiplicities of a chain on the compact surface of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.HomologyClass.Corners
import Canon.Lemmas.BorderedFloer.HomologyClass.SlitChain

/-!
# Multiplicities of a chain give a periodic domain

Let a chain on the compact surface `Σ̄` of a bordered diagram have for boundary a chain in the
α-curves and the boundary circle without the basepoint and a cycle in the β-circles.  A function
that has on every region the local multiplicity of the chain is a periodic domain.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.interior_compl_innerDisc`: the interior of `Σ̄`.
* `BorderedFloer.AnalyticBorderedDiagram.isPeriodicDomain_of_chain`.
-/

open AlgebraicTopology Finsupp Metric Set SingularSubdivision TopManifold

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The interior of `Σ̄` is the complement of the closed disc. -/
theorem interior_compl_innerDisc :
    interior H.innerDiscᶜ = (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ := by
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ H.endChart.target := fun z hz =>
    H.mem_endChart_target (mem_closedBall_zero_iff.1 hz)
  rw [interior_compl, innerDisc]
  refine congrArg compl (Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono hsub)).isClosed) ?_)
  rw [← closure_ball (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  exact (H.endChart.continuousOn_symm.mono
    ((closure_ball (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)).trans_subset hsub)).image_closure

/-- Every region meets the interior of `Σ̄`. -/
theorem exists_mem_interior_of_notMem {p : H.Surface} (hp : p ∉ H.alphaSet ∪ H.betaSet) :
    ∃ q ∈ interior H.innerDiscᶜ, q ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ p := by
  rw [interior_compl_innerDisc]
  by_cases hpD : p ∈ H.endChart.symm '' closedBall 0 (1 / 2)
  · obtain ⟨z, hz, rfl⟩ := hpD
    have hz' := mem_closedBall_zero_iff.1 hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      refine hp (Or.inl (Or.inl (Or.inl ?_)))
      rw [← H.endChart_spec.2.1]
      exact H.endChart.left_inv H.endChart_spec.1
    have hpos := norm_pos_iff.2 hz0
    have hball : ∀ t ∈ Icc 1 (3 / 4 / ‖z‖), (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht => by
      have h := (le_div_iff₀ hpos).1 ht.2
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
      linarith
    have hoff : (fun t : ℝ => H.endChart.symm (t * z)) '' Icc 1 (3 / 4 / ‖z‖) ⊆
        (H.alphaSet ∪ H.betaSet)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ h
      have ht0 : 0 < t := by linarith [ht.1]
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
      obtain ⟨q, hq⟩ := (DomainFiniteness.symm_mem_curves_iff H (hball t ht)
        (mul_ne_zero htc hz0)).1 h
      refine hp ((DomainFiniteness.symm_mem_curves_iff H ?_ hz0).2 ⟨q, mul_left_cancel₀ htc ?_⟩)
      · rw [mem_ball_zero_iff]
        linarith
      · rw [hq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        push_cast
        ring
    have h1 : (1 : ℝ) ≤ 3 / 4 / ‖z‖ := (le_div_iff₀ hpos).2 (by linarith)
    have hpre : IsPreconnected ((fun t : ℝ => H.endChart.symm (t * z)) '' Icc 1 (3 / 4 / ‖z‖)) := by
      refine isPreconnected_Icc.image _ (H.endChart.continuousOn_symm.comp (by fun_prop) ?_)
      rw [H.endChart_spec.2.2.1]
      exact hball
    refine ⟨_, ?_, hpre.subset_connectedComponentIn ⟨1, ⟨le_rfl, h1⟩, by simp⟩ hoff
      ⟨3 / 4 / ‖z‖, ⟨h1, le_rfl⟩, rfl⟩⟩
    rintro ⟨w, hw, h⟩
    have hw' := mem_closedBall_zero_iff.1 hw
    have hwz := H.endChart.symm.injOn (H.mem_endChart_target hw') (by
      rw [OpenPartialHomeomorph.symm_source, H.endChart_spec.2.2.1]
      exact hball _ ⟨h1, le_rfl⟩) h
    rw [hwz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_mul_cancel₀ _ hpos.ne'] at hw'
    norm_num at hw'
  · exact ⟨p, hpD, mem_connectedComponentIn hp⟩

/-- The direction of the basepoint is off the curves. -/
theorem baseRay_subset_compl : H.baseRay ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := fun _ hq h =>
  h.elim (DomainFiniteness.baseRay_subset H hq).2 fun h =>
    disjoint_left.1 disjoint_betaSet_source h (DomainFiniteness.baseRay_subset H hq).1

theorem ofReal_mem_endChart_target {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (r : ℂ) ∈ H.endChart.target := by
  rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  exact hr.2

theorem isPreconnected_baseRay : IsPreconnected H.baseRay :=
  isPreconnected_Ioo.image _ (H.endChart.continuousOn_symm.comp
    Complex.continuous_ofReal.continuousOn fun _ => ofReal_mem_endChart_target)

/-- The direction of the basepoint meets the boundary circle in the basepoint alone. -/
theorem baseRay_inter_boundaryCircle_subset :
    H.baseRay ∩ H.boundaryCircle ⊆ {H.basepoint} := by
  rintro _ ⟨⟨r, hr, rfl⟩, z, hz, hzr⟩
  have hz' := mem_sphere_zero_iff_norm.1 hz
  rw [H.endChart.symm.injOn (H.mem_endChart_target hz'.le) (ofReal_mem_endChart_target hr) hzr,
    Complex.norm_real, Real.norm_of_nonneg hr.1.le] at hz'
  simp [hz', basepoint]

/-- A chain on `Σ̄` whose boundary does not meet the direction of the basepoint has there the local
class zero. -/
theorem exists_mem_baseRay_relativeClass_eq_zero (μ : ROrientation ℤ 2 H.Surface)
    {d : SChain H.CompactSurface 2}
    (hd : ∀ τ ∈ (sbdry _ 1 (push ⟨Subtype.val, continuous_subtype_val⟩ 2 d)).support,
      Disjoint H.baseRay (range τ)) :
    ∃ q ∈ H.baseRay ∩ interior H.innerDiscᶜ, relativeClass ({q}ᶜ : Set H.Surface)
      (push ⟨Subtype.val, continuous_subtype_val⟩ 2 d) = (0 : ℤ) • (μ.toFun q).val := by
  classical
  have h1 : H.endChart.symm (1 / 4 : ℝ) ∈ H.baseRay := ⟨1 / 4, by norm_num, rfl⟩
  have h3 : H.endChart.symm (3 / 4 : ℝ) ∈ H.baseRay := ⟨3 / 4, by norm_num, rfl⟩
  refine ⟨H.endChart.symm (3 / 4 : ℝ), ⟨h3, ?_⟩, relativeClass_eq_smul_of_isPreconnected μ
    isPreconnected_baseRay (fun q _ => ⟨chartAt ℂ q, mem_chart_source ℂ q⟩) _ hd h1 ?_ h3⟩
  · rw [interior_compl_innerDisc]
    rintro ⟨z, hz, h⟩
    have hz' := mem_closedBall_zero_iff.1 hz
    rw [H.endChart.symm.injOn (H.mem_endChart_target hz') (ofReal_mem_endChart_target (by norm_num))
      h] at hz'
    norm_num at hz'
  · rw [zero_smul]
    refine (relativeClass_eq_zero_iff _ fun τ hτ => subset_compl_singleton_iff.2
      (disjoint_left.1 (hd τ hτ) h1)).2 ⟨0, _, by rw [map_zero, zero_add], fun τ hτ =>
        subset_compl_singleton_iff.2 ?_⟩
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rintro ⟨t, ht⟩
    exact (σ t).2 ⟨(1 / 4 : ℝ), by norm_num, ht.symm⟩

/-- **Multiplicities of a chain.** A function that has on every region the local multiplicity of a
chain on `Σ̄` with boundary in the curves and the boundary circle without the basepoint is a
periodic domain, if the part of the boundary in the β-circles is a cycle. -/
theorem isPeriodicDomain_of_chain (μ : ROrientation ℤ 2 H.Surface) {n : H.Surface → ℤ}
    {d : SChain H.CompactSurface 2} {a b : SChain H.CompactSurface 1} (hd : sbdry _ 1 d = a + b)
    (hb0 : sbdry _ 0 b = 0)
    (ha : ∀ τ ∈ a.support, ∀ t,
      (τ t : H.Surface) ∈ H.alphaSet ∪ H.boundaryCircle \ {H.basepoint})
    (hb : ∀ τ ∈ b.support, ∀ t, (τ t : H.Surface) ∈ H.betaSet)
    (hn : ∀ p ∉ H.alphaSet ∪ H.betaSet, ∀ q ∈ interior H.innerDiscᶜ,
      q ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ p →
        relativeClass ({q}ᶜ : Set H.Surface) (push ⟨Subtype.val, continuous_subtype_val⟩ 2 d) =
          n p • (μ.toFun q).val) : H.IsPeriodicDomain n := by
  classical
  let i : C(H.CompactSurface, H.Surface) := ⟨Subtype.val, continuous_subtype_val⟩
  have hsupp : ∀ {m : ℕ} {c : SChain H.CompactSurface m} {τ}, τ ∈ (push i m c).support →
      ∃ σ ∈ c.support, i.comp σ = τ := fun {m c τ} hτ =>
    Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  have hab : sbdry _ 1 (push i 2 d) = push i 1 a + push i 1 b := by
    rw [← push_sbdry, hd, map_add]
  have ha' : ∀ τ ∈ (push i 1 a).support,
      range τ ⊆ H.alphaSet ∪ H.boundaryCircle \ {H.basepoint} := fun τ hτ => by
    obtain ⟨σ, hσ, rfl⟩ := hsupp hτ
    exact range_subset_iff.2 (ha σ hσ)
  have hb' : ∀ τ ∈ (push i 1 b).support, range τ ⊆ H.betaSet := fun τ hτ => by
    obtain ⟨σ, hσ, rfl⟩ := hsupp hτ
    exact range_subset_iff.2 (hb σ hσ)
  have hinj : ∀ q : H.Surface, Function.Injective fun m : ℤ => m • (μ.toFun q).val := fun q => by
    obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ (chartAt ℂ q)
      (mem_chart_source ℂ q) Complex.finrank_real_complex
    rw [← funext fun m => int_smul_eq_zsmul _ m (μ.toFun q).val]
    exact ((span_singleton_eq_top_iff_bijective_smul h₀ _).1 (μ.toFun q).span_eq_top).1
  have hconst : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, n y = n x := fun x hx y hy => by
    obtain ⟨q, hq, hqx⟩ := exists_mem_interior_of_notMem hx
    refine hinj q ((hn y (connectedComponentIn_subset _ _ hy) q hq ?_).symm.trans
      (hn x hx q hq hqx))
    rwa [← connectedComponentIn_eq hy]
  refine ⟨fun x hx y hy => ?_, fun y hy => ?_, fun p _ c hc q hq => ?_⟩
  · rw [← compl_eq_univ_sdiff] at hx hy
    exact hconst x hx y hy
  · obtain ⟨q, ⟨hq, hqi⟩, h0⟩ := exists_mem_baseRay_relativeClass_eq_zero μ (d := d)
      fun τ hτ => disjoint_left.2 fun q hq hqτ => by
        rw [hab] at hτ
        rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h | h
        · exact (ha' τ h hqτ).elim (fun h => baseRay_subset_compl hq (Or.inl h)) fun h =>
            h.2 (baseRay_inter_boundaryCircle_subset ⟨hq, h.1⟩)
        · exact baseRay_subset_compl hq (Or.inr (hb' τ h hqτ))
    exact hinj q ((hn y (baseRay_subset_compl hy) q hqi (isPreconnected_baseRay
      |>.subset_connectedComponentIn hy baseRay_subset_compl hq)).symm.trans h0)
  · refine sum_cornerSet_eq_zero μ hab (by rw [← push_sbdry, hb0, map_zero])
      (fun τ hτ => (ha' τ hτ).trans (union_subset_union_right _ ?_)) hb' hconst
      (fun x hx hxD => hn x hx x ?_ (mem_connectedComponentIn hx)) hc hq
    · exact sdiff_subset.trans (image_mono sphere_subset_closedBall)
    · rwa [interior_compl_innerDisc]

end BorderedFloer.AnalyticBorderedDiagram
