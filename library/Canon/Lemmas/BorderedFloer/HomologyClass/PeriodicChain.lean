/-
The multiplicities of a periodic domain are those of a chain bounded by the curves.
-/
import Canon.Lemmas.BorderedFloer.HomologyClass.Corners
import Canon.Lemmas.BorderedFloer.HomologyClass.NearCurves

/-!
# The chain of a periodic domain on the compact surface

The multiplicities of a periodic domain of a bordered diagram are those of a 2-chain on the compact
surface `Σ̄` whose boundary is the sum of a cycle in the α-curves and the boundary circle without
the basepoint and a cycle in the β-circles.

Route: a chain with these multiplicities away from the curves has its boundary near the curves; this
boundary is pushed into them, and the result is pushed out of the disc around the puncture.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.IsPeriodicDomain.exists_compactSurface_chain`: the chain.
-/

open AlgebraicTopology Manifold.DeRhamPeriods Set Metric Topology TopManifold SingularSubdivision

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The points of a region on one ray of the chart at the puncture lie in the same region. -/
theorem symm_smul_mem_region {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1)
    (h : H.endChart.symm z ∉ H.alphaSet ∪ H.betaSet) {t : ℝ} (ht : 0 < t) (htz : t * ‖z‖ < 1) :
    H.endChart.symm (t • z) ∈
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (H.endChart.symm z) := by
  set T : Set ℝ := Ioi 0 ∩ {s | s * ‖z‖ < 1} with hT
  have hpre : IsPreconnected T := by
    refine Set.OrdConnected.isPreconnected ⟨fun a ha b hb s hs => ⟨ha.1.trans_le hs.1, ?_⟩⟩
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z)).trans_lt hb.2
  have hmem : ∀ s ∈ T, s • z ∈ ball (0 : ℂ) 1 := fun s hs => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (le_of_lt hs.1)]
    exact hs.2
  have hcont : ContinuousOn (fun s : ℝ => H.endChart.symm (s • z)) T :=
    H.endChart.continuousOn_symm.comp (by fun_prop) fun s hs => by
      rw [H.endChart_spec.2.2.1]
      exact hmem s hs
  have hoff : (fun s : ℝ => H.endChart.symm (s • z)) '' T ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hc
    have hs0 : (0 : ℝ) < s := hs.1
    refine h ((DomainFiniteness.symm_mem_curves_iff H (mem_ball_zero_iff.2 hz) hz0).2 ?_)
    obtain ⟨q, hq⟩ := (DomainFiniteness.symm_mem_curves_iff H (hmem s hs)
      (smul_ne_zero hs0.ne' hz0)).1 hc
    refine ⟨q, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hs0.le, Complex.real_smul, Complex.ofReal_mul,
      mul_assoc] at hq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs0.ne') hq
  have h1 : H.endChart.symm z ∈ (fun s : ℝ => H.endChart.symm (s • z)) '' T :=
    ⟨1, ⟨mem_Ioi.2 one_pos, by simpa using hz⟩, by simp⟩
  exact (hpre.image _ hcont).subset_connectedComponentIn h1 hoff ⟨t, ⟨ht, htz⟩, rfl⟩

/-- Every region has points outside the closed disc. -/
theorem exists_mem_region {x : H.Surface} (hx : x ∉ H.alphaSet ∪ H.betaSet) :
    ∃ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, y ∉ H.innerDisc ∪ H.boundaryCircle := by
  by_cases hxD : x ∈ H.innerDisc ∪ H.boundaryCircle
  swap
  · exact ⟨x, mem_connectedComponentIn hx, hxD⟩
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℂ, ‖z‖ ≤ 1 / 2 ∧ H.endChart.symm z = x := by
    rcases hxD with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    exacts [⟨z, (mem_ball_zero_iff.1 hz).le, rfl⟩, ⟨z, (mem_sphere_zero_iff_norm.1 hz).le, rfl⟩]
  have hz0 : z ≠ 0 := by
    rintro rfl
    refine hx (Or.inl (Or.inl (Or.inl ?_)))
    rw [mem_singleton_iff, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]
  have hn := norm_pos_iff.2 hz0
  have h34 : ‖(3 / 4 / ‖z‖ : ℝ) • z‖ = 3 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨_, symm_smul_mem_region hz0 (hz.trans_lt (by norm_num)) hx (t := 3 / 4 / ‖z‖)
    (by positivity) (by rw [div_mul_cancel₀ _ hn.ne']; norm_num), ?_⟩
  have ht : (3 / 4 / ‖z‖ : ℝ) • z ∈ H.endChart.target := by
    rw [H.endChart_spec.2.2.1, mem_ball_zero_iff, h34]
    norm_num
  have key : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → H.endChart.symm w ≠ H.endChart.symm ((3 / 4 / ‖z‖ : ℝ) • z) :=
    fun w hw hwz => by
      rw [H.endChart.symm.injOn (H.mem_endChart_target hw) ht hwz, h34] at hw
      norm_num at hw
  rintro (⟨w, hw, hwz⟩ | ⟨w, hw, hwz⟩)
  exacts [key w (mem_ball_zero_iff.1 hw).le hwz, key w (mem_sphere_zero_iff_norm.1 hw).le hwz]

/-- Finitely many points off the curves and the closed disc meet every region. -/
theorem exists_finite_region_points :
    ∃ F : Set H.Surface, F.Finite ∧
      Disjoint F (H.alphaSet ∪ H.betaSet ∪ (H.innerDisc ∪ H.boundaryCircle)) ∧
      ∀ x ∉ H.alphaSet ∪ H.betaSet,
        ∃ z ∈ F, z ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := by
  obtain ⟨B, hB, hBd, hBm⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H
  choose! g hg hgD using fun (x : H.Surface) (hx : x ∉ H.alphaSet ∪ H.betaSet) =>
    exists_mem_region hx
  refine ⟨g '' B, hB.image g, disjoint_left.2 ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ h
    have hx' := disjoint_left.1 hBd hx
    exact h.elim (connectedComponentIn_subset _ _ (hg x hx')) (hgD x hx')
  · obtain ⟨z, hz, hzx⟩ := hBm x hx
    refine ⟨g z, mem_image_of_mem g hz, ?_⟩
    rw [connectedComponentIn_eq hzx]
    exact hg z (disjoint_left.1 hBd hz)

/-- A region is connected without the disc. -/
theorem isPreconnected_region_sdiff {x : H.Surface} (hx : x ∉ H.alphaSet ∪ H.betaSet) :
    IsPreconnected (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x \ H.innerDisc) := by
  have hsub := connectedComponentIn_subset (H.alphaSet ∪ H.betaSet)ᶜ x
  have h0 : H.endChart.symm 0 ∉ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := fun h =>
    hsub h (Or.inl (Or.inl (Or.inl (by
      rw [mem_singleton_iff, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]))))
  refine (isConnected_sdiff_disc H.endChart_spec.2.2.1 (isConnected_connectedComponentIn_iff.2 hx)
    (Or.inr ⟨h0, fun z hz hzx => ?_⟩)).isPreconnected
  have hz0 : z ≠ 0 := fun h => h0 (h ▸ hzx)
  have hz' := mem_ball_zero_iff.1 hz
  rw [connectedComponentIn_eq hzx]
  refine symm_smul_mem_region hz0 (hz'.trans (by norm_num)) (hsub hzx) (by positivity) ?_
  have h := norm_pushOut_of_le hz0 hz'.le
  rw [pushOut, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  rw [h]
  norm_num

/-- **The chain of a periodic domain on the closed surface.**  The multiplicities of a periodic
domain outside the disc around the puncture are those of a 2-chain off the slit whose boundary is
the sum of a cycle in the α-curves and the disc and a cycle in the β-circles. -/
theorem IsPeriodicDomain.exists_cycles {n : H.Surface → ℤ} (hn : H.IsPeriodicDomain n)
    (μ : ROrientation ℤ 2 H.Surface) :
    ∃ (d : SChain H.Surface 2) (a b : SChain H.Surface 1),
      (∀ τ ∈ d.support, range τ ⊆ H.slitᶜ) ∧
      (∀ τ ∈ a.support, range τ ⊆ (H.alphaSet ∪ H.innerDisc) \ H.slit) ∧
      (∀ τ ∈ b.support, range τ ⊆ H.betaSet) ∧ sbdry _ 1 d = a + b ∧ sbdry _ 0 a = 0 ∧
      sbdry _ 0 b = 0 ∧ ∀ q ∉ H.alphaSet ∪ H.betaSet ∪ H.innerDisc,
        relativeClass ({q}ᶜ : Set H.Surface) d = n q • (μ.toFun q).val := by
  classical
  obtain ⟨F, hF, hFd, hFm⟩ := exists_finite_region_points (H := H)
  obtain ⟨N, hN, hTN, hNF, hpush⟩ := H.exists_cycle_push_curves hF.isClosed
    (hFd.mono_right subset_union_left)
  set D := H.endChart.symm '' ball 0 (1 / 4)
  have hDD : D ⊆ H.innerDisc := image_mono (ball_subset_ball (by norm_num))
  have hDo : IsOpen D := H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
    H.mem_endChart_target ((mem_ball_zero_iff.1 hz).le.trans (by norm_num))
  have hFV : ∀ f ∈ F, f ∉ N ∪ D := fun f hf h => h.elim
    (fun h => disjoint_left.1 hNF h (Or.inr hf))
    fun h => disjoint_left.1 hFd hf (Or.inr (Or.inl (hDD h)))
  obtain ⟨e, he, hde, hcl⟩ := hn.exists_chain μ (hN.union hDo) hTN
  obtain ⟨c, hc, a, ha, b, hb, hw⟩ := hpush _ (fun τ hτ x hx => ⟨(hde τ hτ hx).1, fun h =>
    h.elim (hde τ hτ hx).2 fun h => hFV x h (hde τ hτ hx).1⟩) (sbdry_sbdry e)
  have hb' : ∀ τ ∈ b.support, range τ ⊆ H.betaSet := fun τ hτ => (hb hτ).trans sdiff_subset
  have ha' : ∀ τ ∈ a.support, range τ ⊆ (H.alphaSet ∪ H.innerDisc) \ H.slit := fun τ hτ x hx =>
    ⟨(ha hτ hx).1, fun h => (ha hτ hx).2 (Or.inl h)⟩
  have hdab : sbdry _ 1 (e - c) = a + b := by rw [map_sub, hw]; abel
  have hclass : ∀ q ∉ H.alphaSet ∪ H.betaSet ∪ H.innerDisc,
      relativeClass ({q}ᶜ : Set H.Surface) (e - c) = n q • (μ.toFun q).val := fun q hq => by
    have hq' : q ∉ H.alphaSet ∪ H.betaSet := fun h => hq (Or.inl h)
    obtain ⟨f, hf, hfq⟩ := hFm q hq'
    have hcf : ∀ τ ∈ c.support, range τ ⊆ {f}ᶜ := fun τ hτ x hx (hxf : x = f) =>
      hc hτ hx (Or.inr (hxf ▸ hf))
    have hcf' : ∀ τ ∈ (sbdry _ 1 c).support, range τ ⊆ {f}ᶜ := sbdry_mem_chainsIn hcf
    have hef : ∀ τ ∈ (sbdry _ 1 e).support, range τ ⊆ {f}ᶜ := fun τ hτ x hx (hxf : x = f) =>
      hFV f hf (hxf ▸ (hde τ hτ hx).1)
    have hf' : relativeClass ({f}ᶜ : Set H.Surface) (e - c) = n q • (μ.toFun f).val := by
      rw [relativeClass_sub e c hef hcf', (relativeClass_eq_zero_iff c hcf').2 ⟨0, c, by simp, hcf⟩,
        sub_zero, hcl f (hFV f hf), hn.1 q ⟨mem_univ _, hq'⟩ f (by rwa [← compl_eq_univ_sdiff])]
    refine relativeClass_eq_smul_of_isPreconnected μ (isPreconnected_region_sdiff hq')
      (fun y _ => H.exists_chart y) (e - c) (fun τ hτ => disjoint_left.2 fun y hy hyτ => ?_)
      ⟨hfq, fun h => disjoint_left.1 hFd hf (Or.inr (Or.inl h))⟩ hf'
      ⟨mem_connectedComponentIn hq', fun h => hq (Or.inr h)⟩
    have hy' := connectedComponentIn_subset _ _ hy.1
    rw [hdab] at hτ
    rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h | h
    · exact (ha' τ h hyτ).1.elim (fun h => hy' (Or.inl h)) hy.2
    · exact hy' (Or.inr (hb' τ h hyτ))
  have hDc : H.innerDisc ⊆ H.endChart.symm '' closedBall 0 (1 / 2) :=
    image_mono ball_subset_closedBall
  have hb0 : sbdry _ 0 b = 0 := hn.sbdry_eq_zero μ hdab
    (fun τ hτ x hx => (ha' τ hτ hx).1.imp_right fun h => hDc h) hb'
    fun x hx hx' => hclass x fun h => h.elim hx fun h => hx' (hDc h)
  have ha0 : sbdry _ 0 a = 0 := by
    have h := sbdry_sbdry (e - c)
    rwa [hdab, map_add, hb0, add_zero] at h
  refine ⟨e - c, a, b, fun τ hτ => ?_, ha', hb', hdab, ha0, hb0, hclass⟩
  rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h
  · exact he τ h
  · exact (hc h).trans (compl_subset_compl.2 subset_union_left)

/-- **The chain of a periodic domain on the compact surface.**  The multiplicities of a periodic
domain are those of a 2-chain on `Σ̄` whose boundary is the sum of a cycle in the α-curves and the
boundary circle without the basepoint and a cycle in the β-circles. -/
theorem IsPeriodicDomain.exists_compactSurface_chain {n : H.Surface → ℤ} (hn : H.IsPeriodicDomain n)
    (μ : ROrientation ℤ 2 H.Surface) :
    ∃ (d : SChain H.CompactSurface 2) (a b : SChain H.CompactSurface 1),
      sbdry _ 1 d = a + b ∧ sbdry _ 0 a = 0 ∧ sbdry _ 0 b = 0 ∧
      (∀ τ ∈ a.support, ∀ t,
        (τ t : H.Surface) ∈ H.alphaSet ∪ H.boundaryCircle \ {H.basepoint}) ∧
      (∀ τ ∈ b.support, ∀ t, (τ t : H.Surface) ∈ H.betaSet) ∧
      ∀ q : H.CompactSurface, q ∉ H.compactCurves →
        relativeClass ({(q : H.Surface)}ᶜ : Set H.Surface)
          (push ⟨Subtype.val, continuous_subtype_val⟩ 2 d) = n q • (μ.toFun q).val := by
  obtain ⟨d, a, b, hd, ha, hb, hab, ha0, hb0, hcl⟩ := hn.exists_cycles μ
  obtain ⟨d', a', b', hab', ha0', hb0', ha', hb', hd'⟩ := exists_slitPush_chain hd ha hb hab ha0 hb0
  exact ⟨d', a', b', hab', ha0', hb0', ha', hb', fun q hq => (hd' q hq).trans
    (hcl q fun h => h.elim (fun h => hq (Or.inl h)) q.2)⟩

end BorderedFloer.AnalyticBorderedDiagram
