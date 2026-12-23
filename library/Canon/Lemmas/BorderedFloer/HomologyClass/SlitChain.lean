/-
The two-chain of a periodic domain of a bordered diagram, on the compact surface.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.BorderedFloer.HomologyClass.Basic
import Canon.Lemmas.BorderedFloer.PuncturedSurface
import Canon.Lemmas.SingularHomology.ChainMultiplicities

/-!
# The chain of a periodic domain

A periodic domain of a bordered diagram gives the multiplicities of a two-chain on the closed
surface whose boundary lies near the curves and which avoids the segment from the puncture to the
basepoint.  A chain off this segment is pushed away from the puncture, to a chain on the compact
surface `Σ̄` whose boundary avoids the basepoint.

## Main results

* `BorderedFloer.AnalyticBorderedDiagram.IsPeriodicDomain.exists_chain`: the chain.
* `BorderedFloer.AnalyticBorderedDiagram.exists_slitPush_chain`: the push onto `Σ̄`.
-/

open AlgebraicTopology Set Metric Topology TopManifold SingularSubdivision

noncomputable section

namespace BorderedFloer.AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The open disc around the puncture that is missing in `Σ̄`. -/
def innerDisc : Set H.Surface :=
  H.endChart.symm '' ball 0 (1 / 2)

/-- The segment from the puncture to the basepoint. -/
def slit : Set H.Surface :=
  (fun r : ℝ => H.endChart.symm r) '' Icc 0 (1 / 2)

/-- The closed disc of radius one half lies in the chart. -/
theorem mem_endChart_target {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : z ∈ H.endChart.target := by
  rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
  linarith

theorem isOpen_innerDisc : IsOpen H.innerDisc :=
  H.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun _ hz =>
    H.mem_endChart_target (mem_ball_zero_iff.1 hz).le

theorem isClosed_slit : IsClosed H.slit := by
  refine (isCompact_Icc.image_of_continuousOn ?_).isClosed
  refine H.endChart.continuousOn_symm.comp Complex.continuous_ofReal.continuousOn fun r hr => ?_
  exact H.mem_endChart_target (by rw [Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2)

/-- The slit lies in the disc but for the basepoint. -/
theorem eq_basepoint_of_mem_slit {q : H.Surface} (hq : q ∈ H.slit) (hq' : q ∉ H.innerDisc) :
    q = H.basepoint := by
  obtain ⟨r, hr, rfl⟩ := hq
  rcases hr.2.lt_or_eq with h | rfl
  · exact (hq' ⟨r, by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1],
      rfl⟩).elim
  · simp [basepoint]

theorem exists_chart (y : H.Surface) :
    ∃ e : OpenPartialHomeomorph H.Surface (EuclideanSpace ℝ (Fin 2)), y ∈ e.source :=
  ⟨(chartAt ℂ y).trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
    ⟨mem_chart_source ℂ y, mem_univ _⟩⟩

variable {H}

/-- A periodic domain is constant near the points off the curves. -/
theorem IsPeriodicDomain.eventually_eq {n : H.Surface → ℤ} (hn : H.IsPeriodicDomain n)
    {q : H.Surface} (hq : q ∉ H.alphaSet ∪ H.betaSet) : ∀ᶠ p in 𝓝 q, n p = n q := by
  have hcl := (DomainFiniteness.isClosed_alphaSet H).union (DomainFiniteness.isClosed_betaSet H)
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  have hqs : q ∈ univ \ (H.alphaSet ∪ H.betaSet) := ⟨mem_univ _, hq⟩
  have ho : IsOpen (univ \ (H.alphaSet ∪ H.betaSet)) := isOpen_univ.sdiff hcl
  filter_upwards [ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hqs)] with p hp
  exact hn.1 q hqs p hp

/-- **The chain of a periodic domain.**  For an open set `V` that contains the curves there is a
chain off the segment with boundary in `V` and with the multiplicities of the domain elsewhere. -/
theorem IsPeriodicDomain.exists_chain {n : H.Surface → ℤ} (hn : H.IsPeriodicDomain n)
    (μ : ROrientation ℤ 2 H.Surface) {V : Set H.Surface} (hV : IsOpen V)
    (hTV : H.alphaSet ∪ H.betaSet ⊆ V) :
    ∃ e : SChain H.Surface 2, (∀ τ ∈ e.support, range τ ⊆ H.slitᶜ) ∧
      (∀ τ ∈ (sbdry H.Surface 1 e).support, range τ ⊆ V \ H.slit) ∧
      ∀ q ∉ V, relativeClass ({q}ᶜ : Set H.Surface) e = n q • (μ.toFun q).val := by
  refine exists_chain_of_multiplicities H.exists_chart μ hV H.isClosed_slit n
    (fun q hq => hn.eventually_eq fun h => hq (hTV h)) ?_
  rintro _ ⟨⟨r, hr, rfl⟩, hq⟩
  refine hn.2.1 _ ⟨r, ⟨hr.1.lt_of_ne' fun h => hq (hTV (Or.inl (Or.inl (Or.inl ?_)))),
    hr.2.trans_lt (by norm_num)⟩, rfl⟩
  show H.endChart.symm r = H.puncture
  rw [h, Complex.ofReal_zero, ← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]

variable (H)

open Classical in
/-- The push of the surface without the puncture away from the puncture, out of the open disc. -/
def rimPush (q : H.Surface) : H.Surface :=
  if q ∈ H.endChart.source then H.endChart.symm (pushOut (H.endChart q)) else q

variable {H}

theorem exists_of_mem_innerDisc {q : H.Surface} (hq : q ∈ H.innerDisc) :
    q ∈ H.endChart.source ∧ ‖H.endChart q‖ < 1 / 2 := by
  obtain ⟨z, hz, rfl⟩ := hq
  have hzt := H.mem_endChart_target (mem_ball_zero_iff.1 hz).le
  refine ⟨H.endChart.map_target hzt, ?_⟩
  rw [H.endChart.right_inv hzt]
  exact mem_ball_zero_iff.1 hz

theorem rimPush_of_notMem {q : H.Surface} (hq : q ∉ H.innerDisc) : H.rimPush q = q := by
  rw [rimPush]
  split_ifs with h
  · rw [pushOut_of_le, H.endChart.left_inv h]
    exact not_lt.1 fun h' => hq ⟨_, mem_ball_zero_iff.2 h', H.endChart.left_inv h⟩
  · rfl

theorem rimPush_mem {q : H.Surface} (hq : q ∈ H.innerDisc) (hq' : q ∉ H.slit) :
    H.rimPush q ∈ H.boundaryCircle \ {H.basepoint} := by
  obtain ⟨hs, hlt⟩ := exists_of_mem_innerDisc hq
  have h0 : H.endChart q ≠ 0 := fun h => hq' ⟨0, by norm_num, by
    simp only [Complex.ofReal_zero]
    rw [← h, H.endChart.left_inv hs]⟩
  have hn := norm_pushOut_of_le h0 hlt.le
  rw [rimPush, if_pos hs]
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hn, rfl⟩, fun h => hq' ?_⟩
  have h1 : pushOut (H.endChart q) = 1 / 2 :=
    H.endChart.symm.injOn (H.mem_endChart_target hn.le) (H.mem_endChart_target (by norm_num)) h
  have h2 := norm_pos_iff.2 h0
  rw [pushOut, max_eq_right, Complex.real_smul] at h1
  · refine ⟨‖H.endChart q‖, ⟨h2.le, hlt.le⟩, ?_⟩
    have h3 : ((‖H.endChart q‖ : ℝ) : ℂ) = H.endChart q := by
      have h4 : ((‖H.endChart q‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
      push_cast at h1
      field_simp at h1
      exact h1.symm
    simp only [h3]
    exact H.endChart.left_inv hs
  · rw [le_div_iff₀ (by positivity)]
    linarith

theorem isClosed_innerDisc_union : IsClosed (H.innerDisc ∪ H.boundaryCircle) := by
  rw [innerDisc, boundaryCircle, ← image_union, ball_union_sphere]
  exact ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono fun z hz =>
      H.mem_endChart_target (mem_closedBall_zero_iff.1 hz))).isClosed

theorem innerDisc_union_subset_source : H.innerDisc ∪ H.boundaryCircle ⊆ H.endChart.source := by
  rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
  · exact H.endChart.map_target (H.mem_endChart_target (mem_ball_zero_iff.1 hz).le)
  · exact H.endChart.map_target (H.mem_endChart_target (mem_sphere_zero_iff_norm.1 hz).le)

theorem continuousAt_rimPush {q : H.Surface} (hq : q ∉ H.slit) : ContinuousAt H.rimPush q := by
  by_cases hs : q ∈ H.endChart.source
  · have h0 : H.endChart q ≠ 0 := fun h => hq ⟨0, by norm_num, by
      simp only [Complex.ofReal_zero]
      rw [← h, H.endChart.left_inv hs]⟩
    have ht : pushOut (H.endChart q) ∈ H.endChart.target := by
      rcases le_total (1 / 2) ‖H.endChart q‖ with h | h
      · rw [pushOut_of_le h]
        exact H.endChart.map_source hs
      · exact H.mem_endChart_target (norm_pushOut_of_le h0 h).le
    refine ContinuousAt.congr ?_ (Filter.eventually_of_mem (H.endChart.open_source.mem_nhds hs)
      fun p hp => (if_pos hp).symm)
    exact ContinuousAt.comp (g := H.endChart.symm) (f := fun p => pushOut (H.endChart p))
      (H.endChart.symm.continuousAt ht)
      ((continuousOn_pushOut.continuousAt (isOpen_compl_singleton.mem_nhds h0)).comp
        (H.endChart.continuousAt hs))
  · exact continuousAt_id.congr (Filter.eventually_of_mem
      (isClosed_innerDisc_union.isOpen_compl.mem_nhds fun h => hs (innerDisc_union_subset_source h))
      fun p hp => (rimPush_of_notMem fun h => hp (Or.inl h)).symm)

theorem basepoint_mem : H.basepoint ∈ H.boundaryCircle :=
  ⟨1 / 2, by norm_num, rfl⟩

/-- The boundary circle does not meet the open disc. -/
theorem disjoint_boundaryCircle_innerDisc : Disjoint H.boundaryCircle H.innerDisc := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ h
  have := (exists_of_mem_innerDisc h).2
  rw [H.endChart.right_inv (H.mem_endChart_target (mem_sphere_zero_iff_norm.1 hz).le),
    mem_sphere_zero_iff_norm.1 hz] at this
  exact lt_irrefl _ this

theorem rimPush_notMem {q : H.Surface} (hq : q ∉ H.slit) : H.rimPush q ∉ H.innerDisc := by
  by_cases h : q ∈ H.innerDisc
  · exact disjoint_left.1 disjoint_boundaryCircle_innerDisc (rimPush_mem h hq).1
  · rwa [rimPush_of_notMem h]

variable (H)

/-- The push of the surface without the segment onto `Σ̄`. -/
def slitPush : C((H.slitᶜ : Set H.Surface), H.CompactSurface) where
  toFun q := ⟨H.rimPush q, rimPush_notMem q.2⟩
  continuous_toFun := (continuous_iff_continuousAt.2 fun q =>
    (continuousAt_rimPush q.2).comp continuousAt_subtype_val).subtype_mk _

variable {H}

/-- The β-circles do not meet the chart at the puncture. -/
theorem disjoint_betaSet_source : Disjoint H.betaSet H.endChart.source :=
  disjoint_iUnion_left.2 fun j => (H.circle_spec.1 j).2

theorem slit_subset_source : H.slit ⊆ H.endChart.source := by
  rintro _ ⟨r, hr, rfl⟩
  exact H.endChart.map_target (H.mem_endChart_target (by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2))

/-- **The push onto `Σ̄`.**  A chain off the segment whose boundary consists of a cycle in the
α-curves and the disc and a cycle in the β-circles gives a chain on `Σ̄` with the same local
classes, whose boundary consists of a cycle in the α-curves and the boundary circle without the
basepoint and a cycle in the β-circles. -/
theorem exists_slitPush_chain {d : SChain H.Surface 2} {a b : SChain H.Surface 1}
    (hd : ∀ τ ∈ d.support, range τ ⊆ H.slitᶜ)
    (ha : ∀ τ ∈ a.support, range τ ⊆ (H.alphaSet ∪ H.innerDisc) \ H.slit)
    (hb : ∀ τ ∈ b.support, range τ ⊆ H.betaSet) (hab : sbdry H.Surface 1 d = a + b)
    (ha0 : sbdry H.Surface 0 a = 0) (hb0 : sbdry H.Surface 0 b = 0) :
    ∃ (d' : SChain H.CompactSurface 2) (a' b' : SChain H.CompactSurface 1),
      sbdry _ 1 d' = a' + b' ∧ sbdry _ 0 a' = 0 ∧ sbdry _ 0 b' = 0 ∧
      (∀ τ ∈ a'.support, ∀ t,
        (τ t : H.Surface) ∈ H.alphaSet ∪ H.boundaryCircle \ {H.basepoint}) ∧
      (∀ τ ∈ b'.support, ∀ t, (τ t : H.Surface) ∈ H.betaSet) ∧
      ∀ q : H.CompactSurface, q ∉ H.compactCurves →
        relativeClass ({(q : H.Surface)}ᶜ : Set H.Surface)
          (push ⟨Subtype.val, continuous_subtype_val⟩ 2 d') =
            relativeClass ({(q : H.Surface)}ᶜ : Set H.Surface) d := by
  classical
  have hbs : H.betaSet ⊆ H.slitᶜ := fun q hq h =>
    disjoint_left.1 disjoint_betaSet_source hq (slit_subset_source h)
  obtain ⟨d, rfl⟩ := exists_push_val_eq hd
  have hal : ∀ τ ∈ a.support, range τ ⊆ H.slitᶜ := fun τ hτ q hq => (ha τ hτ hq).2
  obtain ⟨a, rfl⟩ := exists_push_val_eq hal
  obtain ⟨b, rfl⟩ := exists_push_val_eq fun τ hτ => (hb τ hτ).trans hbs
  let i : C((H.slitᶜ : Set H.Surface), H.Surface) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : ∀ n, Function.Injective (push i n) := fun n => push_injective Subtype.val_injective
  have hsupp : ∀ {n : ℕ} {c : SChain (H.slitᶜ : Set H.Surface) n} {σ}, σ ∈ c.support →
      i.comp σ ∈ (push i n c).support := fun {n c σ} hσ =>
    (Finsupp.mapDomain_support_of_injective (f := i.comp) (fun _ _ h => ContinuousMap.ext fun t =>
      Subtype.val_injective (DFunLike.congr_fun h t :)) c).symm ▸ Finset.mem_image_of_mem _ hσ
  have hab' : sbdry _ 1 d = a + b := hi 1 (by rw [push_sbdry, hab, map_add])
  have ha' : sbdry _ 0 a = 0 := hi 0 (by rw [push_sbdry, ha0, map_zero])
  have hb' : sbdry _ 0 b = 0 := hi 0 (by rw [push_sbdry, hb0, map_zero])
  refine ⟨push H.slitPush 2 d, push H.slitPush 1 a, push H.slitPush 1 b, ?_, ?_, ?_,
    fun τ hτ t => ?_, fun τ hτ t => ?_, fun q hq => ?_⟩
  · rw [← push_sbdry, hab', map_add]
  · rw [← push_sbdry, ha', map_zero]
  · rw [← push_sbdry, hb', map_zero]
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    have h := ha _ (hsupp hσ) ⟨t, rfl⟩
    by_cases hD : (σ t : H.Surface) ∈ H.innerDisc
    · exact Or.inr (rimPush_mem hD h.2)
    · exact Or.inl ((rimPush_of_notMem hD).symm.subst (motive := (· ∈ H.alphaSet))
        (h.1.resolve_right hD))
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    have h : (σ t : H.Surface) ∈ H.betaSet := hb _ (hsupp hσ) ⟨t, rfl⟩
    exact (rimPush_of_notMem fun hD => disjoint_left.1 disjoint_betaSet_source h
      (exists_of_mem_innerDisc hD).1).symm.subst (motive := (· ∈ H.betaSet)) h
  · have hqD : (q : H.Surface) ∉ H.innerDisc := q.2
    have hqs : (q : H.Surface) ∉ H.slit := fun h =>
      hq (Or.inr (H.eq_basepoint_of_mem_slit h hqD ▸ basepoint_mem))
    rw [push_push]
    refine relativeClass_push_eq_of_eventuallyEq (g := i) (p := ⟨q, hqs⟩) (fun p hp => ?_)
      (fun p hp => Subtype.ext hp) ?_ d fun τ hτ => ?_
    · have hp' : H.rimPush p = q := hp
      have hpD : (p : H.Surface) ∉ H.innerDisc := fun h =>
        hq (Or.inr (hp' ▸ (rimPush_mem h p.2).1))
      exact Subtype.ext ((rimPush_of_notMem hpD).symm.trans hp')
    · refine Filter.eventually_of_mem ((isClosed_innerDisc_union.isOpen_compl.preimage
        continuous_subtype_val).mem_nhds fun h => h.elim hqD fun h => hq (Or.inr h)) fun p hp => ?_
      exact rimPush_of_notMem fun h => hp (Or.inl h)
    · rintro _ ⟨t, rfl⟩ h
      have hq' : (τ t : H.Surface) = q := congrArg Subtype.val h
      rw [hab'] at hτ
      rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h' | h'
      · have h₁ := ha _ (hsupp h') ⟨t, rfl⟩
        exact h₁.1.elim (fun h₂ => hq (Or.inl (Or.inl (hq' ▸ h₂)))) fun h₂ => hqD (hq' ▸ h₂)
      · have h₁ := hb _ (hsupp h') ⟨t, rfl⟩
        exact hq (Or.inl (Or.inr (hq' ▸ h₁)))

end BorderedFloer.AnalyticBorderedDiagram
