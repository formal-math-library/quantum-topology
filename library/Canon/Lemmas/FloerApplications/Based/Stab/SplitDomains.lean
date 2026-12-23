/-
Functions on the regions of a split stabilisation.
-/
import Canon.Lemmas.FloerApplications.Based.BP.PairCharts
import Canon.Lemmas.FloerApplications.Based.Stab.DomainSigns
import Canon.Lemmas.FloerApplications.Based.Stab.SplitPair
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian

/-!
# Functions on the regions of a split stabilisation

A function on the regions of a based diagram continues to a split stabilisation by its value on
the region of the basepoint, and a function on the regions of the stabilisation restricts in the
same way.  Both keep the corners at the generators that correspond, so that signs of such
functions pass both ways.

## Main definitions

* `FarFloer.Based.carryDomain`: the continuation by a constant.

## Main results

* `FarFloer.Based.IsSplitStabilisation.isDomainBetween_carry`,
  `FarFloer.Based.IsSplitStabilisation.isDomainBetween_carry_symm`: corners are kept.
* `FarFloer.Based.IsSplitStabilisation.isDomainSign_carry`,
  `FarFloer.Based.IsSplitStabilisation.isDomainSign_carry_symm`: so signs pass both ways.
-/

open scoped Manifold ContDiff
open Set Metric Filter Topology HeegaardFloer FloerAnalysis SymmetricProductSpace

noncomputable section

namespace FarFloer.Based

section

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S']

open Classical in
/-- A function carried along a partial homeomorphism, with its value at `a` elsewhere. -/
def carryDomain (f : OpenPartialHomeomorph S S') (F : S → ℤ) (a : S) (q : S') : ℤ :=
  if q ∈ f.target then F (f.symm q) else F a

variable {f : OpenPartialHomeomorph S S'} {F : S → ℤ} {a : S}

/-- On the image the function is the old one. -/
theorem carryDomain_of_mem {q : S'} (hq : q ∈ f.target) :
    carryDomain f F a q = F (f.symm q) :=
  if_pos hq

/-- At the image of a point its value is the old one. -/
theorem carryDomain_apply {p : S} (hp : p ∈ f.source) : carryDomain f F a (f p) = F p := by
  rw [carryDomain_of_mem (f.map_source hp), f.left_inv hp]

/-- Elsewhere it is constant. -/
theorem carryDomain_of_notMem {q : S'} (hq : q ∉ f.target) : carryDomain f F a q = F a :=
  if_neg hq

/-- Carrying respects sums. -/
theorem carryDomain_add (F F' : S → ℤ) :
    carryDomain f (F + F') a = carryDomain f F a + carryDomain f F' a := by
  funext q
  by_cases hq : q ∈ f.target <;> simp [carryDomain, hq]

open Classical in
/-- The multiplicities in a glued tuple. -/
theorem count_points_gluePoint {d : ℕ} {W : Set S'} (hW : Disjoint f.target W)
    {x : SymmetricProductSpace S d} (hx : ∀ q ∈ points x, q ∈ f.source) {c : S'} (hc : c ∈ W) :
    (∀ p ∈ f.source,
      (points (Stab.gluePoint f (x, c))).count (f p) = (points x).count p) ∧
    (points (Stab.gluePoint f (x, c))).count c = 1 := by
  rw [Stab.points_gluePoint]
  refine ⟨fun p hp => ?_, ?_⟩
  · have hne : f p ≠ c := fun h => disjoint_left.1 hW (f.map_source hp) (h ▸ hc)
    rw [Multiset.count_cons_of_ne hne]
    by_cases hpx : p ∈ points x
    · exact Multiset.count_map_eq_count _ _
        (fun a ha b hb h => f.injOn (hx a ha) (hx b hb) h) p hpx
    · rw [Multiset.count_eq_zero.2 hpx, Multiset.count_eq_zero]
      intro h
      obtain ⟨a, ha, he⟩ := Multiset.mem_map.1 h
      exact hpx (f.injOn (hx a ha) hp he ▸ ha)
  · rw [Multiset.count_cons_self, Multiset.count_eq_zero.2]
    intro h
    obtain ⟨a, ha, he⟩ := Multiset.mem_map.1 h
    exact disjoint_left.1 hW (f.map_source (hx a ha)) (he ▸ hc)

variable [ChartedSpace ℂ S] [RiemannSurface S] [ChartedSpace ℂ S'] [RiemannSurface S']

/-- A straightening inside the domain of a biholomorphism is carried to a straightening. -/
theorem isStraightening_carry (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
    (hg : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target) {p : S} (hp : p ∈ f.source)
    {Ψ : OpenPartialHomeomorph S ℂ} (h : IsStraightening 1 p Ψ)
    (hsub : Ψ.source ⊆ f.source ∩ f ⁻¹' (chartAt ℂ (f p)).source) :
    IsStraightening 1 (f p) (f.symm ≫ₕ Ψ) := by
  set φ := chartAt ℂ p with hφ
  set ψ := chartAt ℂ (f p) with hψ
  set T := f.symm ≫ₕ Ψ with hT
  set u : ℂ → ℂ := ψ ∘ f ∘ φ.symm with hu
  set v : ℂ → ℂ := φ ∘ f.symm ∘ ψ.symm with hv
  set V : Set ℂ := φ.target ∩ φ.symm ⁻¹' (f.source ∩ f ⁻¹' ψ.source)
  set V' : Set ℂ := ψ.target ∩ ψ.symm ⁻¹' (f.target ∩ f.symm ⁻¹' φ.source)
  have hu₁ : ContDiffOn ℂ ω u V := by
    simpa [V, u, φ, ψ, extChartAt] using (contMDiffOn_iff.1 hf).2 p (f p)
  have hv₁ : ContDiffOn ℂ ω v V' := by
    simpa [V', v, φ, ψ, extChartAt] using (contMDiffOn_iff.1 hg).2 (f p) p
  have htarget : T.target = ball 0 1 := by
    rw [hT, OpenPartialHomeomorph.trans_target, h.target_eq, inter_eq_left]
    exact fun w hw => (hsub (Ψ.map_target (h.target_eq ▸ hw))).1
  have hmem : ∀ q ∈ T.source, f.symm q ∈ Ψ.source ∧ q ∈ f.target ∧ q ∈ ψ.source := fun q hq =>
    ⟨hq.2, hq.1, f.right_inv hq.1 ▸ (hsub hq.2).2⟩
  have hV : ∀ z ∈ Ψ.source, φ z ∈ V := fun z hz =>
    ⟨φ.map_source (h.source_subset hz), by
      rw [mem_preimage, φ.left_inv (h.source_subset hz)]; exact hsub hz⟩
  have hF : EqOn (ψ ∘ T.symm) (u ∘ (φ ∘ Ψ.symm)) (ball 0 1) := fun w hw => by
    have hs := h.source_subset (Ψ.map_target (h.target_eq ▸ hw))
    show ψ (f (Ψ.symm w)) = ψ (f (φ.symm (φ (Ψ.symm w))))
    rw [φ.left_inv hs]
  have hmaps : MapsTo (φ ∘ Ψ.symm) (ball 0 1) V := fun w hw =>
    hV _ (Ψ.map_target (h.target_eq ▸ hw))
  refine ⟨htarget, ⟨f.map_source hp, ?_⟩, ?_, fun q hq => (hmem q hq).2.2, ?_, ?_, fun w hw => ?_⟩
  · rw [mem_preimage, OpenPartialHomeomorph.symm_symm] at *
    show f.symm (f p) ∈ Ψ.source
    rw [f.left_inv hp]; exact h.mem_source
  · show Ψ (f.symm (f p)) = 0
    rw [f.left_inv hp, h.map_self]
  · exact (((hu₁.restrict_scalars ℝ).of_le le_top).comp h.contDiffOn hmaps).congr hF
  · have hsubV : ψ '' T.source ⊆ V' := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hmem q hq
      exact ⟨ψ.map_source h3, by
        rw [mem_preimage, ψ.left_inv h3]; exact ⟨h2, h.source_subset h1⟩⟩
    have hmaps' : MapsTo v (ψ '' T.source) (φ '' Ψ.source) := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨h1, -, h3⟩ := hmem q hq
      exact ⟨f.symm q, h1, by simp [v, ψ.left_inv h3]⟩
    refine (h.contDiffOn_symm.comp (((hv₁.restrict_scalars ℝ).of_le le_top).mono hsubV)
      hmaps').congr ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, -, h3⟩ := hmem q hq
    show Ψ (f.symm (ψ.symm (ψ q))) = Ψ (φ.symm (φ (f.symm (ψ.symm (ψ q)))))
    rw [ψ.left_inv h3, φ.left_inv (h.source_subset h1)]
  · set z₀ := φ (Ψ.symm w) with hz₀
    have hVopen : IsOpen V := φ.isOpen_inter_preimage_symm (by
      exact f.isOpen_inter_preimage ψ.open_source)
    have hV'open : IsOpen V' := ψ.isOpen_inter_preimage_symm
      (f.symm.isOpen_inter_preimage φ.open_source)
    have hz : z₀ ∈ V := hmaps hw
    have hzs : Ψ.symm w ∈ Ψ.source := Ψ.map_target (h.target_eq ▸ hw)
    have hud : DifferentiableAt ℂ u z₀ :=
      ((hu₁.differentiableOn (by simp)).differentiableAt (hVopen.mem_nhds hz))
    have hu0 : fderiv ℂ u z₀ 1 ≠ 0 := fun h0 => by
      have hz' : u z₀ ∈ V' := by
        obtain ⟨h1, h2⟩ := hsub hzs
        refine ⟨?_, ?_⟩ <;> simp only [u, z₀, Function.comp_apply, mem_preimage,
          φ.left_inv (h.source_subset hzs)]
        · exact ψ.map_source h2
        · rw [ψ.left_inv h2]
          exact ⟨f.map_source h1, by rw [mem_preimage, f.left_inv h1]; exact h.source_subset hzs⟩
      have hvd : DifferentiableAt ℂ v (u z₀) :=
        (hv₁.differentiableOn (by simp)).differentiableAt (hV'open.mem_nhds hz')
      have he : v ∘ u =ᶠ[𝓝 z₀] id := by
        filter_upwards [hVopen.mem_nhds hz] with z hz
        obtain ⟨hz1, hz2, hz3⟩ := hz
        show φ (f.symm (ψ.symm (ψ (f (φ.symm z))))) = z
        rw [ψ.left_inv hz3, f.left_inv hz2, φ.right_inv hz1]
      have := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1)
        (((hvd.hasFDerivAt.comp z₀ hud.hasFDerivAt).congr_of_eventuallyEq he.symm).unique
          (hasFDerivAt_id z₀))
      simp [h0] at this
    have hd : HasFDerivAt (φ ∘ Ψ.symm) (fderiv ℝ (φ ∘ Ψ.symm) w) w :=
      ((h.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds hw)).hasFDerivAt
    rw [(hF.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).fderiv_eq,
      ((hud.hasFDerivAt.restrictScalars ℝ).comp w hd).fderiv, det_comp_clm]
    exact mul_pos (det_restrictScalars_pos _ hu0) (h.det_pos w hw)

end

namespace BasedDiagram

/-- Rewriting the number of circles keeps the circles. -/
theorem iUnion_range_recount (B : BasedDiagram) {n : ℕ} (h : B.d = n) :
    (⋃ k, range ((B.recount h).lower k)) = ⋃ k, range (B.lower k) ∧
      (⋃ k, range ((B.recount h).upper k)) = ⋃ k, range (B.upper k) ∧
      offCurves (range ∘ (B.recount h).lower) (range ∘ (B.recount h).upper) =
        offCurves (range ∘ B.lower) (range ∘ B.upper) := by
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-- The complement of the circles is open. -/
theorem isOpen_offCurves (B : BasedDiagram) :
    IsOpen (offCurves (range ∘ B.lower) (range ∘ B.upper)) :=
  ((isClosed_iUnion_of_finite fun i => (B.isClosed_circles i).1).union
    (isClosed_iUnion_of_finite fun i => (B.isClosed_circles i).2)).isOpen_compl

/-- A function that is constant near every point off the circles is constant on the regions. -/
theorem eq_on_regions_of_eventually (B : BasedDiagram) {F : B.Surface → ℤ}
    (hF : ∀ p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper), ∀ᶠ q in 𝓝 p, F q = F p) :
    ∀ p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ B.lower) (range ∘ B.upper)) p,
        F q = F p := fun p hp q hq =>
  isPreconnected_connectedComponentIn.constant
    (fun z hz => ContinuousAt.continuousWithinAt <| by
      refine (continuousAt_const (y := F z)).congr ?_
      filter_upwards [hF z (connectedComponentIn_subset _ _ hz)] with w hw
      exact hw.symm)
    hq (mem_connectedComponentIn hp)

/-- A function on the regions is constant near every point off the circles. -/
theorem eventually_eq_of_eq_on_regions (B : BasedDiagram) {F : B.Surface → ℤ}
    (hF : ∀ p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ B.lower) (range ∘ B.upper)) p, F q = F p)
    {p : B.Surface} (hp : p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper)) :
    ∀ᶠ q in 𝓝 p, F q = F p := by
  have : LocallyConnectedSpace B.Surface := ChartedSpace.locallyConnectedSpace ℂ B.Surface
  filter_upwards [B.isOpen_offCurves.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp)]
    with q hq
  exact hF p hp q hq

end BasedDiagram

namespace IsSplitStabilisation

variable {B B' : BasedDiagram} {f : OpenPartialHomeomorph B.Surface B'.Surface}
  {W : Set B'.Surface} {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
  (h : IsSplitStabilisation B B' f W σ τ c K)

include h

/-- A point of the domain goes to the circles exactly when it lies on the circles. -/
theorem apply_mem_circles_iff {p : B.Surface} (hp : p ∈ f.source) :
    (f p ∈ (⋃ i, range (B'.lower i)) ↔ p ∈ ⋃ k, range (B.lower k)) ∧
      (f p ∈ (⋃ i, range (B'.upper i)) ↔ p ∈ ⋃ k, range (B.upper k)) := by
  refine ⟨⟨fun hm => ?_, fun hm => ?_⟩, ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases hσ : σ.symm i with _ | k <;> rw [Equiv.symm_apply_eq] at hσ <;> subst hσ
    · exact absurd (h.lower_new hi) (disjoint_left.1 h.disjoint (f.map_source hp))
    · rw [← h.lower_old] at hi
      obtain ⟨q, hq, he⟩ := hi
      exact mem_iUnion.2 ⟨k, f.injOn ((h.circles_source k).1 hq) hp he ▸ hq⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨_, h.lower_old k ▸ mem_image_of_mem f hk⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases hτ : τ.symm i with _ | k <;> rw [Equiv.symm_apply_eq] at hτ <;> subst hτ
    · exact absurd (h.upper_new hi) (disjoint_left.1 h.disjoint (f.map_source hp))
    · rw [← h.upper_old] at hi
      obtain ⟨q, hq, he⟩ := hi
      exact mem_iUnion.2 ⟨k, f.injOn ((h.circles_source k).2 hq) hp he ▸ hq⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨_, h.upper_old k ▸ mem_image_of_mem f hk⟩

/-- A point of the domain goes off the circles exactly when it lies off the circles. -/
theorem apply_mem_offCurves_iff {p : B.Surface} (hp : p ∈ f.source) :
    f p ∈ offCurves (range ∘ B'.lower) (range ∘ B'.upper) ↔
      p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper) :=
  not_congr (or_congr (h.apply_mem_circles_iff hp).1 (h.apply_mem_circles_iff hp).2)

/-- A crossing of the stabilised diagram is an image or the new one. -/
theorem crossing_cases {q : B'.Surface}
    (hq : q ∈ (⋃ i, range (B'.lower i)) ∩ ⋃ i, range (B'.upper i)) :
    (∃ p ∈ (⋃ k, range (B.lower k)) ∩ ⋃ k, range (B.upper k), p ∈ f.source ∧ f p = q) ∨
      q = c := by
  by_cases ht : q ∈ f.target
  · have hs := f.map_target ht
    refine Or.inl ⟨f.symm q, ?_, hs, f.right_inv ht⟩
    rw [← f.right_inv ht] at hq
    exact ⟨(h.apply_mem_circles_iff hs).1.1 hq.1, (h.apply_mem_circles_iff hs).2.1 hq.2⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq.1
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq.2
  rcases hσ : σ.symm i with _ | k <;> rw [Equiv.symm_apply_eq] at hσ <;> subst hσ
  · rcases hτ : τ.symm j with _ | k <;> rw [Equiv.symm_apply_eq] at hτ <;> subst hτ
    · exact Or.inr (h.inter_eq.le ⟨hi, hj⟩)
    · rw [← h.upper_old] at hj
      obtain ⟨p, hp, rfl⟩ := hj
      exact absurd (f.map_source ((h.circles_source k).2 hp)) ht
  · rw [← h.lower_old] at hi
    obtain ⟨p, hp, rfl⟩ := hi
    exact absurd (f.map_source ((h.circles_source k).1 hp)) ht

/-- At an old crossing there is a straightening that is one for both diagrams. -/
theorem exists_straightening_old {p : B.Surface}
    (hp : p ∈ (⋃ k, range (B.lower k)) ∩ ⋃ k, range (B.upper k)) :
    p ∈ f.source ∧ ∃ Ψ : OpenPartialHomeomorph B.Surface ℂ, Ψ.source ⊆ f.source ∧
      IsStraightening 1 p Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ (⋃ k, range (B.lower k)) ↔ (Ψ z).im = 0) ∧
        (z ∈ (⋃ k, range (B.upper k)) ↔ (Ψ z).re = 0)) ∧
      IsStraightening 1 (f p) (f.symm ≫ₕ Ψ) ∧
      ∀ z ∈ (f.symm ≫ₕ Ψ).source,
        (z ∈ (⋃ i, range (B'.lower i)) ↔ ((f.symm ≫ₕ Ψ) z).im = 0) ∧
        (z ∈ (⋃ i, range (B'.upper i)) ↔ ((f.symm ≫ₕ Ψ) z).re = 0) := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hp.1
  have hps := (h.circles_source k).1 hk
  obtain ⟨Ψ, hΨ, hsub, hax⟩ := BP.exists_straightening_chart B hp
    ((f.isOpen_inter_preimage (chartAt ℂ (f p)).open_source).mem_nhds
      ⟨hps, mem_chart_source ℂ (f p)⟩)
  refine ⟨hps, Ψ, hsub.trans inter_subset_left, hΨ, hax,
    isStraightening_carry h.contMDiffOn h.contMDiffOn_symm hps hΨ hsub, fun z hz => ?_⟩
  have hz1 : z ∈ f.target := hz.1
  have h1 := hax _ hz.2
  have h2 := h.apply_mem_circles_iff (f.map_target hz1)
  rw [f.right_inv hz1] at h2
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- The points of a generator lie in the domain. -/
theorem mem_source_of_mem_points (x : B.Generator) {q : B.Surface} (hq : q ∈ points x.1) :
    q ∈ f.source := by
  obtain ⟨a, ha, hax⟩ := x.2.1
  rw [← hax] at hq
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hq
  exact (h.circles_source k).1 (ha k)

/-- **Continued to the stabilisation, a function keeps its corners.** -/
theorem isDomainBetween_carry {x y : B.Generator} {F : B.Surface → ℤ}
    (hF : IsDomainBetween B x y F) (m : Fin B.k) :
    IsDomainBetween (B'.recount (d_eq σ)) (h.generatorEquiv x) (h.generatorEquiv y)
      (carryDomain f F (B.w m)) := by
  classical
  obtain ⟨hl, hu, hoff⟩ := B'.iUnion_range_recount (d_eq σ)
  refine ⟨?_, ?_⟩
  · rw [hoff]
    refine B'.eq_on_regions_of_eventually fun p hp => ?_
    by_cases ht : p ∈ f.target
    · have hs := f.map_target ht
      have hp' : f.symm p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper) :=
        (h.apply_mem_offCurves_iff hs).1 (by rwa [f.right_inv ht])
      filter_upwards [f.open_target.mem_nhds ht, (f.continuousAt_symm ht).eventually
        (B.eventually_eq_of_eq_on_regions hF.eq_on_regions hp')] with q hq hval
      rw [carryDomain_of_mem hq, carryDomain_of_mem ht, hval]
    · have hU : IsOpen (offCurves (range ∘ B'.lower) (range ∘ B'.upper) \ f '' K) :=
        B'.isOpen_offCurves.sdiff
          (h.isCompact.image_of_continuousOn (f.continuousOn.mono h.subset_source)).isClosed
      have hval : ∀ q ∈ offCurves (range ∘ B'.lower) (range ∘ B'.upper) \ f '' K,
          carryDomain f F (B.w m) q = F (B.w m) := fun q hq => by
        by_cases hqt : q ∈ f.target
        · rw [carryDomain_of_mem hqt]
          refine B.eq_on_baseRegion h.k_eq hF.eq_on_regions ?_ m
          rw [← h.base_iff _ (f.map_target hqt), f.right_inv hqt]
          exact h.mem_baseRegion_of_notMem_image hq.1 hq.2
        · exact carryDomain_of_notMem hqt
      have hpK : p ∉ f '' K := fun ⟨r, hr, he⟩ => ht (he ▸ f.map_source (h.subset_source hr))
      filter_upwards [hU.mem_nhds ⟨hp, hpK⟩] with q hq
      rw [hval q hq, carryDomain_of_notMem ht]
  · rw [hl, hu, coe_generatorEquiv, coe_generatorEquiv]
    have hcW := h.lower_new h.mem_new.1
    have hx := count_points_gluePoint h.disjoint (fun q => h.mem_source_of_mem_points x (q := q))
      hcW
    have hy := count_points_gluePoint h.disjoint (fun q => h.mem_source_of_mem_points y (q := q))
      hcW
    intro q hq
    rcases h.crossing_cases hq with ⟨p, hp, -, rfl⟩ | rfl
    · obtain ⟨hps, Ψ, hsub, hΨ, hax, hΨ', hax'⟩ := h.exists_straightening_old hp
      refine ⟨_, hΨ', hax', ?_⟩
      rw [hx.1 p hps, hy.1 p hps,
        ← hF.hasCorners.alternatingSum_eq hF.eq_on_regions hp one_ne_zero hΨ hax]
      have hval : ∀ j, carryDomain f F (B.w m)
          (quadrantPoint (CornerChart.onUniv (f.symm ≫ₕ Ψ)) j) =
          F (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j =>
        carryDomain_apply (hsub (Ψ.map_target (hΨ.target_eq ▸
          mem_ball_zero_iff.2 (CornerChart.middle_mem_sector j).1)))
      simp only [CornerChart.alternatingSum, hval]
    · obtain ⟨Ψ, hΨ, hsub, hax⟩ := BP.exists_straightening_chart B' hq (h.isOpen.mem_nhds hcW)
      refine ⟨Ψ, hΨ, hax, ?_⟩
      rw [hx.2, hy.2, sub_self]
      have hval : ∀ j, carryDomain f F (B.w m) (quadrantPoint (CornerChart.onUniv Ψ) j) =
          F (B.w m) := fun j =>
        carryDomain_of_notMem fun ht => disjoint_left.1 h.disjoint ht (hsub (Ψ.map_target
          (hΨ.target_eq ▸ mem_ball_zero_iff.2 (CornerChart.middle_mem_sector j).1)))
      simp only [CornerChart.alternatingSum, hval]
      ring

/-- **Restricted to the old diagram, a function keeps its corners.** -/
theorem isDomainBetween_carry_symm {x y : B.Generator} {G : B'.Surface → ℤ}
    (hG : IsDomainBetween (B'.recount (d_eq σ)) (h.generatorEquiv x) (h.generatorEquiv y) G)
    (m : Fin B'.k) : IsDomainBetween B x y (carryDomain f.symm G (B'.w m)) := by
  classical
  obtain ⟨hl, hu, hoff⟩ := B'.iUnion_range_recount (d_eq σ)
  have hreg := hG.eq_on_regions
  have hcor := hG.hasCorners
  rw [hoff] at hreg
  rw [hl, hu, coe_generatorEquiv, coe_generatorEquiv] at hcor
  refine ⟨B.eq_on_regions_of_eventually fun p hp => ?_, ?_⟩
  · by_cases hs : p ∈ f.source
    · filter_upwards [f.open_source.mem_nhds hs, (f.continuousAt hs).eventually
        (B'.eventually_eq_of_eq_on_regions hreg ((h.apply_mem_offCurves_iff hs).2 hp))]
        with q hq hval
      rw [carryDomain_of_mem (f := f.symm) hq, carryDomain_of_mem (f := f.symm) hs]
      simpa using hval
    · have hval : ∀ q, q ∉ K → carryDomain f.symm G (B'.w m) q = G (B'.w m) := fun q hq => by
        by_cases hqs : q ∈ f.source
        · rw [carryDomain_of_mem (f := f.symm) hqs, OpenPartialHomeomorph.symm_symm]
          exact B'.eq_on_baseRegion h.k_eq' hreg
            ((h.base_iff q hqs).2 (h.base_of_notMem q hq)) m
        · exact carryDomain_of_notMem (f := f.symm) hqs
      have hpK : p ∉ K := fun hk => hs (h.subset_source hk)
      filter_upwards [h.isCompact.isClosed.isOpen_compl.mem_nhds hpK] with q hq
      rw [hval q hq, hval p hpK]
  · have hcW := h.lower_new h.mem_new.1
    have hx := count_points_gluePoint h.disjoint (fun q => h.mem_source_of_mem_points x (q := q))
      hcW
    have hy := count_points_gluePoint h.disjoint (fun q => h.mem_source_of_mem_points y (q := q))
      hcW
    intro p hp
    obtain ⟨hps, Ψ, hsub, hΨ, hax, hΨ', hax'⟩ := h.exists_straightening_old hp
    refine ⟨Ψ, hΨ, hax, ?_⟩
    rw [← hx.1 p hps, ← hy.1 p hps, ← hcor.alternatingSum_eq hreg
      ⟨(h.apply_mem_circles_iff hps).1.2 hp.1, (h.apply_mem_circles_iff hps).2.2 hp.2⟩
      one_ne_zero hΨ' hax']
    have hval : ∀ j, carryDomain f.symm G (B'.w m) (quadrantPoint (CornerChart.onUniv Ψ) j) =
        G (quadrantPoint (CornerChart.onUniv (f.symm ≫ₕ Ψ)) j) := fun j =>
      carryDomain_of_mem (f := f.symm) (hsub (Ψ.map_target (hΨ.target_eq ▸
        mem_ball_zero_iff.2 (CornerChart.middle_mem_sector j).1)))
    simp only [CornerChart.alternatingSum, hval]

/-- Restricting after continuing gives the function back. -/
theorem carry_symm_carry {x y : B.Generator} {F : B.Surface → ℤ}
    (hF : IsDomainBetween B x y F) (m : Fin B.k) (m' : Fin B'.k) :
    carryDomain f.symm (carryDomain f F (B.w m)) (B'.w m') = F := by
  funext q
  by_cases hq : q ∈ f.source
  · rw [carryDomain_of_mem (f := f.symm) hq, OpenPartialHomeomorph.symm_symm, carryDomain_apply hq]
  rw [carryDomain_of_notMem (f := f.symm) hq,
    B.eq_on_baseRegion h.k_eq hF.eq_on_regions
      (h.base_of_notMem q fun hk => hq (h.subset_source hk)) m]
  by_cases hw : B'.w m' ∈ f.target
  · rw [carryDomain_of_mem hw]
    refine B.eq_on_baseRegion h.k_eq hF.eq_on_regions ?_ m
    rw [← h.base_iff _ (f.map_target hw), f.right_inv hw]
    exact mem_iUnion.2 ⟨m', mem_connectedComponentIn (B'.w_notMem m')⟩
  · exact carryDomain_of_notMem hw

/-- **A sign of functions on the stabilisation gives one on the old diagram.** -/
theorem isDomainSign_carry {κ' : (B'.recount (d_eq σ)).Generator →
      (B'.recount (d_eq σ)).Generator → (B'.Surface → ℤ) → ℤˣ}
    (hκ : IsDomainSign (B'.recount (d_eq σ)) κ') (m : Fin B.k) :
    IsDomainSign B fun x y F =>
      κ' (h.generatorEquiv x) (h.generatorEquiv y) (carryDomain f F (B.w m)) where
  mul {x y z F F'} hF hF' := by
    simp only [carryDomain_add]
    exact hκ.mul (h.isDomainBetween_carry hF m) (h.isDomainBetween_carry hF' m)
  add_const {x y F F'} k hF hF' hk := by
    refine hκ.add_const k (h.isDomainBetween_carry hF m) (h.isDomainBetween_carry hF' m)
      fun p hp => ?_
    rw [(B'.iUnion_range_recount (d_eq σ)).2.2] at hp
    by_cases ht : p ∈ f.target
    · rw [carryDomain_of_mem ht, carryDomain_of_mem ht]
      exact hk _ ((h.apply_mem_offCurves_iff (f.map_target ht)).1 (by rwa [f.right_inv ht]))
    · rw [carryDomain_of_notMem ht, carryDomain_of_notMem ht]
      exact hk _ (B.w_notMem m)

/-- **A sign of functions on the old diagram gives one on the stabilisation.** -/
theorem isDomainSign_carry_symm {κ : B.Generator → B.Generator → (B.Surface → ℤ) → ℤˣ}
    (hκ : IsDomainSign B κ) (m : Fin B'.k) :
    IsDomainSign (B'.recount (d_eq σ)) fun x y G =>
      κ (h.generatorEquiv.symm x) (h.generatorEquiv.symm y)
        (carryDomain f.symm G (B'.w m)) := by
  have hb : ∀ {x y : (B'.recount (d_eq σ)).Generator} {G : B'.Surface → ℤ},
      IsDomainBetween (B'.recount (d_eq σ)) x y G → IsDomainBetween B (h.generatorEquiv.symm x)
        (h.generatorEquiv.symm y) (carryDomain f.symm G (B'.w m)) := fun {x y G} hG =>
    h.isDomainBetween_carry_symm (by simpa using hG) m
  refine ⟨fun {x y z G G'} hG hG' => ?_, fun {x y G G'} k hG hG' hk => ?_⟩
  · simp only [carryDomain_add]
    exact hκ.mul (hb hG) (hb hG')
  · refine hκ.add_const k (hb hG) (hb hG') fun p hp => ?_
    rw [(B'.iUnion_range_recount (d_eq σ)).2.2] at hk
    by_cases hs : p ∈ f.source
    · rw [carryDomain_of_mem (f := f.symm) hs, carryDomain_of_mem (f := f.symm) hs]
      exact hk _ (by simpa using (h.apply_mem_offCurves_iff hs).2 hp)
    · rw [carryDomain_of_notMem (f := f.symm) hs, carryDomain_of_notMem (f := f.symm) hs]
      exact hk _ (B'.w_notMem m)

end IsSplitStabilisation

end FarFloer.Based

end
