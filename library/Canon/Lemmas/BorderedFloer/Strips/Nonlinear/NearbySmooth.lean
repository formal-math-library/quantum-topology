/-
A curve moved to a source over a deformed projection: smoothness and ends.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.EndCharts
import Canon.Lemmas.BorderedFloer.Strips.Source.Atlas
import Canon.Lemmas.BorderedFloer.Strips.Source.Lift

/-!
# Curves on deformed sources

An injective continuous map of an open part of a source that carries a deformed projection to
the projection of a curve and keeps the boundary is smooth off the punctures at the ends: at the
boundary it is the inverse of a chart over the strip composed with the deformed projection, inside
it is holomorphic for the structure of the deformation.  So the curve moved by it is smooth off
its punctures, and, as nothing is deformed near the punctures at the ends, it decays there
exponentially.

## Main results

* `BorderedFloer.Strips.DeformationData.contMDiffAt_of_lift`: smoothness of the lift.
* `BorderedFloer.Strips.IsSimpleCurve.exists_transport_bounds`: the decay at the ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StripCover DiscBranchedCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Strips

variable {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [CompactSpace X] [BorderedRiemannSurface X] {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 2) X'] [CompactSpace X'] [BorderedRiemannSurface X']
  {v : X → ℂ} {P Q : Set X} {v' : X' → ℂ} {P' Q' : Set X'} {ι κ : Type} [Fintype ι] [Fintype κ]
  (D : DeformationData v ι κ) {b : D.Parameter} {Φ : X → X'}

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- A coordinate of a chart in the maximal atlas is smooth. -/
theorem contMDiffAt_coord_of_mem_maximalAtlas
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) {q : X} (hq : q ∈ e.source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (coord e) q := by
  have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ ((𝓡∂ 2) ∘ e) q :=
    ((𝓡∂ 2).contMDiff (n := ∞)).contMDiffAt.comp q (contMDiffAt_of_mem_maximalAtlas he hq)
  have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ) ∞
      fun a : EuclideanSpace ℝ (Fin 2) => (a 1 : ℂ) + (a 0 : ℂ) * Complex.I :=
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2))).contDiff.add
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))).contDiff.mul
        contDiff_const)).contMDiff
  refine (h2.contMDiffAt.comp q h1).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  apply Complex.ext <;> simp [coord, toComplex]

namespace DeformationData

omit [CompactSpace X] in
/-- The deformed projection is smooth at the boundary off the punctures at the ends. -/
theorem contMDiffAt_deform_boundary (hv : IsStripMap v P Q) (b : D.Parameter) {p : X}
    (hb : p ∈ (𝓡∂ 2).boundary X) (hp : p ∉ P ∪ Q) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (D.deform b) p := by
  have hev : D.deform b =ᶠ[𝓝 p] fun q => heightShift D.bump b.2 (v q) := by
    filter_upwards [D.isClosed_iUnion_core.isOpen_compl.mem_nhds (x := p) (by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun i h => D.inside i p (D.core_subset i h) hb)] with q hq
    exact D.deform_of_notMem_core b fun i h => hq (mem_iUnion.2 ⟨i, h⟩)
  refine (ContMDiffAt.comp (g := heightShift D.bump b.2) p ?_
    (CurveRegularity.contMDiffAt_stripMap hv hp)).congr_of_eventuallyEq hev
  exact ((contDiff_heightShift D.bump).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffAt

omit [CompactSpace X] in
/-- Near a puncture at the ends nothing is deformed. -/
theorem eventually_deform_eq_self (hv : IsStripMap v P Q) (b : D.Parameter) {q : X}
    (hq : q ∈ P ∪ Q) : ∀ᶠ r in 𝓝[≠] q, D.deform b r = v r := by
  set B : Set X := (⋃ i, D.core i) ∪
    {p | p ∉ P ∪ Q ∧ v p ∈ ⋃ l, closedBall (D.centre l) (D.bump l).rOut}
  have hB : IsClosed B := D.isClosed_iUnion_core.union (hv.isClosed_setOf_mem_of_isCompact
    (isCompact_iUnion fun l => isCompact_closedBall _ _))
  have hqB : q ∈ Bᶜ := by
    rintro (h | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact D.inside i q (D.core_subset i hi) (hv.subset_boundary hq)
    · exact h.1 hq
  have hfree : ∀ᶠ r in 𝓝[≠] q, r ∉ P ∪ Q := mem_nhdsWithin.2 ⟨((P ∪ Q) \ {q})ᶜ,
    (hv.finite.subset sdiff_subset).isClosed.isOpen_compl, fun h => h.2 rfl,
    fun r hr h => hr.1 ⟨h, hr.2⟩⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hB.isOpen_compl.mem_nhds hqB),
    hfree] with r hr hrf
  refine D.deform_eq_self b (fun i h => hr (.inl (mem_iUnion.2 ⟨i, h⟩))) fun l => ?_
  by_contra hlt
  exact hr (.inr ⟨hrf, mem_iUnion.2 ⟨l, mem_closedBall.2 (not_le.1 hlt).le⟩⟩)

omit [CompactSpace X] in
/-- **Lifts of deformed projections are smooth** off the punctures at the ends. -/
theorem contMDiffAt_of_lift (hv : IsStripMap v P Q) (hv' : IsStripMap v' P' Q')
    (hadapt : let w := D.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w)
    {O : Set X} (hO : IsOpen O) (hΦ : ContinuousOn Φ O) (hinj : InjOn Φ O)
    (hends : ∀ r ∈ O, (Φ r ∈ P' ↔ r ∈ P) ∧ (Φ r ∈ Q' ↔ r ∈ Q))
    (hbd : ∀ r ∈ O, Φ r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X)
    (hvΦ : ∀ r ∈ O, r ∉ P ∪ Q → v' (Φ r) = D.deform b r) {p : X} (hpO : p ∈ O)
    (hp : p ∉ P ∪ Q) : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ Φ p := by
  have hPQ : ∀ r ∈ O, Φ r ∈ P' ∪ Q' ↔ r ∈ P ∪ Q := fun r hr =>
    or_congr (hends r hr).1 (hends r hr).2
  have hp' : Φ p ∉ P' ∪ Q' := fun h => hp ((hPQ p hpO).1 h)
  have hΦp : ContinuousAt Φ p := hΦ.continuousAt (hO.mem_nhds hpO)
  by_cases hb : p ∈ (𝓡∂ 2).boundary X
  · obtain ⟨U, hU, hinjU⟩ := hv'.exists_injOn_nhds_boundary ((hbd p hpO).2 hb) hp'
    obtain ⟨c, hpc, -, hcd, hcv, -⟩ := hv'.exists_chart_of_injOn hp' hU hinjU univ_mem
    have hsrc : ∀ᶠ r in 𝓝 p, r ∈ O ∧ Φ r ∈ c.source :=
      (hO.eventually_mem hpO).and (hΦp.eventually_mem (c.open_source.mem_nhds hpc))
    have hval : ∀ r, r ∈ O ∧ Φ r ∈ c.source → c.toFun (Φ r) = D.deform b r := fun r hr => by
      rw [hcv hr.2]
      exact hvΦ r hr.1 fun h => disjoint_left.1 hcd hr.2 ((hPQ r hr.1).2 h)
    have heq : Φ =ᶠ[𝓝 p] fun r => c.invFun (D.deform b r) := hsrc.mono fun r hr => by
      show Φ r = c.invFun (D.deform b r)
      rw [← hval r hr, c.left_inv' hr.2]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
    have h1 := contMDiffOn_stripChart_symm hv' c hcd (D.deform b p)
      (hval p ⟨hpO, hpc⟩ ▸ c.map_source' hpc)
    refine (h1.comp p (D.contMDiffAt_deform_boundary hv b hb hp).contMDiffWithinAt
      (s := {r | r ∈ O ∧ Φ r ∈ c.source}) fun r hr => ?_).contMDiffAt hsrc
    show D.deform b r ∈ c.target
    rw [← hval r hr]
    exact c.map_source' hr.2
  obtain ⟨C, hC⟩ := hadapt
  let _ : ChartedSpace (EuclideanHalfSpace 2) X := cs
  set e := @chartAt (EuclideanHalfSpace 2) _ X _ C p with he_def
  have he : e ∈ C.atlas := @chart_mem_atlas (EuclideanHalfSpace 2) X _ _ C p
  have hpe : p ∈ e.source := @mem_chart_source (EuclideanHalfSpace 2) X _ _ C p
  have heM := hC.subset_maximalAtlas he
  set e' := chartAt (EuclideanHalfSpace 2) (Φ p)
  have he' : e' ∈ atlas (EuclideanHalfSpace 2) X' := chart_mem_atlas _ _
  have hpe' : Φ p ∈ e'.source := mem_chart_source _ _
  have hiff : ∀ q, q ∈ @ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ 2) X _ C ↔
      q ∈ (𝓡∂ 2).boundary X := fun q =>
    @BorderedRiemannSurface.IsAdapted.mem_boundary_iff X _ C cs inferInstance _ hC q
  have hin : ∀ r ∈ O, r ∉ (𝓡∂ 2).boundary X →
      Φ r ∉ (𝓡∂ 2).boundary X' ∧ v' (Φ r) = D.deform b r := fun r hrO hr =>
    ⟨fun h => hr ((hbd r hrO).1 h), hvΦ r hrO fun h => hr (hv.subset_boundary h)⟩
  set W : Set ℂ := {a | 0 < a.im} ∩
    (ofComplex ⁻¹' e.target ∩ param e ⁻¹' (O ∩ Φ ⁻¹' e'.source))
  have hWo : IsOpen W := (isOpen_lt continuous_const Complex.continuous_im).inter
    ((continuousOn_param e).isOpen_inter_preimage (isOpen_preimage_target e)
      (hΦ.isOpen_inter_preimage hO e'.open_source))
  set F : ℂ → ℂ := fun a => coord e' (Φ (param e a))
  have hFd : DifferentiableOn ℂ F W := fun a ha =>
    (@IsStripMap.differentiableAt_lift X' _ _ _ _ v' P' Q' X _ C hC.surface hv' (D.deform b)
      hC.holomorphic Φ O hO hΦ hinj
      (fun r hrO hr => hin r hrO fun h => hr ((hiff r).2 h)) e he e' he' a ha.1 ha.2.1 ha.2.2.1
      ha.2.2.2).differentiableWithinAt
  have hpi : 0 < (coord e p).im := (coord_im_nonneg e p).lt_of_ne fun h0 => hb ((hiff p).1
    ((@coord_im_eq_zero_iff X _ C hC.surface.toIsManifold e he p hpe).1 h0.symm))
  have hzW : coord e p ∈ W :=
    ⟨hpi, (coord_mem_half e hpe).2, by simpa [param_coord e hpe] using And.intro hpO hpe'⟩
  have hFp : F (coord e p) = coord e' (Φ p) := by
    show coord e' (Φ (param e (coord e p))) = _
    rw [param_coord e hpe]
  have hFs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F (coord e p) :=
    (((hFd.contDiffOn hWo).contDiffAt (hWo.mem_nhds hzW)).restrict_scalars ℝ).contMDiffAt
  have hpos' : 0 < (coord e' (Φ p)).im := (coord_im_nonneg e' _).lt_of_ne fun h0 =>
    (hin p hpO hb).1 ((coord_im_eq_zero_iff he' hpe').1 h0.symm)
  have hpar : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (param e') (F (coord e p)) := by
    rw [hFp]
    exact (contMDiffWithinAt_param he' (coord_mem_half e' hpe')).contMDiffAt
      (mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos')
        fun w (hw : 0 < w.im) => hw.le)
  refine (hpar.comp p (hFs.comp p
    (contMDiffAt_coord_of_mem_maximalAtlas heM hpe))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hpe,
    hΦp.eventually_mem (e'.open_source.mem_nhds hpe')] with r hr hr'
  show Φ r = param e' (coord e' (Φ (param e (coord e r))))
  rw [param_coord e hr, param_coord e' hr']

end DeformationData

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J' : H.StructureFamily} {x' y' : H.Generator}
  {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {E' : Set X'} {u' : X' → H.Surface}
  {V : Set H.Surface}

omit [CompactSpace X] [CompactSpace X'] in
/-- **The ends of the moved curve.**  In a chart of the source at a puncture at an end a map that
is the moved curve near it reads with exponential decay, with its differential. -/
theorem IsSimpleCurve.exists_transport_bounds
    (h' : IsSimpleCurve H J' x' y' ρ' P' Q' E' u' v')
    (hJ' : (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hv : IsStripMap v P Q) {O : Set X} (hO : IsOpen O) (hΦ : ContinuousOn Φ O)
    (hinj : InjOn Φ O) (hends : ∀ r ∈ O, (Φ r ∈ P' ↔ r ∈ P) ∧ (Φ r ∈ Q' ↔ r ∈ Q))
    (hvΦ : ∀ r ∈ O, r ∉ P ∪ Q → v' (Φ r) = D.deform b r) {f : X → H.Surface}
    (hf : ∀ r ∈ O, f r = u' (Φ r)) {q : X} (hqO : q ∈ O) (hq : q ∈ P ∪ Q) (c : StripChart v)
    (hc : Disjoint c.source (P ∪ Q)) (hcv : EqOn c.toFun v c.source) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hhigh : ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
      w ∈ c.target ∧ c.invFun w ∈ N) (hside : (ε = 1 → q ∈ Q) ∧ (ε = -1 → q ∈ P))
    {b' : OpenPartialHomeomorph H.Surface ℂ} (hb' : IsFlatChart H b')
    (hqb : f q ∈ b'.source) :
    let g := fun a : ℝ × ℝ => b' (f (c.invFun (Complex.equivRealProdCLM.symm a)))
    b' (f q) = 0 ∧ ∃ R : ℝ, ∃ δ > 0, ∃ K : ℝ, ∀ a ∈ HeegaardFloer.strip, R < ε * a.2 →
      Complex.equivRealProdCLM.symm a ∈ c.target ∧
        f (c.invFun (Complex.equivRealProdCLM.symm a)) ∈ b'.source ∧
        ContDiffWithinAt ℝ ∞ g HeegaardFloer.strip a ∧
        ‖g a‖ ≤ K * Real.exp (-δ * |a.2|) ∧
        ‖fderivWithin ℝ g HeegaardFloer.strip a‖ ≤ K * Real.exp (-δ * |a.2|) := by
  intro g
  rw [hf q hqO] at hqb ⊢
  have hv' := h'.isStripMap
  have hq' : Φ q ∈ P' ∪ Q' := hq.imp (hends q hqO).1.2 (hends q hqO).2.2
  obtain ⟨c', hcd', hcv', hnb', hhigh'⟩ : ∃ c' : StripChart v', Disjoint c'.source (P' ∪ Q') ∧
      EqOn c'.toFun v' c'.source ∧ insert (Φ q) c'.source ∈ 𝓝 (Φ q) ∧
      ∀ N ∈ 𝓝 (Φ q), ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
        w ∈ c'.target ∧ c'.invFun w ∈ N := by
    rcases hε with rfl | rfl
    · have hq'' : Φ q ∈ Q' := (hends q hqO).2.2 (hside.1 rfl)
      obtain ⟨c', R, ho, -, hd, hcv', -⟩ := hv'.exists_chart_top hq'' univ_mem
      have hnb := ho.mem_nhds (mem_insert _ _)
      refine ⟨c', hd, hcv', hnb, fun N hN => ?_⟩
      obtain ⟨R', hR'⟩ := exists_high_top hv' hq'' c' hnb hcv' hN
      exact ⟨R', fun w hw hlt => hR' w hw (by linarith)⟩
    · have hq'' : Φ q ∈ P' := (hends q hqO).1.2 (hside.2 rfl)
      obtain ⟨c', R, ho, -, hd, hcv', -⟩ := hv'.exists_chart_bot hq'' univ_mem
      have hnb := ho.mem_nhds (mem_insert _ _)
      refine ⟨c', hd, hcv', hnb, fun N hN => ?_⟩
      obtain ⟨R', hR'⟩ := exists_high_bot hv' hq'' c' hnb hcv' hN
      exact ⟨-R', fun w hw hlt => hR' w hw (by linarith)⟩
  obtain ⟨hb0, ⟨R₁, δ, hδ, K, hK⟩, -⟩ :=
    h'.exists_reading_bounds hJ' hq' c' hcd' hcv' hε hhigh' hb' hqb
  obtain ⟨N, hN, hNsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (D.eventually_deform_eq_self hv b hq)
  obtain ⟨R₂, hR₂⟩ := hhigh _ (inter_mem (inter_mem hN (hO.mem_nhds hqO))
    ((hΦ.continuousAt (hO.mem_nhds hqO)).preimage_mem_nhds hnb'))
  -- high up the lift is the chart composed with the inverse chart
  have hsame : ∀ a ∈ HeegaardFloer.strip, R₂ < ε * a.2 →
      Complex.equivRealProdCLM.symm a ∈ c.target ∧
      f (c.invFun (Complex.equivRealProdCLM.symm a)) =
        u' (c'.invFun (Complex.equivRealProdCLM.symm a)) := fun a ha haR => by
    obtain ⟨hT, ⟨hrN, hrO⟩, hr'⟩ := hR₂ (Complex.equivRealProdCLM.symm a)
      (by simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using ha.1)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using haR)
    set r := c.invFun (Complex.equivRealProdCLM.symm a)
    have hrs : r ∈ c.source := c.map_target' hT
    have hrq : r ≠ q := fun e => disjoint_left.1 hc hrs (e ▸ hq)
    have hr's : Φ r ∈ c'.source :=
      (mem_insert_iff.1 hr').resolve_left fun e => hrq (hinj hrO hqO e)
    have hvr : c'.toFun (Φ r) = Complex.equivRealProdCLM.symm a := by
      rw [hcv' hr's, hvΦ r hrO (disjoint_left.1 hc hrs), show D.deform b r = v r from
        hNsub ⟨hrN, hrq⟩, ← hcv hrs, c.right_inv' hT]
    refine ⟨hT, ?_⟩
    rw [hf r hrO, ← hvr, c'.left_inv' hr's]
  refine ⟨hb0, max R₁ R₂, δ, hδ, K, fun a ha haR => ?_⟩
  obtain ⟨hT, hΦa⟩ := hsame a ha ((le_max_right _ _).trans_lt haR)
  obtain ⟨hT', hs', hg1, hg2⟩ := hK a ha ((le_max_left _ _).trans_lt haR)
  have hev : g =ᶠ[𝓝[HeegaardFloer.strip] a]
      fun a => b' (u' (c'.invFun (Complex.equivRealProdCLM.symm a))) := by
    filter_upwards [inter_mem_nhdsWithin HeegaardFloer.strip
      ((isOpen_lt continuous_const (by fun_prop)).mem_nhds haR :
        {z : ℝ × ℝ | max R₁ R₂ < ε * z.2} ∈ 𝓝 a)] with z hz
    exact congrArg b' (hsame z hz.1 ((le_max_right _ _).trans_lt hz.2)).2
  refine ⟨hT, hΦa ▸ hs', ?_, ?_, ?_⟩
  · have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
    obtain ⟨hs, -⟩ := h'.reading_equation hJ' c' hcd'
      (b'.mem_maximalAtlas_of_contMDiffOn hb'.smooth hb'.smooth_symm)
    have hmem : ∀ z ∈ HeegaardFloer.strip, max R₁ R₂ < ε * z.2 →
        Complex.equivRealProdCLM.symm z ∈ c'.target ∧
          c'.invFun (Complex.equivRealProdCLM.symm z) ∉ E' ∧
          u' (c'.invFun (Complex.equivRealProdCLM.symm z)) ∈ b'.source := fun z hz hzR => by
      obtain ⟨h1, h2, -⟩ := hK z hz ((le_max_left _ _).trans_lt hzR)
      exact ⟨h1, fun hE => hb'.puncture_notMem ((h'.eq_puncture_iff _).2 hE ▸ h2), h2⟩
    refine (((hs a (hmem a ha haR))).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq hev
      (congrArg b' hΦa)
    exact mem_of_superset (inter_mem_nhdsWithin _
      ((isOpen_lt continuous_const (by fun_prop)).mem_nhds haR :
        {z : ℝ × ℝ | max R₁ R₂ < ε * z.2} ∈ 𝓝 a)) fun z hz => hmem z hz.1 hz.2
  · show ‖b' (f _)‖ ≤ _
    rw [hΦa]
    exact hg1
  · rw [hev.fderivWithin_eq_of_mem ha]
    exact hg2

end BorderedFloer.Strips
