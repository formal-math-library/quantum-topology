import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.PatchDiffeomorph

/-!
# Smoothing a homeomorphism of compact one-dimensional manifolds

A homeomorphism of oriented compact one-dimensional manifolds with boundary that is a local
diffeomorphism, and preserves orientations, except at finitely many interior points can be
changed near these points to an orientation preserving diffeomorphism.

## Main results

* `ComplementaryLemmas.LineBordism.exists_perm_interval`: an increasing function of an interval that is
  smooth near the ends becomes smooth by a change of parameter inside the interval.
* `ComplementaryLemmas.LineBordism.exists_diffeomorph_of_finite`: the statement above.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace ComplementaryLemmas.LineBordism

/-- An increasing continuous function `k` of the interval `[a, b]`, smooth with positive derivative
near the ends, becomes a smooth function `g` with positive derivative after composition with a
bijection `J` of the line that moves points of the interval only. -/
theorem exists_perm_interval {a b : ℝ} (hab : a < b) {k : ℝ → ℝ} (hk : ContinuousOn k (Icc a b))
    (hm : StrictMonoOn k (Icc a b)) (ha : ∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ k t)
    (hb : ∀ᶠ t in 𝓝 b, ContDiffAt ℝ ∞ k t) (da : 0 < deriv k a) (db : 0 < deriv k b) :
    ∃ (g : ℝ → ℝ) (J : Equiv.Perm ℝ), ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ g =ᶠ[𝓝 a] k ∧
      g =ᶠ[𝓝 b] k ∧ (∀ t ∈ Icc a b, J t ∈ Icc a b ∧ k (J t) = g t) ∧ ∀ t ∉ Icc a b, J t = t := by
  classical
  have ha' := left_mem_Icc.2 hab.le
  have hb' := right_mem_Icc.2 hab.le
  obtain ⟨g, hg, hg', ga, gb⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between hab ha hb
    (hm ha' hb' hab) da db
  have bij : ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) → StrictMonoOn f (Icc a b) → f a = k a →
      f b = k b → BijOn f (Icc a b) (Icc (k a) (k b)) := by
    intro f hf hfm h1 h2
    refine ⟨fun t ht => ⟨?_, ?_⟩, hfm.injOn, ?_⟩
    · rw [← h1]
      exact hfm.monotoneOn ha' ht ht.1
    · rw [← h2]
      exact hfm.monotoneOn ht hb' ht.2
    · rw [← h1, ← h2]
      exact intermediate_value_Icc hab.le hf
  have bk := bij k hk hm rfl rfl
  have bg := bij g hg.continuous.continuousOn ((strictMono_of_deriv_pos hg').strictMonoOn _)
    ga.self_of_nhds gb.self_of_nhds
  refine ⟨g, Equiv.Perm.ofSubtype ((BijOn.equiv g bg).trans (BijOn.equiv k bk).symm), hg, hg', ga,
    gb, fun t ht => ?_, fun t ht => Equiv.Perm.ofSubtype_apply_of_not_mem _ ht⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ ht]
  exact ⟨Subtype.prop _, congrArg Subtype.val ((BijOn.equiv k bk).apply_symm_apply _)⟩

section Regular

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H H' H'' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H''] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''} {X X' X'' : Type*}
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H' X']
  [TopologicalSpace X''] [ChartedSpace H'' X'']

/-- Smooth maps with bijective differentials compose. -/
theorem bijective_mfderiv_comp {g : X' → X''} {f : X → X'} {x : X}
    (hg : ContMDiffAt I' I'' ∞ g (f x) ∧ Bijective (mfderiv I' I'' g (f x)))
    (hf : ContMDiffAt I I' ∞ f x ∧ Bijective (mfderiv I I' f x)) :
    ContMDiffAt I I'' ∞ (g ∘ f) x ∧ Bijective (mfderiv I I'' (g ∘ f) x) := by
  refine ⟨hg.1.comp x hf.1, ?_⟩
  rw [mfderiv_comp x (hg.1.mdifferentiableAt (by simp)) (hf.1.mdifferentiableAt (by simp))]
  exact hg.2.comp hf.2

/-- Partial diffeomorphisms are smooth with bijective differential. -/
theorem bijective_mfderiv_partialDiffeomorph [IsManifold I ∞ X] [IsManifold I' ∞ X']
    (φ : PartialDiffeomorph I I' X X' ∞) {x : X} (hx : x ∈ φ.source) :
    ContMDiffAt I I' ∞ φ x ∧ Bijective (mfderiv I I' φ x) :=
  ⟨(φ.contMDiffOn x hx).contMDiffAt (φ.open_source.mem_nhds hx),
    ((φ.isLocalDiffeomorphAt _ _ _ hx).mfderivToContinuousLinearEquiv (by simp)).bijective⟩

end Regular

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  [IsManifold (𝓡∂ 1) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 1) M']
  [IsManifold (𝓡∂ 1) ∞ M']

/-- Every interior point of a one-dimensional manifold has a chart with values in the line. -/
theorem exists_lineChart {x : M} (hx : (𝓡∂ 1).IsInteriorPoint x) :
    ∃ φ : PartialDiffeomorph (𝓡∂ 1) 𝓘(ℝ, ℝ) M ℝ ∞, x ∈ φ.source ∧
      ∀ y ∈ φ.source, (𝓡∂ 1).IsInteriorPoint y := by
  let L : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have he : chartAt (EuclideanHalfSpace 1) x ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ M :=
    IsManifold.chart_mem_maximalAtlas x
  refine ⟨(Manifold.interiorFlatChart _ he).trans L.toDiffeomorph.toPartialDiffeomorph,
    ⟨?_, mem_univ _⟩, fun y hy => Manifold.isInteriorPoint_of_mem_flat_source
      (Φ := Manifold.interiorFlatChart _ he) hy.1⟩
  show x ∈ (Manifold.interiorFlatChart _ he).source
  rw [Manifold.interiorFlatChart_source]
  exact ⟨mem_chart_source _ x, hx⟩

/-- Let the homeomorphism `h` be increasing in the charts `φ` and `χ` on an interval around `c`, and
regular there except perhaps at `c`.  Then a change of parameter in the middle half of the interval
makes it regular. -/
theorem exists_correction_of_strictMonoOn (h : M ≃ₜ M')
    (φ : PartialDiffeomorph (𝓡∂ 1) 𝓘(ℝ, ℝ) M ℝ ∞) (χ : PartialDiffeomorph (𝓡∂ 1) 𝓘(ℝ, ℝ) M' ℝ ∞)
    {c δ : ℝ} (hδ : 0 < δ) (hφ : Icc (c - δ) (c + δ) ⊆ φ.target)
    (hχ : ∀ t ∈ Icc (c - δ) (c + δ), h (φ.symm t) ∈ χ.source)
    (hm : StrictMonoOn (fun t => χ (h (φ.symm t))) (Icc (c - δ) (c + δ)))
    (hh : ∀ t ∈ Icc (c - δ) (c + δ), t ≠ c → ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ h (φ.symm t) ∧
      Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) h (φ.symm t))) :
    ∃ J : Equiv.Perm ℝ, (∀ t ∉ Icc (c - δ / 2) (c + δ / 2), J t = t) ∧
      ∀ t ∈ Ioo (c - δ) (c + δ),
        ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun p => h (φ.symm (J p))) t ∧
          Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun p => h (φ.symm (J p))) t) := by
  set k : ℝ → ℝ := fun t => χ (h (φ.symm t)) with hk
  have hsub : Icc (c - δ / 2) (c + δ / 2) ⊆ Ioo (c - δ) (c + δ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub' := hsub.trans Ioo_subset_Icc_self
  have hφs : ∀ t ∈ Icc (c - δ) (c + δ), ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ φ.symm t ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) φ.symm t) := fun t ht =>
    bijective_mfderiv_partialDiffeomorph φ.symm (hφ ht)
  have hhφ : ∀ t ∈ Icc (c - δ) (c + δ), t ≠ c →
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun p => h (φ.symm p)) t ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun p => h (φ.symm p)) t) := fun t ht htc =>
    bijective_mfderiv_comp (hh t ht htc) (hφs t ht)
  have hkr : ∀ t ∈ Icc (c - δ) (c + δ), t ≠ c → ContDiffAt ℝ ∞ k t ∧ deriv k t ≠ 0 := by
    intro t ht htc
    obtain ⟨h1, h2⟩ := bijective_mfderiv_comp (g := χ) (f := fun p => h (φ.symm p))
      (bijective_mfderiv_partialDiffeomorph χ (hχ t ht)) (hhφ t ht htc)
    refine ⟨h1.contDiffAt, fun h0 => ?_⟩
    rw [mfderiv_eq_fderiv] at h2
    have h3 : fderiv ℝ k t 1 = fderiv ℝ k t 0 := by
      rw [map_zero]
      exact h0
    exact one_ne_zero (α := ℝ) (h2.1 h3)
  have hpos : ∀ t ∈ Ioo (c - δ) (c + δ), t ≠ c → 0 < deriv k t := by
    intro t ht htc
    refine lt_of_le_of_ne ?_ (hkr t (Ioo_subset_Icc_self ht) htc).2.symm
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hm.monotoneOn.derivWithin_nonneg
  have hev : ∀ t ∈ Ioo (c - δ) (c + δ), t ≠ c → ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ k s := by
    intro t ht htc
    filter_upwards [isOpen_Ioo.mem_nhds ht, isOpen_ne.mem_nhds htc] with s hs hsc
    exact (hkr s (Ioo_subset_Icc_self hs) hsc).1
  have hab : c - δ / 2 < c + δ / 2 := by linarith
  have hkc : ContinuousOn k (Icc (c - δ) (c + δ)) := by
    refine χ.contMDiffOn.continuousOn.comp ?_ hχ
    exact h.continuous.comp_continuousOn (φ.symm.contMDiffOn.continuousOn.mono hφ)
  have ha := hsub (left_mem_Icc.2 hab.le)
  have hb := hsub (right_mem_Icc.2 hab.le)
  obtain ⟨g, J, hg, hg', ga, gb, hJ, hJ'⟩ := exists_perm_interval hab (hkc.mono hsub')
    (hm.mono hsub') (hev _ ha (by linarith)) (hev _ hb (by linarith)) (hpos _ ha (by linarith))
    (hpos _ hb (by linarith))
  refine ⟨J, hJ', fun t ht => ?_⟩
  by_cases hti : t ∈ Icc (c - δ / 2) (c + δ / 2)
  · have hgt : g t ∈ χ.target := by
      rw [← (hJ t hti).2]
      exact χ.map_source (hχ _ (hsub' (hJ t hti).1))
    have hgs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g t ∧ Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t) := by
      have h1 : ⇑(fderiv ℝ g t) = fun y : ℝ => y * deriv g t :=
        funext fun y => fderiv_eq_smul_deriv y
      have h2 : Bijective fun y : ℝ => y * deriv g t :=
        ⟨mul_left_injective₀ (hg' t).ne', fun z => ⟨z / deriv g t, div_mul_cancel₀ z (hg' t).ne'⟩⟩
      rw [mfderiv_eq_fderiv]
      exact ⟨hg.contMDiff.contMDiffAt, h1 ▸ h2⟩
    have hcomp := bijective_mfderiv_comp (bijective_mfderiv_partialDiffeomorph χ.symm hgt) hgs
    have hgk : ∀ᶠ p in 𝓝 t, p ∈ Icc (c - δ / 2) (c + δ / 2) ∨ g p = k p := by
      rcases hti.1.eq_or_lt with h1 | h1
      · rw [← h1]
        exact ga.mono fun p hp => Or.inr hp
      rcases hti.2.eq_or_lt with h2 | h2
      · rw [h2]
        exact gb.mono fun p hp => Or.inr hp
      · filter_upwards [Icc_mem_nhds h1 h2] with p hp using Or.inl hp
    have hev : (fun p => h (φ.symm (J p))) =ᶠ[𝓝 t] χ.symm ∘ g := by
      filter_upwards [hgk, isOpen_Ioo.mem_nhds ht] with p hp hpt
      have hkp : ∀ q ∈ Icc (c - δ) (c + δ), k q = g p → h (φ.symm q) = χ.symm (g p) := by
        intro q hq hqp
        rw [← hqp]
        exact (χ.left_inv (hχ q hq)).symm
      by_cases hpi : p ∈ Icc (c - δ / 2) (c + δ / 2)
      · exact hkp _ (hsub' (hJ p hpi).1) (hJ p hpi).2
      · rw [hJ' p hpi]
        exact hkp _ (Ioo_subset_Icc_self hpt) (hp.resolve_left hpi).symm
    exact ⟨hcomp.1.congr_of_eventuallyEq hev, by rw [hev.mfderiv_eq]; exact hcomp.2⟩
  · have hev : (fun p => h (φ.symm (J p))) =ᶠ[𝓝 t] fun p => h (φ.symm p) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hti] with s hs
      rw [hJ' s hs]
    have htc : t ≠ c := by
      rintro rfl
      exact hti ⟨by linarith, by linarith⟩
    have := hhφ t (Ioo_subset_Icc_self ht) htc
    exact ⟨this.1.congr_of_eventuallyEq hev, by rw [hev.mfderiv_eq]; exact this.2⟩

/-- A homeomorphism of one-dimensional manifolds that is regular near an interior point `x`, except
perhaps at `x`, becomes regular there after a change of parameter in a chart around `x` that moves
only the points of a closed set `C`. -/
theorem exists_correction [T2Space M] (h : M ≃ₜ M') {x : M} (hx : (𝓡∂ 1).IsInteriorPoint x)
    {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    (hh : ∀ y ∈ U, y ≠ x → ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ h y ∧
      Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) h y)) :
    ∃ (ψ : PartialDiffeomorph (𝓡∂ 1) 𝓘(ℝ, ℝ) M ℝ ∞) (J : Equiv.Perm ℝ) (C : Set M),
      (ψ.source ⊆ U ∧ (∀ y ∈ ψ.source, (𝓡∂ 1).IsInteriorPoint y) ∧ IsPreconnected ψ.source) ∧
      (x ∈ C ∧ IsClosed C ∧ C ⊆ ψ.source ∧ ∃ y ∈ ψ.source, y ∉ C) ∧
      (∀ p, J p ∈ ψ.target ↔ p ∈ ψ.target) ∧ (∀ y ∈ ψ.source, y ∉ C → J (ψ y) = ψ y) ∧
      ∀ p ∈ ψ.target, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (fun p => h (ψ.symm (J p))) p ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) (fun p => h (ψ.symm (J p))) p) := by
  obtain ⟨φ, hxφ, hφi⟩ := exists_lineChart hx
  obtain ⟨χ₀, hχ₀, -⟩ := exists_lineChart
    ((Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ 1) (𝓡∂ 1) h.isOpenEmbedding x).2 hx)
  have hV : IsOpen (φ.target ∩ φ.symm ⁻¹' (U ∩ h ⁻¹' χ₀.source)) :=
    φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage φ.open_target
      (hU.inter (χ₀.open_source.preimage h.continuous))
  have hsx : φ.symm (φ x) = x := φ.left_inv hxφ
  have hc : φ x ∈ φ.target ∩ φ.symm ⁻¹' (U ∩ h ⁻¹' χ₀.source) := by
    refine ⟨φ.map_source hxφ, ?_⟩
    rw [mem_preimage, hsx]
    exact ⟨hxU, hχ₀⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hc
  obtain ⟨c, hcx⟩ : ∃ c, c = φ x := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / 2 := ⟨_, rfl⟩
  rw [← hcx] at hsx hball
  have hI : Icc (c - δ) (c + δ) ⊆ φ.target ∩ φ.symm ⁻¹' (U ∩ h ⁻¹' χ₀.source) := fun t ht =>
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
  -- a chart in which the homeomorphism is increasing
  obtain ⟨χ, hχ, hm⟩ : ∃ χ : PartialDiffeomorph (𝓡∂ 1) 𝓘(ℝ, ℝ) M' ℝ ∞,
      (∀ t ∈ Icc (c - δ) (c + δ), h (φ.symm t) ∈ χ.source) ∧
        StrictMonoOn (fun t => χ (h (φ.symm t))) (Icc (c - δ) (c + δ)) := by
    have h1 : ContinuousOn (fun t => χ₀ (h (φ.symm t))) (Icc (c - δ) (c + δ)) :=
      χ₀.contMDiffOn.continuousOn.comp (h.continuous.comp_continuousOn
        (φ.symm.contMDiffOn.continuousOn.mono fun t ht => (hI ht).1)) fun t ht => (hI ht).2.2
    have h2 : InjOn (fun t => χ₀ (h (φ.symm t))) (Icc (c - δ) (c + δ)) := fun s hs t ht hst =>
      φ.symm.injOn (hI hs).1 (hI ht).1 (h.injective (χ₀.injOn (hI hs).2.2 (hI ht).2.2 hst))
    rcases h1.strictMonoOn_of_injOn_Icc' (by linarith) h2 with h3 | h3
    · exact ⟨χ₀, fun t ht => (hI ht).2.2, h3⟩
    · exact ⟨χ₀.trans (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.toPartialDiffeomorph,
        fun t ht => ⟨(hI ht).2.2, mem_univ _⟩, fun s hs t ht hst => neg_lt_neg (h3 hs ht hst)⟩
  obtain ⟨J, hJ, hreg⟩ := exists_correction_of_strictMonoOn h φ χ (by linarith)
    (fun t ht => (hI ht).1) hχ hm fun t ht htc => hh _ (hI ht).2.1 fun hx' => htc (by
      rw [hcx, ← hx']
      exact (φ.right_inv (hI ht).1).symm)
  have hsub : Icc (c - δ / 2) (c + δ / 2) ⊆ Ioo (c - δ) (c + δ) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJI : ∀ p ∈ Icc (c - δ / 2) (c + δ / 2), J p ∈ Icc (c - δ / 2) (c + δ / 2) := by
    intro p hp
    by_contra hn
    rw [J.injective (hJ _ hn)] at hn
    exact hn hp
  let ρ : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
    { toPartialEquiv := PartialEquiv.ofSet (Ioo (c - δ) (c + δ))
      open_source := isOpen_Ioo
      open_target := isOpen_Ioo
      contMDiffOn_toFun := contMDiffOn_id
      contMDiffOn_invFun := contMDiffOn_id }
  have htgt : ∀ p, p ∈ (φ.trans ρ).target ↔ p ∈ Ioo (c - δ) (c + δ) := fun p =>
    ⟨fun hp => hp.1, fun hp => ⟨hp, (hI (Ioo_subset_Icc_self hp)).1⟩⟩
  have hsrc : ∀ p ∈ Ioo (c - δ) (c + δ), φ.symm p ∈ (φ.trans ρ).source := fun p hp =>
    (φ.trans ρ).map_target ((htgt p).2 hp)
  refine ⟨φ.trans ρ, J, φ.symm '' Icc (c - δ / 2) (c + δ / 2), ⟨fun y hy => ?_,
    fun y hy => hφi y hy.1, ?_⟩, ⟨⟨c, ⟨by linarith, by linarith⟩, hsx⟩, ?_, ?_, ?_⟩, fun p => ?_,
    fun y hy hyC => hJ _ fun hy' => hyC ⟨φ y, hy', φ.left_inv hy.1⟩,
    fun p hp => hreg p ((htgt p).1 hp)⟩
  · have h1 : φ.symm (φ y) = y := φ.left_inv hy.1
    rw [← h1]
    exact (hI (Ioo_subset_Icc_self hy.2)).2.1
  · have h1 : (φ.trans ρ).source = φ.symm '' Ioo (c - δ) (c + δ) :=
      Subset.antisymm (fun y hy => ⟨φ y, hy.2, φ.left_inv hy.1⟩) (image_subset_iff.2 hsrc)
    rw [h1]
    exact isPreconnected_Ioo.image _ (φ.symm.contMDiffOn.continuousOn.mono fun t ht =>
      (hI (Ioo_subset_Icc_self ht)).1)
  · exact (isCompact_Icc.image_of_continuousOn (φ.symm.contMDiffOn.continuousOn.mono fun t ht =>
      (hI (Ioo_subset_Icc_self (hsub ht))).1)).isClosed
  · exact image_subset_iff.2 fun t ht => hsrc t (hsub ht)
  · have h1 : c + 3 * δ / 4 ∈ Ioo (c - δ) (c + δ) := ⟨by linarith, by linarith⟩
    refine ⟨_, hsrc _ h1, ?_⟩
    rintro ⟨t, ht, hte⟩
    have h2 : t = c + 3 * δ / 4 := φ.symm.injOn (hI (Ioo_subset_Icc_self (hsub ht))).1
      (hI (Ioo_subset_Icc_self h1)).1 hte
    linarith [ht.2]
  · rw [htgt, htgt]
    by_cases hp : p ∈ Icc (c - δ / 2) (c + δ / 2)
    · exact ⟨fun _ => hsub hp, fun _ => hsub (hJI p hp)⟩
    · rw [hJ p hp]

/-- **A homeomorphism of oriented compact one-dimensional manifolds can be smoothed.**  If it is
smooth and preserves the orientations outside a finite set of interior points, there is an
orientation preserving diffeomorphism with the same values on the boundary. -/
theorem exists_diffeomorph_of_finite [T2Space M] (o : Manifold.Orientation (𝓡∂ 1) M)
    (o' : Manifold.Orientation (𝓡∂ 1) M') (h : M ≃ₜ M') {T : Set M} (hT : T.Finite)
    (hTi : ∀ x ∈ T, (𝓡∂ 1).IsInteriorPoint x)
    (hh : ∀ x ∉ T, ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ h x ∧ o.PreservesAt o' h x) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ M', o.Preserves o' Φ ∧
      ∀ x, (𝓡∂ 1).IsBoundaryPoint x → Φ x = h x := by
  have hreg : ∀ x ∉ T, ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ h x ∧
      Bijective (mfderiv (𝓡∂ 1) (𝓡∂ 1) h x) := fun x hx => by
    obtain ⟨h1, A, hA, -⟩ := hh x hx
    exact ⟨h1, (funext hA : ⇑A = _) ▸ A.bijective⟩
  obtain ⟨U, hU, hUT⟩ := hT.t2_separation
  have hUt : ∀ t ∈ T, ∀ y ∈ U t, y ≠ t → y ∉ T := fun t ht y hy hyt hyT =>
    Set.disjoint_left.1 (hUT ht hyT hyt.symm) hy (hU y).1
  choose ψ J C hψ hC hJ hJC hin using fun t : T => exists_correction h (hTi t t.2) (hU t).2 (hU t).1
    fun y hy hyt => hreg y (hUt t t.2 y hy hyt)
  have := hT.to_subtype
  have hdisj : ∀ i j x, x ∈ (ψ i).source → x ∈ (ψ j).source → i = j := fun i j x hi hj => by
    by_contra hij
    exact Set.disjoint_left.1 (hUT i.2 j.2 fun h => hij (Subtype.ext h)) ((hψ i).1 hi)
      ((hψ j).1 hj)
  obtain ⟨Φ, -, hΦ⟩ := Manifold.exists_diffeomorph_patch h ψ hdisj J hJ C (fun i => (hC i).2.1)
    (fun i => (hC i).2.2.1) hJC hin
    (fun x hx => hreg x fun hxT => hx ⟨x, hxT⟩ ((hC ⟨x, hxT⟩).2.2.1 (hC ⟨x, hxT⟩).1))
    fun x hx i hi => (((𝓡∂ 1).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx) ((hψ i).2.1 x hi)
  have hoff : ∀ x, (∀ i, x ∉ C i) → o.PreservesAt o' Φ x := fun x hx =>
    (hh x fun hxT => hx ⟨x, hxT⟩ (hC ⟨x, hxT⟩).1).2.congr_of_eventuallyEq
      ((hΦ x hx).mono fun _ h => h.symm)
  refine ⟨Φ, fun x => ?_, fun x hx => (hΦ x fun i hi => ?_).self_of_nhds⟩
  · by_cases hx : ∀ i, x ∉ C i
    · exact hoff x hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    -- the set of points where the orientation is preserved is open and closed
    have hA : IsClopen {y | o.PreservesAt o' Φ y} :=
      ⟨isClosed_of_closure_subset fun y hy =>
        Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
          (Φ.isLocalDiffeomorph y) hy,
      isOpen_iff_mem_nhds.2 fun y hy =>
        hy.eventually (Φ.contMDiff.contMDiffAt.of_le (by simp))⟩
    obtain ⟨y, hy, hyC⟩ := (hC i).2.2.2
    refine (hψ i).2.2.subset_isClopen hA ⟨y, hy, hoff y fun j hj => ?_⟩ ((hC i).2.2.1 hi)
    obtain rfl := hdisj i j y hy ((hC j).2.2.1 hj)
    exact hyC hj
  · exact ((𝓡∂ 1).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx
      ((hψ i).2.1 x ((hC i).2.2.1 hi))

end ComplementaryLemmas.LineBordism
