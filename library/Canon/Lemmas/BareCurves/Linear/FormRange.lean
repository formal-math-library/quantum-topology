/-
The range of realised Cauchy-Riemann operators and the forms with small support.
-/
import Canon.Lemmas.BareCurves.Linear.ChartForms
import Canon.Lemmas.BareCurves.Linear.Forms
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.RiemannSurface.ComponentInterior

/-!
# The range of Cauchy-Riemann operators

Let the Cauchy-Riemann operators on the functions on a compact surface with boundary be realised by
Fredholm operators that depend continuously on the term of order zero.  Then every form is the image
of a function up to a form with support in a given open set that meets all components: a functional
on forms that kills the range has a density, whose zeros spread.

## Main definitions

* `BareCurves.supportedForms`: the forms with support in a given set.

## Main results

* `BareCurves.exists_norm_formsOfChart_le`: a functional that is continuous on families of forms is
  bounded by the supremum on forms in a chart.
* `BareCurves.apply_eq_zero_of_eventually_union`: the zeros of a functional spread off finitely many
  points.
* `BareCurves.exists_dbar_add_eq_of_finite`: every form is the image of a function that vanishes at
  given points, up to a form with small support.
-/

open Manifold Set Metric SkeinCount FloerAnalysis.Orientation
open BorderedRiemannSurface
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {n : ℕ}

/-- The forms with support in a given set. -/
def supportedForms (n : ℕ) (O : Set S) : Submodule ℝ (antilinearForms S n) where
  carrier := {h | tsupport h.1 ⊆ O}
  add_mem' {g h} hg hh := (tsupport_add g.1 h.1).trans (union_subset hg hh)
  zero_mem' := by simp [tsupport]
  smul_mem' c h hh := (tsupport_smul_subset_right (fun _ => c) h.1).trans hh

/-- The forms of maps of the plane, in a chart. -/
def formsOfChart (q : S) :
    smoothTests (Fin n → ℂ) (chartRegion q) →ₗ[ℝ] antilinearForms S n where
  toFun g := ⟨formOfChart q g.1, formOfChart_mem g.2⟩
  map_add' f g := Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v => by
    have h : ofChart q (f.1 + g.1) p = ofChart q f.1 p + ofChart q g.1 p := by
      by_cases hp : p ∈ (extChartAt (𝓡∂ 2) q).source
      · simp only [ofChart_apply hp, Pi.add_apply]
      · simp only [ofChart_of_notMem hp, add_zero]
    exact (congrArg (starRingEnd ℂ (chartDeriv q p v) • ·) h).trans (smul_add _ _ _))
  map_smul' c f := Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v => by
    have h : ofChart q (c • f.1) p = c • ofChart q f.1 p := by
      by_cases hp : p ∈ (extChartAt (𝓡∂ 2) q).source
      · simp only [ofChart_apply hp, Pi.smul_apply]
      · simp only [ofChart_of_notMem hp, smul_zero]
    exact (congrArg (starRingEnd ℂ (chartDeriv q p v) • ·) h).trans (smul_comm _ _ _))

private theorem exists_bound {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (N : V →ₗ[ℝ] E) (hN : Continuous N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖N x‖ ≤ K * ‖x‖ :=
  ⟨‖(⟨N, hN⟩ : V →L[ℝ] E)‖, norm_nonneg _, (⟨N, hN⟩ : V →L[ℝ] E).le_opNorm⟩

/-- The smooth maps of the plane with support in `C`, with the supremum norm. -/
private def boundedTests (n : ℕ) (C : Set ℂ) : Submodule ℝ (ℂ →ᵇ (Fin n → ℂ)) where
  carrier := {g | ContDiff ℝ ∞ g ∧ tsupport g ⊆ C}
  add_mem' hf hg := ⟨hf.1.add hg.1, (tsupport_add _ _).trans (union_subset hf.2 hg.2)⟩
  zero_mem' := ⟨contDiff_const, by simp [tsupport]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c,
    (tsupport_smul_subset_right (fun _ => c) _).trans hf.2⟩

/-- A linear map on forms that carries continuous families of forms to continuous families is
bounded by the supremum on forms in a chart. -/
theorem exists_norm_formsOfChart_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : antilinearForms S n →ₗ[ℝ] E}
    (hT : ∀ {Θ : Type} [TopologicalSpace Θ] (f : Θ → antilinearForms S n),
      (Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => (f q.1).1 q.2.1 q.2.2) →
        Continuous fun τ => T (f τ)) {q : S} {C : Set ℂ} (hC : IsCompact C)
    (hCq : C ⊆ chartRegion q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ g : smoothTests (Fin n → ℂ) (chartRegion q), tsupport g.1 ⊆ C →
      ∀ M, (∀ z, ‖g.1 z‖ ≤ M) → ‖T (formsOfChart q g)‖ ≤ K * M := by
  let V : Submodule ℝ (ℂ →ᵇ (Fin n → ℂ)) := boundedTests n C
  have hV : ∀ g : V, (⇑g.1 : ℂ → Fin n → ℂ) ∈ smoothTests (Fin n → ℂ) (chartRegion q) := fun g =>
    ⟨g.2.1, hC.of_isClosed_subset (isClosed_tsupport _) g.2.2, g.2.2.trans hCq⟩
  let N : V →ₗ[ℝ] E :=
    { toFun := fun g => T (formsOfChart q ⟨g.1, hV g⟩)
      map_add' := fun f g => by
        rw [← map_add, ← map_add]
        rfl
      map_smul' := fun c f => by
        rw [← map_smul, ← map_smul]
        rfl }
  have hN : Continuous N := by
    refine hT (fun g : V => formsOfChart q ⟨g.1, hV g⟩) ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨g, v⟩
    have hπ : ContinuousAt (fun x : V × TangentBundle (𝓡∂ 2) S => x.2.1) (g, v) :=
      (contMDiff_tangentProj.continuous.comp continuous_snd).continuousAt
    by_cases hv : v.1 ∈ (extChartAt (𝓡∂ 2) q).source
    · have h1 := (contMDiffAt_chartDeriv hv).continuousAt.comp (f := Prod.snd (α := V))
        (x := (g, v)) continuous_snd.continuousAt
      have h2 : ContinuousAt (fun x : V × TangentBundle (𝓡∂ 2) S => x.1.1 (chartCoord q x.2.1))
          (g, v) :=
        (continuous_eval (F := ℂ →ᵇ (Fin n → ℂ))).continuousAt.comp
          ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
            ((contMDiffAt_chartCoord hv).continuousAt.comp (x := (g, v))
              (f := fun x : V × TangentBundle (𝓡∂ 2) S => x.2.1) hπ))
      refine ((Complex.continuous_conj.continuousAt.comp h1).smul h2).congr ?_
      filter_upwards [hπ.preimage_mem_nhds ((isOpen_extChartAt_source q).mem_nhds hv)] with x hx
      exact congrArg (starRingEnd ℂ (chartDeriv q x.2.1 x.2.2) • ·)
        (ofChart_apply (F := Fin n → ℂ) hx _).symm
    · refine (continuousAt_const (y := (0 : Fin n → ℂ))).congr ?_
      filter_upwards [hπ.preimage_mem_nhds ((isCompact_chartCoord_preimage q hC
        hCq).isClosed.isOpen_compl.mem_nhds fun h => hv h.1)] with x hx
      have h0 : ofChart q x.1.1 x.2.1 = 0 := by
        by_contra h
        have h' := support_ofChart_subset q _ h
        exact hx ⟨h'.1, x.1.2.2 h'.2⟩
      exact (smul_zero _).symm.trans
        (congrArg (starRingEnd ℂ (chartDeriv q x.2.1 x.2.2) • ·) h0.symm)
  obtain ⟨K, hK, hb⟩ := exists_bound (V := V) N hN
  refine ⟨K, hK, fun g hg M hM => ?_⟩
  let g' : V := ⟨BoundedContinuousFunction.ofNormedAddCommGroup g.1 g.2.1.continuous M hM,
    g.2.1, hg⟩
  refine (hb g').trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans (hM 0))).2 hM

/-- The inclusion of the forms in a realisation that depends continuously on the terms of order zero
carries continuous families of forms to continuous families. -/
theorem continuous_tgt {Q : Set ((S → Fin n → ℂ) → ℝ)} {W E : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Realisation (realFunctions S n) (antilinearForms S n) Q W E)
    {L : potentials S n → W →L[ℝ] E}
    (hL : ∀ A, R.Realises (fun w p => dbar w p + A.1 p (w p)) (L A))
    (hc : ∀ {Θ : Type} [TopologicalSpace Θ] (A : Θ → potentials S n),
      (∀ z, Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => (A q.1).1 q.2.1 z q.2.2) →
        Continuous fun τ => L (A τ)) (j : Fin n) {Θ : Type} [TopologicalSpace Θ]
    (f : Θ → antilinearForms S n)
    (hf : Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => (f q.1).1 q.2.1 q.2.2) :
    Continuous fun τ => R.tgt (f τ) := by
  let A : Θ → potentials S n := fun τ =>
    ⟨fun p => (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ)
      j)).smulRight ((f τ).1 p), fun z => (antilinearForms S n).smul_mem (z j).re (f τ).2⟩
  have hA := hc A fun z => hf.const_smul (z j).re
  let w : realFunctions S n := ⟨fun _ => Pi.single j 1, contMDiff_const, fun p _ k => by
    rcases eq_or_ne k j with rfl | h <;> simp [*]⟩
  refine (hA.clm_apply continuous_const (g := fun _ => R.emb w)).congr fun τ => ?_
  rw [(hL (A τ)).comm]
  congr 1
  refine Subtype.ext (funext fun p => ?_)
  have h0 : dbar w.1 p = 0 := dbar_eq_zero_of_eventuallyEq (.of_forall fun _ => rfl)
  change dbar w.1 p + ((Pi.single j 1 : Fin n → ℂ) j).re • (f τ).1 p = (f τ).1 p
  rw [h0, Pi.single_eq_same, Complex.one_re, one_smul, zero_add]

section Spread

variable [CompactSpace S] {A : potentials S n} {T : antilinearForms S n →ₗ[ℝ] ℝ} {P : Set S}

/-- The points near which a functional on forms vanishes. -/
private def zeroSet (T : antilinearForms S n →ₗ[ℝ] ℝ) : Set S :=
  {p | ∃ N ∈ 𝓝 p, ∀ f : antilinearForms S n, tsupport f.1 ⊆ N → T f = 0}

omit [CompactSpace S] in
private theorem isOpen_zeroSet : IsOpen (zeroSet T) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨N, hN, hNT⟩ => ?_
  filter_upwards [eventually_mem_nhds_iff.2 hN] with r hr
  exact ⟨N, hr, hNT⟩

/-- A functional kills the forms with support in its zero set. -/
private theorem apply_eq_zero {f : antilinearForms S n} (h : tsupport f.1 ⊆ zeroSet T) :
    T f = 0 := by
  have h' : ∀ p ∈ tsupport f.1, ∃ N ∈ 𝓝 p, ∀ f : antilinearForms S n, tsupport f.1 ⊆ N → T f = 0 :=
    h
  choose! N hN hNT using h'
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) (isClosed_tsupport f.1)
    (fun p : tsupport f.1 => interior (N p)) (fun _ => isOpen_interior) fun p hp =>
      mem_iUnion.2 ⟨⟨p, hp⟩, mem_interior_iff_mem_nhds.2 (hN p hp)⟩
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  let F : tsupport f.1 → antilinearForms S n := fun i => ⟨_, smul_mem_forms (ρ i).contMDiff f.2⟩
  have hsum : f = ∑ i ∈ hfin.toFinset, F i := by
    refine Subtype.ext (funext fun p => ?_)
    have h1 : (∑ i ∈ hfin.toFinset, F i).1 p = ∑ i ∈ hfin.toFinset, ρ i p • f.1 p := by
      rw [Submodule.coe_sum, Finset.sum_apply]
    rw [h1, ← Finset.sum_smul]
    by_cases hp : p ∈ tsupport f.1
    · rw [← finsum_eq_sum_of_support_subset (fun i => ρ i p) fun i hi =>
        hfin.mem_toFinset.2 ⟨p, hi⟩, ρ.sum_eq_one hp, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hp, smul_zero]
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun i _ => hNT i i.2 (F i) ?_
  exact ((tsupport_smul_subset_left (ρ i) f.1).trans (hρ i)).trans interior_subset

omit [CompactSpace S] in
/-- A nonempty open set is not contained in a finite set. -/
theorem nonempty_sdiff_of_finite {U : Set S} (hU : IsOpen U) (hne : U.Nonempty) (hP : P.Finite) :
    (U \ P).Nonempty := by
  obtain ⟨r, hr⟩ := hne
  obtain ⟨s, hs, hsi⟩ := mem_closure_iff.1 ((𝓡∂ 2).dense_interior (M := S) r) _ hU hr
  have hz : chartCoord s s ∈ insideTarget (chartAt (EuclideanHalfSpace 2) s) :=
    toComplex_mem_insideTarget (chart_mem_atlas _ s) (mem_chart_source _ s) hsi
  have h1 : insideTarget (chartAt (EuclideanHalfSpace 2) s) ∩ chartPoint s ⁻¹' U ∈
      𝓝 (chartCoord s s) := Filter.inter_mem ((isOpen_insideTarget _).mem_nhds hz)
    ((contMDiffAt_chartPoint hz).continuousAt.preimage_mem_nhds (by
      rw [chartPoint_chartCoord (mem_extChartAt_source s)]
      exact hU.mem_nhds hs))
  rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty]
  intro h
  refine (infinite_of_mem_nhds _ h1) (.of_finite_image (f := chartPoint s)
    (hP.subset (image_subset_iff.2 fun z hz => h hz.2)) fun z hz w hw hzw => ?_)
  rw [← chartCoord_chartPoint hz.1, hzw, chartCoord_chartPoint hw.1]

omit [CompactSpace S] in
/-- Points with a coordinate inside the image of the chart are interior points. -/
private theorem mem_interior {p r : S} (hr : r ∈ (extChartAt (𝓡∂ 2) p).source)
    (h : chartCoord p r ∈ insideTarget (chartAt (EuclideanHalfSpace 2) p)) :
    r ∈ (𝓡∂ 2).interior S := by
  rw [extChartAt_source] at hr
  exact (isInteriorPoint_iff (chart_mem_atlas _ p) hr).2 h.1

omit [CompactSpace S] in
/-- Functions with support inside a chart satisfy the boundary condition. -/
private theorem ofChart_mem_realFunctions {p : S} {ξ : ℂ → Fin n → ℂ}
    (hξ : ξ ∈ smoothTests (Fin n → ℂ) (insideTarget (chartAt (EuclideanHalfSpace 2) p))) :
    ofChart p ξ ∈ realFunctions S n := by
  refine ⟨contMDiff_ofChart ⟨hξ.1, hξ.2.1, hξ.2.2.trans fun z hz => hz.2⟩, fun r hr k => ?_⟩
  have h : ofChart p ξ r = 0 := by_contra fun h => by
    have h1 := support_ofChart_subset p ξ h
    exact (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨mem_interior h1.1 (hξ.2.2 h1.2), hr⟩
  exact congrArg (fun z : Fin n → ℂ => (z k).im) h

omit [CompactSpace S] in
/-- A function with support in a disc that vanishes at its centre, where the operator has a given
value. -/
private theorem exists_dbar_apply_eq {p : S} {r : ℝ} (hr0 : 0 < r)
    (hr : closedBall (chartCoord p p) r ⊆ insideTarget (chartAt (EuclideanHalfSpace 2) p))
    (f : antilinearForms S n) : ∃ w : realFunctions S n,
      tsupport w.1 ⊆ (extChartAt (𝓡∂ 2) p).source ∩ chartCoord p ⁻¹' ball (chartCoord p p) r ∧
        w.1 p = 0 ∧ dbar w.1 p = f.1 p := by
  have hps := mem_extChartAt_source (I := 𝓡∂ 2) p
  set z₀ := chartCoord p p
  let e := f.1 p (unitVector p p)
  let χ : ContDiffBump z₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let L : ℂ →L[ℝ] Fin n → ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).smulRight ((1 / 2 : ℂ) • e)
  let ξ (z : ℂ) : Fin n → ℂ := χ z • L (z - z₀)
  have hξs : ContDiff ℝ ∞ ξ :=
    χ.contDiff.smul (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hξχ : tsupport ξ ⊆ tsupport χ := tsupport_smul_subset_left χ fun z => L (z - z₀)
  have hξ : ξ ∈ smoothTests (Fin n → ℂ) (ball z₀ r) := by
    refine ⟨hξs, χ.hasCompactSupport.smul_right (f' := fun z => L (z - z₀)), hξχ.trans ?_⟩
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (half_lt_self hr0)
  have hξ' : ξ ∈ smoothTests (Fin n → ℂ) (insideTarget (chartAt (EuclideanHalfSpace 2) p)) :=
    ⟨hξ.1, hξ.2.1, (hξ.2.2.trans ball_subset_closedBall).trans hr⟩
  have hξr : ξ ∈ smoothTests (Fin n → ℂ) (chartRegion p) :=
    ⟨hξ.1, hξ.2.1, hξ'.2.2.trans fun z hz => hz.2⟩
  refine ⟨⟨ofChart p ξ, ofChart_mem_realFunctions hξ'⟩, fun q hq => ?_, ?_, ?_⟩
  · have h := tsupport_ofChart_subset p hξ.2.1 hξr.2.2 hq
    exact ⟨h.1, hξ.2.2 h.2⟩
  · change ofChart p ξ p = 0
    rw [ofChart_apply hps]
    change χ z₀ • L (z₀ - z₀) = 0
    rw [sub_self, map_zero, smul_zero]
  · have h1 : fderiv ℝ ξ z₀ = L := by
      have h2 : ξ =ᶠ[𝓝 z₀] fun z => L (z - z₀) := by
        filter_upwards [χ.eventuallyEq_one] with z hz
        rw [← one_smul ℝ (L (z - z₀))]
        exact congrArg (· • L (z - z₀)) hz
      rw [h2.fderiv_eq]
      exact (L.hasFDerivAt.comp z₀ ((hasFDerivAt_id z₀).sub_const z₀)).fderiv
    refine ContinuousLinearMap.ext fun v => ?_
    change dbar (ofChart p ξ) p v = f.1 p v
    rw [dbar_ofChart hξr, formOfChart_apply, ofChart_apply hps, apply_eq_smul hps f.2]
    refine congrArg (starRingEnd ℂ (chartDeriv p p v) • ·) ?_
    change fderiv ℝ ξ z₀ 1 + Complex.I • fderiv ℝ ξ z₀ Complex.I = e
    rw [h1]
    change starRingEnd ℂ 1 • (1 / 2 : ℂ) • e +
      Complex.I • starRingEnd ℂ Complex.I • (1 / 2 : ℂ) • e = e
    rw [map_one, Complex.conj_I, one_smul, smul_smul Complex.I, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul, ← add_smul, add_halves, one_smul]

section Off

variable (hb : ∀ (q : S) {C : Set ℂ}, IsCompact C → C ⊆ chartRegion q →
    (∀ z ∈ C, chartPoint q z ∉ P) → ∃ K : ℝ, 0 ≤ K ∧
      ∀ g : smoothTests (Fin n → ℂ) (chartRegion q), tsupport g.1 ⊆ C →
        ∀ M, (∀ z, ‖g.1 z‖ ≤ M) → |T (formsOfChart q g)| ≤ K * M)
  (hP : P.Finite)
  (hA : ∀ w : realFunctions S n, (∀ᶠ p in 𝓝ˢ P, w.1 p = 0) → T (dbarForm w + termForm A w) = 0)
include hb hP hA

/-- The zeros of a functional on forms that is bounded by the supremum off `P` and kills the images
of the functions that vanish near `P` spread in the interior off `P`. -/
private theorem mem_zeroSet_of_notMem {p : S} (hp : p ∈ (𝓡∂ 2).interior S) (hpP : p ∉ P)
    (hc : p ∈ closure (zeroSet T)) : p ∈ zeroSet T := by
  have hps := mem_extChartAt_source (I := 𝓡∂ 2) p
  have hps' := mem_chart_source (EuclideanHalfSpace 2) p
  set I := BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) p) with hI
  have hIo : IsOpen I := BorderedRiemannSurface.isOpen_insideTarget _
  have hIr : I ⊆ chartRegion p := fun z hz => hz.2
  have hz₀ : chartCoord p p ∈ I :=
    BorderedRiemannSurface.toComplex_mem_insideTarget (chart_mem_atlas _ p) hps' hp
  have hcP : ∀ᶠ z in 𝓝 (chartCoord p p), chartPoint p z ∉ P :=
    (contMDiffAt_chartPoint hz₀).continuousAt.tendsto.eventually_mem (by
      rw [chartPoint_chartCoord hps]
      exact hP.isClosed.isOpen_compl.mem_nhds hpP)
  obtain ⟨r₀, hr₀, hball'⟩ := nhds_basis_closedBall.eventually_iff.1
    (Filter.Eventually.and (hIo.mem_nhds hz₀) hcP)
  have hball : closedBall (chartCoord p p) r₀ ⊆ I := fun z hz => (hball' hz).1
  obtain ⟨K, hK, hKb⟩ := hb p (isCompact_closedBall (chartCoord p p) r₀) (hball.trans hIr)
    fun z hz => (hball' hz).2
  set O := ball (chartCoord p p) r₀ with hO
  have hOI : O ⊆ I := ball_subset_closedBall.trans hball
  have hmem : ∀ g : smoothTests (Fin n → ℂ) O, g.1 ∈ smoothTests (Fin n → ℂ) (chartRegion p) :=
    fun g => ⟨g.2.1, g.2.2.1, g.2.2.2.trans (hOI.trans hIr)⟩
  let l : smoothTests (Fin n → ℂ) O →ₗ[ℝ] ℝ :=
    (T ∘ₗ formsOfChart p) ∘ₗ
      { toFun := fun g => ⟨g.1, hmem g⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let B : ℂ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := fun z =>
    (A.1 (chartPoint p z)).flip (unitVector p (chartPoint p z))
  have hB : ContDiffOn ℝ ∞ B O := contDiffOn_clm_apply.2 fun c =>
    (contDiffOn_coefficient p (A.2 c)).mono hOI
  obtain ⟨W, hW, hWa⟩ := exists_nhds_vanishing_of_le_sup (l := l) isOpen_ball hB hK
    (fun f M hM => hKb ⟨f.1, hmem f⟩ (f.2.2.2.trans ball_subset_closedBall) M hM)
    (fun ξ f hf => by
      have h0 {r : S} (h : r ∈ (extChartAt (𝓡∂ 2) p).source ∩ chartCoord p ⁻¹' tsupport ξ.1) :
          r ∈ (𝓡∂ 2).interior S ∧ r ∉ P := by
        have h2 := hball' (ball_subset_closedBall (ξ.2.2.2 h.2))
        rw [chartPoint_chartCoord h.1] at h2
        exact ⟨mem_interior h.1 h2.1, h2.2⟩
      have h1 := isCompact_chartCoord_preimage p ξ.2.2.1 ((ξ.2.2.2.trans hOI).trans hIr)
      refine Eq.trans (congrArg T (Subtype.ext (funext fun r => ?_))) (hA ⟨ofChart p ξ.1,
        contMDiff_ofChart (hmem ξ), fun r hr k => ?_⟩ (Filter.mem_of_superset
          (h1.isClosed.isOpen_compl.mem_nhdsSet.2 fun r hr h => (h0 h).2 hr) fun r hr =>
            by_contra fun h => hr (support_ofChart_subset p ξ.1 h)))
      · refine ContinuousLinearMap.ext fun v => ?_
        change starRingEnd ℂ (chartDeriv p r v) • ofChart p f.1 r =
          dbar (ofChart p ξ.1) r v + A.1 r (ofChart p ξ.1 r) v
        rw [dbar_ofChart (hmem ξ), formOfChart_apply]
        by_cases hr : r ∈ (extChartAt (𝓡∂ 2) p).source
        · rw [ofChart_apply hr, ofChart_apply hr, ofChart_apply hr, hf,
            apply_eq_smul hr (A.2 (ξ.1 (chartCoord p r))), ← smul_add]
          simp only [B, chartPoint_chartCoord hr]
          rfl
        · simp only [ofChart_of_notMem hr, smul_zero, map_zero]
          exact (zero_add (0 : Fin n → ℂ)).symm
      · have h : ofChart p ξ.1 r = 0 := by_contra fun h =>
          (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨(h0 (support_ofChart_subset p ξ.1 h)).1, hr⟩
        exact congrArg (fun z : Fin n → ℂ => (z k).im) h) (mem_ball_self hr₀)
  have hc' := (contMDiffAt_chartCoord hps).continuousAt
  have hso := isOpen_extChartAt_source (I := 𝓡∂ 2) p
  obtain ⟨r, ⟨hrs, hrW, hrO⟩, N, hN, hNT⟩ := mem_closure_iff_nhds.1 hc _ (Filter.inter_mem
    (hso.mem_nhds hps) (hc'.preimage_mem_nhds (Filter.inter_mem hW (ball_mem_nhds _ hr₀))))
  have hcp := (contMDiffAt_chartPoint (hOI hrO)).continuousAt
  rw [← chartPoint_chartCoord hrs] at hN
  obtain ⟨δ, hδ, hδN⟩ := nhds_basis_closedBall.mem_iff.1 (hcp.preimage_mem_nhds hN)
  obtain ⟨δ', hδ', h0⟩ := hWa _ hrW ⟨δ, hδ, fun f hf => hNT _ fun s hs => by
    have h := tsupport_formOfChart_subset p f.2.2.1 (f.2.2.2.trans (hOI.trans hIr)) hs
    rw [← chartPoint_chartCoord h.1]
    exact hδN (hf h.2)⟩
  refine ⟨_, Filter.inter_mem (hso.mem_nhds hps) (hc'.preimage_mem_nhds (Filter.inter_mem
    (ball_mem_nhds _ hδ') (ball_mem_nhds _ hr₀))), fun f hf => ?_⟩
  obtain ⟨g, hg, hgf⟩ := exists_formOfChart_eq f.2 (isOpen_ball.inter isOpen_ball)
    (inter_subset_right.trans hOI) hf
  have := h0 ⟨g, hg.1, hg.2.1, hg.2.2.trans inter_subset_right⟩
    ((hg.2.2.trans inter_subset_left).trans ball_subset_closedBall)
  rwa [show f = formsOfChart p ⟨g, _⟩ from Subtype.ext hgf.symm]


variable {O : Set S} (hO : IsOpen O) (hne : ∀ p, (connectedComponent p ∩ O).Nonempty)
  (h0 : ∀ f : antilinearForms S n, tsupport f.1 ⊆ O → T f = 0)
include hO hne h0

/-- If such a functional also kills the forms with support in an open set that meets all components
then it vanishes near all interior points off `P`. -/
private theorem sdiff_subset_zeroSet : (𝓡∂ 2).interior S \ P ⊆ zeroSet T := fun p hp => by
  have hU := (isOpen_connectedComponent p).inter
    ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp))
  refine (Manifold.isPreconnected_diff_finite (I := 𝓡∂ 2)
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) hU
      (isPreconnected_connectedComponent_inter_interior p) (fun _ h => h.2)
        hP).subset_of_closure_inter_subset isOpen_zeroSet ?_ (fun r ⟨hr, hri, hrP⟩ =>
          mem_zeroSet_of_notMem hb hP hA hri.2 hrP hr) ⟨⟨mem_connectedComponent, hp.1⟩, hp.2⟩
  obtain ⟨r, hr, hrO⟩ := hne p
  obtain ⟨s, ⟨hs, hsO⟩, hsi⟩ := mem_closure_iff.1 ((𝓡∂ 2).dense_interior (M := S) r) _
    ((isOpen_connectedComponent p).inter hO) ⟨hr, hrO⟩
  obtain ⟨t, ht, htP⟩ := nonempty_sdiff_of_finite (hU.inter hO) ⟨s, ⟨hs, hsi⟩, hsO⟩ hP
  exact ⟨t, ⟨ht.1, htP⟩, O, hO.mem_nhds ht.2, h0⟩

/-- **The zeros spread** off finitely many points.  A functional on forms that is bounded by the
supremum off `P`, kills the images of the functions that vanish near `P` and the forms with support
in an open set that meets all components also kills the forms that vanish near the boundary and near
`P`. -/
theorem apply_eq_zero_of_eventually_union (f : antilinearForms S n)
    (hf : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S ∪ P), f.1 p = 0) : T f = 0 := by
  refine apply_eq_zero (subset_trans (fun p hp => ?_) (sdiff_subset_zeroSet hb hP hA hO hne h0))
  by_contra h
  have hp' : p ∈ (𝓡∂ 2).boundary S ∪ P := by
    rw [← ModelWithCorners.compl_interior]
    by_cases hpP : p ∈ P
    · exact Or.inr hpP
    · exact Or.inl fun hpi => h ⟨hpi, hpP⟩
  exact (notMem_tsupport_iff_eventuallyEq.2 ((eventually_nhdsSet_iff_forall.1 hf) p hp')) hp

end Off

variable (hb : ∀ (q : S) {C : Set ℂ}, IsCompact C → C ⊆ chartRegion q → ∃ K : ℝ, 0 ≤ K ∧
  ∀ g : smoothTests (Fin n → ℂ) (chartRegion q), tsupport g.1 ⊆ C →
    ∀ M, (∀ z, ‖g.1 z‖ ≤ M) → |T (formsOfChart q g)| ≤ K * M)
include hb

/-- A functional that is bounded by the supremum and vanishes near the points of a punctured disc
kills the forms in the disc that vanish at its centre. -/
private theorem apply_eq_zero_of_apply {p : S} {r : ℝ}
    (hr : closedBall (chartCoord p p) r ⊆ insideTarget (chartAt (EuclideanHalfSpace 2) p))
    (hT : chartPoint p '' (ball (chartCoord p p) r \ {chartCoord p p}) ⊆ zeroSet T)
    (f : antilinearForms S n)
    (hf : tsupport f.1 ⊆ (extChartAt (𝓡∂ 2) p).source ∩ chartCoord p ⁻¹' ball (chartCoord p p) r)
    (hfp : f.1 p = 0) : T f = 0 := by
  have hps := mem_extChartAt_source (I := 𝓡∂ 2) p
  set z₀ := chartCoord p p
  obtain ⟨K, hK, hKb⟩ := hb p (isCompact_closedBall z₀ r) fun z hz => (hr hz).2
  have hsub : smoothTests (Fin n → ℂ) (ball z₀ r) ≤ smoothTests (Fin n → ℂ) (chartRegion p) :=
    fun g hg => ⟨hg.1, hg.2.1, hg.2.2.trans fun z hz => (hr (ball_subset_closedBall hz)).2⟩
  obtain ⟨g, hg, hgf⟩ := exists_formOfChart_eq f.2 isOpen_ball (ball_subset_closedBall.trans hr) hf
  have hg0 : g z₀ = 0 := by
    have h1 := formOfChart_apply p g p (unitVector p p)
    rw [hgf, hfp, chartDeriv_unitVector hps, map_one, one_smul, ofChart_apply hps] at h1
    exact h1.symm
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  have h1 : ∀ᶠ z in 𝓝 z₀, ‖g z‖ < ε / (K + 1) :=
    hg.1.continuous.norm.continuousAt.eventually_lt continuousAt_const (by
      rw [hg0, norm_zero]
      positivity)
  obtain ⟨δ, hδ, hgδ⟩ := Metric.eventually_nhds_iff_ball.1 h1
  let χ : ContDiffBump z₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let g₁ (z : ℂ) : Fin n → ℂ := χ z • g z
  have hχs : ContDiff ℝ ∞ g₁ := χ.contDiff.smul hg.1
  have hχg : tsupport g₁ ⊆ tsupport g := tsupport_smul_subset_right χ g
  have hχ : g₁ ∈ smoothTests (Fin n → ℂ) (ball z₀ r) :=
    ⟨hχs, hg.2.1.smul_left (f := χ), hχg.trans hg.2.2⟩
  have hχ' : g - g₁ ∈ smoothTests (Fin n → ℂ) (ball z₀ r) := sub_mem hg hχ
  have h2 : f = formsOfChart p ⟨g₁, hsub hχ⟩ + formsOfChart p ⟨g - g₁, hsub hχ'⟩ := by
    rw [← map_add]
    refine Subtype.ext (hgf.symm.trans (congrArg (formOfChart p) ?_))
    exact (add_sub_cancel g₁ g).symm
  have hz₀ : z₀ ∉ tsupport (g - g₁) := notMem_tsupport_iff_eventuallyEq.2 (by
    filter_upwards [χ.eventuallyEq_one] with z hz
    rw [Pi.sub_apply, show g₁ z = g z by rw [← one_smul ℝ (g z)]; exact congrArg (· • g z) hz,
      sub_self, Pi.zero_apply])
  have h3 : T (formsOfChart p ⟨g - g₁, hsub hχ'⟩) = 0 := apply_eq_zero fun q hq => by
    have h4 := tsupport_formOfChart_subset p hχ'.2.1 (hsub hχ').2.2 hq
    exact hT ⟨chartCoord p q, ⟨hχ'.2.2 h4.2, fun h5 => hz₀ (mem_singleton_iff.1 h5 ▸ h4.2)⟩,
      chartPoint_chartCoord h4.1⟩
  rw [h2, map_add, h3, add_zero, zero_add]
  refine (hKb ⟨g₁, hsub hχ⟩ (hχ.2.2.trans ball_subset_closedBall) (ε / (K + 1))
    fun z => ?_).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hz : z ∈ ball z₀ δ
    · exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hgδ z hz).le
    · rw [χ.zero_of_le_dist (not_lt.1 hz), zero_mul]
      positivity
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

variable (hP : P.Finite)
  (hA : ∀ w : realFunctions S n, (∀ p ∈ P, w.1 p = 0) → T (dbarForm w + termForm A w) = 0)
include hP hA

/-- If such a functional vanishes near all interior points off `P` then also near `P`. -/
private theorem mem_zeroSet (hT : (𝓡∂ 2).interior S \ P ⊆ zeroSet T) {p : S}
    (hp : p ∈ (𝓡∂ 2).interior S) : p ∈ zeroSet T := by
  have hps := mem_extChartAt_source (I := 𝓡∂ 2) p
  have hz₀ : chartCoord p p ∈ insideTarget (chartAt (EuclideanHalfSpace 2) p) :=
    toComplex_mem_insideTarget (chart_mem_atlas _ p) (mem_chart_source _ p) hp
  have hcP : ∀ᶠ z in 𝓝 (chartCoord p p), z ∈ insideTarget (chartAt (EuclideanHalfSpace 2) p) ∧
      chartPoint p z ∈ (P \ {p})ᶜ := by
    refine .and ((isOpen_insideTarget _).mem_nhds hz₀)
      ((contMDiffAt_chartPoint hz₀).continuousAt.tendsto.eventually_mem ?_)
    rw [chartPoint_chartCoord hps]
    exact (hP.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨r₀, hr₀, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hcP
  set z₀ := chartCoord p p
  have hN : (extChartAt (𝓡∂ 2) p).source ∩ chartCoord p ⁻¹' ball z₀ r₀ ∈ 𝓝 p :=
    Filter.inter_mem (extChartAt_source_mem_nhds p)
      ((contMDiffAt_chartCoord hps).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr₀))
  have hD : chartPoint p '' (ball z₀ r₀ \ {z₀}) ⊆ zeroSet T := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := hball (ball_subset_closedBall hz.1)
    have h2 := chartCoord_chartPoint h1.1
    refine hT ⟨(isInteriorPoint_iff (chart_mem_atlas _ p) ?_).2 (h2.symm ▸ h1.1 :).1,
      fun h => h1.2 ⟨h, fun h => hz.2 ?_⟩⟩
    · rw [← extChartAt_source (𝓡∂ 2)]
      exact (extChartAt (𝓡∂ 2) p).map_target (interior_subset (chartPoint_mem h1.1))
    · rw [mem_singleton_iff, ← h2, mem_singleton_iff.1 h]
  refine ⟨_, hN, fun f hf => ?_⟩
  obtain ⟨w, hws, hwp, hwf⟩ := exists_dbar_apply_eq hr₀ (fun z hz => (hball hz).1) f
  have hwP (q : S) (hq : q ∈ P) : w.1 q = 0 := by
    by_cases hqp : q = p
    · rw [hqp, hwp]
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h1 := (hball (ball_subset_closedBall (hws h).2)).2
    rw [chartPoint_chartCoord (hws h).1] at h1
    exact h1 ⟨hq, hqp⟩
  have hD' : tsupport (dbarForm w + termForm A w).1 ⊆ tsupport w.1 := by
    refine closure_minimal (fun q hq => by_contra fun h => hq ?_) (isClosed_tsupport _)
    have h1 : w.1 =ᶠ[𝓝 q] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
    change dbar w.1 q + A.1 q (w.1 q) = 0
    rw [dbar_eq_zero_of_eventuallyEq h1, h1.self_of_nhds, map_zero, add_zero]
  have h2 := apply_eq_zero_of_apply hb (fun z hz => (hball hz).1) hD
    (f - (dbarForm w + termForm A w)) ?_ ?_
  · exact (sub_eq_zero.1 ((map_sub T f _).symm.trans h2)).trans (hA w hwP)
  · exact (tsupport_sub f.1 (dbarForm w + termForm A w).1).trans
      (union_subset hf (hD'.trans hws))
  · change f.1 p - (dbar w.1 p + A.1 p (w.1 p)) = 0
    rw [hwf, hwp, map_zero, add_zero, sub_self]

/-- If such a functional also kills the forms with support in an open set that meets all components
then it kills the forms that vanish near the boundary. -/
private theorem apply_eq_zero_of_eventually {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty)
    (h0 : ∀ f : antilinearForms S n, tsupport f.1 ⊆ O → T f = 0) (f : antilinearForms S n)
    (hf : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f.1 p = 0) : T f = 0 := by
  have hint : (𝓡∂ 2).interior S ⊆ zeroSet T := fun p hp =>
    mem_zeroSet hb hP hA (sdiff_subset_zeroSet (fun q _ hC hCq _ => hb q hC hCq) hP
      (fun w hw => hA w fun p hp => (eventually_nhdsSet_iff_forall.1 hw p hp).self_of_nhds)
        hO hne h0) hp
  refine apply_eq_zero (subset_trans (fun p hp => ?_) hint)
  by_contra h
  have hp' : p ∈ (𝓡∂ 2).boundary S := by rwa [← ModelWithCorners.compl_interior]
  have h' := (eventually_nhdsSet_iff_forall.1 hf) p hp'
  exact (notMem_tsupport_iff_eventuallyEq.2 h') hp

end Spread

/-- A vector off a subspace that contains the range of a Fredholm operator is seen by a continuous
functional that kills the subspace. -/
private theorem exists_functional {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : W →L[ℝ] E} (hL : IsFredholm L) {V : Submodule ℝ E}
    (hV : L.range ≤ V) {y : E} (hy : y ∉ V) : ∃ φ : E →L[ℝ] ℝ, φ y ≠ 0 ∧ ∀ y ∈ V, φ y = 0 := by
  obtain ⟨φ, hφ, hφV⟩ := V.exists_dual_map_eq_bot_of_notMem hy inferInstance
  have hφV' : V ≤ LinearMap.ker φ := LinearMap.le_ker_iff_map.2 hφV
  have := hL.finite_coker
  have := hL.isClosed_range
  have hc : Continuous (L.range.liftQ φ (hV.trans hφV')) :=
    LinearMap.continuous_of_finiteDimensional _
  exact ⟨⟨φ, hc.comp continuous_quot_mk⟩, hφ, fun y hy => hφV' hy⟩

section Range

variable [CompactSpace S] {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (R : Realisation (realFunctions S n) (antilinearForms S n) (pointForms S (Fin n → ℂ)) W E)
  {L : potentials S n → W →L[ℝ] E}
  (hL : ∀ A, R.Realises (fun w p => dbar w p + A.1 p (w p)) (L A) ∧ IsFredholm (L A))
  (hc : ∀ {Θ : Type} [TopologicalSpace Θ] (A : Θ → potentials S n),
    (∀ z, Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => (A q.1).1 q.2.1 z q.2.2) →
      Continuous fun τ => L (A τ))
  (hd : ∀ f : antilinearForms S n, ∀ ε > 0, ∃ g : antilinearForms S n,
    (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), g.1 p = 0) ∧ ‖R.tgt g - R.tgt f‖ < ε)
  (A : potentials S n) {O : Set S} (hO : IsOpen O) (hne : ∀ p, (connectedComponent p ∩ O).Nonempty)

omit [CompactSpace S] [CompleteSpace W] [CompleteSpace E] in
include R in
/-- The values at given points are given by continuous forms. -/
private theorem exists_forms {P : Set S} (hP : P.Finite) : ∃ (m : ℕ) (ℓ : Fin m → W →L[ℝ] ℝ),
    ∀ w : realFunctions S n, (∀ j, ℓ j (R.emb w) = 0) ↔ ∀ p ∈ P, w.1 p = 0 := by
  have := hP.fintype
  let b := Module.finBasis ℝ (Fin n → ℂ)
  let σ := (Fintype.equivFin (P × Fin (Module.finrank ℝ (Fin n → ℂ)))).symm
  choose ℓ hℓ using fun j => R.exists_form _
    ⟨(σ j).1.1, LinearMap.toContinuousLinearMap (b.coord (σ j).2), rfl⟩
  refine ⟨_, ℓ, fun w => ⟨fun h p hp => b.forall_coord_eq_zero_iff.1 fun k => ?_, fun h j => ?_⟩⟩
  · have h1 := (hℓ (σ.symm (⟨p, hp⟩, k)) w).trans (h _)
    rwa [σ.apply_symm_apply] at h1
  · rw [← hℓ, h _ (σ j).1.2, map_zero]

include hL hc hd hO hne

/-- **Every form is the image of a function** that vanishes at given points, up to a form with
support in a given open set that meets all components, if the operators are realised by Fredholm
operators. -/
theorem exists_dbar_add_eq_of_finite {P : Set S} (hP : P.Finite)
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} (hf : f ∈ antilinearForms S n) :
    ∃ w ∈ realFunctions S n, (∀ p ∈ P, w p = 0) ∧ ∃ h ∈ antilinearForms S n, tsupport h ⊆ O ∧
      ∀ p, dbar w p + A.1 p (w p) + h p = f p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, zero_mem _, fun _ _ => rfl, 0, zero_mem _, by simp [tsupport], fun p =>
      ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩
  -- the operator together with the values at the given points
  obtain ⟨m, ℓ, hℓ⟩ := exists_forms R hP
  let B := bordered (L A) (Fin.elim0 : Fin 0 → E) ℓ 0
  have hB (x) : B x = (L A x.1, fun j => ℓ j x.1) := by simp [B, bordered_apply]
  let ι : E →L[ℝ] E × (Fin m → ℝ) := ContinuousLinearMap.inl ℝ E (Fin m → ℝ)
  have hV : ι (R.tgt ⟨f, hf⟩) ∈ B.range ⊔ (supportedForms n O).map (ι.toLinearMap ∘ₗ R.tgt) := by
    by_contra hV
    obtain ⟨φ, hφ, hφV⟩ := exists_functional (isFredholm_bordered (hL A).2 _ _ _) le_sup_left hV
    refine hφ (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨g, hg, hlt⟩ := hd ⟨f, hf⟩ (ε / (‖φ.comp ι‖ + 1)) (by positivity)
    let T : antilinearForms S n →ₗ[ℝ] ℝ := (φ.comp ι).toLinearMap ∘ₗ R.tgt
    have h0 : T g = 0 := by
      refine apply_eq_zero_of_eventually (A := A) (fun q C hC hCq =>
        exists_norm_formsOfChart_le (T := T) (fun g hg => (φ.comp ι).continuous.comp
          (continuous_tgt R (fun A => (hL A).1) hc ⟨0, hn⟩ g hg)) hC hCq) hP (fun w hw => ?_) hO hne
            (fun g hg => hφV _ (Submodule.mem_sup_right ⟨g, hg, rfl⟩)) g hg
      refine hφV _ (Submodule.mem_sup_left ⟨(R.emb w, 0), (hB _).trans (Prod.ext ?_ ?_)⟩)
      · exact (hL A).1.comm w
      · exact funext ((hℓ w).2 hw)
    have h := (φ.comp ι).le_opNorm (R.tgt g - R.tgt ⟨f, hf⟩)
    rw [map_sub, show (φ.comp ι) (R.tgt g) = 0 from h0, zero_sub, norm_neg] at h
    have h1 := mul_le_mul_of_nonneg_left hlt.le (by positivity : 0 ≤ ‖φ.comp ι‖ + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at h1
    have h2 : ‖φ (ι (R.tgt ⟨f, hf⟩))‖ ≤ ‖φ.comp ι‖ * ‖R.tgt g - R.tgt ⟨f, hf⟩‖ := h
    nlinarith [norm_nonneg (R.tgt g - R.tgt ⟨f, hf⟩)]
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨h, hh, rfl⟩, hxh⟩ := Submodule.mem_sup.1 hV
  have hx1 : L A x.1 + R.tgt h = R.tgt ⟨f, hf⟩ := by
    have h1 := congrArg Prod.fst hxh
    rwa [show B.toLinearMap x = _ from hB x] at h1
  have hx2 (j : Fin m) : ℓ j x.1 = 0 := by
    have h1 := congrFun (congrArg Prod.snd hxh) j
    rw [show B.toLinearMap x = _ from hB x] at h1
    exact (add_zero _).symm.trans h1
  have hx : L A x.1 = R.tgt (⟨f, hf⟩ - h) :=
    (eq_sub_of_add_eq hx1).trans (map_sub R.tgt _ _).symm
  obtain ⟨w, hw⟩ := (hL A).1.regular x.1 _ hx
  rw [← hw, (hL A).1.comm] at hx
  refine ⟨w, w.2, (hℓ w).1 fun j => hw ▸ hx2 j, h, h.2, hh, fun p => ?_⟩
  exact eq_sub_iff_add_eq.1 (congrFun (congrArg Subtype.val (R.tgt_injective hx)) p)

end Range

end BareCurves
