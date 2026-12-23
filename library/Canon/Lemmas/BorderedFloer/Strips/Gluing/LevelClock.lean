/-
The clock of a level.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.LowWindow
import Canon.Lemmas.BorderedFloer.Strips.Gluing.ModelMotion
import Canon.Lemmas.BorderedFloer.Strips.Gluing.WindowClock
import Canon.Lemmas.BorderedFloer.Strips.Transversality.InjectivePoints
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The clock of a level

In a model at a curve that is not constant near a puncture at `-∞` there is a window far down, on
one line, in which one sheet of the curve moves with the time and is told apart from the others by
its values.  There nothing is deformed and the centre stands still, so the coordinate of that
sheet along the centre reads the patched value of a family of sections linearly.  Its mean over
the window is a clock of the tautological map, which is affine in the sections of every nearby
curve, whatever the parameters, and ignores sections that live beyond some height at the ends.

## Main results

* `BorderedFloer.Strips.CurveModel.exists_window`: the window.
* `BorderedFloer.Strips.CurveModel.exists_levelClock`: **the clock of a level**.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval ComplexConjugate
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Strips.CurveModel

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The coordinate along a point, read in a chart, is smooth. -/
private theorem contDiffOn_flatDifference_symm {S : FlatSystem H}
    {ψ : OpenPartialHomeomorph H.Surface ℂ} (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target) {A : H.Surface} (hA : A ∈ ψ.source)
    {O : Set ℂ} (hO : O ⊆ ψ.target) (hOd : ∀ z ∈ O, (A, ψ.symm z) ∈ S.domain) :
    ContDiffOn ℝ ∞ (fun z => flatDifference S ψ A (ψ.symm z)) O :=
  contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.comp (g := fun w => flatDifference S ψ w.1 w.2)
    (f := fun z => (A, ψ.symm z)) (S.contMDiffOn_flatDifference hψ)
    (contMDiffOn_const.prodMk (hψ'.mono hO)) fun z hz => ⟨hOd z hz, hA, trivial⟩)

/-- A bump on an interval, with its derivative. -/
private theorem exists_bump {a b : ℝ} (hab : a < b) :
    ∃ χ χ' : ℝ → ℝ, Continuous χ ∧ Continuous χ' ∧ (∀ t, HasDerivAt χ (χ' t) t) ∧
      (∀ t, 0 ≤ χ t) ∧ (∃ t ∈ Ioo a b, 0 < χ t) ∧ ∀ t ∉ Ioo a b, χ t = 0 ∧ χ' t = 0 := by
  set m := (a + b) / 2
  set bT : ContDiffBump m := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  have hz : ∀ t ∉ Ioo a b, bT t = 0 := fun t ht => bT.zero_of_le_dist (by
    rw [Real.dist_eq]
    show (b - a) / 2 ≤ |t - (a + b) / 2|
    rcases not_and_or.1 ht with h1 | h1
    · rw [abs_of_nonpos (by linarith [not_lt.1 h1])]; linarith [not_lt.1 h1]
    · rw [abs_of_nonneg (by linarith [not_lt.1 h1])]; linarith [not_lt.1 h1])
  refine ⟨bT, deriv bT, bT.continuous, (bT.contDiff (n := 1)).continuous_deriv le_rfl,
    fun t => ((bT.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt, fun _ => bT.nonneg,
    ⟨m, ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩,
      bT.pos_of_mem_ball (mem_ball_self bT.rOut_pos)⟩, fun t ht => ⟨hz t ht, ?_⟩⟩
  refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t' => ?_)
  rw [hz t ht]
  exact bT.nonneg

/-- The mean over a window of a reading of tuples, computed off finitely many moments. -/
private theorem windowValue_sum_map {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : ℝ}
    (hab : a ≤ b) {χ : ℝ → ℝ} (hχ : ∀ t ∉ Ioo a b, χ t = 0) (φ : S → ℝ) (s₀ : I)
    {f : C(ℝ × I, SymmetricProductSpace S d)} {F : ℝ → ℝ} {N : Set ℝ} (hN : N.Finite)
    (hF : ∀ t ∈ Ioo a b \ N, ((SymmetricProductSpace.points (f (t, s₀))).map φ).sum = F t) :
    Orbits.windowValue (fun t T => ((SymmetricProductSpace.points T).map fun z => χ t * φ z).sum)
      s₀ f = ∫ t in a..b, χ t * F t := by
  have hsupp : support (fun t =>
      ((SymmetricProductSpace.points (f (t, s₀))).map fun z => χ t * φ z).sum) ⊆ Ioc a b :=
    fun t ht => by
      by_contra hnot
      exact ht (by simp [hχ t fun h' => hnot (Ioo_subset_Ioc_self h')])
  rw [Orbits.windowValue, ← intervalIntegral.integral_eq_integral_of_support_subset hsupp]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(measure_eq_zero_iff_ae_notMem.1 ((hN.union (finite_singleton b)).measure_zero
    volume))] with t ht htI
  rw [uIoc_of_le hab] at htI
  rw [Multiset.sum_map_mul_left,
    hF t ⟨⟨htI.1, lt_of_le_of_ne htI.2 fun e => ht (.inr e)⟩, fun e => ht (.inl e)⟩]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ)
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : Fin M.cover.size → TR.StripSections 1 p}

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The mean of a linear reading of the patched value along a compact piece of a path. -/
private theorem exists_reading (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) (hp : 2 < p)
    (hp' : p ≠ ⊤) {i : Fin M.cover.size} {a b : ℝ} (hab : a ≤ b) {q : ℝ → X}
    (hq : ContinuousOn q (Icc a b)) (hqs : ∀ t ∈ Icc a b, q t ∈ (M.cover.chart i).source)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (g : (Fin 1 → ℂ) →L[ℝ] ℝ) :
    ∃ l : (Fin M.cover.size → TR.StripSections 1 p) →L[ℝ] ℝ, ∀ η,
      l η = ∫ t in a..b, χ t * g (M.cover.patch (M.cover.frameChange M.centre) η i (q t)) := by
  set π : ℝ → ℝ := fun t => (projIcc a b hab t : ℝ)
  have hπ : ∀ t, π t ∈ Icc a b := fun t => (projIcc a b hab t).2
  have hpc : Continuous fun z : (Fin M.cover.size → TR.StripSections 1 p) × ℝ =>
      M.cover.patch (M.cover.frameChange M.centre) z.1 i (q (π z.2)) :=
    (M.cover.continuousOn_patch hL hp hp' i).comp_continuous
      (continuous_fst.prodMk ((hq.comp_continuous
        (continuous_subtype_val.comp continuous_projIcc) hπ).comp continuous_snd))
      fun z => ⟨mem_univ _, hqs _ (hπ z.2)⟩
  set L : (Fin M.cover.size → TR.StripSections 1 p) → ℝ → ℝ := fun η t =>
    χ t * g (M.cover.patch (M.cover.frameChange M.centre) η i (q (π t)))
  have hLc : Continuous (uncurry L) :=
    (hχ.comp continuous_snd).mul (g.continuous.comp hpc)
  have hLadd : ∀ η η' t, L (η + η') t = L η t + L η' t := fun η η' t => by
    obtain ⟨T, hT⟩ := M.cover.exists_patchEval (M.cover.frameChange M.centre) hp hp' (i := i)
      (hqs _ (hπ t))
    simp only [L, ← hT, map_add, mul_add]
  have hLsmul : ∀ (r : ℝ) η t, L (r • η) t = r * L η t := fun r η t => by
    obtain ⟨T, hT⟩ := M.cover.exists_patchEval (M.cover.frameChange M.centre) hp hp' (i := i)
      (hqs _ (hπ t))
    simp only [L, ← hT, map_smul, smul_eq_mul]
    ring
  have hLi : ∀ η, IntervalIntegrable (L η) volume a b := fun η =>
    (hLc.comp (Continuous.prodMk_right η)).intervalIntegrable _ _
  refine ⟨{ toFun := fun η => ∫ t in a..b, L η t
            map_add' := fun η η' => by
              simp only [hLadd]
              exact intervalIntegral.integral_add (hLi η) (hLi η')
            map_smul' := fun r η => by simp [hLsmul]
            cont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hLc a b
              },
    fun η => intervalIntegral.integral_congr fun t ht => ?_⟩
  rw [uIcc_of_le hab] at ht
  simp only [π, projIcc_of_mem hab ht]

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- Sections that live beyond a height at the ends are not seen below it. -/
private theorem patch_eq_zero_of_beyond (hv : ∀ q ∈ Pm ∪ Pp, q ∈ (𝓡∂ 2).boundary X) {R : ℝ}
    {η : Fin M.cover.size → TR.StripSections 1 p} (hp : 2 < p) (hp' : p ≠ ⊤)
    (hη : ∀ j, η j = 0 ∨ ((M.cover.nbhd j ∩ (Pm ∪ Pp)).Nonempty ∧
      ∀ z ∈ strip, |z.2| ≤ R → CR.rep (η j) z = 0))
    {i : Fin M.cover.size} {q : X} (hq : q ∈ (M.cover.chart i).source) (hqR : |(v q).im| ≤ R) :
    M.cover.patch (M.cover.frameChange M.centre) η i q = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases eq_or_ne (M.cover.plateau j q) 0 with h0 | h0
  · rw [h0, zero_smul]
  have hqj := M.cover.mem_source hq (M.cover.plateau_subset j (subset_tsupport _ h0))
  have hst : Complex.equivRealProdCLM ((M.cover.chart j).toFun q) ∈ strip := by
    simpa [strip, StripCover.closedStrip] using ((M.cover.chart j).mem_region hqj).2
  rcases hη j with hj | ⟨⟨q', hq'n, hq'⟩, hzero⟩
  · obtain ⟨T, hT⟩ : ∃ T : TR.StripSections 1 p →L[ℝ] (Fin 1 → ℂ), ∀ z, T z = CR.rep z
        (TR.stripClamp (Complex.equivRealProdCLM ((M.cover.chart j).toFun q))) :=
      ⟨(BoundedContinuousFunction.evalCLM ℝ (Complex.equivRealProdCLM
        ((M.cover.chart j).toFun q))).comp (TR.stripEval hp hp'), fun z => by
        simp [TR.stripEval_apply]⟩
    have := hT (η j)
    rw [hj, map_zero, TR.stripClamp_of_mem hst] at this
    rw [hj, ← this, map_zero, smul_zero]
  · rw [hzero _ hst ?_, map_zero, smul_zero]
    rw [M.cover.coord_eq j ⟨q', hq'n, hv q' hq'⟩ hqj]
    simpa using hqR

variable (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
  (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
    ‖M.cover.patch (M.cover.frameChange M.centre) ξ i q‖ < M.radius ∧
      M.curve ξ q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) ξ i q))
  (hu : M.curve ξ = u) {q₀ : X} (hq₀ : q₀ ∈ Pm) (hne : ¬ ∀ᶠ r in 𝓝 q₀, u r = u q₀)
include hJ h hξ hu hq₀ hne

/-- **The window.**  On a line far down a sheet moves, and a function of the surface values reads
it linearly along the centre, sees it grow and does not see the other sheets. -/
theorem exists_window :
    ∃ (i : Fin M.cover.size) (s a b : ℝ) (φ : H.Surface → ℝ) (g : (Fin 1 → ℂ) →L[ℝ] ℝ)
      (W : Set (H.Surface × H.Surface)),
      (M.cover.nbhd i ∩ Pm).Nonempty ∧ s ∈ Ioo (0 : ℝ) 1 ∧ a < b ∧ Continuous φ ∧ IsOpen W ∧
      (∀ z, (z, z) ∈ W) ∧
      (∀ᶠ β in 𝓝 (0 : M.data.Parameter), ∀ t ∈ Icc a b, ∀ r,
        M.data.deform β r = windowPoint s t ↔ v r = windowPoint s t) ∧
      (∀ t ∈ Icc a b, windowPoint s t ∈ (M.cover.chart i).target ∧
        v ((M.cover.chart i).invFun (windowPoint s t)) = windowPoint s t ∧
        M.cover.psi i ((M.cover.chart i).invFun (windowPoint s t)) = 1) ∧
      (∀ t ∈ Icc a b, ∀ r ∉ Pm ∪ Pp, v r = windowPoint s t →
        r ≠ (M.cover.chart i).invFun (windowPoint s t) → ∀ z, (u r, z) ∈ W → φ z = 0) ∧
      (∀ t ∈ Icc a b, ∀ w : Fin 1 → ℂ, ‖w‖ < M.radius →
        (u ((M.cover.chart i).invFun (windowPoint s t)),
          M.point i ((M.cover.chart i).invFun (windowPoint s t)) w) ∈ W →
        φ (M.point i ((M.cover.chart i).invFun (windowPoint s t)) w) = g w) ∧
      ∃ f' : ℝ → ℝ, ContinuousOn f' (Icc a b) ∧ ∀ t ∈ Icc a b, 0 < f' t ∧
        HasDerivAt (fun t => φ (u ((M.cover.chart i).invFun (windowPoint s t)))) (f' t) t := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have : T2Space H.Surface := RiemannSurface.toT2Space
  -- the chart of the puncture
  obtain ⟨i, hqi⟩ := mem_iUnion.1 (M.cover.covers.symm.subset (mem_univ q₀))
  have hiE : Disjoint (M.cover.nbhd i) E := disjoint_left.2 fun e he heE =>
    disjoint_left.1 h.punctures.2.2.2 (show q₀ ∈ Pm ∪ Pp from .inl hq₀)
      (M.cover.puncture_single i ⟨.inr heE, he⟩ ⟨.inl (.inl hq₀), hqi⟩ ▸ heE)
  set c := M.cover.chart i
  set ψ := M.cover.readingChart i
  have hc : Disjoint c.source (Pm ∪ Pp) := M.cover.disjoint_source i
  have hcv : EqOn c.toFun v c.source :=
    M.cover.coord_eq i ⟨q₀, hqi, h.punctures.2.1 (.inl (.inl hq₀))⟩
  have hnb := M.cover.insert_source_mem_nhds (p := q₀) (.inl hq₀) hqi
  have hflat : IsFlatChart H ψ := M.cover.isFlatChart_readingChart hiE
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    ψ.mem_maximalAtlas_of_contMDiffOn hflat.smooth hflat.smooth_symm
  have hψq : u q₀ ∈ ψ.source := M.cover.mapsTo_readingChart i hqi
  -- far down
  obtain ⟨T₁, hT₁⟩ := M.data.exists_low
  obtain ⟨A, hA, R₁, hR₁⟩ := h.exists_mem_of_im_lt hq₀ hnb
  obtain ⟨R₂, hR₂⟩ := exists_high_bot h.isStripMap hq₀ c hnb hcv
    (N := u ⁻¹' interior A ∩ {r | M.cover.psi i r = 1}) (inter_mem
      (h.continuous.1.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hA))
      (M.cover.eventually_psi_eq_one (.inl (.inl hq₀)) hqi))
  have hd := M.flat_data i hiE
  obtain ⟨a₀, -, ha₀⟩ := hd.static_bot
  set T := min (min T₁ R₁) (min R₂ (-M.height))
  obtain ⟨s, hs, t₀, ht₀, htgt, hus, hder⟩ :=
    h.exists_moving_low hJ hq₀ c hc hcv hnb hψ hψq hne T
  set q : ℝ → X := fun t => c.invFun (windowPoint s t)
  set y₁ : ℝ → ℂ := fun t => ψ (u (q t))
  have hstrip : ∀ t, windowPoint s t ∈ StripCover.closedStrip := fun t => by
    simpa [StripCover.closedStrip] using Ioo_subset_Icc_self hs
  have hlow : ∀ t < T, windowPoint s t ∈ c.target ∧ q t ∈ c.source ∧ u (q t) ∈ interior A ∧
      M.cover.psi i (q t) = 1 := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hR₂ _ (hstrip t) (by
      simpa using ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨h1, c.map_target' h1, h2, h3⟩
  have hcentre : ∀ t < T, ψ (M.centre (q t)) = a₀ := by
    intro t ht
    have hx : toC (s, t) = windowPoint s t := by
      apply Complex.ext <;> simp [toC, Complex.equivRealProdCLM_symm_apply]
    have h1 := ha₀ (s, t) ⟨⟨Ioo_subset_Icc_self hs, trivial⟩, show toC (s, t) ∈ c.region by
      rw [hx]; exact (c.target_eq.subset (hlow t ht).1).1⟩
      (ht.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    simpa only [chartPoint, hx] using h1
  set A₀ := ψ.symm a₀
  have hA₀ : ∀ t < T, M.centre (q t) = A₀ := fun t ht => by
    rw [show A₀ = ψ.symm (ψ (M.centre (q t))) by rw [hcentre t ht],
      ψ.left_inv (M.mapsTo_centre i (M.cover.mem_nbhd (hlow t ht).2.1))]
  have hA₀ψ : A₀ ∈ ψ.source := hA₀ t₀ ht₀ ▸ M.mapsTo_centre i (M.cover.mem_nbhd (hlow t₀ ht₀).2.1)
  -- the coordinate along the centre
  set F : ℂ → ℂ := fun z => flatDifference M.system ψ A₀ (ψ.symm z)
  set O := ψ.target ∩ ψ.symm ⁻¹' (interior A ∩ {z | (A₀, z) ∈ M.system.domain})
  have hO : IsOpen O := ψ.isOpen_inter_preimage_symm
    (isOpen_interior.inter (M.system.isOpen_domain.preimage (Continuous.prodMk_right A₀)))
  have hF : ContDiffOn ℝ ∞ F O := contDiffOn_flatDifference_symm hflat.smooth hflat.smooth_symm
    hA₀ψ inter_subset_left fun z hz => hz.2.2
  set e := M.expMap i a₀
  have hexp : ∀ t < T, ∀ w : Fin 1 → ℂ, ‖w‖ < M.radius →
      let z := e (frame s * scalarEquiv w)
      M.point i (q t) w = ψ.symm z ∧ z ∈ ψ.target ∧ (A₀, ψ.symm z) ∈ M.system.domain ∧
        F z = frame s * scalarEquiv w := by
    intro t ht w hw z
    have hf : M.cover.readingFactor M.centre i (q t) = frame s := by
      rw [SourceCover.readingFactor, if_pos hiE]
      show frame (c.toFun (c.invFun (windowPoint s t))).re = _
      rw [c.right_inv' (hlow t ht).1, re_windowPoint]
    have hd' : M.cover.readingFactor M.centre i (q t) * scalarEquiv w ∈ ball (0 : ℂ) M.radius :=
      mem_ball_zero_iff.2 ((M.norm_factor_mul hiE _ w).trans_lt hw)
    have hs' := M.expMap_spec i hiE (q t) (hlow t ht).2.1 _ hd'
    simp only [hf] at hs'
    rw [show M.cover.readingChart i (M.centre (q t)) = a₀ from hcentre t ht, hA₀ t ht] at hs'
    refine ⟨?_, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1⟩
    show (if _ then _ else _) = _
    rw [if_pos hiE, hf]
    show ψ.symm (M.expMap i (ψ (M.centre (q t))) _) = _
    rw [hcentre t ht]
  -- the curve in the coordinate
  set w₀ : ℝ → Fin 1 → ℂ := fun t => M.cover.patch (M.cover.frameChange M.centre) ξ i (q t)
  have hcurve : ∀ t < T, ‖w₀ t‖ < M.radius ∧ y₁ t = e (frame s * scalarEquiv (w₀ t)) ∧
      y₁ t ∈ O := by
    intro t ht
    obtain ⟨hw, hcu⟩ := hξ i _ (hlow t ht).2.1
    rw [hu] at hcu
    obtain ⟨hpt, htg, hdom, -⟩ := hexp t ht (w₀ t) hw
    rw [hpt] at hcu
    have hy : y₁ t = e (frame s * scalarEquiv (w₀ t)) := by
      show ψ (u (q t)) = _
      rw [hcu, ψ.right_inv htg]
    refine ⟨hw, hy, hy ▸ htg, ?_⟩
    rw [mem_preimage, hy, ← hcu]
    exact ⟨(hlow t ht).2.2.1, by rw [hcu]; exact hdom⟩
  set y₀ := y₁ t₀
  obtain ⟨hw₀, hy₀, hy₀O⟩ := hcurve t₀ ht₀
  -- the derivative of the coordinate
  set v₀ := fderiv ℝ F y₀ (deriv y₁ t₀)
  have hrb : ∀ t < T, q t ∉ (𝓡∂ 2).boundary X := fun t ht hb =>
    (c.mem_boundary_iff _ (hlow t ht).2.1).1 hb
      (by rw [c.right_inv' (hlow t ht).1]; simpa [StripCover.openStrip] using hs)
  have hy₁ : ∀ t < T, ContDiffAt ℝ ∞ y₁ t := fun t ht => by
    have hd := contDiffAt_reading hJ h hc (hlow t ht).2.1 (hrb t ht) hψ
      (M.cover.mapsTo_readingChart i (M.cover.mem_nbhd (hlow t ht).2.1))
    rw [c.right_inv' (hlow t ht).1] at hd
    exact hd.comp (f := windowPoint s) t
      (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffAt
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    obtain ⟨O', K, hK, hKO, -, hinv⟩ := hd.exponential
    set k₀ := frame s * scalarEquiv (w₀ t₀)
    have hk₀ : k₀ ∈ ball (0 : ℂ) M.radius := by
      rw [mem_ball_zero_iff]
      calc ‖frame s * scalarEquiv (w₀ t₀)‖ ≤ ‖w₀ t₀‖ := by
            rw [norm_mul, norm_frame, one_mul]
            exact norm_le_pi_norm _ 0
        _ < M.radius := hw₀
    have ha₀K : a₀ ∈ K := by
      have hx : (s, t₀) ∈ strip ∩ chartPart c := ⟨⟨Ioo_subset_Icc_self hs, trivial⟩,
        show toC (s, t₀) ∈ c.region by
          rw [show toC (s, t₀) = windowPoint s t₀ by
            apply Complex.ext <;> simp [toC, Complex.equivRealProdCLM_symm_apply]]
          exact (c.target_eq.subset htgt).1⟩
      have := hK hx
      simp only [chartPoint, show toC (s, t₀) = windowPoint s t₀ by
        apply Complex.ext <;> simp [toC, Complex.equivRealProdCLM_symm_apply]] at this
      rwa [← hcentre t₀ ht₀]
    obtain ⟨-, hde, -, hDinv⟩ := hinv (a₀, k₀) (hKO ⟨ha₀K, hk₀⟩)
    have hid : F ∘ e =ᶠ[𝓝 k₀] id := by
      filter_upwards [isOpen_ball.mem_nhds hk₀] with k hk
      set w := scalarEquiv.symm ((frame s)⁻¹ * k)
      have hw' : frame s * scalarEquiv w = k := by
        simp only [w, ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc,
          mul_inv_cancel₀ (frame_ne_zero s), one_mul]
      have hwn : ‖w‖ < M.radius := by
        rw [norm_scalarEquiv_symm, norm_mul, norm_inv, norm_frame, inv_one, one_mul]
        exact mem_ball_zero_iff.1 hk
      have := (hexp t₀ ht₀ w hwn).2.2.2
      rwa [hw'] at this
    have hFd : DifferentiableAt ℝ F (e k₀) := by
      rw [← hy₀]
      exact (hF.contDiffAt (hO.mem_nhds hy₀O)).differentiableAt (by simp)
    have hcomp := (hFd.hasFDerivAt.comp k₀ hde.hasFDerivAt).congr_of_eventuallyEq hid.symm
    have hDid := hcomp.unique (hasFDerivAt_id k₀)
    obtain ⟨De, hDe⟩ := hDinv
    obtain ⟨z, hz⟩ := De.surjective (deriv y₁ t₀)
    have hzero : z = 0 := by
      have := DFunLike.congr_fun hDid z
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      rw [← this, ← hy₀, show fderiv ℝ (M.expMap i a₀) k₀ z = deriv y₁ t₀ by rw [← hDe]; exact hz]
      exact h0
    rw [hzero, map_zero] at hz
    exact hder hz.symm
  set h₁ : ℝ → ℝ := fun t => (conj v₀ * F (y₁ t)).re
  have hh₁ : ∀ t < T, ContDiffAt ℝ 1 h₁ t := fun t ht =>
    Complex.reCLM.contDiff.contDiffAt.comp t (contDiffAt_const.mul
      (((hF.contDiffAt (hO.mem_nhds (hcurve t ht).2.2)).comp t (hy₁ t ht)).of_le (by simp)))
  have hpos₀ : 0 < deriv h₁ t₀ := by
    have hFy : HasDerivAt (fun t => F (y₁ t)) v₀ t₀ :=
      ((hF.contDiffAt (hO.mem_nhds hy₀O)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t₀ ((hy₁ t₀ ht₀).differentiableAt (by simp)).hasDerivAt
    have hd₁ : HasDerivAt h₁ (conj v₀ * v₀).re t₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ (hFy.const_mul (conj v₀))
    rw [hd₁.deriv, Complex.conj_mul']
    norm_cast
    exact sq_pos_of_pos (norm_pos_iff.2 hv₀)
  have hcd : ContinuousOn (deriv h₁) (Iio T) :=
    (ContDiffOn.continuousOn_deriv_of_isOpen (fun t ht => (hh₁ t ht).contDiffWithinAt) isOpen_Iio
      le_rfl)
  obtain ⟨ε, hε, hεO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hy₀O)
  have hev : ∀ᶠ t in 𝓝 t₀, t < T ∧ 0 < deriv h₁ t ∧ y₁ t ∈ ball y₀ (ε / 2) :=
    (eventually_lt_nhds ht₀).and
      (((hcd.continuousAt (Iio_mem_nhds ht₀)).eventually (Ioi_mem_nhds hpos₀)).and
        ((hy₁ t₀ ht₀).continuousAt.eventually (ball_mem_nhds _ (half_pos hε))))
  obtain ⟨δ, hδ, hδev⟩ := nhds_basis_closedBall.mem_iff.1 hev
  rw [Real.closedBall_eq_Icc] at hδev
  -- the function of the values
  set bY : ContDiffBump y₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  set φY : ℂ → ℝ := fun z => bY z * (conj v₀ * F z).re
  have hφY0 : ∀ z ∉ closedBall y₀ ε, φY z = 0 := fun z hz => by
    simp [φY, bY.zero_of_le_dist (not_le.1 (mem_closedBall.not.1 hz)).le]
  have hφYc : Continuous φY := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ closedBall y₀ ε
    · exact bY.continuous.continuousAt.mul (Complex.continuous_re.continuousAt.comp
        (continuousAt_const.mul (hF.continuousOn.continuousAt (hO.mem_nhds (hεO hz)))))
    · exact continuousAt_const.congr (eventually_of_mem
        (isClosed_closedBall.isOpen_compl.mem_nhds hz) fun z' hz' => (hφY0 z' hz').symm)
  set φ : H.Surface → ℝ := ψ.source.indicator fun z => φY (ψ z)
  have hφ : Continuous φ :=
    (continuous_indicator_chart (T := Unit) (φ := fun _ => φY) (isCompact_closedBall y₀ ε)
      (hεO.trans inter_subset_left) (hφYc.comp continuous_snd).continuousOn
      fun _ => hφY0).comp (Continuous.prodMk_right ())
  set Ky := ψ.symm '' closedBall y₀ ε
  have hKy : IsClosed Ky := ((isCompact_closedBall y₀ ε).image_of_continuousOn
    (ψ.continuousOn_symm.mono (hεO.trans inter_subset_left))).isClosed
  have hKyA : Ky ⊆ interior A := image_subset_iff.2 fun z hz => (hεO hz).2.1
  set K₁ := (fun t => u (q t)) '' Icc (t₀ - δ) (t₀ + δ)
  have hK₁ : IsClosed K₁ := by
    refine (isCompact_Icc.image_of_continuousOn (h.continuous.1.comp_continuousOn
      (c.continuousOn_invFun.comp (Continuous.continuousOn (by unfold windowPoint; fun_prop))
        fun t ht => (hlow t (hδev ht).1).1))).isClosed
  set U₁ := ψ.source ∩ ψ ⁻¹' ball y₀ (ε / 2)
  have hU₁ : IsOpen U₁ := ψ.isOpen_inter_preimage isOpen_ball
  have hK₁U : K₁ ⊆ U₁ := image_subset_iff.2 fun t ht =>
    ⟨M.cover.mapsTo_readingChart i (M.cover.mem_nbhd (hlow t (hδev ht).1).2.1), (hδev ht).2.2⟩
  set W := ((Prod.fst ⁻¹' interior A) ∪ (Prod.snd ⁻¹' Kyᶜ)) ∩
    ((Prod.fst ⁻¹' K₁ᶜ) ∪ (Prod.snd ⁻¹' U₁))
  refine ⟨i, s, t₀ - δ, t₀ + δ, φ,
    (Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (conj v₀ * frame s)).comp
      scalarEquiv.toContinuousLinearMap)), W, ⟨q₀, hqi, hq₀⟩, hs, by linarith, hφ,
    ((isOpen_interior.preimage continuous_fst).union
      (hKy.isOpen_compl.preimage continuous_snd)).inter
      ((hK₁.isOpen_compl.preimage continuous_fst).union (hU₁.preimage continuous_snd)),
    fun z => ⟨(em (z ∈ Ky)).imp (fun hz =>
      hKyA hz) id, (em (z ∈ K₁)).symm.imp id (fun hz => hK₁U hz)⟩,
    ?_, ?_, ?_, ?_, deriv h₁, hcd.mono fun t ht => (hδev ht).1, fun t ht => ⟨(hδev ht).2.1, ?_⟩⟩
  · filter_upwards [hT₁] with β hβ t ht r
    have hlt : (windowPoint s t).im < T₁ := by
      simpa using (hδev ht).1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    constructor <;> intro he
    · rw [← he, hβ r (.inl (he ▸ hlt))]
    · rw [← he, hβ r (.inr (he ▸ hlt))]
  · intro t ht
    obtain ⟨h1, h2, -, h3⟩ := hlow t (hδev ht).1
    exact ⟨h1, (hcv h2).symm.trans (c.right_inv' h1), h3⟩
  · intro t ht r hr hvr hne' z hz
    have hrA : u r ∉ interior A := fun hmem => by
      rcases hR₁ r hr (by
        rw [hvr]
        simpa using (hδev ht).1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        (interior_subset hmem) with rfl | hrs
      · exact hr (.inl hq₀)
      · exact hne' (by rw [← hvr, ← hcv hrs, c.left_inv' hrs])
    have hzK : z ∉ Ky := hz.1.resolve_left hrA
    by_cases hzs : z ∈ ψ.source
    · rw [show φ z = φY (ψ z) from indicator_of_mem hzs _]
      exact hφY0 _ fun hb => hzK ⟨_, hb, ψ.left_inv hzs⟩
    · exact indicator_of_notMem hzs _
  · intro t ht w hw hW
    obtain ⟨hzs, hball⟩ := hW.2.resolve_left (not_not_intro ⟨t, ht, rfl⟩)
    obtain ⟨hpt, htg, -, hFz⟩ := hexp t (hδev ht).1 w hw
    rw [show φ _ = φY (ψ _) from indicator_of_mem hzs _, hpt, ψ.right_inv htg]
    rw [mem_preimage, hpt, ψ.right_inv htg] at hball
    simp only [φY, bY.one_of_mem_closedBall (ball_subset_closedBall hball), one_mul, hFz]
    simp [mul_assoc]
  · refine ((hh₁ t (hδev ht).1).differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (hδev ht).1,
      (hy₁ t (hδev ht).1).continuousAt.eventually (isOpen_ball.mem_nhds (hδev ht).2.2)]
      with t' ht' hball
    rw [show φ (u (q t')) = φY (y₁ t') from indicator_of_mem
      (M.cover.mapsTo_readingChart i (M.cover.mem_nbhd (hlow t' ht').2.1)) _]
    simp only [φY, bY.one_of_mem_closedBall (ball_subset_closedBall hball), one_mul, h₁]

/-- **The clock of a level.**  It is affine in the sections of every curve near the curve of the
model, for all small parameters, and does not see sections beyond some height at the ends. -/
theorem exists_levelClock (hp : 2 < p) (hp' : p ≠ ⊤)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v w) :
    ∃ (G G' : C(ℝ × I, SymmetricProductSpace H.Surface H.genus) → ℝ) (s₀ : I) (a b : ℝ)
      (l : (Fin M.cover.size → TR.StripSections 1 p) →L[ℝ] ℝ) (W : Set (H.Surface × H.Surface)),
      Orbits.IsClock w G G' ∧ (s₀ : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ IsOpen W ∧ (∀ z, (z, z) ∈ W) ∧
      (∀ᶠ β in 𝓝 (0 : M.data.Parameter), ∀ (η : Fin M.cover.size → TR.StripSections 1 p)
        (f : C(ℝ × I, SymmetricProductSpace H.Surface H.genus)),
        (∀ i, ∀ q ∈ (M.cover.chart i).source, M.cover.psi i q ≠ 0 →
          ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius ∧
            M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q)) →
        (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo a b \ N, ∃ S : Finset X,
          (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧ M.data.deform β r = windowPoint s₀ t) ∧
          (∀ r ∈ S, (u r, M.curve η r) ∈ W) ∧
          SymmetricProductSpace.points (f (t, s₀)) = S.val.map (M.curve η)) →
        G f = l η - l ξ) ∧
      ∃ R : ℝ, ∀ η : Fin M.cover.size → TR.StripSections 1 p,
        (∀ j, η j = 0 ∨ ((M.cover.nbhd j ∩ (Pm ∪ Pp)).Nonempty ∧
          ∀ z ∈ strip, |z.2| ≤ R → CR.rep (η j) z = 0)) → l η = 0 := by
  classical
  obtain ⟨i, s, a, b, φ, g, W, -, hs, hab, hφ, hWo, hWd, hdef, hline, hother, hread, f', hf'c,
    hf'⟩ := M.exists_window hJ h hξ hu hq₀ hne
  obtain ⟨χ, χ', hχc, hχ'c, hχd, hχ0, ⟨m, hm, hχm⟩, hχz⟩ := exists_bump hab
  let q : ℝ → X := fun t => (M.cover.chart i).invFun (windowPoint s t)
  have hqs : ∀ t ∈ Icc a b, q t ∈ (M.cover.chart i).source := fun t ht =>
    (M.cover.chart i).map_target' (hline t ht).1
  obtain ⟨l, hl⟩ := M.exists_reading (M.isFrame h.boundary h.isStripMap) hp hp' hab.le (q := q)
    ((M.cover.chart i).continuousOn_invFun.comp
      (Continuous.continuousOn (by unfold windowPoint; fun_prop)) fun t ht => (hline t ht).1)
    hqs hχc g
  let R₀ := |a| + |b|
  let s₀ : I := ⟨s, Ioo_subset_Icc_self hs⟩
  let Φ : (ℝ → ℝ) → ℝ → SymmetricProductSpace H.Surface H.genus → ℝ := fun χ t S =>
    ((SymmetricProductSpace.points S).map fun z => χ t * φ z).sum
  have hΦc : ∀ χ : ℝ → ℝ, Continuous χ → Continuous (uncurry (Φ χ)) := fun χ hχ =>
    continuous_tupleSum (φ := fun t z => χ t * φ z)
      ((hχ.comp continuous_fst).mul (hφ.comp continuous_snd))
  have hout : ∀ t, R₀ ≤ |t| → t ∉ Ioo a b := fun t ht h' => by
    rcases le_abs.1 ht with h1 | h1 <;>
      linarith [h'.1, h'.2, le_abs_self b, neg_abs_le a, abs_nonneg a, abs_nonneg b]
  have hΦs : ∀ t S, R₀ ≤ |t| → Φ χ t S = 0 ∧ Φ χ' t S = 0 := fun t S ht => by
    simp [Φ, hχz t (hout t ht)]
  have hΦd : ∀ t S, HasDerivAt (fun t => Φ χ t S) (Φ χ' t S) t := fun t S => by
    simp only [Φ, Multiset.sum_map_mul_left]
    exact (hχd t).mul_const _
  -- the tuples of nearby curves
  have hkey : ∀ᶠ β in 𝓝 (0 : M.data.Parameter), ∀ t ∈ Icc a b,
    ∀ (S : Finset X) (g₁ : X → H.Surface),
      (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧ M.data.deform β r = windowPoint s t) →
      (∀ r ∈ S, (u r, g₁ r) ∈ W) →
      ((S.val.map g₁).map φ).sum = φ (g₁ (q t)) ∧ q t ∈ S := by
    filter_upwards [hdef] with β hβ t ht S g₁ hS hSW
    have hqS : q t ∈ S := (hS _).2
      ⟨disjoint_left.1 (M.cover.disjoint_source i) (hqs t ht), (hβ t ht _).2 (hline t ht).2.1⟩
    refine ⟨?_, hqS⟩
    simp only [Multiset.map_map, Function.comp_apply]
    exact Finset.sum_eq_single_of_mem (f := fun r => φ (g₁ r)) _ hqS fun r hr hne' =>
      hother t ht r ((hS r).1 hr).1 ((hβ t ht r).1 ((hS r).1 hr).2) hne' _ (hSW r hr)
  -- the value and the rate at the map itself
  obtain ⟨B, hB, hwB⟩ := hw
  have hpt : ∀ t, Orbits.arcForm w (t, s₀) = stripForm w (s, t) := fun t =>
    GLUB.apply_stripPointIn w s₀ t
  let N := (fun t => (s, t)) ⁻¹' B
  have hN : N.Finite := hB.preimage fun t _ t' _ e => congrArg Prod.snd e
  have hsum : ∀ t ∈ Ioo a b \ N,
      ((SymmetricProductSpace.points (Orbits.arcForm w (t, s₀))).map φ).sum = φ (u (q t)) := by
    intro t ht
    obtain ⟨S, hS, hpts⟩ := hwB (s, t) ht.2 hs
    rw [hpt, hpts]
    refine (hkey.self_of_nhds t (Ioo_subset_Icc_self ht.1) S u (fun r => ?_) fun r _ => hWd _).1
    rw [hS, M.data.deform_zero]
    rfl
  have hF₁ : ContinuousOn (fun t => φ (u (q t))) (Icc a b) :=
    fun t ht => (hf' t ht).2.continuousAt.continuousWithinAt
  have hrate : Orbits.windowValue (Φ χ') s₀ (Orbits.arcForm w) ≠ 0 := by
    rw [windowValue_sum_map hab.le (fun t ht => (hχz t ht).2) φ s₀ hN hsum]
    have hIcc : uIcc a b = Icc a b := uIcc_of_le hab.le
    have hparts := intervalIntegral.integral_deriv_mul_eq_sub (u := χ) (v := fun t => φ (u (q t)))
      (fun t _ => hχd t) (fun t ht => (hf' t (hIcc ▸ ht)).2) (hχ'c.intervalIntegrable a b)
      (hf'c.intervalIntegrable_of_Icc hab.le)
    rw [(hχz a fun h' => lt_irrefl _ h'.1).1, (hχz b fun h' => lt_irrefl _ h'.2).1, zero_mul,
      zero_mul, sub_zero, intervalIntegral.integral_add (f := fun t => χ' t * φ (u (q t)))
      (g := fun t => χ t * f' t) ((hχ'c.continuousOn.mul hF₁).intervalIntegrable_of_Icc hab.le)
        ((hχc.continuousOn.mul hf'c).intervalIntegrable_of_Icc hab.le)] at hparts
    have hpos : 0 < ∫ t in a..b, χ t * f' t :=
      intervalIntegral.integral_pos hab (hχc.continuousOn.mul hf'c)
        (fun t ht => mul_nonneg (hχ0 t) (hf' t (Ioc_subset_Icc_self ht)).1.le)
        ⟨m, Ioo_subset_Icc_self hm, mul_pos hχm (hf' m (Ioo_subset_Icc_self hm)).1⟩
    linarith
  have hl₀ : Orbits.windowValue (Φ χ) s₀ (Orbits.arcForm w) = l ξ := by
    rw [windowValue_sum_map hab.le (fun t ht => (hχz t ht).1) φ s₀ hN hsum, hl]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab.le] at ht
    obtain ⟨hsm, hcu⟩ := hξ i _ (hqs t ht)
    rw [hu] at hcu
    rw [hcu, hread t ht _ hsm (by rw [← hcu]; exact hWd _)]
  refine ⟨_, _, s₀, a, b, l, W, Orbits.isClock_windowValue (hΦc _ hχc)
    (fun t S ht => (hΦs t S ht).1) (hΦc _ hχ'c) hΦd (fun t S ht => (hΦs t S ht).2) s₀ hrate,
    hs, hWo, hWd, ?_, R₀, fun η hη => ?_⟩
  · filter_upwards [hkey] with β hβ η f hη ⟨N', hN', hfib⟩
    refine (sub_left_inj.2 ?_).trans (congrArg _ hl₀)
    rw [hl]
    refine windowValue_sum_map hab.le (fun t ht => (hχz t ht).1) φ s₀ hN' fun t ht => ?_
    obtain ⟨S, hS, hSW, hpts⟩ := hfib t ht
    have htc : t ∈ Icc a b := Ioo_subset_Icc_self ht.1
    obtain ⟨hsum', hqS⟩ := hβ t htc S _ hS hSW
    obtain ⟨hsm, hcu⟩ := hη i _ (hqs t htc) (by rw [(hline t htc).2.2]; exact one_ne_zero)
    rw [hpts, hsum', hcu, hread t htc _ hsm (hcu ▸ hSW _ hqS)]
  -- sections beyond the height
  rw [hl]
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le hab.le] at ht
  have h0 := M.patch_eq_zero_of_beyond (η := η) (fun q hq => h.punctures.2.1 (.inl hq)) hp hp' hη
    (hqs t ht) (R := R₀) (by
      rw [show v (q t) = _ from (hline t ht).2.1, im_windowPoint, abs_le]
      constructor <;> linarith [ht.1, ht.2, le_abs_self b, neg_abs_le b, le_abs_self a,
        neg_abs_le a, abs_nonneg a, abs_nonneg b])
  simp only [h0, map_zero, mul_zero]

end BorderedFloer.Strips.CurveModel
