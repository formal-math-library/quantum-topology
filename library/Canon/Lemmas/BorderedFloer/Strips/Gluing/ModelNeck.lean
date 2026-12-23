/-
The neck between two models at curves that meet at a generator.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenEnds
import Canon.Lemmas.BorderedFloer.Strips.Gluing.CrossingCoefficient
import Canon.Lemmas.BorderedFloer.Strips.Gluing.LevelEquation
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveContinuity

/-!
# The neck between two models

Two models at curves that end and begin at one generator read near the punctures there in the same
flat charts at the crossings, along constants and with exponential maps that invert the same flat
difference, hence agree on the smaller ball.  So far out both have the coefficients of the
constant maps at the crossings, which do not depend on the time: one neck joins the two levels.
The component of a section at an end is bounded by its reading, so sections with readings below
both radii are in the domain of the neck.

## Main results

* `BorderedFloer.Strips.FlatSystem.eqOn_of_flatDifference`: inverses of the difference agree.
* `BorderedFloer.Strips.SourceCover.norm_rep_le_of_reading`: components and readings.
* `BorderedFloer.Strips.expMap_eqOn_crossing`: one exponential map at a crossing.
* `BorderedFloer.Strips.exists_modelNeck`: **the neck**.
* `BorderedFloer.Strips.CurveModel.mem_gluedDomain_neckDomain`: the reference is in both domains.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

open Linear

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **Inverses of the difference agree.**  Two continuous right inverses of the difference from
one point on a ball that agree at the centre agree on the ball, if one of them has invertible
derivatives. -/
theorem FlatSystem.eqOn_of_flatDifference (e : FlatSystem H)
    {c : OpenPartialHomeomorph H.Surface ℂ} (hc : IsFlatChart H c) {a : H.Surface}
    (ha : a ∈ c.source) {F F' : ℂ → ℂ} {r : ℝ}
    (hF : ∀ w ∈ ball (0 : ℂ) r, F w ∈ c.target ∧ (a, c.symm (F w)) ∈ e.domain ∧
      flatDifference e c a (c.symm (F w)) = w ∧ DifferentiableAt ℝ F w ∧
        (fderiv ℝ F w).IsInvertible)
    (hF' : ∀ w ∈ ball (0 : ℂ) r, flatDifference e c a (c.symm (F' w)) = w ∧ ContinuousAt F' w)
    (h0 : F 0 = F' 0) : EqOn F F' (ball 0 r) := by
  rcases le_or_gt r 0 with hr | hr
  · intro w hw
    rw [Metric.ball_eq_empty.2 hr] at hw
    exact absurd hw (notMem_empty w)
  set O : Set ℂ := c.target ∩ (fun z => (a, c.symm z)) ⁻¹' e.domain
  have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage
    (continuousOn_const.prodMk c.continuousOn_symm) c.open_target e.isOpen_domain
  set D := fun z : ℂ => flatDifference e c a (c.symm z)
  have hD : ContDiffOn ℝ ∞ D O := contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.comp
    (g := fun w => flatDifference e c w.1 w.2) (f := fun z => (a, c.symm z))
    (e.contMDiffOn_flatDifference hc.smooth)
    (contMDiffOn_const.prodMk (hc.smooth_symm.mono inter_subset_left))
    fun z hz => ⟨hz.2, ha, trivial⟩)
  set u : Set ℂ := interior {w | w ∈ ball (0 : ℂ) r ∧ F w = F' w}
  have hloc : ∀ w ∈ ball (0 : ℂ) r, F w = F' w → w ∈ u := fun w hw heq => by
    obtain ⟨h1, h2, -, hd, L, hL⟩ := hF w hw
    have hat : HasStrictFDerivAt D (fderiv ℝ D (F w)) (F w) :=
      (hD.contDiffAt (hO.mem_nhds ⟨h1, h2⟩)).hasStrictFDerivAt (by simp)
    have hid : (fderiv ℝ D (F w)).comp (L : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ := by
      rw [hL]
      refine (hat.hasFDerivAt.comp w hd.hasFDerivAt).unique
        ((hasFDerivAt_id w).congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_ball.mem_nhds hw] with x hx
      exact (hF x hx).2.2.1
    have hDe : fderiv ℝ D (F w) = (L.symm : ℂ →L[ℝ] ℂ) := ContinuousLinearMap.ext fun x => by
      have h := congrArg (fun T : ℂ →L[ℝ] ℂ => T (L.symm x)) hid
      simpa using h
    have hat' : HasStrictFDerivAt D (L.symm : ℂ →L[ℝ] ℂ) (F w) := hDe ▸ hat
    set Θ := hat'.toOpenPartialHomeomorph D
    have hs := hat'.mem_toOpenPartialHomeomorph_source
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [isOpen_ball.mem_nhds hw, hd.continuousAt.eventually_mem
      (Θ.open_source.mem_nhds hs), (hF' w hw).2.eventually_mem
        (Θ.open_source.mem_nhds (heq ▸ hs))] with x hx h3 h4
    exact ⟨hx, Θ.injOn h3 h4 (((hF x hx).2.2.1).trans (hF' x hx).1.symm)⟩
  refine fun w hw => (interior_subset ((convex_ball (0 : ℂ) r).isPreconnected
    |>.subset_of_closure_inter_subset isOpen_interior
      ⟨0, mem_ball_self hr, hloc 0 (mem_ball_self hr) h0⟩ (fun x hx => hloc x hx.2 ?_) hw)).2
  have hcl := mem_closure_iff_nhdsWithin_neBot.1 hx.1
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[u] x)
    ((hF x hx.2).2.2.2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hF' x hx.2).2.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (interior_subset hy).2

namespace SourceCover

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X}
  {r : ℝ} {d : ℕ} (C : SourceCover H u v Pm Pp E r) (hv : IsStripMap v Pm Pp)
  {L : Fin C.size → Fin C.size → X → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hL : C.IsFrame L)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The components of a section are bounded by its readings, which they are cut off from. -/
theorem norm_rep_le_of_reading (hp : 2 < p) (hp' : p ≠ ⊤) (η : (C.system hv hL).sections p)
    {i : Fin C.size} {c : ℝ}
    (h : ∀ x, ‖CR.rep (combine (C.reading hv hL) p η.1 i) x‖ ≤ c) (x : ℝ × ℝ) :
    ‖CR.rep (η.1 i) x‖ ≤ c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (h x)
  by_cases hx : x ∈ strip
  swap
  · rw [CR.rep_of_notMem _ hx, norm_zero]
    exact hc
  by_cases hxt : toC x ∈ (C.chart i).target
  · set q := (C.chart i).invFun (toC x)
    have hq : q ∈ (C.chart i).source := (C.chart i).map_target' hxt
    have hxq : Complex.equivRealProdCLM ((C.chart i).toFun q) = x := by
      rw [(C.chart i).right_inv' hxt]
      simp
    rw [← hxq, C.rep_section hv hL hp hp' η i hq]
    by_cases hψ : C.psi i q = 0
    · rw [hψ, zero_smul, norm_zero]
      exact hc
    have hr := h (Complex.equivRealProdCLM ((C.chart i).toFun q))
    rw [C.rep_reading hv hL hp' η.1 i hq, (eventually_nhdsSet_iff_forall.1 (C.plateau_one i) q
      (subset_tsupport _ hψ)).self_of_nhds, one_smul] at hr
    rw [norm_smul, Real.norm_of_nonneg (C.psi.nonneg i q)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (C.psi.le_one i q)).trans hr
  · rw [show η.1 i = combine (C.system hv hL).glue p η.1 i from
      congrFun (((C.system hv hL).mem_sections_iff hp hp').1 η.2).symm i,
      rep_combine hp' _ _ _ hx, Finset.sum_eq_zero fun j _ => ?_, norm_zero]
    · exact hc
    rw [show (C.system hv hL).glue i j = C.transfer hv hL C.isWeight_psi C.isWeight_plateau i j
      from rfl, C.transfer_mult hv hL C.isWeight_psi C.isWeight_plateau i j hx,
      chartField_of_notMem _ _ hxt, zero_apply]

end SourceCover

namespace CurveModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {i : Fin M.cover.size} {q : X}

section
omit [BorderedRiemannSurface X]

/-- A chart at a puncture at the ends is away from east infinity. -/
theorem disjoint_east_of_puncture (hd : Disjoint (Pm ∪ Pp) E) (hq : q ∈ Pm ∪ Pp)
    (hi : q ∈ M.cover.nbhd i) : Disjoint (M.cover.nbhd i) E :=
  disjoint_left.2 fun _ hp hpE => disjoint_left.1 hd hq
    (M.cover.puncture_single i ⟨.inl hq, hi⟩ ⟨.inr hpE, hp⟩ ▸ hpE)

variable (hd : Disjoint (Pm ∪ Pp) E) (hq : q ∈ Pm ∪ Pp) (hi : q ∈ M.cover.nbhd i) {ε : ℝ}
  (hε : ε = 1 ∨ ε = -1) (hhigh : ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
    w ∈ (M.cover.chart i).target ∧ (M.cover.chart i).invFun w ∈ N)
include hq hi hhigh

/-- **Far out in the chart of a puncture** the centre is the crossing, read as zero, and the
cut-off is one. -/
theorem exists_static_end (h0 : M.cover.readingChart i (u q) = 0) :
    ∃ R : ℝ, M.height < R ∧ ∀ x ∈ strip, R ≤ ε * x.2 →
      (x ∈ strip ∩ chartPart (M.cover.chart i) ∧ M.centre (chartPoint (M.cover.chart i) x) = u q ∧
        chartPoint (M.cover.chart i) x ∈ (M.cover.chart i).source) ∧
      (∀ᶠ y in 𝓝[strip ∩ chartPart (M.cover.chart i)] x, M.map i y = 0) ∧
        M.cutoff i x = 1 := by
  obtain ⟨R, hR⟩ := hhigh _ (inter_mem (M.isCentre.eventually_const q hq)
    (M.cover.isWeight_plateau.one q (.inl hq) i hi))
  have him : ∀ x : ℝ × ℝ, (toC x).im = x.2 := fun x => by
    simp [Complex.equivRealProdCLM_symm_apply]
  have hmem : ∀ x ∈ strip, R < ε * x.2 → toC x ∈ (M.cover.chart i).target ∧
      M.centre (chartPoint (M.cover.chart i) x) = u q ∧
        M.cover.plateau i (chartPoint (M.cover.chart i) x) = 1 := fun x hx hlt =>
    hR (toC x) (by simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using hx.1)
      (by rwa [him])
  refine ⟨max R M.height + 1, by linarith [le_max_right R M.height], fun x hx hle => ?_⟩
  have hlt : R < ε * x.2 := by linarith [le_max_left R M.height]
  obtain ⟨ht, hc, hone⟩ := hmem x hx hlt
  have hs : chartPoint (M.cover.chart i) x ∈ (M.cover.chart i).source :=
    (M.cover.chart i).map_target' ht
  refine ⟨⟨⟨hx, ((M.cover.chart i).target_eq.subset ht).1⟩, hc, hs⟩, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_const.mul continuous_snd).continuousAt.eventually_mem
        (Ioi_mem_nhds hlt))] with y hy hy'
    show M.cover.readingChart i (M.centre (chartPoint (M.cover.chart i) y)) = 0
    rw [(hmem y hy.1 hy').2.1, h0]
  · have h := M.cutoff_one i _ hs (subset_tsupport _ (by rw [Function.mem_support, hone]; simp))
    rwa [show (M.cover.chart i).toFun (chartPoint (M.cover.chart i) x) = toC x from
      (M.cover.chart i).right_inv' ht, ContinuousLinearEquiv.apply_symm_apply] at h

include hd hε in
/-- **The exponential map at a crossing** fixes zero and inverts the difference from the crossing
by maps with invertible derivatives. -/
theorem expMap_at_crossing
    (h0 : M.cover.readingChart i (u q) = 0) :
    M.expMap i 0 0 = 0 ∧ ∀ w ∈ ball (0 : ℂ) M.radius,
      M.expMap i 0 w ∈ (M.cover.readingChart i).target ∧
      (u q, (M.cover.readingChart i).symm (M.expMap i 0 w)) ∈ M.system.domain ∧
      flatDifference M.system (M.cover.readingChart i) (u q)
        ((M.cover.readingChart i).symm (M.expMap i 0 w)) = w ∧
      DifferentiableAt ℝ (M.expMap i 0) w ∧ (fderiv ℝ (M.expMap i 0) w).IsInvertible := by
  have hdis := M.disjoint_east_of_puncture hd hq hi
  obtain ⟨R, -, hR⟩ := M.exists_static_end hq hi hhigh h0
  have hεR : R ≤ ε * (ε * R) := by rcases hε with rfl | rfl <;> simp
  obtain ⟨⟨hxW, hc, hs⟩, hmap, -⟩ := hR (0, ε * R) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩ hεR
  obtain ⟨O, K, hA, hK, -, hO⟩ := (M.flat_data i hdis).exponential
  have h0K : (0 : ℂ) ∈ K := by
    have h : M.cover.readingChart i (M.centre (chartPoint (M.cover.chart i) (0, ε * R))) ∈ K :=
      hA hxW
    rwa [show M.cover.readingChart i (M.centre (chartPoint (M.cover.chart i) (0, ε * R))) = 0
      from hmap.self_of_nhdsWithin hxW] at h
  have hspec := fun w hw => M.expMap_spec i hdis _ hs w hw
  simp only [hc, h0] at hspec
  refine ⟨(hspec 0 (mem_ball_self M.radius_pos)).1, fun w hw => ?_⟩
  obtain ⟨-, h2, h3, h4, -⟩ := hspec w hw
  obtain ⟨-, h5, -, h6⟩ := hO (0, w) (hK ⟨h0K, hw⟩)
  exact ⟨h2, h3, h4, h5, h6⟩

end

end CurveModel

namespace CurveModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V (fun _ : P => J) U₀ p₀ u v Pm Pp E ι κ) {i : Fin M.cover.size} {q : X}
  {ε : ℝ}

omit [BorderedRiemannSurface X] in
/-- **Far out in the chart of a puncture** the coefficients are those of the constant map at the
crossing, for an exponential map agreeing near zero. -/
theorem exists_eq_crossing (hd : Disjoint (Pm ∪ Pp) E) (hq : q ∈ Pm ∪ Pp)
    (hi : q ∈ M.cover.nbhd i) (hε : ε = 1 ∨ ε = -1)
    (hhigh : ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
      w ∈ (M.cover.chart i).target ∧ (M.cover.chart i).invFun w ∈ N)
    {c : OpenPartialHomeomorph H.Surface ℂ} (hc : M.cover.readingChart i = c)
    (h0 : c (u q) = 0) {E₀ : ℂ → ℂ → ℂ} {ρ₀ r : ℝ}
    (h₀ : FlatChartData H c V (fun _ : Fin 0 → ℝ => J) univ (fun (_ : Fin 0 → ℝ) z => z) univ
      (0 : NeckParam) E₀ ρ₀ (fun _ => 0) univ (fun _ => 1) (-1))
    (hr : r ≤ M.radius) (hr₀ : r ≤ ρ₀) (hE : EqOn (E₀ 0) (M.expMap i 0) (ball 0 r)) :
    ∃ R : ℝ, ∀ x ∈ strip, R ≤ ε * x.2 → ∀ z ∈ M.domain, ∀ w ∈ ball (0 : Fin 1 → ℂ) r,
      M.lead i x (z, w) = crossingLead c J E₀ x (0, w) ∧
        M.zero i x (z, w) = crossingZero c J E₀ x (0, w) := by
  subst hc
  have hdis := M.disjoint_east_of_puncture hd hq hi
  obtain ⟨R, hRh, hR⟩ := M.exists_static_end hq hi hhigh h0
  refine ⟨R, fun x hx hle z hz w hw => ?_⟩
  obtain ⟨⟨hxW, -, -⟩, hmap, hcut⟩ := hR x hx hle
  have habs : M.height < |x.2| := by
    rcases hε with rfl | rfl <;> linarith [le_abs_self x.2, neg_abs_le x.2]
  simp only [lead, zero, if_pos hdis]
  exact (M.flat_data i hdis).eq_crossing h₀ hxW habs hmap hcut hr hr₀ (fun y hy => hE hy)
    hz.2 rfl hw

end CurveModel

section Neck

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂]
  {V : Set H.Surface} {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  {P₁ P₂ : Type} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂] {U₁ : Set P₁} {U₂ : Set P₂} {p₁ : P₁} {p₂ : P₂}
  {u₁ : X₁ → H.Surface} {v₁ : X₁ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁} {u₂ : X₂ → H.Surface}
  {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂} {ι₁ κ₁ ι₂ κ₂ : Type} [Fintype ι₁] [Fintype κ₁]
  [Fintype ι₂] [Fintype κ₂]

omit [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] in
/-- The flat chart at a point of a generator reads it as zero. -/
theorem flatChartAt_crossing {z : H.Generator} {a : H.Surface} (ha : a ∈ z.1)
    (hne : a ≠ H.puncture) :
    a ∈ (flatChartAt H a).source ∧ IsFlatChart H (flatChartAt H a) ∧ flatChartAt H a a = 0 := by
  obtain ⟨hs, hflat, -⟩ := flatChartAt_spec hne
  have hmem := z.2.1 ha
  have hα : a ∈ H.alphaSet := hmem.1.1
  refine ⟨hs, hflat, Complex.ext ?_ ?_⟩
  · exact ((hflat.beta.resolve_left fun hd => disjoint_left.1 hd hs hmem.2) _ hs).1 hmem.2
  · exact ((hflat.alpha.resolve_left fun hd => disjoint_left.1 hd hs hα) _ hs).1 hα

/-- **The exponential maps at a crossing agree.**  Two models with one flat system and one flat
chart at punctures of one crossing have one exponential map there on the smaller ball. -/
theorem expMap_eqOn_crossing (M₁ : CurveModel H V (fun _ : P₁ => J) U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁)
    (M₂ : CurveModel H V (fun _ : P₂ => J) U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ κ₂)
    (hv₁ : IsStripMap v₁ Pm₁ Pp₁) (hv₂ : IsStripMap v₂ Pm₂ Pp₂)
    (hd₁ : Disjoint (Pm₁ ∪ Pp₁) E₁) (hd₂ : Disjoint (Pm₂ ∪ Pp₂) E₂)
    (hsys : M₁.system = M₂.system) {i : Fin M₁.cover.size} {j : Fin M₂.cover.size}
    {q : X₁} (hq : q ∈ Pp₁ ∩ M₁.cover.nbhd i) {q' : X₂} (hq' : q' ∈ Pm₂ ∩ M₂.cover.nbhd j)
    (hu : u₂ q' = u₁ q) {c : OpenPartialHomeomorph H.Surface ℂ}
    (hi : M₁.cover.readingChart i = c) (hj : M₂.cover.readingChart j = c)
    (hflat : IsFlatChart H c) (hs : u₁ q ∈ c.source) (h0 : c (u₁ q) = 0) :
    EqOn (M₁.expMap i 0) (M₂.expMap j 0) (ball 0 (min M₁.radius M₂.radius)) := by
  have hhigh₁ : ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < 1 * w.im →
      w ∈ (M₁.cover.chart i).target ∧ (M₁.cover.chart i).invFun w ∈ N := fun N hN => by
    simpa only [one_mul] using exists_high_top hv₁ hq.1 _
      (M₁.cover.insert_source_mem_nhds (.inr hq.1) hq.2)
      (M₁.cover.coord_eq i ⟨q, hq.2, hv₁.subset_boundary (.inr hq.1)⟩) hN
  have hhigh₂ : ∀ N ∈ 𝓝 q', ∃ R : ℝ, ∀ w ∈ closedStrip, R < (-1) * w.im →
      w ∈ (M₂.cover.chart j).target ∧ (M₂.cover.chart j).invFun w ∈ N := fun N hN => by
    obtain ⟨R, hR⟩ := exists_high_bot hv₂ hq'.1 _
      (M₂.cover.insert_source_mem_nhds (.inl hq'.1) hq'.2)
      (M₂.cover.coord_eq j ⟨q', hq'.2, hv₂.subset_boundary (.inl hq'.1)⟩) hN
    exact ⟨-R, fun w hw hlt => hR w hw (by linarith)⟩
  have hexp₁ := M₁.expMap_at_crossing hd₁ (.inr hq.1) hq.2 (.inl rfl) hhigh₁ (hi.symm ▸ h0)
  have hexp₂ := M₂.expMap_at_crossing hd₂ (.inl hq'.1) hq'.2 (.inr rfl) hhigh₂
    (hj.symm ▸ hu.symm ▸ h0)
  refine M₁.system.eqOn_of_flatDifference (a := u₁ q) hflat hs (fun w hw => ?_) (fun w hw => ?_) ?_
  · have h := hexp₁.2 w (ball_subset_ball (min_le_left _ _) hw)
    rwa [hi] at h
  · obtain ⟨-, -, h, hdiff, -⟩ := hexp₂.2 w (ball_subset_ball (min_le_right _ _) hw)
    rw [hj, hu, ← hsys] at h
    exact ⟨h, hdiff.continuousAt⟩
  · rw [hexp₁.1, hexp₂.1]

/-- **The neck between two models.**  The models of two curves that end and begin at the
generator `z`, with one flat system and the flat charts of the crossings, have charts at the
punctures there, matched by the crossings, and one neck: coefficients that do not depend on the
time and are those of both models far out, on the smaller ball. -/
theorem exists_modelNeck (M₁ : CurveModel H V (fun _ : P₁ => J) U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁)
    (M₂ : CurveModel H V (fun _ : P₂ => J) U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ κ₂)
    (hv₁ : IsStripMap v₁ Pm₁ Pp₁) (hv₂ : IsStripMap v₂ Pm₂ Pp₂)
    (hd₁ : Disjoint (Pm₁ ∪ Pp₁) E₁) (hd₂ : Disjoint (Pm₂ ∪ Pp₂) E₂) {z : H.Generator}
    (hz₁ : InjOn u₁ Pp₁ ∧ u₁ '' Pp₁ = z.1) (hz₂ : InjOn u₂ Pm₂ ∧ u₂ '' Pm₂ = z.1)
    (hne : ∀ q ∈ Pp₁, u₁ q ≠ H.puncture) (hsys : M₁.system = M₂.system)
    (hread₁ : ∀ i, ∀ q ∈ Pp₁ ∩ M₁.cover.nbhd i,
      M₁.cover.readingChart i = flatChartAt H (u₁ q))
    (hread₂ : ∀ i, ∀ q ∈ Pm₂ ∩ M₂.cover.nbhd i,
      M₂.cover.readingChart i = flatChartAt H (u₂ q)) :
    ∃ (ch : Pp₁ ↪ Fin M₁.cover.size) (ch' : Pp₁ ↪ Fin M₂.cover.size)
      (a₀ : Pp₁ → TR.LeadCoeff 1 NeckParam) (b₀ : Pp₁ → TR.ZeroCoeff 1 NeckParam),
      (∀ m, (m : X₁) ∈ M₁.cover.nbhd (ch m)) ∧
      (∀ m, ∃ q ∈ Pm₂ ∩ M₂.cover.nbhd (ch' m), u₂ q = u₁ m) ∧
      (∀ m, TR.IsSmoothStripCoeff (univ : Set NeckParam) (min M₁.radius M₂.radius) 0 (a₀ m)
        (b₀ m)) ∧
      (∀ m, ∀ x ∈ strip, ∀ c, ∀ w ∈ ball (0 : Fin 1 → ℂ) (min M₁.radius M₂.radius),
        a₀ m (GLUA.timeShift c x) (0, w) = a₀ m x (0, w) ∧
          b₀ m (GLUA.timeShift c x) (0, w) = b₀ m x (0, w)) ∧
      ∀ᶠ r₀ in atTop,
        (∀ m, ∀ x ∈ strip, x.2 ∈ Ici r₀ → ∀ q ∈ M₁.domain,
          ∀ w ∈ ball (0 : Fin 1 → ℂ) (min M₁.radius M₂.radius),
            M₁.lead (ch m) x (q, w) = a₀ m x (0, w) ∧ M₁.zero (ch m) x (q, w) = b₀ m x (0, w)) ∧
        ∀ m, ∀ x ∈ strip, x.2 ∈ Iic (-r₀) → ∀ q ∈ M₂.domain,
          ∀ w ∈ ball (0 : Fin 1 → ℂ) (min M₁.radius M₂.radius),
            M₂.lead (ch' m) x (q, w) = a₀ m x (0, w) ∧
              M₂.zero (ch' m) x (q, w) = b₀ m x (0, w) := by
  have hfin : Finite Pp₁ := (hv₁.finite.subset subset_union_right).to_subtype
  choose i hi using fun m : Pp₁ =>
    mem_iUnion.1 (M₁.cover.covers.symm.subset (mem_univ (m : X₁)))
  choose g hg hug using fun m : Pp₁ =>
    (mem_image _ _ _).1 (hz₂.2.symm.subset (hz₁.2.subset (mem_image_of_mem u₁ m.2)))
  choose j hj using fun m : Pp₁ => mem_iUnion.1 (M₂.cover.covers.symm.subset (mem_univ (g m)))
  have hi_inj : Function.Injective i := fun m m' e => Subtype.ext
    (M₁.cover.puncture_single (i m) ⟨.inl (.inr m.2), hi m⟩ ⟨.inl (.inr m'.2), e ▸ hi m'⟩)
  have hj_inj : Function.Injective j := fun m m' e => by
    have hgg : g m = g m' :=
      M₂.cover.puncture_single (j m) ⟨.inl (.inl (hg m)), hj m⟩ ⟨.inl (.inl (hg m')), e ▸ hj m'⟩
    exact Subtype.ext (hz₁.1 m.2 m'.2 (by rw [← hug m, ← hug m', hgg]))
  have hhigh₁ : ∀ m : Pp₁, ∀ N ∈ 𝓝 (m : X₁), ∃ R : ℝ, ∀ w ∈ closedStrip, R < 1 * w.im →
      w ∈ (M₁.cover.chart (i m)).target ∧ (M₁.cover.chart (i m)).invFun w ∈ N := fun m N hN => by
    simpa only [one_mul] using exists_high_top hv₁ m.2 _
      (M₁.cover.insert_source_mem_nhds (.inr m.2) (hi m))
      (M₁.cover.coord_eq (i m) ⟨m, hi m, hv₁.subset_boundary (.inr m.2)⟩) hN
  have hhigh₂ : ∀ m : Pp₁, ∀ N ∈ 𝓝 (g m), ∃ R : ℝ, ∀ w ∈ closedStrip, R < (-1) * w.im →
      w ∈ (M₂.cover.chart (j m)).target ∧ (M₂.cover.chart (j m)).invFun w ∈ N := fun m N hN => by
    obtain ⟨R, hR⟩ := exists_high_bot hv₂ (hg m) _
      (M₂.cover.insert_source_mem_nhds (.inl (hg m)) (hj m))
      (M₂.cover.coord_eq (j m) ⟨g m, hj m, hv₂.subset_boundary (.inl (hg m))⟩) hN
    exact ⟨-R, fun w hw hlt => hR w hw (by linarith)⟩
  set c := fun m : Pp₁ => flatChartAt H (u₁ m)
  have hc₁ : ∀ m, M₁.cover.readingChart (i m) = c m := fun m => hread₁ (i m) m ⟨m.2, hi m⟩
  have hc₂ : ∀ m, M₂.cover.readingChart (j m) = c m := fun m =>
    (hread₂ (j m) (g m) ⟨hg m, hj m⟩).trans (congrArg _ (hug m))
  have hzero : ∀ m : Pp₁, u₁ m ∈ (c m).source ∧ IsFlatChart H (c m) ∧ c m (u₁ m) = 0 := fun m =>
    flatChartAt_crossing (hz₁.2.subset (mem_image_of_mem u₁ m.2)) (hne m m.2)
  have hexp₁ := fun m : Pp₁ => M₁.expMap_at_crossing hd₁ (.inr m.2) (hi m) (.inl rfl) (hhigh₁ m)
    ((hc₁ m).symm ▸ (hzero m).2.2)
  set r := min M₁.radius M₂.radius
  have hEE : ∀ m, EqOn (M₁.expMap (i m) 0) (M₂.expMap (j m) 0) (ball 0 r) := fun m =>
    expMap_eqOn_crossing M₁ M₂ hv₁ hv₂ hd₁ hd₂ hsys ⟨m.2, hi m⟩ ⟨hg m, hj m⟩ (hug m) (hc₁ m)
      (hc₂ m) (hzero m).2.1 (hzero m).1 (hzero m).2.2
  have hdata : ∀ m, FlatChartData H (c m) V (fun _ : Fin 0 → ℝ => J) univ
      (fun (_ : Fin 0 → ℝ) z => z) univ (0 : NeckParam) (M₁.expMap (i m)) M₁.radius
      (fun _ => 0) univ (fun _ => 1) (-1) := fun m => by
    obtain ⟨R, -, hR⟩ := M₁.exists_static_end (.inr m.2) (hi m) (hhigh₁ m)
      ((hc₁ m).symm ▸ (hzero m).2.2)
    obtain ⟨⟨hxW, -, -⟩, hmap, -⟩ := hR (0, R) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
      (le_of_eq (one_mul R).symm)
    have h := (M₁.flat_data (i m) (M₁.disjoint_east_of_puncture hd₁ (.inr m.2) (hi m))).crossing
      ⟨_, hxW, hmap.self_of_nhdsWithin hxW⟩ (hexp₁ m).1
    rwa [hc₁ m] at h
  have hball : ∀ {w : Fin 1 → ℂ}, w ∈ ball 0 r → w ∈ ball 0 M₁.radius := fun hw =>
    ball_subset_ball (min_le_left _ _) hw
  choose R₁ hR₁ using fun m : Pp₁ => M₁.exists_eq_crossing hd₁ (.inr m.2) (hi m) (.inl rfl)
    (hhigh₁ m) (hc₁ m) (hzero m).2.2 (hdata m) (min_le_left _ M₂.radius) (min_le_left _ _)
    (fun _ _ => rfl)
  choose R₂ hR₂ using fun m : Pp₁ => M₂.exists_eq_crossing hd₂ (.inl (hg m)) (hj m) (.inr rfl)
    (hhigh₂ m) (hc₂ m) ((hug m).symm ▸ (hzero m).2.2) (hdata m) (min_le_right M₁.radius _)
    (min_le_left _ _) (hEE m)
  refine ⟨⟨i, hi_inj⟩, ⟨j, hj_inj⟩, fun m => crossingLead (c m) J (M₁.expMap (i m)),
    fun m => crossingZero (c m) J (M₁.expMap (i m)), hi, fun m => ⟨g m, ⟨hg m, hj m⟩, hug m⟩,
    fun m => ?_, fun m x hx t w hw => ?_, ?_⟩
  · have h := (hdata m).isSmoothStripCoeff
    rw [univ_prod_univ, show (-1 : ℝ) + 1 = 0 by norm_num] at h
    exact ⟨h.isOpen, lt_min M₁.radius_pos M₂.radius_pos,
      h.contDiffOn_lead.mono (prod_mono Subset.rfl (prod_mono Subset.rfl fun _ => hball)),
      h.contDiffOn_zero.mono (prod_mono Subset.rfl (prod_mono Subset.rfl fun _ => hball)),
      fun s hs t ht z hz => h.static_pos s hs t ht z ⟨hz.1, hball hz.2⟩,
      fun s hs t ht z hz => h.static_neg s hs t ht z ⟨hz.1, hball hz.2⟩, h.end_zero⟩
  · exact FlatChartData.crossing_shift (hdata m) (x' := GLUA.timeShift t x) hx
      (GLUA.timeShift_mem_strip_iff.2 hx) rfl (hball hw)
  · filter_upwards [eventually_all.2 fun m => eventually_ge_atTop (R₁ m),
      eventually_all.2 fun m => eventually_ge_atTop (R₂ m)] with r₀ h₁ h₂
    exact ⟨fun m x hx hxr q hq w hw => hR₁ m x hx
        (by rw [one_mul]; exact (h₁ m).trans hxr) q hq w hw,
      fun m x hx hxr q hq w hw => hR₂ m x hx
        (by linarith [h₂ m, mem_Iic.1 hxr]) q hq w hw⟩

end Neck

namespace CurveModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The reference is in both domains.**  A section with readings below a radius of the neck not
above that of the model is, at the parameter of the reference, in the domain of the glued
equation, and its components at any charts are in that of the neck. -/
theorem mem_gluedDomain_neckDomain (hp : 2 < p) (hp' : p ≠ ⊤) (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
    (ξ : (M.cover.system hv hL).sections p) {c ρ₀ : ℝ} (hc₀ : c < ρ₀) (hρ : ρ₀ ≤ M.radius)
    (hξ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv hL) p ξ.1 i) x‖ ≤ c)
    {γ : Type*} [Fintype γ] (ch : γ ↪ Fin M.cover.size) :
    (M.base, ξ.1) ∈ gluedDomain (M.cover.reading hv hL) M.domain (fun _ => M.radius) ∧
      (fun m => ξ.1 (ch m)) ∈
        Gluing.neckDomain (univ : Set NeckParam) (fun _ : γ => ρ₀) :=
  ⟨mem_gluedDomain_of_bound M.isOpen_domain.2 (fun _ => hc₀.trans_le hρ) hξ,
    fun m => ⟨trivial, c, hc₀, M.cover.norm_rep_le_of_reading hv hL hp hp' ξ (hξ (ch m))⟩⟩

end CurveModel

end BorderedFloer.Strips
