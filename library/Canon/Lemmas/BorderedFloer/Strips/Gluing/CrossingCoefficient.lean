/-
The coefficient of the neck at a crossing.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ChartEquation

/-!
# The coefficient at a crossing

Far along an end a chart of a level reads along a constant and the projection is the coordinate.
So its coefficients there are those of the constant map at the crossing in the flat chart and with
the exponential map: the coefficients of a neck, which do not depend on the time and not on which
of two levels gives them.

## Main definitions

* `BorderedFloer.Strips.crossingLead`, `BorderedFloer.Strips.crossingZero`: the coefficients.

## Main results

* `BorderedFloer.Strips.FlatChartData.crossing`: the data of the constant map.
* `BorderedFloer.Strips.FlatChartData.crossing_shift`: they do not depend on the time.
* `BorderedFloer.Strips.FlatChartData.eq_crossing`: the coefficients of a chart far along an end.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedRiemannSurface
open StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The parameters of a neck: none. -/
abbrev NeckParam : Type := (Fin 0 → ℝ) × (Fin 0 → ℝ)

/-- The leading coefficient of the maps near the constant map at the origin of a chart. -/
def crossingLead (c : OpenPartialHomeomorph H.Surface ℂ)
    (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (E : ℂ → ℂ → ℂ) : TR.LeadCoeff 1 NeckParam :=
  chartLead c (fun _ => J) (fun _ z => z) E (fun _ => 0) (fun _ => 1) 0

/-- Their term of order zero. -/
def crossingZero (c : OpenPartialHomeomorph H.Surface ℂ)
    (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (E : ℂ → ℂ → ℂ) : TR.ZeroCoeff 1 NeckParam :=
  chartZero c (fun _ => J) (fun _ z => z) E (fun _ => 0) univ (fun _ => 1)

namespace FlatChartData

variable {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B]
  [NormedSpace ℝ B] {c : OpenPartialHomeomorph H.Surface ℂ} {V : Set H.Surface}
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {F : B → ℂ → ℂ} {U₁ : Set B}
  {c₀ : P × B} {E : ℂ → ℂ → ℂ} {ρ : ℝ} {A : ℝ × ℝ → ℂ} {W : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} {R : ℝ}
  (h : FlatChartData H c V J U₀ F U₁ c₀ E ρ A W χ R)
include h

/-- The derivative along the strip of the coordinates where the map is the constant `a`. -/
theorem fderivWithin_fibreChart_static {x : ℝ × ℝ} (hx : x ∈ strip ∩ W) {a : ℂ}
    (hax : ∀ᶠ w in 𝓝[strip ∩ W] x, A w = a) {v : Fin 1 → ℂ} (hv : v ∈ ball 0 ρ) :
    fderivWithin ℝ (fun w => fibreChart E A w v) (strip ∩ W) x =
      (fderiv ℝ (fun s => scalarEquiv.symm (E a (frame s * scalarEquiv v))) x.1).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
  obtain ⟨O, K, hA, hK, -, hE⟩ := h.exponential
  have hg : DifferentiableAt ℝ (fun s => scalarEquiv.symm (E a (frame s * scalarEquiv v))) x.1 := by
    have hd := (hE _ (fibreChart_mem hK hA hx hv)).2.1
    rw [hax.self_of_nhdsWithin hx] at hd
    exact scalarEquiv.symm.differentiableAt.comp x.1 (hd.comp x.1
      (((contDiff_frame.differentiable (by simp)) x.1).mul_const _))
  have hev : (fun w => fibreChart E A w v) =ᶠ[𝓝[strip ∩ W] x]
      (fun s => scalarEquiv.symm (E a (frame s * scalarEquiv v))) ∘ Prod.fst :=
    hax.mono fun u hu => by simp [fibreChart, hu]
  rw [hev.fderivWithin_eq_of_mem hx]
  exact (hg.hasFDerivAt.comp x hasFDerivAt_fst).hasFDerivWithinAt.fderivWithin
    (h.uniqueDiffOn x hx)

/-- **Static coefficients of two charts agree** when the constants, the exponential maps near them
and the structures do. -/
theorem static_eq {P' B' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    [NormedAddCommGroup B'] [NormedSpace ℝ B'] {J' : P' → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    {U₀' : Set P'} {F' : B' → ℂ → ℂ} {U₁' : Set B'} {c₀' : P' × B'} {E' : ℂ → ℂ → ℂ} {ρ' : ℝ}
    {A' : ℝ × ℝ → ℂ} {W' : Set (ℝ × ℝ)} {χ' : ℝ × ℝ → ℝ} {R' : ℝ}
    (h' : FlatChartData H c V J' U₀' F' U₁' c₀' E' ρ' A' W' χ' R')
    {x x' : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hx' : x' ∈ strip ∩ W') (hxx : x'.1 = x.1)
    (hR : R < |x.2|) (hR' : R' < |x'.2|) {a : ℂ} (hax : ∀ᶠ w in 𝓝[strip ∩ W] x, A w = a)
    (hax' : ∀ᶠ w in 𝓝[strip ∩ W'] x', A' w = a) (hχ : χ x = 1) (hχ' : χ' x' = 1)
    {r : ℝ} (hr : r ≤ ρ) (hr' : r ≤ ρ') (hE : ∀ w ∈ ball (0 : ℂ) r, E' a w = E a w)
    {q : P × B} (hq : q.2 ∈ U₁) {q' : P' × B'} (hq' : q'.2 ∈ U₁')
    (hJ : J' q'.1 x.1 = J q.1 x.1) {v : Fin 1 → ℂ} (hv : v ∈ ball 0 r) :
    chartLead c J' F' E' A' χ' c₀' x' (q', v) = chartLead c J F E A χ c₀ x (q, v) ∧
      chartZero c J' F' E' A' W' χ' x' (q', v) = chartZero c J F E A W χ x (q, v) := by
  have hvρ : v ∈ ball (0 : Fin 1 → ℂ) ρ := ball_subset_ball hr hv
  have hvρ' : v ∈ ball (0 : Fin 1 → ℂ) ρ' := ball_subset_ball hr' hv
  have hAx := hax.self_of_nhdsWithin hx
  have hAx' := hax'.self_of_nhdsWithin hx'
  have hfr : ∀ w ∈ ball (0 : Fin 1 → ℂ) r, ∀ s : ℝ, frame s * scalarEquiv w ∈ ball (0 : ℂ) r :=
    fun w hw s => mem_ball_zero_iff.2 (by rw [norm_frame_mul]; exact mem_ball_zero_iff.1 hw)
  have hP : fibreChart E' A' x' =ᶠ[𝓝 v] fibreChart E A x :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) fun w hw => by
      simp [fibreChart, hAx, hAx', hxx, hE _ (hfr w hw x.1)]
  have hg : fderiv ℝ (fun s => scalarEquiv.symm (E' a (frame s * scalarEquiv v))) x.1 =
      fderiv ℝ (fun s => scalarEquiv.symm (E a (frame s * scalarEquiv v))) x.1 :=
    Filter.EventuallyEq.fderiv_eq
      (Eventually.of_forall fun s : ℝ => congrArg scalarEquiv.symm (hE _ (hfr v hv s)))
  have hj : equationLead c J' F' x' (q', fibreChart E' A' x' v) =
      equationLead c J F x (q, fibreChart E A x v) := by
    rw [h'.equationLead_static (q := (q', fibreChart E' A' x' v)) hx' hR' hq',
      h.equationLead_static (q := (q, fibreChart E A x v)) hx hR hq, hxx, hP.eq_of_nhds]
    simp only [hJ]
  obtain ⟨e1, e2⟩ := extend_of_one (c₀ := c₀) (z := (q, v))
    (a := pullLead (fibreChart E A) (equationLead c J F))
    (b := pullZero (strip ∩ W) (fibreChart E A) (equationLead c J F)) hχ
    fun w => (h.pullLead_facts hx hvρ).1 w
  obtain ⟨e1', e2'⟩ := extend_of_one (c₀ := c₀') (z := (q', v))
    (a := pullLead (fibreChart E' A') (equationLead c J' F'))
    (b := pullZero (strip ∩ W') (fibreChart E' A') (equationLead c J' F')) hχ'
    fun w => (h'.pullLead_facts hx' hvρ').1 w
  refine ⟨(e1'.trans ?_).trans e1.symm, (e2'.trans ?_).trans e2.symm⟩
  · simp only [pullLead, hP.fderiv_eq, hj]
  · simp only [pullZero, hP.fderiv_eq, hj, h.fderivWithin_fibreChart_static hx hax hvρ,
      h'.fderivWithin_fibreChart_static hx' hax' hvρ', hg, hxx]

omit h in
/-- The identity does not deform the standard structure. -/
theorem wirtingerBar_id (z : ℂ) : wirtingerBar (fun w : ℂ => w) z = 0 :=
  (wirtinger_of_differentiableAt differentiableAt_id).2

omit h in
/-- The identity pulls the standard structure back to itself. -/
theorem contDiffAt_pulledStructure_id (q : B × ℂ) :
    ContDiffAt ℝ ∞ (fun q : B × ℂ => pulledStructure (fun w : ℂ => w) q.2) q :=
  (contDiffAt_const (c := pulledStructure (fun w : ℂ => w) q.2)).congr_of_eventuallyEq
    (Eventually.of_forall fun p => by
      simp only [pulledStructure, wirtingerBar_id,
        (wirtinger_of_differentiableAt differentiableAt_fun_id).1, deriv_id''])

/-- **The data of the constant map**, where the map takes the value zero. -/
theorem crossing (hzero : ∃ x ∈ strip ∩ W, A x = 0) (hfix : E 0 0 = 0) :
    FlatChartData H c V (fun _ : Fin 0 → ℝ => J c₀.1) univ (fun (_ : Fin 0 → ℝ) z => z) univ
      (0 : NeckParam) E ρ (fun _ => 0) univ (fun _ => 1) (-1) where
  flat := h.flat
  oriented := h.oriented
  smooth_family x₀ := by
    refine ((h.smooth_family x₀).comp ((contDiff_const (c := c₀.1)).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨h.isOpen_param.2.2.1, hq.2⟩).congr fun q _ => rfl
  split := h.split
  isOpen_param := ⟨isOpen_univ, isOpen_univ, trivial, trivial⟩
  smooth_model := contDiff_snd
  smooth_structure _ _ _ _ := contDiffAt_pulledStructure_id _
  re_mem _ _ x hx := by simpa [Complex.equivRealProdCLM_symm_apply] using hx.1.1
  holomorphic _ _ := wirtingerBar_id _
  radius_pos := h.radius_pos
  isOpen_part := isOpen_univ
  smooth_map := contDiffOn_const
  exponential := by
    obtain ⟨O, K, hA, hK, hEs, hE⟩ := h.exponential
    obtain ⟨y, hy, hy0⟩ := hzero
    exact ⟨O, K, fun x _ => show (0 : ℂ) ∈ K from hy0 ▸ hA hy, hK, hEs, hE⟩
  cutoff := ⟨contDiff_const, fun _ =>
    ⟨zero_le_one, le_rfl⟩, inter_subset_left.trans (subset_univ _)⟩
  cutoff_static _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  static_top := ⟨0, hfix, fun _ _ _ => rfl⟩
  static_bot := ⟨0, hfix, fun _ _ _ => rfl⟩
  model_static _ _ _ _ _ := ⟨wirtingerBar_id _, by simp [Complex.equivRealProdCLM_symm_apply]⟩

omit h in
/-- **The coefficients of the constant map do not depend on the time.** -/
theorem crossing_shift {J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (h₀ : FlatChartData H c V (fun _ : Fin 0 → ℝ => J₀) univ (fun (_ : Fin 0 → ℝ) z => z) univ
      (0 : NeckParam) E ρ (fun _ => 0) univ (fun _ => 1) (-1))
    {x x' : ℝ × ℝ} (hx : x ∈ strip) (hx' : x' ∈ strip) (hxx : x'.1 = x.1) {v : Fin 1 → ℂ}
    (hv : v ∈ ball 0 ρ) :
    crossingLead c J₀ E x' (0, v) = crossingLead c J₀ E x (0, v) ∧
      crossingZero c J₀ E x' (0, v) = crossingZero c J₀ E x (0, v) :=
  h₀.static_eq h₀ ⟨hx, trivial⟩ ⟨hx', trivial⟩ hxx
    (lt_of_lt_of_le (by norm_num) (abs_nonneg _)) (lt_of_lt_of_le (by norm_num) (abs_nonneg _))
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl) rfl rfl le_rfl le_rfl
    (fun _ _ => rfl) trivial trivial rfl hv

/-- **Far along an end** a chart whose map is constantly zero there has the coefficients of the
constant map, for any exponential map that agrees with its own near zero. -/
theorem eq_crossing {J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {E₀ : ℂ → ℂ → ℂ} {ρ₀ : ℝ}
    (h₀ : FlatChartData H c V (fun _ : Fin 0 → ℝ => J₀) univ (fun (_ : Fin 0 → ℝ) z => z) univ
      (0 : NeckParam) E₀ ρ₀ (fun _ => 0) univ (fun _ => 1) (-1))
    {x : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hR : R < |x.2|)
    (hax : ∀ᶠ w in 𝓝[strip ∩ W] x, A w = 0) (hχ : χ x = 1) {r : ℝ} (hr : r ≤ ρ) (hr₀ : r ≤ ρ₀)
    (hE : ∀ w ∈ ball (0 : ℂ) r, E₀ 0 w = E 0 w) {q : P × B} (hq : q.2 ∈ U₁)
    (hJ : J₀ x.1 = J q.1 x.1) {v : Fin 1 → ℂ} (hv : v ∈ ball 0 r) :
    chartLead c J F E A χ c₀ x (q, v) = crossingLead c J₀ E₀ x (0, v) ∧
      chartZero c J F E A W χ x (q, v) = crossingZero c J₀ E₀ x (0, v) :=
  (h.static_eq h₀ hx ⟨hx.1, trivial⟩ rfl hR (lt_of_lt_of_le (by norm_num) (abs_nonneg _)) hax
    (Eventually.of_forall fun _ => rfl) hχ rfl hr hr₀ hE hq (q' := (0 : NeckParam)) trivial hJ
    hv).imp Eq.symm Eq.symm

end FlatChartData

end BorderedFloer.Strips
