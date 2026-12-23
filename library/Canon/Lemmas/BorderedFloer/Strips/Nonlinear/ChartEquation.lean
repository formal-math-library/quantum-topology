/-
The coefficients of the equation of nearby maps in one chart of the source.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.DeformedLead
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Frames

/-!
# The equation in one chart

In a chart of the source a map near a given map `A` is a section in fibre coordinates along it,
and the equation of a curve on the source deformed by a model of the projection, for a family of
structures, becomes an equation on the strip with smooth coefficients.  Cut off to the standard
one outside the chart, these coefficients are smooth on the whole strip, static far up and down,
and at the undeformed parameter a complex structure.

## Main definitions

* `BorderedFloer.Strips.equationLead`: the coefficient for a family of structures.
* `BorderedFloer.Strips.chartLead`, `BorderedFloer.Strips.chartZero`: the coefficients in the
  fibre coordinates, cut off.

## Main results

* `BorderedFloer.Strips.FlatChartData.isSmoothStripCoeff`: smooth static coefficients.
* `BorderedFloer.Strips.FlatChartData.chartLead_sq`: at the undeformed parameter.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedRiemannSurface
open StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {P B : Type*}

/-- The coefficient of maps that follow one of the paths `J` on a source with projection `F`, the
parameters being that of the path and that of the projection. -/
def equationLead (c : OpenPartialHomeomorph H.Surface ℂ)
    (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (F : B → ℂ → ℂ) : TR.LeadCoeff 1 (P × B) :=
  fun x z => deformedCoeff c (J z.1.1) F x (z.1.2, z.2)

/-- The leading coefficient in fibre coordinates, cut off by `χ`. -/
def chartLead (c : OpenPartialHomeomorph H.Surface ℂ) (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)
    (F : B → ℂ → ℂ) (E : ℂ → ℂ → ℂ) (A : ℝ × ℝ → ℂ) (χ : ℝ × ℝ → ℝ) (c₀ : P × B) :
    TR.LeadCoeff 1 (P × B) :=
  extendLead χ c₀ (pullLead (fibreChart E A) (equationLead c J F))

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The term of order zero in fibre coordinates within `W`, cut off by `χ`. -/
def chartZero (c : OpenPartialHomeomorph H.Surface ℂ) (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)
    (F : B → ℂ → ℂ) (E : ℂ → ℂ → ℂ) (A : ℝ × ℝ → ℂ) (W : Set (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ) :
    TR.ZeroCoeff 1 (P × B) :=
  extendZero χ (pullZero (strip ∩ W) (fibreChart E A) (equationLead c J F))

variable (H) in
/-- A chart of the source read in a flat chart: the flat chart `c` with an exponential map `E`,
the map `A`, the part `W` of the plane, the cut-off `χ`, the model `F` of the projection and the
family `J` of structures with the domains `U₀`, `U₁` of their parameters, of which `c₀` is one
that does not deform the projection; beyond `R` all is static. -/
structure FlatChartData (c : OpenPartialHomeomorph H.Surface ℂ) (V : Set H.Surface)
    (J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (U₀ : Set P) (F : B → ℂ → ℂ) (U₁ : Set B)
    (c₀ : P × B) (E : ℂ → ℂ → ℂ) (ρ : ℝ) (A : ℝ × ℝ → ℂ) (W : Set (ℝ × ℝ)) (χ : ℝ × ℝ → ℝ)
    (R : ℝ) : Prop where
  /-- The chart is flat. -/
  flat : IsFlatChart H c
  /-- It keeps the orientation. -/
  oriented : ∀ q ∈ c.source, 0 ≤ CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c q)
  /-- The family of structures is smooth. -/
  smooth_family : ∀ x₀, ContDiffOn ℝ ∞
    (fun q : P × (ℝ × ℂ) => PathCoefficients.coefficients (J q.1) x₀ q.2)
    (U₀ ×ˢ PathSpace.chartDomain ℂ x₀)
  /-- The first structure is split over `V`. -/
  split : J c₀.1 ∈ H.structuresSplitOver V
  /-- The domains are open. -/
  isOpen_param : IsOpen U₀ ∧ IsOpen U₁ ∧ c₀.1 ∈ U₀ ∧ c₀.2 ∈ U₁
  /-- The model is smooth. -/
  smooth_model : ContDiff ℝ ∞ fun q : B × ℂ => F q.1 q.2
  /-- So is the structure it induces. -/
  smooth_structure : ∀ b ∈ U₁, ∀ x ∈ strip ∩ W,
    ContDiffAt ℝ ∞ (fun q : B × ℂ => pulledStructure (F q.1) q.2) (b, toC x)
  /-- The deformed projection stays over the strip. -/
  re_mem : ∀ b ∈ U₁, ∀ x ∈ strip ∩ W, (F b (toC x)).re ∈ Icc (0 : ℝ) 1
  /-- The first one is holomorphic. -/
  holomorphic : ∀ x ∈ strip ∩ W, wirtingerBar (F c₀.2) (toC x) = 0
  /-- The radius is positive. -/
  radius_pos : 0 < ρ
  /-- The part of the plane is open. -/
  isOpen_part : IsOpen W
  /-- The map is smooth there. -/
  smooth_map : ContDiffOn ℝ ∞ A (strip ∩ W)
  /-- The exponential map is smooth along it, stays in the chart, is invertible in the fibre and
  keeps the orientation. -/
  exponential : ∃ (O : Set (ℂ × ℂ)) (K : Set ℂ), MapsTo A (strip ∩ W) K ∧ K ×ˢ ball 0 ρ ⊆ O ∧
    ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => E q.1 q.2) O ∧ ∀ q ∈ O, E q.1 q.2 ∈ c.target ∧
      DifferentiableAt ℝ (E q.1) q.2 ∧ 0 < CPT.planeDet (fderiv ℝ (E q.1) q.2) ∧
        (fderiv ℝ (E q.1) q.2).IsInvertible
  /-- The cut-off is smooth with values between zero and one and carried by the part. -/
  cutoff : ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ tsupport χ ∩ strip ⊆ W
  /-- It is static far up and down. -/
  cutoff_static : ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ t, R < t → χ (s, t) = χ (s, R + 1)) ∧ ∀ t, t < -R → χ (s, t) = χ (s, -(R + 1))
  /-- Far up the map is a constant fixed by the exponential map. -/
  static_top : ∃ a, E a 0 = a ∧ ∀ x ∈ strip ∩ W, R < x.2 → A x = a
  /-- So far down. -/
  static_bot : ∃ a, E a 0 = a ∧ ∀ x ∈ strip ∩ W, x.2 < -R → A x = a
  /-- Far up and down nothing is deformed. -/
  model_static : ∀ x ∈ strip ∩ W, R < |x.2| → ∀ b ∈ U₁,
    wirtingerBar (F b) (toC x) = 0 ∧ (F b (toC x)).re = x.1

namespace FlatChartData

variable {c : OpenPartialHomeomorph H.Surface ℂ} {V : Set H.Surface}
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {F : B → ℂ → ℂ} {U₁ : Set B}
  {c₀ : P × B} {E : ℂ → ℂ → ℂ} {ρ : ℝ} {A : ℝ × ℝ → ℂ} {W : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} {R : ℝ}
  (h : FlatChartData H c V J U₀ F U₁ c₀ E ρ A W χ R)
include h

/-- The chart is in the maximal atlas. -/
theorem mem_maximalAtlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  c.mem_maximalAtlas_of_contMDiffOn h.flat.smooth h.flat.smooth_symm

/-- The part of the strip has unique derivatives. -/
theorem uniqueDiffOn : UniqueDiffOn ℝ (strip ∩ W) :=
  ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter h.isOpen_part

/-- The coordinates are smooth, invertible in the fibre and stay in the chart. -/
theorem fibre_facts :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 1 → ℂ) => fibreChart E A q.1 q.2)
        ((strip ∩ W) ×ˢ ball 0 ρ) ∧
      ∀ x ∈ strip ∩ W, ∀ v ∈ ball (0 : Fin 1 → ℂ) ρ,
        (fderiv ℝ (fibreChart E A x) v).IsInvertible ∧
          scalarEquiv (fibreChart E A x v) ∈ c.target := by
  obtain ⟨O, K, hA, hK, hEs, hE⟩ := h.exponential
  refine ⟨contDiffOn_fibreChart hEs hK hA h.smooth_map, fun x hx v hv => ?_⟩
  obtain ⟨h1, h2, -, h4⟩ := hE _ (fibreChart_mem hK hA hx hv)
  exact ⟨isInvertible_fderiv_fibreChart h2 h4, by rw [scalarEquiv_fibreChart]; exact h1⟩

/-- The coefficient for the family is smooth. -/
theorem contDiffOn_equationLead : ContDiffOn ℝ ∞
    (fun q : (ℝ × ℝ) × (P × B) × (Fin 1 → ℂ) => equationLead c J F q.1 q.2)
    ((strip ∩ W) ×ˢ (U₀ ×ˢ U₁) ×ˢ (scalarEquiv ⁻¹' c.target)) :=
  contDiffOn_deformedCoeff h.mem_maximalAtlas h.smooth_family h.smooth_model h.smooth_structure
    h.re_mem

/-- Far up and down the coefficient is that of the path at the abscissa. -/
theorem equationLead_static {x : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hR : R < |x.2|)
    {q : (P × B) × (Fin 1 → ℂ)} (hq : q.1.2 ∈ U₁) :
    equationLead c J F x q = scalarEquiv.symm.toContinuousLinearMap.comp
      ((chartCoeff c (fun _ => J q.1.1 x.1) (0, scalarEquiv q.2)).comp
        scalarEquiv.toContinuousLinearMap) := by
  obtain ⟨h1, h2⟩ := h.model_static x hx hR _ hq
  rw [equationLead, deformedCoeff_of_holomorphic c (J q.1.1) h1, h2]

/-- The reference parameter gives complex structures turning one upwards. -/
theorem pullLead_facts {x : ℝ × ℝ} (hx : x ∈ strip ∩ W) {v : Fin 1 → ℂ} (hv : v ∈ ball 0 ρ) :
    (∀ w, pullLead (fibreChart E A) (equationLead c J F) x (c₀, v)
        (pullLead (fibreChart E A) (equationLead c J F) x (c₀, v) w) = -w) ∧
      0 < (pullLead (fibreChart E A) (equationLead c J F) x (c₀, v) (fun _ => 1) 0).im := by
  obtain ⟨-, hP⟩ := h.fibre_facts
  obtain ⟨O, K, hA, hK, -, hE⟩ := h.exponential
  obtain ⟨-, h2, h3, h4⟩ := hE _ (fibreChart_mem hK hA hx hv)
  obtain ⟨hinv, hmem⟩ := hP x hx v hv
  have hhol := h.holomorphic x hx
  have hre := h.re_mem _ h.isOpen_param.2.2.2 x hx
  have hsq : ∀ w, equationLead c J F x (c₀, fibreChart E A x v)
      (equationLead c J F x (c₀, fibreChart E A x v) w) = -w :=
    deformedCoeff_sq h.mem_maximalAtlas h.split.1 hhol hre hmem
  refine ⟨pullLead_sq hinv hsq, pullLead_fibreChart_pos h2 h4 h3 hsq ?_⟩
  exact deformedCoeff_pos h.mem_maximalAtlas ⟨J c₀.1, h.split⟩ hhol hre hmem
    (h.oriented _ (c.map_target hmem))

/-- Where the map is constant near `x` the term of order zero depends on the abscissa alone. -/
theorem pullZero_congr_static {x y : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hy : y ∈ strip ∩ W)
    (hxy : x.1 = y.1) {a : ℂ} (hax : ∀ᶠ z in 𝓝[strip ∩ W] x, A z = a)
    (hay : ∀ᶠ z in 𝓝[strip ∩ W] y, A z = a) {z : (P × B) × (Fin 1 → ℂ)}
    (hz : z.2 ∈ ball 0 ρ)
    (hj : equationLead c J F x (z.1, fibreChart E A x z.2) =
      equationLead c J F y (z.1, fibreChart E A x z.2)) :
    pullZero (strip ∩ W) (fibreChart E A) (equationLead c J F) x z =
      pullZero (strip ∩ W) (fibreChart E A) (equationLead c J F) y z := by
  obtain ⟨O, K, hA, hK, -, hE⟩ := h.exponential
  have hAx : A x = a := hax.self_of_nhdsWithin hx
  have hfib : fibreChart E A x = fibreChart E A y := funext fun η => by
    simp only [fibreChart, hAx, hay.self_of_nhdsWithin hy, hxy]
  set g : ℝ → (Fin 1 → ℂ) := fun s => scalarEquiv.symm (E a (frame s * scalarEquiv z.2))
  have hg : DifferentiableAt ℝ g x.1 := by
    have hd := (hE _ (fibreChart_mem hK hA hx hz)).2.1
    rw [hAx] at hd
    exact scalarEquiv.symm.differentiableAt.comp x.1 (hd.comp x.1
      (((contDiff_frame.differentiable (by simp)) x.1).mul_const _))
  have hD : ∀ w ∈ strip ∩ W, w.1 = x.1 → (∀ᶠ z in 𝓝[strip ∩ W] w, A z = a) →
      fderivWithin ℝ (fun w => fibreChart E A w z.2) (strip ∩ W) w =
        (fderiv ℝ g x.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    intro w hw hw1 hev
    have hev' : (fun w => fibreChart E A w z.2) =ᶠ[𝓝[strip ∩ W] w] g ∘ Prod.fst :=
      hev.mono fun u hu => by simp [fibreChart, g, hu]
    rw [hev'.fderivWithin_eq_of_mem hw]
    exact ((hw1 ▸ hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g x.1) w.1).comp w
      hasFDerivAt_fst).hasFDerivWithinAt.fderivWithin (h.uniqueDiffOn w hw)
  simp only [pullZero, hD x hx rfl hax, hD y hy hxy.symm hay, hj, ← hfib]

/-- Far up and down the coefficients of the chart are static. -/
theorem pulled_static {x y : ℝ × ℝ} (hx : x ∈ strip ∩ W) (hy : y ∈ strip ∩ W) (hxy : x.1 = y.1)
    (hR : R < x.2 ∧ R < y.2 ∨ x.2 < -R ∧ y.2 < -R) {z : (P × B) × (Fin 1 → ℂ)}
    (hz : z ∈ (U₀ ×ˢ U₁) ×ˢ ball 0 ρ) :
    pullLead (fibreChart E A) (equationLead c J F) x z =
        pullLead (fibreChart E A) (equationLead c J F) y z ∧
      pullZero (strip ∩ W) (fibreChart E A) (equationLead c J F) x z =
        pullZero (strip ∩ W) (fibreChart E A) (equationLead c J F) y z := by
  obtain ⟨a, hax, hay⟩ : ∃ a, (∀ᶠ z in 𝓝[strip ∩ W] x, A z = a) ∧
      ∀ᶠ z in 𝓝[strip ∩ W] y, A z = a := by
    rcases hR with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · obtain ⟨a, -, ha⟩ := h.static_top
      refine ⟨a, ?_, ?_⟩ <;>
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const continuous_snd).mem_nhds (by assumption))] with w hw hw'
        exact ha w hw hw'
    · obtain ⟨a, -, ha⟩ := h.static_bot
      refine ⟨a, ?_, ?_⟩ <;>
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_snd continuous_const).mem_nhds (by assumption))] with w hw hw'
        exact ha w hw hw'
  have hfib : fibreChart E A x = fibreChart E A y := funext fun η => by
    simp only [fibreChart, hax.self_of_nhdsWithin hx, hay.self_of_nhdsWithin hy, hxy]
  have habs : R < |x.2| ∧ R < |y.2| := by
    rcases hR with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.trans_le (le_abs_self _), h2.trans_le (le_abs_self _)⟩
    · constructor <;> linarith [neg_abs_le x.2, neg_abs_le y.2]
  have hj : ∀ w, equationLead c J F x (z.1, w) = equationLead c J F y (z.1, w) := fun w => by
    rw [h.equationLead_static (q := (z.1, w)) hx habs.1 hz.1.2,
      h.equationLead_static (q := (z.1, w)) hy habs.2 hz.1.2, hxy]
  exact ⟨by simp only [pullLead, hfib, hj],
    h.pullZero_congr_static hx hy hxy hax hay hz.2 (hj _)⟩

/-- **The coefficients are smooth and static.** -/
theorem isSmoothStripCoeff :
    TR.IsSmoothStripCoeff (U₀ ×ˢ U₁) ρ (R + 1) (chartLead c J F E A χ c₀)
      (chartZero c J F E A W χ) := by
  obtain ⟨hPs, hP⟩ := h.fibre_facts
  obtain ⟨hU₀, hU₁, hc₀, hc₁⟩ := h.isOpen_param
  have hT : ∀ x ∈ strip ∩ W, ∀ v ∈ ball (0 : Fin 1 → ℂ) ρ,
      fibreChart E A x v ∈ scalarEquiv ⁻¹' c.target := fun x hx v hv => (hP x hx v hv).2
  have hinv : ∀ x ∈ strip ∩ W, ∀ v ∈ ball (0 : Fin 1 → ℂ) ρ,
      (fderiv ℝ (fibreChart E A x) v).IsInvertible := fun x hx v hv => (hP x hx v hv).1
  have hW : ∀ {y : ℝ × ℝ}, y ∈ strip → χ y ≠ 0 → y ∈ strip ∩ W := fun hy hne =>
    ⟨hy, h.cutoff.2.2 ⟨subset_tsupport _ hne, hy⟩⟩
  refine isSmoothStripCoeff_extend h.isOpen_part h.cutoff.1 h.cutoff.2.1 h.cutoff.2.2
    (show c₀ ∈ U₀ ×ˢ U₁ from ⟨hc₀, hc₁⟩) (fun x hx v hv => (h.pullLead_facts hx hv).1)
    (fun x hx v hv => (h.pullLead_facts hx hv).2) (hU₀.prod hU₁) h.radius_pos
    (contDiffOn_pullLead h.uniqueDiffOn isOpen_ball hPs hinv hT h.contDiffOn_equationLead)
    (contDiffOn_pullZero h.uniqueDiffOn isOpen_ball hPs hinv hT h.contDiffOn_equationLead)
    (fun s hs t ht => ?_) (fun s hs t ht => ?_) fun x hx hR hne q hq => ?_
  · have hχ := (h.cutoff_static s hs).1 t (by linarith)
    refine ⟨hχ, fun hne z hz => ?_⟩
    have hne' : χ (s, t) ≠ 0 := hχ ▸ hne
    exact h.pulled_static (hW ⟨hs, trivial⟩ hne') (hW ⟨hs, trivial⟩ hne) rfl
      (.inl ⟨show R < t by linarith, show R < R + 1 by linarith⟩) hz
  · have hχ := (h.cutoff_static s hs).2 t (by linarith)
    refine ⟨hχ, fun hne z hz => ?_⟩
    have hne' : χ (s, t) ≠ 0 := hχ ▸ hne
    exact h.pulled_static (hW ⟨hs, trivial⟩ hne') (hW ⟨hs, trivial⟩ hne) rfl
      (.inr ⟨show t < -R by linarith, show -(R + 1) < -R by linarith⟩) hz
  · have hx' := hW hx hne
    have hq' : R < x.2 ∨ x.2 < -R := by
      rcases lt_abs.1 (show R < |x.2| by linarith) with h0 | h0
      exacts [.inl h0, .inr (by linarith)]
    rcases hq' with h0 | h0
    · obtain ⟨a, ha, hAa⟩ := h.static_top
      refine pullZero_fibreChart_eq_zero hx' ?_ ha q
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_snd).mem_nhds h0)] with y hy hy'
      exact hAa y hy hy'
    · obtain ⟨a, ha, hAa⟩ := h.static_bot
      refine pullZero_fibreChart_eq_zero hx' ?_ ha q
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_snd continuous_const).mem_nhds h0)] with y hy hy'
      exact hAa y hy hy'

/-- At the reference parameter the leading coefficient is a complex structure that turns one
upwards. -/
theorem chartLead_sq {x : ℝ × ℝ} (hx : x ∈ strip) {v : Fin 1 → ℂ} (hv : v ∈ ball 0 ρ) :
    (∀ w, chartLead c J F E A χ c₀ x (c₀, v) (chartLead c J F E A χ c₀ x (c₀, v) w) = -w) ∧
      0 < (chartLead c J F E A χ c₀ x (c₀, v) (fun _ => 1) 0).im :=
  extendLead_sq (a := pullLead (fibreChart E A) (equationLead c J F)) (c₀ := c₀) (W := W) (ρ := ρ)
    h.cutoff.2.1 h.cutoff.2.2 (fun _ hx _ hv => (h.pullLead_facts hx hv).1)
    (fun _ hx _ hv => (h.pullLead_facts hx hv).2) hx hv

end FlatChartData

end BorderedFloer.Strips
