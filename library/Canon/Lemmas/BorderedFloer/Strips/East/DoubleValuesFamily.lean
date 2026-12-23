/-
The values on two merging sheets as functions of the numbers, the family and the point.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleDiscReadings
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueValues

/-!
# The values on two merging sheets as functions of the family

The map on the old source and the map on the piece are continuous in the two small numbers, the
family and the point together, as far as their values stay in the chart at the puncture; and over
the centre of the half disc the values on the piece tend to zero with the numbers, whichever of
the two points over a point is taken.

## Main results

* `BorderedFloer.Strips.East.tendsto_pairFunction`: functions of converging pairs converge.
* `BorderedFloer.Strips.East.DoublePair.tendsto_innerValue`: the values on the piece.
* `BorderedFloer.Strips.East.DoublePair.continuousAt_outerCurve`: the map on the old source.
* `BorderedFloer.Strips.East.DoublePair.tendsto_innerValue_centre`: at the centre they tend
  to zero.
-/

open scoped Manifold ContDiff Topology ENNReal ComplexConjugate
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East

/-- The function of a pair is continuous in the pair, uniformly on a disc, and the point. -/
theorem tendsto_pairFunction {α : Type*} {l : Filter α} {η₁ η₂ : α → ℂ → ℂ} {θ₁ θ₂ : ℂ → ℂ}
    {ρ : ℝ} {P Q : α → ℝ} {ζ : α → ℂ} {p q : ℝ} {z : ℂ}
    (hη : ∀ᶠ a in l, DifferentiableOn ℂ (η₁ a) (ball 0 ρ) ∧ DifferentiableOn ℂ (η₂ a) (ball 0 ρ))
    (h₁ : DifferentiableOn ℂ θ₁ (ball 0 ρ)) (h₂ : DifferentiableOn ℂ θ₂ (ball 0 ρ))
    (hlim : ∀ ε > 0, ∀ᶠ a in l, ∀ w ∈ ball (0 : ℂ) ρ,
      ‖η₁ a w - θ₁ w‖ ≤ ε ∧ ‖η₂ a w - θ₂ w‖ ≤ ε)
    (hP : Tendsto P l (𝓝 p)) (hQ : Tendsto Q l (𝓝 q)) (hζ : Tendsto ζ l (𝓝 z)) (hz : z ≠ 0)
    (hρ : ‖doubleCover p q z‖ < ρ) :
    Tendsto (fun a => pairFunction (η₁ a) (η₂ a) (P a) (Q a) (ζ a)) l
      (𝓝 (pairFunction θ₁ θ₂ p q z)) := by
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hρ
  have hn : ball (0 : ℂ) ρ ∈ 𝓝 (doubleCover p q z) :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hρ)
  have hPQ : Tendsto (fun a => ((P a * Q a : ℝ) : ℂ)) l (𝓝 ((p * q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hP.mul hQ)
  have hσ := hPQ.div hζ hz
  have hcov : Tendsto (fun a => doubleCover (P a) (Q a) (ζ a)) l (𝓝 (doubleCover p q z)) :=
    (hζ.add ((Complex.continuous_ofReal.tendsto _).comp (hQ.sub hP))).sub hσ
  -- the function of the limit
  have hd := ((Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) hρ0)).2 (h₁.sub h₂)
    ).differentiableAt
    hn
  have hmain : Tendsto (fun a => pairFunction θ₁ θ₂ (P a) (Q a) (ζ a)) l
      (𝓝 (pairFunction θ₁ θ₂ p q z)) :=
    (((((h₁.differentiableAt hn).continuousAt.tendsto.comp hcov).add
      ((h₂.differentiableAt hn).continuousAt.tendsto.comp hcov)).div_const 2)).add
        (((hd.continuousAt.tendsto.comp hcov).mul (hζ.add hσ)).div_const 2)
  -- the difference is the function of a small pair
  obtain ⟨T, hT⟩ : ∃ T, ‖z‖ < T ∧ ‖((p * q : ℝ) : ℂ) / z‖ < T :=
    ⟨max ‖z‖ ‖((p * q : ℝ) : ℂ) / z‖ + 1, lt_add_of_le_of_pos (le_max_left _ _) one_pos,
      lt_add_of_le_of_pos (le_max_right _ _) one_pos⟩
  have hT0 : 0 < T := (norm_nonneg _).trans_lt hT.1
  refine (hmain.congr_dist ?_)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set c := 1 + 4 / ρ * T with hc
  have hc0 : 0 < c := by positivity
  filter_upwards [hη, hlim (ε / 2 / c) (by positivity),
    hcov.norm.eventually (eventually_lt_nhds hρ), hζ.norm.eventually (eventually_lt_nhds hT.1),
    hσ.norm.eventually (eventually_lt_nhds hT.2), hζ.eventually (eventually_ne_nhds hz)]
    with a hd' hle hw hzT hsT hne
  have hn' : ball (0 : ℂ) ρ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ hρ0
  have hlin : pairFunction (η₁ a) (η₂ a) (P a) (Q a) (ζ a) -
      pairFunction θ₁ θ₂ (P a) (Q a) (ζ a) = pairFunction (fun w => η₁ a w - θ₁ w)
        (fun w => η₂ a w - θ₂ w) (P a) (Q a) (ζ a) := by
    simp only [pairFunction]
    rcases eq_or_ne (doubleCover (P a) (Q a) (ζ a)) 0 with h0 | h0
    · have e1 : DifferentiableAt ℂ (fun w => η₁ a w - η₂ a w) 0 :=
        (hd'.1.sub hd'.2).differentiableAt hn'
      have e2 : DifferentiableAt ℂ (fun w => θ₁ w - θ₂ w) 0 := (h₁.sub h₂).differentiableAt hn'
      have e3 : deriv (fun w => (η₁ a w - θ₁ w) - (η₂ a w - θ₂ w)) 0 =
          deriv (fun w => η₁ a w - η₂ a w) 0 - deriv (fun w => θ₁ w - θ₂ w) 0 := by
        rw [← deriv_fun_sub e1 e2]
        exact congrArg (deriv · 0) (funext fun w => by ring)
      rw [h0, dslope_same, dslope_same, dslope_same, e3]
      ring
    · simp only [dslope_of_ne _ h0, slope_def_field]
      ring
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm, hlin]
  refine (norm_pairFunction_le hρ0 (hd'.1.sub h₁) (hd'.2.sub h₂) hle hw hzT.le hsT.le).trans_lt ?_
  calc ε / 2 / c + 4 * (ε / 2 / c) / ρ * T = ε / 2 / c * c := by rw [hc]; ring
    _ = ε / 2 := div_mul_cancel₀ _ hc0.ne'
    _ < ε := half_lt_self hε

namespace DoublePair

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The image of a closed half disc on a sheet is compact. -/
theorem isCompact_sheet_image (k : Bool) {c : ℝ} (hc : c < D.radius) :
    IsCompact (D.sheet k '' (closedBall (0 : ℂ) c ∩ {w | 0 ≤ w.im})) :=
  ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
      ((D.continuousOn_sheet k).mono (inter_subset_inter_left _ (closedBall_subset_ball hc)))

/-- The values of the families on the half disc depend continuously on the family, uniformly. -/
private theorem norm_sectionValue_sub_le (hp : 2 < p) (hp' : p ≠ ⊤)
    (η η' : Fin M.cover.size → TR.StripSections 1 p) (k : Bool) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) :
    ‖D.sectionValue η k w - D.sectionValue η' k w‖ ≤
      ‖TR.stripEval hp hp' (η (D.chart k)) - TR.stripEval hp hp' (η' (D.chart k))‖ := by
  have hx := mem_strip_of_mem_mergeRegion (D.spec k).radius.2 (planePoint_mem (t₀ := t₀) hw)
  have h := (TR.stripEval hp hp' (η (D.chart k)) -
    TR.stripEval hp hp' (η' (D.chart k))).norm_coe_le_norm (planePoint t₀ w)
  rw [BoundedContinuousFunction.sub_apply, TR.stripEval_apply, TR.stripEval_apply,
    TR.stripClamp_of_mem hx] at h
  refine le_trans ?_ h
  exact norm_le_pi_norm
    (CR.rep (η (D.chart k)) (planePoint t₀ w) - CR.rep (η' (D.chart k)) (planePoint t₀ w)) 0

/-- The readings converge uniformly on the disc. -/
theorem eventually_norm_reading_sub_le (hp : 2 < p) (hp' : p ≠ ⊤) {α : Type*} {l : Filter α}
    {η : α → Fin M.cover.size → TR.StripSections 1 p}
    {η₁ : Fin M.cover.size → TR.StripSections 1 p} (hη : Tendsto η l (𝓝 η₁)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ a in l, ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius,
      ‖D.reading (η a) k w - D.reading η₁ k w‖ ≤ ε := by
  refine eventually_all.2 fun k => ?_
  have hlim := tendsto_iff_norm_sub_tendsto_zero.1
    (((TR.stripEval (d := 1) hp hp').continuous.tendsto _).comp
      (((continuous_apply (D.chart k)).tendsto η₁).comp hη))
  filter_upwards [hlim.eventually (eventually_le_nhds hε)] with a ha w hw
  by_cases hi : 0 ≤ w.im
  · rw [reading, reading, upperReflect_of_nonneg hi, upperReflect_of_nonneg hi,
      add_sub_add_left_eq_sub]
    exact (D.norm_sectionValue_sub_le hp hp' _ _ k ⟨hw, hi⟩).trans ha
  · have hc : conj w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
      ⟨by simpa using hw, show (0 : ℝ) ≤ (conj w).im by rw [Complex.conj_im]; linarith⟩
    simp only [reading, upperReflect, if_neg hi, ← map_sub, Complex.norm_conj,
      add_sub_add_left_eq_sub]
    exact (D.norm_sectionValue_sub_le hp hp' _ _ k hc).trans ha

/-- **The values on the piece are continuous** in the numbers, the family and the point. -/
theorem tendsto_innerValue (hp : 2 < p) (hp' : p ≠ ⊤) {α : Type*} {l : Filter α}
    {S : α → ℝ × ℝ} {η : α → Fin M.cover.size → TR.StripSections 1 p} {ζ : α → ℂ} {s : ℝ × ℝ}
    {η₁ : Fin M.cover.size → TR.StripSections 1 p} {z : ℂ}
    (hd : ∀ᶠ a in l, ∀ k, DifferentiableOn ℂ (D.reading (η a) k) (ball 0 D.cut.rIn))
    (hd₁ : ∀ k, DifferentiableOn ℂ (D.reading η₁ k) (ball 0 D.cut.rIn)) (hS : Tendsto S l (𝓝 s))
    (hη : Tendsto η l (𝓝 η₁)) (hζ : Tendsto ζ l (𝓝 z)) (hzi : 0 ≤ z.im) (hz : z ≠ 0)
    (hc : ‖doubleCover s.1 s.2 z‖ < D.cut.rIn) :
    Tendsto (fun a => D.innerValue (S a) (η a) (ζ a)) l (𝓝 (D.innerValue s η₁ z)) := by
  have hP := (continuous_fst.tendsto s).comp hS
  have hQ := (continuous_snd.tendsto s).comp hS
  have hsub : ball (0 : ℂ) D.cut.rIn ⊆ ball 0 D.radius :=
    ball_subset_ball (D.cut.rIn_lt_rOut.trans D.cut_lt).le
  have hpair : Tendsto (fun a => pairFunction (D.reading (η a) true)
      (fun w => D.reading (η a) false w + (D.reading (η a) true 0 - D.reading (η a) false 0))
      (S a).1 (S a).2 (ζ a)) l (𝓝 (pairFunction (D.reading η₁ true)
      (fun w => D.reading η₁ false w + (D.reading η₁ true 0 - D.reading η₁ false 0))
      s.1 s.2 z)) := by
    refine tendsto_pairFunction (hd.mono fun a ha => ⟨ha true, (ha false).add_const _⟩) (hd₁ true)
      ((hd₁ false).add_const _) (fun ε hε => ?_) hP hQ hζ hz hc
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) D.radius := mem_ball_self (D.spec true).radius.1
    filter_upwards [D.eventually_norm_reading_sub_le hp hp' hη (ε := ε / 3) (by positivity)]
      with a ha w hw
    have h1 := ha true w (hsub hw)
    have h2 := ha false w (hsub hw)
    have h3 := ha true 0 h0
    have h4 := ha false 0 h0
    refine ⟨by linarith, ?_⟩
    have he : D.reading (η a) false w + (D.reading (η a) true 0 - D.reading (η a) false 0) -
        (D.reading η₁ false w + (D.reading η₁ true 0 - D.reading η₁ false 0)) =
        (D.reading (η a) false w - D.reading η₁ false w) +
          ((D.reading (η a) true 0 - D.reading η₁ true 0) -
            (D.reading (η a) false 0 - D.reading η₁ false 0)) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sub_le _ _)).trans ?_)
    linarith
  have hl : Tendsto (fun a => upperPower D.left (ζ a - (S a).1)) l
      (𝓝 (upperPower D.left (z - s.1))) :=
    (continuousAt_upperPower D.exponents.1.le (sub_ofReal_im_nonneg hzi s.1)).tendsto.comp
      (hζ.sub ((Complex.continuous_ofReal.tendsto _).comp hP))
  have hr : Tendsto (fun a => upperPower D.right (ζ a + (S a).2)) l
      (𝓝 (upperPower D.right (z + s.2))) :=
    (continuousAt_upperPower D.exponents.2.1 (z := z + s.2) (by simpa using hzi)).tendsto.comp
      (hζ.add ((Complex.continuous_ofReal.tendsto _).comp hQ))
  have hlo : Tendsto (fun a => (upperPower D.lower (ζ a))⁻¹) l (𝓝 (upperPower D.lower z)⁻¹) :=
    ((differentiableAt_upperPower _ hzi hz).continuousAt.tendsto.comp hζ).inv₀
      (by simp [upperPower_eq_zero_iff, hz])
  exact ((tendsto_const_nhds.add hpair).cexp).mul ((hl.mul hr).mul hlo)

variable [CompactSpace X] [BorderedRiemannSurface X]

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The value in a disc at a moving point is continuous. -/
private theorem continuousAt_discValue_comp {A : Type*} [TopologicalSpace A] (hp : 2 < p)
    (hp' : p ≠ ⊤) {f : A → (ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)} {g : A → ℂ}
    {a₁ : A} (hf : ContinuousAt f a₁) (hg : ContinuousAt g a₁) (k : Bool)
    (hin : ∀ᶠ a in 𝓝 a₁, g a ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im})
    (h1 : |(f a₁).1.1| < ‖g a₁‖ / 8) (h2 : |(f a₁).1.2| < ‖g a₁‖ / 8) :
    ContinuousAt (fun a => D.discValue (f a).1 (f a).2 k (g a)) a₁ := by
  have hc := D.continuousWithinAt_discValue hp hp' (f a₁).1 (f a₁).2 k hin.self_of_nhds h1 h2
  exact Tendsto.comp (f := fun a => (f a, g a)) hc (tendsto_nhdsWithin_iff.2
    ⟨hf.tendsto.prodMk_nhds hg.tendsto, hin.mono fun a ha => ⟨mem_univ _, ha⟩⟩)

omit [CompactSpace X] in
/-- **The map on the old source is continuous** in the numbers, the family and the point, off the
centres and where its values are in the chart. -/
theorem continuousAt_outerCurve (hp : 2 < p) (hp' : p ≠ ⊤)
    {q : (ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)} {r : X}
    (hcurve : ContinuousAt (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X =>
      M.curve a.1 a.2) (q.2, r))
    (hr : ∀ k, r ∈ D.disc k → ‖D.coordOf k r‖ ≤ D.cut.rOut →
      |q.1.1| < ‖D.coordOf k r‖ / 8 ∧ |q.1.2| < ‖D.coordOf k r‖ / 8 ∧
        ‖D.discValue q.1 q.2 k (D.coordOf k r)‖ < M.size * Real.exp M.radius) :
    ContinuousAt (fun a : ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × X =>
      D.outerCurve a.1.1 a.1.2 a.2) (q, r) := by
  set A := ((ℝ × ℝ) × (Fin M.cover.size → TR.StripSections 1 p)) × X
  by_cases hin : ∃ k, r ∈ D.disc k ∧ ‖D.coordOf k r‖ ≤ D.cut.rOut
  · obtain ⟨k, hk, hle⟩ := hin
    obtain ⟨h1, h2, hlt⟩ := hr k hk hle
    obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
    have hco : ContinuousAt (fun a : A => D.coordOf k a.2) (q, r) :=
      ((D.continuousOn_coordOf k).continuousAt ((D.isOpen_disc k).mem_nhds hk)).comp'
        (f := Prod.snd) continuousAt_snd
    have hnhd : ∀ᶠ a : A in 𝓝 (q, r), a.2 ∈ D.disc k :=
      continuousAt_snd.eventually_mem ((D.isOpen_disc k).mem_nhds hk)
    have hv : ContinuousAt (fun a : A => D.discValue a.1.1 a.1.2 k (D.coordOf k a.2)) (q, r) :=
      D.continuousAt_discValue_comp hp hp' (f := fun a : A => a.1)
        (g := fun a : A => D.coordOf k a.2) (a₁ := (q, r)) continuous_fst.continuousAt hco k
        (hnhd.mono fun a ha => (D.exists_sheet_eq k ha).1) h1 h2
    refine ((H.endChart.continuousAt_symm ?_).comp_of_eq hv rfl).congr ?_
    · rw [H.endChart_spec.2.2.1, mem_ball_zero_iff]
      exact hlt.trans M.east_spec.2.2.1
    · filter_upwards [hnhd] with a ha
      obtain ⟨hwa, hea⟩ := D.exists_sheet_eq k ha
      conv_rhs => rw [← hea, D.outerCurve_eq_symm a.1.1 a.1.2 k hwa]
      rfl
  push Not at hin
  have := ‹BorderedRiemannSurface X›.toT2Space
  have hF : ∀ k, r ∉ D.sheet k '' (closedBall (0 : ℂ) D.cut.rOut ∩ {w | 0 ≤ w.im}) := by
    rintro k ⟨w, hw, rfl⟩
    have hwD : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
      ⟨closedBall_subset_ball D.cut_lt hw.1, hw.2⟩
    obtain ⟨hd, hc, -⟩ := D.sheet_spec k hwD
    have := hin k hd
    rw [hc] at this
    exact this.not_ge (mem_closedBall_zero_iff.1 hw.1)
  refine (hcurve.comp_of_eq (f := fun a : A => (a.1.2, a.2))
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt rfl).congr ?_
  have hev : ∀ k, ∀ᶠ a : A in 𝓝 (q, r),
      a.2 ∉ D.sheet k '' (closedBall (0 : ℂ) D.cut.rOut ∩ {w | 0 ≤ w.im}) := fun k =>
    continuousAt_snd.eventually_mem
      ((D.isCompact_sheet_image k D.cut_lt).isClosed.isOpen_compl.mem_nhds (mem_compl (hF k)))
  filter_upwards [eventually_all.2 hev] with a ha
  refine (D.outerCurve_of_far a.1.1 a.1.2 fun k hk => ?_).symm
  by_contra h
  obtain ⟨hw, he⟩ := D.exists_sheet_eq k hk
  exact ha k ⟨_, ⟨mem_closedBall_zero_iff.2 (not_le.1 h).le, hw.2⟩, he⟩

/-- The readings are bounded on the inner disc, uniformly over small readings. -/
theorem exists_norm_reading_le (hp' : p ≠ ⊤) (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)) (δ : ℝ) :
    ∃ C, ∀ η : Fin M.cover.size → TR.StripSections 1 p,
      (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ δ) →
      ∀ k, ∀ w ∈ ball (0 : ℂ) D.cut.rIn, ‖D.reading η k w‖ ≤ C := by
  have hlt : D.cut.rIn < D.radius := D.cut.rIn_lt_rOut.trans D.cut_lt
  choose C hC using fun k => (isCompact_closedBall (0 : ℂ) D.cut.rIn).exists_bound_of_continuousOn
    ((D.spec k).holomorphic.1.continuousOn.mono (closedBall_subset_ball hlt))
  refine ⟨max (C true) (C false) + δ, fun η hη k w hw => ?_⟩
  have hmax : C k ≤ max (C true) (C false) := by cases k <;> simp
  have key : ∀ x ∈ ball (0 : ℂ) D.cut.rIn, 0 ≤ x.im →
      ‖D.holo k x + D.sectionValue η k x‖ ≤ max (C true) (C false) + δ := fun x hx hi =>
    (norm_add_le _ _).trans (add_le_add ((hC k x (ball_subset_closedBall hx)).trans hmax)
      (D.norm_sectionValue_le hv hbd hp' hη k ⟨ball_subset_ball hlt.le hx, hi⟩))
  rw [reading, upperReflect]
  split_ifs with hi
  · exact key w hw hi
  · rw [Complex.norm_conj]
    exact key _ (by simpa using hw) (by rw [Complex.conj_im]; linarith)

/-- **At the centre both values tend to zero** as the numbers do. -/
theorem tendsto_innerValue_centre (hp' : p ≠ ⊤) (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)) {α : Type*}
    {l : Filter α} {S : α → ℝ × ℝ} {η : α → Fin M.cover.size → TR.StripSections 1 p} {ζ : α → ℂ}
    {δ : ℝ}
    (hη : ∀ᶠ a in l, (0 < (S a).1 ∧ 0 < (S a).2 ∧ ζ a ≠ 0) ∧
      (∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p (η a) i) x‖ ≤ δ) ∧
      (∀ k, DifferentiableOn ℂ (D.reading (η a) k) (ball 0 D.cut.rIn)) ∧
      (D.left - D.lower) * Real.log (S a).1 + (D.right - D.lower) * Real.log (S a).2 =
        D.matchValue (η a))
    (hS : Tendsto S l (𝓝 0)) (hw : Tendsto (fun a => doubleCover (S a).1 (S a).2 (ζ a)) l (𝓝 0)) :
    Tendsto (fun a => D.innerValue (S a) (η a) (ζ a)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := D.exists_norm_reading_le (p := p) hp' hv hbd δ
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨R, hR, hlt⟩ := exists_innerValue_lt (p := p) D (C := C) D.cut.rIn_pos hε
  filter_upwards [hη, hS.norm.eventually (eventually_le_nhds (by simpa using hR)),
    hw.norm.eventually (eventually_le_nhds (show ‖(0 : ℂ)‖ < 2 * R by rw [norm_zero]; linarith))]
    with a ⟨⟨hp0, hq0, hz⟩, hle, hd, hm⟩ hs hc
  rw [dist_zero_right]
  refine hlt (η a) (S a) hp0 hq0 ((le_abs_self _).trans ?_) ((le_abs_self _).trans ?_) hd
    (fun k => hC _ hle k) hm _ hz hc
  · exact (norm_fst_le (S a)).trans hs
  · exact (norm_snd_le (S a)).trans hs

end DoublePair

end BorderedFloer.Strips.East
