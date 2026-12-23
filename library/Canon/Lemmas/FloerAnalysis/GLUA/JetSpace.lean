/-
Spaces of one-jets on a cylinder and the data that are spliced in gluing.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Pregluing
import Canon.Lemmas.FloerAnalysis.GLUA.PointwiseOperator
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Jet spaces and spliced configurations

Sections of class `W^{1,p}` on `S × ℝ` are recorded by their one-jets `(ξ, ∂ξ/∂s, ∂ξ/∂t)` in
`L^p`.  A jet space is a space of such jets, closed under translation in the time `ℝ` and under
multiplication by cut-off functions of the time, on which the first component is bounded by the
norm.  A piece is an equation with bounded coefficients, a zero of it and functionals that make
its linearisation bijective (none, when it already is); two pieces are joined when their
coefficients agree at the common end and their zeros tend to zero there.  Then they can be
spliced at every large neck length.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff

noncomputable section

namespace FloerAnalysis.GLUA

variable {S : Type*} [MeasurableSpace S] {μ : Measure (S × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The measure does not change under translations of the time. -/
def IsTimeInvariant (μ : Measure (S × ℝ)) : Prop :=
  ∀ c : ℝ, MeasurePreserving (timeShift c) μ μ

variable {hμ : IsTimeInvariant μ}

/-- Translation of `L^p` maps in time: `f ↦ f (·, · + c)`. -/
def translation (hμ : IsTimeInvariant μ) (c : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Lp E p μ →L[ℝ] Lp E p μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (timeShift c) (hμ c)).toContinuousLinearMap

theorem coeFn_translation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (f : Lp E p μ) : translation hμ c f =ᵐ[μ] fun q => f (timeShift c q) :=
  Lp.coeFn_compMeasurePreserving f (hμ c)

@[simp]
theorem norm_translation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (f : Lp E p μ) : ‖translation hμ c f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (timeShift c) (hμ c)).norm_map f

theorem translation_translation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c c' : ℝ)
    (f : Lp E p μ) : translation hμ c (translation hμ c' f) = translation hμ (c + c') f := by
  ext1
  filter_upwards [coeFn_translation (hμ := hμ) c (translation hμ c' f),
    (hμ c).quasiMeasurePreserving.ae (coeFn_translation (hμ := hμ) c' f),
    coeFn_translation (hμ := hμ) (c + c') f] with q h h₁ h₂
  rw [h, h₁, h₂]
  simp only [timeShift, add_assoc]

@[simp]
theorem translation_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Lp E p μ) :
    translation hμ 0 f = f := by
  ext1
  filter_upwards [coeFn_translation (hμ := hμ) 0 f] with q h
  simpa [timeShift] using h

/-- The action on jets of multiplication by the scalar function `χ` of the time. -/
def cutField (χ : ℝ → ℝ) (q : S × ℝ) : (V × V × V) →L[ℝ] V × V × V :=
  χ q.2 • ContinuousLinearMap.id ℝ (V × V × V) + deriv χ q.2 •
    ((0 : V × V × V →L[ℝ] V).prod
      ((0 : V × V × V →L[ℝ] V).prod (ContinuousLinearMap.fst ℝ V (V × V))))

omit [MeasurableSpace S] in
@[simp]
theorem cutField_apply (χ : ℝ → ℝ) (q : S × ℝ) (j : V × V × V) :
    cutField χ q j = (χ q.2 • j.1, χ q.2 • j.2.1, χ q.2 • j.2.2 + deriv χ q.2 • j.1) := by
  ext <;> simp [cutField]

/-- A cut-off: a smooth function with values of absolute value at most one and bounded slope. -/
structure IsCutoff (χ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  abs_le_one : ∀ t, |χ t| ≤ 1
  exists_slope : ∃ C, ∀ t, |deriv χ t| ≤ C

omit [MeasurableSpace S] in
theorem IsCutoff.norm_cutField_le {χ : ℝ → ℝ} (hχ : IsCutoff χ) {C : ℝ}
    (hC : ∀ t, |deriv χ t| ≤ C) (q : S × ℝ) :
    ‖(cutField χ q : (V × V × V) →L[ℝ] V × V × V)‖ ≤ 1 + C := by
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j => ?_
  rw [cutField_apply]
  have h1 : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have h2 : ‖j.2.1‖ ≤ ‖j‖ := (norm_fst_le j.2).trans (norm_snd_le j)
  have h3 : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  have hsmul : ∀ v : V, ‖χ q.2 • v‖ ≤ ‖v‖ := fun v => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg v) (hχ.abs_le_one _)
  have hle : ‖j‖ ≤ (1 + C) * ‖j‖ := le_mul_of_one_le_left (norm_nonneg j) (by linarith)
  refine max_le ((hsmul _).trans (h1.trans hle)) (max_le ((hsmul _).trans (h2.trans hle)) ?_)
  calc ‖χ q.2 • j.2.2 + deriv χ q.2 • j.1‖ ≤ ‖j.2.2‖ + C * ‖j.1‖ := by
        refine norm_add_le_of_le (hsmul _) ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    _ ≤ ‖j‖ + C * ‖j‖ := by gcongr
    _ = (1 + C) * ‖j‖ := by ring

theorem IsCutoff.isBoundedField {χ : ℝ → ℝ} (hχ : IsCutoff χ) :
    IsBoundedField μ (cutField χ : S × ℝ → (V × V × V) →L[ℝ] V × V × V) := by
  obtain ⟨C, hC⟩ := hχ.exists_slope
  refine IsBoundedField.of_bound ?_ (1 + C) (hχ.norm_cutField_le hC)
  exact ((hχ.contDiff.continuous.measurable.comp measurable_snd).stronglyMeasurable.smul_const
    _).aestronglyMeasurable.add
    (((ContDiff.continuous_deriv hχ.contDiff (by simp)).measurable.comp
      measurable_snd).stronglyMeasurable.smul_const _).aestronglyMeasurable

variable {W : Submodule ℝ (Lp (V × V × V) p μ)}

/-- The space `W` of jets, with values bounded by `K` times the norm, is closed under
translations and cut-offs in time. -/
structure IsJetSpace (W : Submodule ℝ (Lp (V × V × V) p μ)) (hμ : IsTimeInvariant μ) (K : ℝ) :
    Prop where
  nonneg : 0 ≤ K
  ae_norm_le : ∀ ξ ∈ W, ∀ᵐ q ∂μ, ‖(ξ q).1‖ ≤ K * ‖ξ‖
  translation_mem : ∀ c, ∀ ξ ∈ W, translation hμ c ξ ∈ W
  cut_mem : ∀ χ (hχ : IsCutoff χ), ∀ ξ ∈ W, pointwiseOperator _ hχ.isBoundedField ξ ∈ W

/-- Translation in time of a jet space. -/
def IsJetSpace.shift {K : ℝ} (hW : IsJetSpace W hμ K) (c : ℝ) : W →L[ℝ] W :=
  ((translation hμ c).comp W.subtypeL).codRestrict W fun ξ => hW.translation_mem c _ ξ.2

/-- Multiplication of a jet space by a cut-off. -/
def IsJetSpace.cut {K : ℝ} (hW : IsJetSpace W hμ K) {χ : ℝ → ℝ} (hχ : IsCutoff χ) : W →L[ℝ] W :=
  ((pointwiseOperator _ hχ.isBoundedField).comp W.subtypeL).codRestrict W
    fun ξ => hW.cut_mem χ hχ _ ξ.2

@[simp]
theorem IsJetSpace.coe_shift {K : ℝ} (hW : IsJetSpace W hμ K) (c : ℝ) (ξ : W) :
    (hW.shift c ξ : Lp (V × V × V) p μ) = translation hμ c (ξ : Lp (V × V × V) p μ) :=
  rfl

@[simp]
theorem IsJetSpace.norm_shift {K : ℝ} (hW : IsJetSpace W hμ K) (c : ℝ) (ξ : W) :
    ‖hW.shift c ξ‖ = ‖ξ‖ :=
  norm_translation c (ξ : Lp (V × V × V) p μ)

theorem IsJetSpace.shift_shift {K : ℝ} (hW : IsJetSpace W hμ K) (c c' : ℝ) (ξ : W) :
    hW.shift c (hW.shift c' ξ) = hW.shift (c + c') ξ :=
  Subtype.ext (translation_translation c c' _)

theorem IsJetSpace.coeFn_cut {K : ℝ} (hW : IsJetSpace W hμ K) {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    (ξ : W) : (hW.cut hχ ξ : Lp (V × V × V) p μ) =ᵐ[μ]
      fun q => cutField χ q ((ξ : Lp (V × V × V) p μ) q) :=
  coeFn_pointwiseOperator _ hχ.isBoundedField _

theorem IsJetSpace.norm_cut_le {K : ℝ} (hW : IsJetSpace W hμ K) {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    {C : ℝ} (hC : ∀ t, |deriv χ t| ≤ C) : ‖hW.cut hχ‖ ≤ 1 + C := by
  have hC₀ : 0 ≤ 1 + C := by linarith [(abs_nonneg _).trans (hC 0)]
  refine ContinuousLinearMap.opNorm_le_bound _ hC₀ fun ξ => ?_
  simp only [Submodule.coe_norm]
  have h : ∀ᵐ q ∂μ, ‖(hW.cut hχ ξ : Lp (V × V × V) p μ) q‖ ≤
      (1 + C) * ‖(ξ : Lp (V × V × V) p μ) q‖ := ?_
  · exact Lp.norm_le_mul_norm_of_ae_le_mul (f := (hW.cut hχ ξ : Lp (V × V × V) p μ))
      (g := (ξ : Lp (V × V × V) p μ)) h
  filter_upwards [hW.coeFn_cut hχ ξ] with q hq
  rw [hq]
  exact ContinuousLinearMap.le_of_opNorm_le (cutField (V := V) χ q)
    (hχ.norm_cutField_le (V := V) hC q) ((ξ : Lp (V × V × V) p μ) q)

/-- The values and the two derivatives on a jet space. -/
def IsJetSpace.jets {K : ℝ} (hW : IsJetSpace W hμ K) : GLUB.Jets μ p V W where
  val := ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p μ).comp W.subtypeL
  ds := (((ContinuousLinearMap.fst ℝ V V).comp
    (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p μ).comp W.subtypeL
  dt := (((ContinuousLinearMap.snd ℝ V V).comp
    (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p μ).comp W.subtypeL
  supConst := K
  supConst_nonneg := hW.nonneg
  ae_norm_val_le ξ := by
    filter_upwards [hW.ae_norm_le _ ξ.2, (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL
      (ξ : Lp (V × V × V) p μ)] with q h h'
    simpa [h'] using h

theorem IsJetSpace.coeFn_jets {K : ℝ} (hW : IsJetSpace W hμ K) (ξ : W) :
    ∀ᵐ q ∂μ, hW.jets.val ξ q = ((ξ : Lp (V × V × V) p μ) q).1 ∧
      hW.jets.ds ξ q = ((ξ : Lp (V × V × V) p μ) q).2.1 ∧
        hW.jets.dt ξ q = ((ξ : Lp (V × V × V) p μ) q).2.2 := by
  filter_upwards [(ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL (ξ : Lp (V × V × V) p μ),
    ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL
      (ξ : Lp (V × V × V) p μ),
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL
      (ξ : Lp (V × V × V) p μ)] with q h h' h''
  exact ⟨h, h', h''⟩

/-- A piece to be glued: coefficients, a zero `sol` of the equation with essentially bounded jet
and values well inside the ball of the coefficients, and `rank` functionals that depend on the
times in a bounded window alone and make the linearisation at `sol` bijective. -/
structure Piece {K : ℝ} (hW : IsJetSpace W hμ K) where
  /-- The coefficients of the equation. -/
  coeff : GLUB.Coefficients μ p V
  /-- The zero. -/
  sol : W
  ae_norm_sol_le : ∀ᵐ q ∂μ, ‖((sol : Lp (V × V × V) p μ) q).1‖ ≤ coeff.radius / 2
  exists_jet_bound : ∃ M, ∀ᵐ q ∂μ, ‖(sol : Lp (V × V × V) p μ) q‖ ≤ M
  inBall : coeff.InBall hW.jets sol
  op_sol : coeff.op hW.jets sol = 0
  /-- The number of normalisations: one for a disc that is fixed in its translates, none for a
  zero with bijective linearisation. -/
  rank : ℕ
  /-- The normalisations. -/
  functional : W →L[ℝ] (Fin rank → ℝ)
  /-- The window that the functional sees. -/
  window : ℝ
  functional_eq_zero : ∀ ξ : W,
    (∀ᵐ q ∂μ, |q.2| ≤ window → (ξ : Lp (V × V × V) p μ) q = 0) → functional ξ = 0
  exists_equiv : ∃ e : W ≃L[ℝ] Lp V p μ × (Fin rank → ℝ),
    ∀ ξ, e ξ = (coeff.deriv hW.jets inBall ξ, functional ξ)

/-- Two pieces are joined at the end `+∞` of the first and `-∞` of the second: beyond the time
`R` their coefficients are the same, the term of order zero vanishes at the zero section, and there
their jets tend to zero. -/
structure IsJoined {K : ℝ} {hW : IsJetSpace W hμ K} (P₁ P₂ : Piece hW) (R : ℝ) : Prop where
  radius_eq : P₁.coeff.radius = P₂.coeff.radius
  agree : ∀ q q' : S × ℝ, q.1 = q'.1 → R ≤ q.2 → q'.2 ≤ -R →
    P₁.coeff.a q = P₂.coeff.a q' ∧ P₁.coeff.b q = P₂.coeff.b q' ∧
      P₁.coeff.Da q = P₂.coeff.Da q' ∧ P₁.coeff.Db q = P₂.coeff.Db q'
  zero_end : ∀ q : S × ℝ, R ≤ q.2 → P₁.coeff.b q 0 = 0
  small₁ : ∀ ε > 0, ∃ R', ∀ᵐ q ∂μ, R' ≤ q.2 → ‖(P₁.sol : Lp (V × V × V) p μ) q‖ ≤ ε
  small₂ : ∀ ε > 0, ∃ R', ∀ᵐ q ∂μ, q.2 ≤ -R' → ‖(P₂.sol : Lp (V × V × V) p μ) q‖ ≤ ε

/-- The cut-off of the first piece in splicing: one up to the time `-2`, zero from `-1` on. -/
def leftCutoff (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (t + 2)

/-- The cut-off of the second piece in splicing: zero up to the time `1`, one from `2` on. -/
def rightCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (t - 1)

/-- The coefficients of the first piece moved back by `T` up to the time zero, followed by those
of the second moved on by `T`. -/
def splicedField {A : Type*} (f₁ f₂ : S × ℝ → A) (T : ℝ) (q : S × ℝ) : A :=
  if q.2 ≤ 0 then f₁ (timeShift T q) else f₂ (timeShift (-T) q)

omit [NormedSpace ℝ V] in
/-- Values of a spliced field at a measurable map are measurable when those of the fields are. -/
theorem aestronglyMeasurable_splicedField (hμ : IsTimeInvariant μ) {U : Type*}
    [TopologicalSpace U] {f₁ f₂ : S × ℝ → V → U} {x : S × ℝ → V} (hx : AEStronglyMeasurable x μ)
    {s : Set V} (hs : ∀ᵐ q ∂μ, x q ∈ s) (T : ℝ)
    (h₁ : ∀ y : S × ℝ → V, AEStronglyMeasurable y μ → (∀ᵐ q ∂μ, y q ∈ s) →
      AEStronglyMeasurable (fun q => f₁ q (y q)) μ)
    (h₂ : ∀ y : S × ℝ → V, AEStronglyMeasurable y μ → (∀ᵐ q ∂μ, y q ∈ s) →
      AEStronglyMeasurable (fun q => f₂ q (y q)) μ) :
    AEStronglyMeasurable (fun q => splicedField f₁ f₂ T q (x q)) μ := by
  have key : ∀ (c : ℝ) (f : S × ℝ → V → U),
      (∀ y : S × ℝ → V, AEStronglyMeasurable y μ → (∀ᵐ q ∂μ, y q ∈ s) →
        AEStronglyMeasurable (fun q => f q (y q)) μ) →
      AEStronglyMeasurable (fun q => f (timeShift c q) (x q)) μ := fun c f hf => by
    have h := (hf (fun q => x (timeShift (-c) q)) (hx.comp_measurePreserving (hμ (-c)))
      ((hμ (-c)).quasiMeasurePreserving.ae hs)).comp_measurePreserving (hμ c)
    simpa [Function.comp_def, timeShift] using h
  have hset : MeasurableSet {q : S × ℝ | q.2 ≤ 0} := measurable_snd measurableSet_Iic
  refine ((key T f₁ h₁).restrict.piecewise hset (key (-T) f₂ h₂).restrict).congr
    (.of_forall fun q => ?_)
  by_cases hq : q.2 ≤ 0 <;> simp [splicedField, Set.piecewise, hq]

end FloerAnalysis.GLUA
