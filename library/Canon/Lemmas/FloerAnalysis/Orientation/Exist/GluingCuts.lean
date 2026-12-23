/-
Translations and cut-offs of the time on the spaces of sections and right-hand sides.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedCutoffs
import Canon.Lemmas.FloerAnalysis.GLUA.StripJetSpace
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator

/-!
# Moving and cutting sections

Translations of the time are isometries of the sections of class `W^{1,p}` and of `L^p`, and carry
an operator to the one with moved coefficients.  Cut-offs of the time commute with an operator up
to their slope, between coefficients that agree where the cut-off does not vanish.  A right-hand
side moved by `x` is small beyond a fixed distance from `x`.

## Main definitions

* `FloerAnalysis.Orientation.moveSection`, `FloerAnalysis.Orientation.moveTarget`: translations.
* `FloerAnalysis.Orientation.cutSection`, `FloerAnalysis.Orientation.cutTarget`: cut-offs.

## Main results

* `FloerAnalysis.Orientation.norm_linOperator_cutSection_sub_le`: the commutator estimate.
* `FloerAnalysis.Orientation.exists_norm_cutTarget_moveTarget_le`: the tails.
* `FloerAnalysis.Orientation.exists_borderForms_window`: forms of a border see a bounded window.
-/

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

open HeegaardFloer (stripTargets stripSections stripForms stripShift)
open GLUA (IsCutoff timeShift)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The space `L^p` of right-hand sides on the strip. -/
abbrev StripLp (d : ℕ) (p : ℝ≥0∞) :=
  Lp (Fin d → ℂ) p (Measure.restrict (volume : Measure (ℝ × ℝ)) (Icc (0 : ℝ) 1 ×ˢ univ))

/-- The operator `ξ ↦ ∂ξ/∂s + A ∂ξ/∂t + B ξ` between the spaces of sections and right-hand
sides. -/
abbrev fieldMap (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    TR.StripSections d p →L[ℝ] StripLp d p :=
  TR.linOperator A B

/-- The right-hand side moved on by the time `x`. -/
def moveTarget (x : ℝ) : StripLp d p ≃ₗᵢ[ℝ] StripLp d p :=
  GLUA.translationEquiv GLUA.isTimeInvariant_strip (-x) (Fin d → ℂ)

/-- The values of a moved right-hand side. -/
theorem coeFn_moveTarget (x : ℝ) (f : StripLp d p) :
    moveTarget x f =ᵐ[Measure.restrict volume (Icc (0 : ℝ) 1 ×ˢ univ)]
      fun q => f (q.1, q.2 - x) :=
  (GLUA.coeFn_translation (hμ := GLUA.isTimeInvariant_strip) (-x) f).trans
    (.of_forall fun q => by simp [timeShift, sub_eq_add_neg])

/-- The translation of the time on sections, as a bounded map. -/
def moveSectionMap (x : ℝ) : TR.StripSections d p →L[ℝ] TR.StripSections d p :=
  ((GLUA.translation GLUA.isTimeInvariant_strip (-x)).comp
    (TR.StripSections d p).subtypeL).codRestrict _
      fun ξ => GLUA.translation_mem_stripBoundarySpace ξ.2 (-x)

/-- The jet of a translated section. -/
theorem jet_moveSectionMap (x : ℝ) (w : TR.StripSections d p) :
    CR.jet (moveSectionMap x w) =
      GLUA.translation GLUA.isTimeInvariant_strip (-x) (CR.jet w) :=
  rfl

/-- A translation keeps the norm of a section. -/
theorem norm_moveSectionMap (x : ℝ) (w : TR.StripSections d p) : ‖moveSectionMap x w‖ = ‖w‖ := by
  rw [Submodule.coe_norm, Submodule.coe_norm]
  exact GLUA.norm_translation (hμ := GLUA.isTimeInvariant_strip) (-x) (CR.jet w)

/-- The section moved on by the time `x`. -/
def moveSection (x : ℝ) : TR.StripSections d p ≃ₗᵢ[ℝ] TR.StripSections d p where
  toFun := moveSectionMap x
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := moveSectionMap (-x)
  left_inv w := Subtype.ext (by
    show CR.jet (moveSectionMap (-x) (moveSectionMap x w)) = CR.jet w
    rw [jet_moveSectionMap, jet_moveSectionMap, GLUA.translation_translation, neg_add_cancel,
      GLUA.translation_zero])
  right_inv w := Subtype.ext (by
    show CR.jet (moveSectionMap x (moveSectionMap (-x) w)) = CR.jet w
    rw [jet_moveSectionMap, jet_moveSectionMap, GLUA.translation_translation, add_neg_cancel,
      GLUA.translation_zero])
  norm_map' w := norm_moveSectionMap x w

/-- The jet of a moved section. -/
theorem coeFn_moveSection (x : ℝ) (w : TR.StripSections d p) :
    ⇑(CR.jet (moveSection x w)) =ᵐ[Measure.restrict volume (Icc (0 : ℝ) 1 ×ˢ univ)]
      fun q => CR.jet w (q.1, q.2 - x) :=
  (GLUA.coeFn_translation (hμ := GLUA.isTimeInvariant_strip) (-x) (CR.jet w)).trans
    (.of_forall fun q => by simp [timeShift, sub_eq_add_neg])

/-- The representative of a moved section. -/
theorem rep_moveSection (x : ℝ) (w : TR.StripSections d p) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) :
    CR.rep (moveSection x w) q = CR.rep w (q.1, q.2 - x) := by
  refine CR.rep_eqOn (moveSection x w) (u := fun q => CR.rep w (q.1, q.2 - x))
    ((CR.continuousOn_rep w).comp (by fun_prop) fun r hr => ⟨hr.1, mem_univ _⟩) ?_ hq
  filter_upwards [coeFn_moveSection x w,
    (GLUA.isTimeInvariant_strip (-x)).quasiMeasurePreserving.ae (CR.rep_ae_eq w)] with r h₁ h₂
  rw [h₁]
  simpa [timeShift, sub_eq_add_neg] using h₂

/-- Sections with one representative are equal. -/
theorem eq_of_rep_eqOn {v w : TR.StripSections d p}
    (h : EqOn (CR.rep v) (CR.rep w) HeegaardFloer.strip) : v = w := by
  refine sub_eq_zero.1 (eq_zero_of_rep (funext fun q => ?_))
  rw [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
  by_cases hq : q ∈ HeegaardFloer.strip
  · exact h hq
  · rw [CR.rep_of_notMem v hq, CR.rep_of_notMem w hq]

/-- Moves add up. -/
theorem moveSection_moveSection (x y : ℝ) (w : TR.StripSections d p) :
    moveSection x (moveSection y w) = moveSection (x + y) w :=
  eq_of_rep_eqOn fun q hq => by
    rw [rep_moveSection x _ hq, rep_moveSection (x + y) _ hq,
      rep_moveSection y w (q := (q.1, q.2 - x)) ⟨hq.1, mem_univ _⟩]
    simp only [sub_sub]

/-- A move back undoes a move. -/
theorem moveSection_neg_moveSection (x : ℝ) (w : TR.StripSections d p) :
    moveSection (-x) (moveSection x w) = w := by
  rw [moveSection_moveSection, neg_add_cancel]
  exact eq_of_rep_eqOn fun q hq => by rw [rep_moveSection 0 _ hq, sub_zero]

/-- A shifted decaying section, embedded, is the moved one. -/
theorem sectionEmb_stripShift (hp' : p ≠ ⊤) (x : ℝ) (u : sectionSubmodule d)
    (h : stripShift x (u : ℝ × ℝ → Fin d → ℂ) ∈ sectionSubmodule d) :
    sectionEmb (p := p) hp' ⟨_, h⟩ = moveSection x (sectionEmb hp' u) :=
  eq_of_rep_eqOn fun q hq => by
    rw [rep_moveSection x _ hq, rep_sectionEmb, rep_sectionEmb]
    rfl

/-- A shifted right-hand side, embedded, is the moved one. -/
theorem targetEmb_stripShift (hp' : p ≠ ⊤) (x : ℝ) (f : targetSubmodule d)
    (h : stripShift x (f : ℝ × ℝ → Fin d → ℂ) ∈ targetSubmodule d) :
    targetEmb (p := p) hp' ⟨_, h⟩ = moveTarget x (targetEmb hp' f) := by
  refine Lp.ext ?_
  filter_upwards [targetEmb_ae_eq (p := p) hp' ⟨_, h⟩, coeFn_moveTarget x (targetEmb hp' f),
    (GLUA.isTimeInvariant_strip (-x)).quasiMeasurePreserving.ae (targetEmb_ae_eq (p := p) hp' f)]
    with q h₁ h₂ h₃
  rw [h₁, h₂]
  simp only [timeShift, ← sub_eq_add_neg] at h₃
  rw [h₃]
  rfl

variable {χ : ℝ → ℝ}

/-- Multiplication by a cut-off of the time as a bounded field. -/
theorem isBoundedField_timeCut (hχ : IsCutoff χ) :
    GLUA.IsBoundedField (Measure.restrict volume (Icc (0 : ℝ) 1 ×ˢ univ))
      fun q : ℝ × ℝ => χ q.2 • ContinuousLinearMap.id ℝ (Fin d → ℂ) :=
  .of_bound (((hχ.contDiff.continuous.comp continuous_snd).smul
      continuous_const).aestronglyMeasurable) 1 fun q =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hχ.abs_le_one _) (norm_nonneg v)

/-- A right-hand side multiplied by a cut-off. -/
def cutTarget (hχ : IsCutoff χ) : StripLp d p →L[ℝ] StripLp d p :=
  GLUA.pointwiseOperator _ (isBoundedField_timeCut hχ)

/-- The values of a right-hand side cut off. -/
theorem coeFn_cutTarget (hχ : IsCutoff χ) (f : StripLp d p) :
    cutTarget hχ f =ᵐ[Measure.restrict volume (Icc (0 : ℝ) 1 ×ˢ univ)]
      fun q => χ q.2 • f q :=
  (GLUA.coeFn_pointwiseOperator _ (isBoundedField_timeCut hχ) f).trans
    (.of_forall fun _ => rfl)

/-- Cutting off does not increase the norm in `L^p`. -/
theorem norm_cutTarget_le (hχ : IsCutoff χ) : ‖(cutTarget hχ : StripLp d p →L[ℝ] _)‖ ≤ 1 :=
  GLUA.norm_pointwiseOperator_le _ _ zero_le_one (.of_forall fun q =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hχ.abs_le_one _) (norm_nonneg v))

/-- A section multiplied by a cut-off. -/
def cutSection (hχ : IsCutoff χ) : TR.StripSections d p →L[ℝ] TR.StripSections d p :=
  ((GLUA.pointwiseOperator _ hχ.isBoundedField).comp
    (TR.StripSections d p).subtypeL).codRestrict _
      fun ξ => GLUA.cut_mem_stripBoundarySpace hχ ξ.2

/-- The jet of a section cut off. -/
theorem coeFn_cutSection (hχ : IsCutoff χ) (w : TR.StripSections d p) :
    ⇑(CR.jet (cutSection hχ w)) =ᵐ[Measure.restrict volume (Icc (0 : ℝ) 1 ×ˢ univ)]
      fun q => GLUA.cutField χ q (CR.jet w q) :=
  GLUA.coeFn_pointwiseOperator _ hχ.isBoundedField (CR.jet w)

/-- The representative of a section cut off. -/
theorem rep_cutSection (hχ : IsCutoff χ) (w : TR.StripSections d p) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) : CR.rep (cutSection hχ w) q = χ q.2 • CR.rep w q := by
  refine CR.rep_eqOn (cutSection hχ w) (u := fun q => χ q.2 • CR.rep w q)
    (((hχ.contDiff.continuous.comp continuous_snd).continuousOn).smul (CR.continuousOn_rep w))
    ?_ hq
  filter_upwards [coeFn_cutSection hχ w, CR.rep_ae_eq w] with r h₁ h₂
  rw [h₁, GLUA.cutField_apply, h₂]

/-- The norm of a cut-off on sections is one plus its slope. -/
theorem norm_cutSection_le (hχ : IsCutoff χ) {C : ℝ} (hC : ∀ t, |deriv χ t| ≤ C) :
    ‖(cutSection hχ : TR.StripSections d p →L[ℝ] _)‖ ≤ 1 + C := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (by linarith [(abs_nonneg _).trans (hC 0)]) fun w => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul (f := CR.jet (cutSection hχ w)) (g := CR.jet w) ?_
  filter_upwards [coeFn_cutSection hχ w] with q hq
  rw [hq]
  exact ContinuousLinearMap.le_of_opNorm_le _ (hχ.norm_cutField_le hC q) _

/-- Cut-offs that multiply to one of them and add up to one decompose the right-hand sides. -/
theorem sum_cutTarget {ι : Type*} [Fintype ι] {χ φ : ι → ℝ → ℝ} (hχ : ∀ i, IsCutoff (χ i))
    (hφ : ∀ i, IsCutoff (φ i)) (hsum : ∀ t, ∑ i, χ i t * φ i t = 1) (f : StripLp d p) :
    ∑ i, cutTarget (hχ i) (cutTarget (hφ i) f) = f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => cutTarget (hχ i) (cutTarget (hφ i) f),
    ae_all_iff.2 fun i => coeFn_cutTarget (hχ i) (cutTarget (hφ i) f),
    ae_all_iff.2 fun i => coeFn_cutTarget (hφ i) f] with q h₁ h₂ h₃
  rw [h₁, Finset.sum_apply]
  simp only [h₂, h₃, smul_smul, ← Finset.sum_smul, hsum, one_smul]

/-- Cut-offs that multiply to one of them and add up to one decompose the sections. -/
theorem sum_cutSection {ι : Type*} [Fintype ι] {χ φ : ι → ℝ → ℝ} (hχ : ∀ i, IsCutoff (χ i))
    (hφ : ∀ i, IsCutoff (φ i)) (hsum : ∀ t, ∑ i, χ i t * φ i t = 1) (w : TR.StripSections d p) :
    ∑ i, cutSection (hχ i) (cutSection (hφ i) w) = w := by
  refine eq_of_rep_eqOn fun q hq => ?_
  rw [map_sum, Finset.sum_apply]
  simp only [rep_cutSection _ _ hq, smul_smul, ← Finset.sum_smul, hsum, one_smul]

variable {A B A' B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A move carries the operator to the one with moved coefficients. -/
theorem linOperator_moveSection (hA : ContinuousOn A HeegaardFloer.strip)
    (hB : ContinuousOn B HeegaardFloer.strip)
    (hb : ∃ C, ∀ q ∈ HeegaardFloer.strip, ‖A q‖ ≤ C ∧ ‖B q‖ ≤ C) (x : ℝ)
    (w : TR.StripSections d p) :
    fieldMap (p := p) (fun q => A (q.1, q.2 - x)) (fun q => B (q.1, q.2 - x)) (moveSection x w) =
      moveTarget x (fieldMap (p := p) A B w) := by
  obtain ⟨C, hC⟩ := hb
  have hm : MapsTo (fun q : ℝ × ℝ => (q.1, q.2 - x)) HeegaardFloer.strip HeegaardFloer.strip :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  refine Lp.ext ?_
  filter_upwards [TR.linOperator_ae_eq (p := p) (hA.comp (by fun_prop) hm) (hB.comp (by fun_prop) hm)
      ⟨C, fun q hq => hC _ (hm hq)⟩ (moveSection x w),
    coeFn_moveTarget x (fieldMap (p := p) A B w),
    coeFn_moveSection x w,
    (GLUA.isTimeInvariant_strip (-x)).quasiMeasurePreserving.ae
      (TR.linOperator_ae_eq (p := p) hA hB ⟨C, hC⟩ w)] with q h₁ h₂ h₃ h₄
  simp only [timeShift, ← sub_eq_add_neg] at h₄
  refine h₁.trans ?_
  rw [h₂, h₄]
  simp only [Function.comp_apply, h₃]

/-- **The commutator with a cut-off.**  Where the cut-off does not vanish the coefficients agree;
`Λ` bounds the leading one. -/
theorem norm_linOperator_cutSection_sub_le (hA : ContinuousOn A HeegaardFloer.strip)
    (hB : ContinuousOn B HeegaardFloer.strip)
    (hb : ∃ C, ∀ q ∈ HeegaardFloer.strip, ‖A q‖ ≤ C ∧ ‖B q‖ ≤ C)
    (hA' : ContinuousOn A' HeegaardFloer.strip) (hB' : ContinuousOn B' HeegaardFloer.strip)
    (hb' : ∃ C, ∀ q ∈ HeegaardFloer.strip, ‖A' q‖ ≤ C ∧ ‖B' q‖ ≤ C) (hχ : IsCutoff χ) {η Λ : ℝ}
    (hη : ∀ t, |deriv χ t| ≤ η) (hΛ : ∀ q ∈ HeegaardFloer.strip, ‖A q‖ ≤ Λ)
    (he : ∀ q ∈ HeegaardFloer.strip, χ q.2 ≠ 0 → A q = A' q ∧ B q = B' q)
    (w : TR.StripSections d p) :
    ‖fieldMap (p := p) A B (cutSection hχ w) -
      cutTarget hχ (fieldMap (p := p) A' B' w)‖ ≤ η * Λ * ‖w‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := CR.jet w) ?_
  filter_upwards [TR.linOperator_ae_eq (p := p) hA hB hb (cutSection hχ w),
    coeFn_cutTarget hχ (fieldMap (p := p) A' B' w),
    TR.linOperator_ae_eq (p := p) hA' hB' hb' w, coeFn_cutSection hχ w,
    Lp.coeFn_sub (fieldMap (p := p) A B (cutSection hχ w))
      (cutTarget hχ (fieldMap (p := p) A' B' w)), CR.ae_mem_strip]
    with q h₁ h₂ h₃ h₄ h₅ hq
  rw [h₅, Pi.sub_apply, h₁, h₂, h₃, h₄, GLUA.cutField_apply]
  set j := CR.jet w q
  have hval : χ q.2 • A q j.2.2 = χ q.2 • A' q j.2.2 ∧ χ q.2 • B q j.1 = χ q.2 • B' q j.1 := by
    by_cases h : χ q.2 = 0
    · simp [h]
    · rw [(he q hq h).1, (he q hq h).2]
      exact ⟨rfl, rfl⟩
  have e : χ q.2 • j.2.1 + A q (χ q.2 • j.2.2 + deriv χ q.2 • j.1) + B q (χ q.2 • j.1) -
      χ q.2 • (j.2.1 + A' q j.2.2 + B' q j.1) = deriv χ q.2 • A q j.1 := by
    simp only [map_add, map_smul, smul_add, hval.1, hval.2]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (hη _) ((A q).le_of_opNorm_le_of_le (hΛ q hq) (norm_fst_le j)) (norm_nonneg _)
    ((abs_nonneg _).trans (hη q.2))

/-- **Tails.**  A right-hand side moved by `x` is small where a cut-off vanishes on a window of a
fixed width about `x`, and is hardly changed by one that is one there. -/
theorem exists_norm_cutTarget_moveTarget_le (hp' : p ≠ ⊤) (e : StripLp d p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, ∀ (x : ℝ) {χ : ℝ → ℝ} (hχ : IsCutoff χ),
      ((∀ t, |t - x| ≤ r → χ t = 0) → ‖cutTarget hχ (moveTarget x e)‖ ≤ δ) ∧
      ((∀ t, |t - x| ≤ r → χ t = 1) →
        ‖cutTarget hχ (moveTarget x e) - moveTarget x e‖ ≤ δ) := by
  obtain ⟨u, hu, hue⟩ := GLUA.exists_tail hp' e (A := fun r => {t : ℝ | r < |t|})
    (fun r => measurableSet_lt measurable_const continuous_abs.measurable)
    fun t => (eventually_gt_atTop |t|).mono fun r hr => by
      simp only [mem_ofPred_eq, not_lt]
      exact hr.le
  obtain ⟨r, hr⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 hu).eventually_le_const
    (half_pos hδ)).exists
  have key : ∀ (x : ℝ) (g : StripLp d p), (∀ᵐ q ∂Measure.restrict volume (Icc (0 : ℝ) 1 ×ˢ univ),
      (|q.2 - x| ≤ r → g q = 0) ∧ ‖g q‖ ≤ 2 * ‖e (q.1, q.2 - x)‖) → ‖g‖ ≤ δ := by
    intro x g hg
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 2) (g := moveTarget x (u r)) ?_).trans ?_
    · filter_upwards [hg, coeFn_moveTarget x (u r),
        (GLUA.isTimeInvariant_strip (-x)).quasiMeasurePreserving.ae (hue r)] with q h₁ h₂ h₃
      simp only [timeShift, ← sub_eq_add_neg] at h₃
      rw [h₂]
      by_cases hq : |q.2 - x| ≤ r
      · rw [h₁.1 hq, norm_zero]
        positivity
      · rw [h₃ (show r < |q.2 - x| from not_le.1 hq)]
        exact h₁.2
    · rw [LinearIsometryEquiv.norm_map]
      linarith
  refine ⟨r, fun x χ hχ => ⟨fun h => key x _ ?_, fun h => key x _ ?_⟩⟩
  · filter_upwards [coeFn_cutTarget hχ (moveTarget x e), coeFn_moveTarget x e] with q h₁ h₂
    rw [h₁, h₂]
    refine ⟨fun hq => by rw [h _ hq, zero_smul], ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hχ.abs_le_one _).trans one_le_two) (norm_nonneg _)
  · filter_upwards [coeFn_cutTarget hχ (moveTarget x e), coeFn_moveTarget x e,
      Lp.coeFn_sub (cutTarget hχ (moveTarget x e)) (moveTarget x e)] with q h₁ h₂ h₃
    rw [h₃, Pi.sub_apply, h₁, h₂]
    refine ⟨fun hq => by rw [h _ hq, one_smul, sub_self], (norm_sub_le _ _).trans ?_⟩
    rw [norm_smul, Real.norm_eq_abs, two_mul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hχ.abs_le_one _)) le_rfl

/-- The bounded forms of a border, all of which see only the times in one bounded window. -/
theorem exists_borderForms_window (hp : 2 < p) (hp' : p ≠ ⊤) {n : ℕ}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin n → ℝ} (hQ : ∀ i, (fun u => Q u i) ∈ stripForms d) :
    ∃ (ρ : ℝ) (ℓ : Fin n → TR.StripSections d p →L[ℝ] ℝ),
      (∀ i, ∀ u : sectionSubmodule d, Q u i = ℓ i (sectionEmb hp' u)) ∧
      ∀ i, ∀ v w : TR.StripSections d p,
        (∀ q ∈ HeegaardFloer.strip, |q.2| ≤ ρ → CR.rep v q = CR.rep w q) → ℓ i v = ℓ i w := by
  choose x l hx hl using hQ
  refine ⟨∑ i, |(x i).2|, fun i => evalForm hp hp' ⟨x i, hx i⟩ (l i),
    fun i u => ?_, fun i v w h => ?_⟩
  · rw [evalForm_apply, rep_sectionEmb]
    exact congrFun (hl i) _
  · simp only [evalForm_apply]
    rw [h _ (hx i) (Finset.single_le_sum (fun j _ => abs_nonneg (x j).2) (Finset.mem_univ i))]

end FloerAnalysis.Orientation
