/-
Decaying sections in the space of sections of class `W^{1,p}`, and regularity of solutions of
Fredholm equations with decaying right-hand side.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation.Basic
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation.Core
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming
import Canon.Lemmas.FloerAnalysis.TR.LinearisedFredholm
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay
import Canon.Lemmas.FloerAnalysis.Transverse.DecayingPreimage
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Decaying sections realised in `W^{1,p}`

The decaying sections lie in the sections of class `W^{1,p}`, the decaying right-hand sides
densely in `L^p`, and the evaluations at points are bounded.  If `∂_s + A ∂_t + B` is Fredholm
from `W^{1,p}` to `L^p`, each of its solutions with decaying right-hand side decays: bordered to
a bijection by point evaluations and decaying vectors, it stays bijective with the weight
`e^{δ √(1 + t²)}` for small `δ`, and the weighted solution with the weight taken off is the
solution.

## Main definitions

* `FloerAnalysis.Orientation.stripRealisation`: the Banach spaces of the decaying sections.

## Main results

* `FloerAnalysis.Orientation.mem_range_sectionEmb`: the regularity.
* `FloerAnalysis.Orientation.realises_linOperator`: a Fredholm operator realises its formula.
-/

open Set Filter MeasureTheory Topology SingularInstanton
open scoped ContDiff ENNReal

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FloerAnalysis.Orientation

open HeegaardFloer (strip stripTargets stripSections stripForms)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A decaying section is its own representative. -/
theorem rep_sectionEmb (hp' : p ≠ ⊤) (u : sectionSubmodule d) :
    CR.rep (sectionEmb (p := p) hp' u) = u := by
  funext x
  by_cases hx : x ∈ strip
  · exact CR.rep_eqOn _ u.2.1.2.1.continuousOn
      ((jet_sectionEmb hp' u).mono fun y hy => congrArg Prod.fst hy) hx
  · rw [CR.rep_of_notMem _ hx, u.2.1.1 x hx]

/-- Admitted right-hand sides that agree almost everywhere are equal. -/
theorem targetEmb_injective (hp' : p ≠ ⊤) : Function.Injective
    (targetEmb (d := d) (p := p) hp') := by
  intro f g h
  have he : (f : ℝ × ℝ → Fin d → ℂ) =ᵐ[stripVolume] g :=
    (targetEmb_ae_eq hp' f).symm.trans (h ▸ targetEmb_ae_eq hp' g)
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ strip
  · exact CR.eqOn_strip he f.2.2.1.continuousOn g.2.2.1.continuousOn hx
  · rw [f.2.1 x hx, g.2.1 x hx]

/-- The evaluation of a section at a point of the strip. -/
def evalAt (hp : 2 < p) (hp' : p ≠ ⊤) (x : strip) : TR.StripSections d p →L[ℝ] (Fin d → ℂ) :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (TR.repBounded hp hp')

/-- The evaluation of a section at a point of the strip, followed by a form. -/
def evalForm (hp : 2 < p) (hp' : p ≠ ⊤) (x : strip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    TR.StripSections d p →L[ℝ] ℝ :=
  ℓ.comp (evalAt hp hp' x)

/-- The value of the evaluation. -/
@[simp]
theorem evalForm_apply (hp : 2 < p) (hp' : p ≠ ⊤) (x : strip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ)
    (w : TR.StripSections d p) : evalForm hp hp' x ℓ w = ℓ (CR.rep w x) :=
  rfl

/-- The Banach spaces of the decaying sections and right-hand sides. -/
theorem stripRealisation_exists_form (hp : 2 < p) (hp' : p ≠ ⊤)
    {q : (ℝ × ℝ → Fin d → ℂ) → ℝ} (hq : q ∈ stripForms d) :
    ∃ ℓ : TR.StripSections d p →L[ℝ] ℝ, ∀ u : sectionSubmodule d,
      q u = ℓ (sectionEmb hp' u) := by
  obtain ⟨x, ℓ, hx, rfl⟩ := hq
  exact ⟨evalForm hp hp' ⟨x, hx⟩ ℓ, fun u => by rw [evalForm_apply, rep_sectionEmb]⟩

/-- The spaces `W^{1,p}` and `L^p` of the decaying sections and right-hand sides. -/
def stripRealisation (hp : 2 < p) (hp' : p ≠ ⊤) :
    Realisation (sectionSubmodule d) (targetSubmodule d) (stripForms d) (TR.StripSections d p)
      (Lp (Fin d → ℂ) p stripVolume) where
  emb := sectionEmb hp'
  tgt := targetEmb hp'
  emb_injective u v h := Subtype.ext (by rw [← rep_sectionEmb hp' u, h, rep_sectionEmb])
  tgt_injective := targetEmb_injective hp'
  denseRange_tgt := denseRange_targetEmb hp'
  exists_form _ hq := stripRealisation_exists_form hp hp' hq
  forms_separate u h := Subtype.ext (eq_zero_of_forms (u := (u : ℝ × ℝ → Fin d → ℂ)) u.2.1.1
    fun x hx ℓ => h _ ⟨x, ℓ, hx, rfl⟩)

/-- A tuple of forms depends continuously, as a map to `ℝⁿ`, on the forms. -/
theorem continuous_pi_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (n : ℕ) :
    Continuous fun ℓ : Fin n → W →L[ℝ] ℝ => ContinuousLinearMap.pi ℓ := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun ℓ ℓ' => ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  exact ((ℓ i - ℓ' i).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (norm_le_pi_norm (ℓ - ℓ') i) (norm_nonneg _))

/-- Bijectivity of bordered extensions is an open condition on all their data. -/
theorem eventually_bijective_bordered {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : W →L[ℝ] E} {m n : ℕ} {e : Fin m → E} {ℓ : Fin n → W →L[ℝ] ℝ}
    {M : Matrix (Fin n) (Fin m) ℝ} (h : Function.Bijective (bordered L e ℓ M)) :
    ∀ᶠ q : (W →L[ℝ] E) × (Fin m → E) × (Fin n → W →L[ℝ] ℝ) in 𝓝 (L, e, ℓ),
      Function.Bijective (bordered q.1 q.2.1 q.2.2 M) := by
  have hc : Continuous fun q : (W →L[ℝ] E) × (Fin m → E) × (Fin n → W →L[ℝ] ℝ) =>
      bordered q.1 q.2.1 q.2.2 M := by
    refine (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (.prodMk ?_ ?_)
    · refine ((((ContinuousLinearMap.compL ℝ (W × (Fin m → ℝ)) W E).flip
        (ContinuousLinearMap.fst ℝ W (Fin m → ℝ))).continuous).comp continuous_fst).add
        (continuous_finsetSum _ fun j _ => ?_)
      exact (ContinuousLinearMap.smulRightL ℝ (W × (Fin m → ℝ)) E
        ((ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.snd ℝ W (Fin m → ℝ)))).continuous.comp
          ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    · refine Continuous.add ?_ continuous_const
      exact ((ContinuousLinearMap.compL ℝ (W × (Fin m → ℝ)) W (Fin n → ℝ)).flip
        (ContinuousLinearMap.fst ℝ W (Fin m → ℝ))).continuous.comp
          ((continuous_pi_clm (W := W) n).comp (continuous_snd.comp continuous_snd))
  have hopen := (ContinuousLinearEquiv.isOpen (E := W × (Fin m → ℝ)) (F := E × (Fin n → ℝ))
    (𝕜 := ℝ)).mem_nhds ⟨ContinuousLinearEquiv.ofBijective (bordered L e ℓ M)
      (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  filter_upwards [hc.continuousAt.eventually hopen] with q hq
  obtain ⟨u, hu⟩ := hq
  rw [← hu]
  exact u.bijective

variable {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The operator with the weight `e^{δ √(1 + t²)}` tends to the operator as `δ` tends to zero. -/
theorem tendsto_linOperator_weighted (hA : ContinuousOn A strip) (hB : ContinuousOn B strip)
    (hb : ∃ C, ∀ x ∈ strip, ‖A x‖ ≤ C ∧ ‖B x‖ ≤ C) :
    Tendsto (fun δ : ℝ => (TR.linOperator A
      (fun x => B x - (δ * Transverse.timeSlope x.2) • A x) :
        TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume))
      (𝓝 0) (𝓝 (TR.linOperator A B)) := by
  obtain ⟨C, hC⟩ := hb
  refine (tendsto_iff_norm_sub_tendsto_zero
    (E := TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume)).2 ?_
  refine squeeze_zero' (g := fun δ : ℝ => |δ| * (2 * |C|))
    (Eventually.of_forall fun δ => ContinuousLinearMap.opNorm_nonneg _) ?_ ?_
  case refine_2 =>
    simpa using ((continuous_abs (G := ℝ)).tendsto 0).mul_const (2 * |C|)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with δ hδ
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hδ
  have hd : ∀ x ∈ strip, ‖(δ * Transverse.timeSlope x.2) • A x‖ ≤ |δ| * |C| := fun x hx => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg δ) (Transverse.abs_timeSlope_le _))
      ((hC x hx).1.trans (le_abs_self C)) (norm_nonneg _) (abs_nonneg δ)
  have hc : ContinuousOn (fun x => B x - (δ * Transverse.timeSlope x.2) • A x) strip :=
    hB.sub ((continuous_const.mul (Transverse.contDiff_timeSlope.continuous.comp
      continuous_snd)).continuousOn.smul hA)
  refine (TR.norm_linOperator_sub_le (C := 2 * |C|) (ε := |δ| * |C|) hA hA hc hB (by positivity)
    (fun x hx => ?_) fun x hx => ⟨by simp only [sub_self, norm_zero]; positivity,
      by rw [sub_sub_cancel_left, norm_neg]; exact hd x hx⟩).trans_eq (by ring)
  have h1 := (hC x hx).1.trans (le_abs_self C)
  have h2 := (hC x hx).2.trans (le_abs_self C)
  have h3 := (hd x hx).trans (mul_le_of_le_one_left (abs_nonneg C) hδ.le)
  exact ⟨by linarith [abs_nonneg C], (norm_sub_le _ _).trans (by linarith),
    by linarith [abs_nonneg C], by linarith [abs_nonneg C]⟩

open Classical in
/-- An admitted right-hand side times `e^{δ √(1 + t²)}` in `L^p`; zero if it is not there. -/
def weightedTarget (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) (f : ℝ × ℝ → Fin d → ℂ) :
    Lp (Fin d → ℂ) p stripVolume :=
  if h : MemLp (fun x => Real.exp (δ * Transverse.timeWeight x.2) • f x) p stripVolume
      then h.toLp _ else 0

/-- For small weights the weighted right-hand side is the multiple, and it tends to the
right-hand side. -/
theorem eventually_weightedTarget (hp' : p ≠ ⊤) (f : targetSubmodule d) :
    (∀ᶠ δ : ℝ in 𝓝[>] 0, ⇑(weightedTarget p δ (f : ℝ × ℝ → Fin d → ℂ)) =ᵐ[stripVolume]
      fun x => Real.exp (δ * Transverse.timeWeight x.2) • (f : ℝ × ℝ → Fin d → ℂ) x) ∧
    Tendsto (fun δ : ℝ => weightedTarget p δ (f : ℝ × ℝ → Fin d → ℂ)) (𝓝[>] 0)
      (𝓝 (targetEmb hp' f)) := by
  obtain ⟨ε, hε, hmem'⟩ := Transverse.memLp_weighted (p := p) hp' f.2
  have hmem : ∀ δ : ℝ, 0 < δ → δ < ε → MemLp
      (fun x => Real.exp (δ * Transverse.timeWeight x.2) • (f : ℝ × ℝ → Fin d → ℂ) x) p stripVolume
        := hmem'
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ⇑(weightedTarget p δ (f : ℝ × ℝ → Fin d → ℂ)) =ᵐ[stripVolume]
      fun x => Real.exp (δ * Transverse.timeWeight x.2) • (f : ℝ × ℝ → Fin d → ℂ) x := by
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    rw [weightedTarget, dif_pos (hmem δ hδ.1 hδ.2)]
    exact MemLp.coeFn_toLp _
  refine ⟨hev, ?_⟩
  obtain ⟨k, hk, K, hK⟩ := exists_decay_one f.2
  set K' : ℝ := (1 + 4 / k) * Real.exp k * |K| with hK'
  have hg : MemLp (fun x : ℝ × ℝ => K' * Real.exp (-(k / 2) * |x.2|)) p stripVolume :=
    TR.memLp_exp_decay (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp' K' (half_pos hk)
  set g : Lp ℝ p stripVolume := hg.toLp _
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
    fun δ => norm_nonneg (weightedTarget p δ (f : ℝ × ℝ → Fin d → ℂ) - targetEmb hp' f)) ?_
      (((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const
      ‖g‖).trans_eq (by simp)))
  filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ) < k / 4 by positivity)] with δ hδe hδ
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (weightedTarget p δ (f : ℝ × ℝ → Fin d → ℂ)) (targetEmb hp' f),
    hδe, targetEmb_ae_eq (p := p) hp' f, hg.coeFn_toLp, CR.ae_mem_strip]
    with x h₁ h₂ h₃ h₄ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄]
  set a : ℝ := δ * Transverse.timeWeight x.2
  have ht : 0 ≤ |x.2| := abs_nonneg _
  have ha0 : 0 ≤ a := mul_nonneg hδ.1.le ((abs_nonneg _).trans (Transverse.abs_le_timeWeight _))
  have hexp : |Real.exp a - 1| ≤ a * Real.exp a := by
    rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp ha0))]
    have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) (Real.exp_nonneg a)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
    nlinarith
  have hw : a ≤ δ * (1 + |x.2|) :=
    mul_le_mul_of_nonneg_left (Transverse.timeWeight_le _) hδ.1.le
  have hpoly : 1 + |x.2| ≤ (1 + 4 / k) * Real.exp (k / 4 * |x.2|) := by
    have h5 := Real.add_one_le_exp (k / 4 * |x.2|)
    have h6 : 4 / k * (k / 4 * |x.2|) = |x.2| := by field_simp
    nlinarith [show (0 : ℝ) ≤ 4 / k from by positivity, mul_nonneg hk.le ht]
  calc ‖Real.exp a • (f : ℝ × ℝ → Fin d → ℂ) x - (f : ℝ × ℝ → Fin d → ℂ) x‖
      = |Real.exp a - 1| * ‖(f : ℝ × ℝ → Fin d → ℂ) x‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul, sub_smul, one_smul]
    _ ≤ δ * ((1 + 4 / k) * Real.exp (k / 4 * |x.2|)) * Real.exp (k + k / 4 * |x.2|) *
          (|K| * Real.exp (-k * |x.2|)) := by
        refine mul_le_mul (hexp.trans (mul_le_mul
          (hw.trans (mul_le_mul_of_nonneg_left hpoly hδ.1.le)) (Real.exp_le_exp.2 (hw.trans ?_))
          (Real.exp_nonneg _) (mul_nonneg hδ.1.le (by positivity))))
          ((hK x hx).1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_nonneg _)))
          (norm_nonneg _) (mul_nonneg (mul_nonneg hδ.1.le (by positivity)) (Real.exp_nonneg _))
        nlinarith [hδ.2, hδ.1]
    _ = δ * (K' * Real.exp (-(k / 2) * |x.2|)) := by
        rw [hK', show -(k / 2) * |x.2| = k / 4 * |x.2| + k / 4 * |x.2| + -k * |x.2| by ring,
          Real.exp_add, Real.exp_add, Real.exp_add]
        ring
    _ ≤ δ * ‖K' * Real.exp (-(k / 2) * |x.2|)‖ :=
        mul_le_mul_of_nonneg_left (Real.le_norm_self _) hδ.1.le

set_option maxHeartbeats 800000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- A Fredholm operator is bordered to a bijection by admitted right-hand sides and evaluations
at points. -/
theorem exists_bordered_evaluations (hp : 2 < p) (hp' : p ≠ ⊤)
    {L : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume} (hL : L.IsFredholm) :
    ∃ (m n : ℕ) (ψ : Fin m → targetSubmodule d) (x : Fin n → strip)
      (ℓ₀ : Fin n → (Fin d → ℂ) →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin m) ℝ),
      Function.Bijective (bordered L (fun j => targetEmb hp' (ψ j))
        (fun i => evalForm hp hp' (x i) (ℓ₀ i)) M) := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  -- the operator on its solutions with admitted right-hand side
  set U := Submodule.comap L.toLinearMap (LinearMap.range (targetEmb (d := d) (p := p) hp'))
  set D : TR.StripSections d p → (ℝ × ℝ → Fin d → ℂ) := fun v =>
    (Function.invFun (targetEmb (d := d) (p := p) hp') (L v) : targetSubmodule d) with hD
  have hinv : ∀ v : U, targetEmb hp' (Function.invFun (targetEmb (d := d) (p := p) hp') (L v)) =
      L v := fun v => Function.invFun_eq v.2
  set Q : Set (TR.StripSections d p → ℝ) :=
    {q | ∃ (x : strip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ), q = evalForm hp hp' x ℓ}
  let R : Realisation U (targetSubmodule d) Q (TR.StripSections d p)
      (Lp (Fin d → ℂ) p stripVolume) :=
    { emb := U.subtype
      tgt := targetEmb hp'
      emb_injective := U.injective_subtype
      tgt_injective := targetEmb_injective hp'
      denseRange_tgt := denseRange_targetEmb hp'
      exists_form := fun _ ⟨x, ℓ, hq⟩ => ⟨evalForm hp hp' x ℓ, fun _ => by rw [hq]; rfl⟩
      forms_separate := fun v h => Subtype.ext (eq_zero_of_rep (eq_zero_of_forms
        (fun x hx => CR.rep_of_notMem _ hx) fun x hx ℓ => h _ ⟨⟨x, hx⟩, ℓ, rfl⟩)) }
  have hR : R.Realises D L :=
    { isLinearMap := by
        have hadd : ∀ v v' : U, (D (v + v' : U) : ℝ × ℝ → Fin d → ℂ) = D v + D v' := fun v v' =>
          congrArg Subtype.val (targetEmb_injective hp' (by
            rw [hinv, map_add, hinv, hinv, Submodule.coe_add, map_add]) :
              Function.invFun (targetEmb (d := d) (p := p) hp') (L (v + v' : U)) =
                Function.invFun (targetEmb (d := d) (p := p) hp') (L v) +
                  Function.invFun (targetEmb (d := d) (p := p) hp') (L v'))
        refine ⟨hadd, fun c v => ?_⟩
        exact congrArg Subtype.val (targetEmb_injective hp' (by
          rw [hinv, map_smul, hinv, Submodule.coe_smul, map_smul]) :
            Function.invFun (targetEmb (d := d) (p := p) hp') (L (c • v : U)) =
              c • Function.invFun (targetEmb (d := d) (p := p) hp') (L v))
      mapsTo := fun v => Subtype.coe_prop _
      comm := fun v => (hinv v).symm
      regular := fun v g hv => ⟨⟨v, ⟨g, hv.symm⟩⟩, rfl⟩ }
  obtain ⟨b, hbf⟩ := R.exists_framing hR hL
  choose x ℓ₀ hℓ₀ using hbf.2.1
  set ℓ : Fin b.n → TR.StripSections d p →L[ℝ] ℝ := fun i => evalForm hp hp' (x i) (ℓ₀ i) with hℓ
  have hbij := (R.isFraming_iff hR hL b hbf.1 hbf.2.1 ℓ fun i v => congrFun (hℓ₀ i) v).1 hbf
  exact ⟨b.m, b.n, fun j => ⟨b.ψ j, hbf.1 j⟩, x, ℓ₀, b.M, hbij⟩

set_option maxHeartbeats 800000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Regularity.**  When the operator is Fredholm, a solution of class `W^{1,p}` with admitted
right-hand side is a decaying section. -/
theorem mem_range_sectionEmb (hp : 2 < p) (hp' : p ≠ ⊤)
    (hA : HasUniformDerivBounds ⊤ (fun _ : Unit => A) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip)
    (hsq : ∀ x ∈ strip, ∀ v, A x (A x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖))
    (hL : (TR.linOperator A B : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume).IsFredholm)
    (w : TR.StripSections d p) (f : targetSubmodule d)
    (hw : TR.linOperator A B w = targetEmb hp' f) :
    w ∈ LinearMap.range (sectionEmb (d := d) (p := p) hp') := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨CA, -, hCA⟩ := hA.exists_norm_le
  obtain ⟨CB, -, hCB⟩ := hB.exists_norm_le
  have hb : ∃ C, ∀ x ∈ strip, ‖A x‖ ≤ C ∧ ‖B x‖ ≤ C := ⟨max CA CB, fun x hx =>
    ⟨(hCA () x hx).trans (le_max_left _ _), (hCB () x hx).trans (le_max_right _ _)⟩⟩
  have hAc := (hA.1 ()).continuousOn
  have hBc := (hB.1 ()).continuousOn
  set L : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume := TR.linOperator A B with hLdef
  obtain ⟨m, n, ψ, x, ℓ₀, M, hbij⟩ := exists_bordered_evaluations hp hp' hL
  set e : Fin m → Lp (Fin d → ℂ) p stripVolume := fun j => targetEmb hp' (ψ j) with he
  set ℓ : Fin n → TR.StripSections d p →L[ℝ] ℝ := fun i => evalForm hp hp' (x i) (ℓ₀ i) with hℓ
  -- a small weight
  set c : ℝ → Fin n → ℝ := fun δ i => Real.exp (-δ * Transverse.timeWeight (x i).1.2)
  have hlim : Tendsto (fun δ : ℝ => ((TR.linOperator A
      (fun z => B z - (δ * Transverse.timeSlope z.2) • A z) :
        TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume),
      (fun j => weightedTarget p δ (ψ j : ℝ × ℝ → Fin d → ℂ)), fun i => c δ i • ℓ i))
      (𝓝[>] 0) (𝓝 (L, e, ℓ)) :=
    (tendsto_linOperator_weighted hAc hBc hb).mono_left nhdsWithin_le_nhds |>.prodMk_nhds
      ((tendsto_pi_nhds.2 fun j => (eventually_weightedTarget hp' (ψ j)).2).prodMk_nhds
        (tendsto_pi_nhds.2 fun i => Tendsto.mono_left (by
          have : Continuous fun δ : ℝ => c δ i • ℓ i :=
            (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).smul continuous_const
          have h0 := this.tendsto 0
          simp only [c, neg_zero, zero_mul, Real.exp_zero, one_smul] at h0
          exact h0) nhdsWithin_le_nhds))
  obtain ⟨δ, hδbij, hδe, hδf, hδ⟩ := ((hlim.eventually (eventually_bijective_bordered hbij)).and
    ((eventually_all.2 fun j => (eventually_weightedTarget (p := p) hp' (ψ j)).1).and
      ((eventually_weightedTarget (p := p) hp' f).1.and self_mem_nhdsWithin))).exists
  obtain ⟨⟨η, q⟩, hηq⟩ := hδbij.2 (weightedTarget p δ (f : ℝ × ℝ → Fin d → ℂ), fun i => ℓ i w)
  rw [bordered_apply] at hηq
  obtain ⟨hη, hQ⟩ := Prod.mk.inj hηq
  -- the weight taken off
  set g : targetSubmodule d := f - ∑ j, q j • (ψ j)
  have hgm : MemLp (fun z => Real.exp (δ * Transverse.timeWeight z.2) •
      (g : ℝ × ℝ → Fin d → ℂ) z) p stripVolume ∧
      TR.linOperator A (fun z => B z - (δ * Transverse.timeSlope z.2) • A z) η =ᵐ[stripVolume]
        fun z => Real.exp (δ * Transverse.timeWeight z.2) • (g : ℝ × ℝ → Fin d → ℂ) z := by
    have hsum : ⇑(weightedTarget p δ (f : ℝ × ℝ → Fin d → ℂ) -
        ∑ j, q j • weightedTarget p δ (ψ j : ℝ × ℝ → Fin d → ℂ)) =ᵐ[stripVolume]
        fun z => Real.exp (δ * Transverse.timeWeight z.2) • (g : ℝ × ℝ → Fin d → ℂ) z := by
      filter_upwards [Lp.coeFn_sub (weightedTarget p δ (f : ℝ × ℝ → Fin d → ℂ))
          (∑ j, q j • weightedTarget p δ (ψ j : ℝ × ℝ → Fin d → ℂ)),
        Lp.coeFn_finsetSum Finset.univ
          (fun j => q j • weightedTarget p δ (ψ j : ℝ × ℝ → Fin d → ℂ)),
        eventually_all.2 fun j => Lp.coeFn_smul (q j)
          (weightedTarget p δ (ψ j : ℝ × ℝ → Fin d → ℂ)),
        eventually_all.2 hδe, hδf] with z h₁ h₂ h₃ h₄ h₅
      rw [h₁, Pi.sub_apply, h₂, h₅]
      simp only [Finset.sum_apply, h₃, Pi.smul_apply, h₄, g, Submodule.coe_sub,
        Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply, smul_sub, Finset.smul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => smul_comm _ _ _)
    exact ⟨(Lp.memLp _).ae_eq hsum, by rwa [← eq_sub_of_add_eq hη] at hsum⟩
  have hBs : ContDiffOn ℝ ∞ (fun z => B z - (δ * Transverse.timeSlope z.2) • A z) strip :=
    ((hB.1 ()).of_le le_rfl).sub ((contDiff_const.mul (Transverse.contDiff_timeSlope.comp
      contDiff_snd)).contDiffOn.smul ((hA.1 ()).of_le le_rfl))
  have hBb : ∃ C, ∀ z ∈ strip, ‖A z‖ ≤ C ∧ ‖B z - (δ * Transverse.timeSlope z.2) • A z‖ ≤ C :=
    ⟨max CA (CB + δ * CA), fun z hz => ⟨(hCA () z hz).trans (le_max_left _ _),
      ((norm_sub_le _ _).trans (add_le_add (hCB () z hz) (by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (show (0 : ℝ) < δ from hδ)]
        exact mul_le_mul (mul_le_of_le_one_right hδ.le (Transverse.abs_timeSlope_le _))
          (hCA () z hz) (norm_nonneg _) hδ.le))).trans (le_max_right _ _)⟩⟩
  obtain ⟨hvsm, hveq⟩ := Transverse.contDiffOn_rep_of_linOperator_eq hp hp'
    ((hA.1 ()).of_le le_rfl) hBs hsq hBb
    ((Real.contDiff_exp.comp (contDiff_const.mul
      (Transverse.contDiff_timeWeight.comp contDiff_snd))).contDiffOn.smul g.2.2.1) hgm.1
    (η := η) (Lp.ext (hgm.2.trans hgm.1.coeFn_toLp.symm))
  obtain ⟨u, hu, hue, hueq⟩ := Transverse.exists_decaying_of_weighted hp hp' hA hB hsq hinj g.2
    hδ hvsm fun z hz => by
      have h := hveq z hz
      rwa [sub_apply, ← add_sub_assoc] at h
  -- it is the solution
  have hLu := linOperator_sectionEmb (p := p) hp' hAc hBc hb ⟨u, hu⟩ g hueq
  have heq : bordered L e ℓ M (sectionEmb hp' ⟨u, hu⟩, q) = bordered L e ℓ M (w, 0) := by
    rw [bordered_apply, bordered_apply, hLu, hw]
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [g, e, map_sub, map_sum]
    · have := congrFun hQ i
      simp only [Pi.add_apply, smul_apply, smul_eq_mul] at this
      simp only [Pi.add_apply, Matrix.mulVec_zero, Pi.zero_apply, add_zero, ← this]
      simp [ℓ, c, rep_sectionEmb, hue]
  exact ⟨_, congrArg Prod.fst (hbij.1 heq)⟩

/-- **Realisation.**  A map that is given by the formula on the decaying sections is realised by
its Fredholm operator. -/
theorem realises_linOperator (hp : 2 < p) (hp' : p ≠ ⊤)
    (hA : HasUniformDerivBounds ⊤ (fun _ : Unit => A) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip)
    (hsq : ∀ x ∈ strip, ∀ v, A x (A x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖))
    (hL : (TR.linOperator A B : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume).IsFredholm)
    {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hlin : IsLinearMap ℝ fun u : sectionSubmodule d => D u)
    (hmaps : ∀ u : sectionSubmodule d, D u ∈ targetSubmodule d)
    (hD : ∀ u ∈ stripSections d, ∀ x ∈ Transverse.openStrip,
      D u x = fderiv ℝ u x (1, 0) + A x (fderiv ℝ u x (0, 1)) + B x (u x)) :
    (stripRealisation (d := d) hp hp').Realises D (TR.linOperator A B) where
  isLinearMap := hlin
  mapsTo := hmaps
  comm u := by
    obtain ⟨CA, -, hCA⟩ := hA.exists_norm_le
    obtain ⟨CB, -, hCB⟩ := hB.exists_norm_le
    exact linOperator_sectionEmb hp' (hA.1 ()).continuousOn (hB.1 ()).continuousOn
      ⟨max CA CB, fun x hx => ⟨(hCA () x hx).trans (le_max_left _ _),
        (hCB () x hx).trans (le_max_right _ _)⟩⟩ u ⟨D u, hmaps u⟩ fun x hx => (hD u u.2 x hx).symm
  regular w f h := mem_range_sectionEmb hp hp' hA hB hsq hinj hL w f h

end FloerAnalysis.Orientation
