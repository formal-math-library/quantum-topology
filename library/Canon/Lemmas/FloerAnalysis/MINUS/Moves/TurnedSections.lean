/-
The half turn of the strip on sections and on the equation of a strip.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripEquation
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The strip turned by a half turn

The half turn `(s, t) ↦ (1 - s, -t)` of the strip exchanges the edges and the ends and keeps the
area.  It acts on sections of class `W^{1,p}` with real values on both edges, changing the sign of
the partial derivatives.  An equation whose coefficients are the turned ones, the term of order
zero with the opposite sign, is the turned equation with the opposite sign, so it has a regular
zero at the turned section.

## Main definitions

* `FloerAnalysis.StripTurn.turn`: the half turn of the plane that keeps the strip.
* `FloerAnalysis.StripTurn.turnSection`: the turned sections.

## Main results

* `FloerAnalysis.StripTurn.rep_turnSection`: their representatives.
* `FloerAnalysis.StripTurn.isRegularZero_turn`: regular zeros turn into regular zeros.
-/

open scoped ENNReal ContDiff
open MeasureTheory Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.StripTurn

/-- The half turn `(s, t) ↦ (1 - s, -t)`. -/
def turn (q : ℝ × ℝ) : ℝ × ℝ := (1, 0) - q

/-- The coordinates of a turned point. -/
theorem turn_apply (q : ℝ × ℝ) : turn q = (1 - q.1, -q.2) := by
  simp [turn, Prod.ext_iff]

/-- Two half turns are the identity. -/
theorem turn_turn (q : ℝ × ℝ) : turn (turn q) = q := sub_sub_cancel _ _

/-- The half turn is smooth. -/
theorem contDiff_turn {n : WithTop ℕ∞} : ContDiff ℝ n turn := contDiff_const.sub contDiff_id

/-- The derivative of the half turn is minus the identity. -/
theorem hasFDerivAt_turn (q : ℝ × ℝ) : HasFDerivAt turn (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
  (hasFDerivAt_id q).const_sub _

/-- The half turn as a homeomorphism. -/
def turnHomeomorph : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun := turn
  invFun := turn
  left_inv := turn_turn
  right_inv := turn_turn
  continuous_toFun := contDiff_turn.continuous (n := 0)
  continuous_invFun := contDiff_turn.continuous (n := 0)

/-- The half turn keeps the strip. -/
theorem turn_mem_strip_iff {q : ℝ × ℝ} : turn q ∈ strip ↔ q ∈ strip := by
  show turn q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ↔ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)
  simp only [turn_apply, mem_prod, mem_Icc, mem_univ, and_true]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The half turn keeps the area of the strip. -/
theorem measurePreserving_turn :
    MeasurePreserving turn (volume.restrict strip) (volume.restrict strip) := by
  have h : MeasurePreserving turn (volume : Measure (ℝ × ℝ)) volume := by
    rw [Measure.volume_eq_prod, show turn = Prod.map ((1 : ℝ) - ·) ((0 : ℝ) - ·) from rfl]
    exact (Measure.measurePreserving_sub_left _ _).prod (Measure.measurePreserving_sub_left _ _)
  have := h.restrict_preimage CR.measurableSet_strip
  rw [show turn ⁻¹' (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) = strip from
    ext fun q => turn_mem_strip_iff] at this
  exact this

section WeakPartial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Turning a map with a weak partial derivative on the strip turns the derivative and changes
its sign. -/
theorem hasWeakPartial_turn {v : ℝ × ℝ} {f g : ℝ × ℝ → V} (h : HasWeakPartial strip v f g) :
    HasWeakPartial strip v (f ∘ turn) fun x => -g (turn x) := by
  intro w hw hc hs
  set w' : ℝ × ℝ → ℝ := w ∘ turn with hw'
  have hsup : tsupport w' ⊆ interior strip := by
    intro x hx
    have h1 : turn x ∈ tsupport w := tsupport_comp_subset_preimage w turnHomeomorph.continuous hx
    have h2 : x ∈ turnHomeomorph ⁻¹' interior strip := hs h1
    rwa [turnHomeomorph.preimage_interior, show turnHomeomorph ⁻¹' strip = strip from
      ext fun q => turn_mem_strip_iff] at h2
  obtain ⟨hg, hf, he⟩ := h w' (hw.comp contDiff_turn) (hc.comp_homeomorph turnHomeomorph) hsup
  have hd : ∀ x, fderiv ℝ w' (turn x) v = -fderiv ℝ w x v := fun x => by
    have h1 : HasFDerivAt w' _ (turn x) :=
      ((hw.differentiable (by simp)) (turn (turn x))).hasFDerivAt.comp (turn x)
        (hasFDerivAt_turn (turn x))
    rw [h1.fderiv]
    simp [turn_turn]
  have e₁ : (fun x => w x • -g (turn x)) = fun x => -((fun x => w' x • g x) (turn x)) := by
    funext x
    simp [hw', turn_turn]
  have e₂ : (fun x => fderiv ℝ w x v • (f ∘ turn) x) =
      fun x => -((fun x => fderiv ℝ w' x v • f x) (turn x)) := by
    funext x
    simp [hd]
  have hemb : MeasurableEmbedding turn := turnHomeomorph.measurableEmbedding
  refine ⟨?_, ?_, ?_⟩
  · rw [e₁]
    exact ((measurePreserving_turn.integrable_comp_emb hemb).2 hg).neg
  · rw [e₂]
    exact ((measurePreserving_turn.integrable_comp_emb hemb).2 hf).neg
  · rw [e₁, e₂, integral_neg, integral_neg,
      measurePreserving_turn.integral_comp hemb fun x => w' x • g x,
      measurePreserving_turn.integral_comp hemb fun x => fderiv ℝ w' x v • f x, he]

end WeakPartial

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The action of the half turn on a jet: the partial derivatives change sign. -/
def turnJet (d : ℕ) : TR.Jet d →L[ℝ] TR.Jet d :=
  (ContinuousLinearMap.id ℝ (Fin d → ℂ)).prodMap
    (-ContinuousLinearMap.id ℝ ((Fin d → ℂ) × (Fin d → ℂ)))

/-- The value of the action on a jet. -/
theorem turnJet_apply (z : TR.Jet d) : turnJet d z = (z.1, -z.2.1, -z.2.2) := rfl

/-- Turned jets in `L^p`. -/
def turnLp (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (TR.Jet d) p (volume.restrict strip) →L[ℝ] Lp (TR.Jet d) p (volume.restrict strip) :=
  ((turnJet d).compLpL p (volume.restrict strip)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ turn measurePreserving_turn).toContinuousLinearMap

/-- The values of turned jets. -/
theorem turnLp_ae_eq (ξ : Lp (TR.Jet d) p (volume.restrict strip)) :
    ⇑(turnLp d p ξ) =ᵐ[volume.restrict strip] fun x => turnJet d (ξ (turn x)) := by
  refine ((turnJet d).coeFn_compLpL
    (Lp.compMeasurePreservingₗᵢ ℝ turn measurePreserving_turn ξ)).trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving ξ measurePreserving_turn] with x hx
  exact congrArg (turnJet d) hx

/-- Turned jets of sections are sections. -/
theorem turnLp_mem (ξ : TR.StripSections d p) :
    turnLp d p (CR.jet ξ) ∈
      stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p := by
  obtain ⟨⟨h₁, h₂⟩, -⟩ := ξ.2
  have hjet := turnLp_ae_eq (CR.jet ξ)
  refine ⟨⟨(hasWeakPartial_turn h₁).congr ?_ ?_, (hasWeakPartial_turn h₂).congr ?_ ?_⟩,
    CR.rep ξ ∘ turn, (CR.continuousOn_rep ξ).comp turnHomeomorph.continuous.continuousOn
      fun x hx => turn_mem_strip_iff.2 hx, ?_, fun t => ?_⟩
  · filter_upwards [hjet] with x hx
    exact (congrArg (fun z : TR.Jet d => z.1) hx).symm
  · filter_upwards [hjet] with x hx
    exact (congrArg (fun z : TR.Jet d => z.2.1) hx).symm
  · filter_upwards [hjet] with x hx
    exact (congrArg (fun z : TR.Jet d => z.1) hx).symm
  · filter_upwards [hjet] with x hx
    exact (congrArg (fun z : TR.Jet d => z.2.2) hx).symm
  · filter_upwards [hjet, measurePreserving_turn.quasiMeasurePreserving.ae_eq_comp
      (CR.rep_ae_eq ξ)] with x hx hx'
    exact (congrArg (fun z : TR.Jet d => z.1) hx).trans hx'
  · simp only [Function.comp_apply, turn_apply, sub_zero, sub_self]
    exact ⟨CR.rep_mem_right ξ (-t), CR.rep_mem_left ξ (-t)⟩

/-- The half turn on sections. -/
def turnSection (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TR.StripSections d p →L[ℝ] TR.StripSections d p :=
  ((turnLp d p).comp (stripBoundarySpace (fun _ => CR.realSubspace d)
    (fun _ => CR.realSubspace d) p).subtypeL).codRestrict _ turnLp_mem

/-- The jets of turned sections. -/
theorem jet_turnSection_ae_eq (ξ : TR.StripSections d p) :
    ⇑(CR.jet (turnSection d p ξ)) =ᵐ[volume.restrict strip]
      fun x => turnJet d (CR.jet ξ (turn x)) :=
  turnLp_ae_eq (CR.jet ξ)

/-- A section turned twice is the section. -/
theorem turnSection_turnSection (ξ : TR.StripSections d p) :
    turnSection d p (turnSection d p ξ) = ξ := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [jet_turnSection_ae_eq (turnSection d p ξ),
    measurePreserving_turn.quasiMeasurePreserving.ae_eq_comp (jet_turnSection_ae_eq ξ)]
    with x h₁ h₂
  refine h₁.trans ((congrArg (turnJet d) h₂).trans ?_)
  simp [Function.comp_apply, turn_turn, turnJet_apply]

/-- The half turn on sections is an isomorphism. -/
def turnEquiv (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TR.StripSections d p ≃L[ℝ] TR.StripSections d p :=
  .equivOfInverse (turnSection d p) (turnSection d p) turnSection_turnSection
    turnSection_turnSection

/-- The representative of a turned section is the turned representative. -/
theorem rep_turnSection (ξ : TR.StripSections d p) (x : ℝ × ℝ) :
    CR.rep (turnSection d p ξ) x = CR.rep ξ (turn x) := by
  by_cases hx : x ∈ strip
  · refine CR.rep_eqOn (turnSection d p ξ) ((CR.continuousOn_rep ξ).comp
      turnHomeomorph.continuous.continuousOn fun x hx => turn_mem_strip_iff.2 hx) ?_ hx
    filter_upwards [jet_turnSection_ae_eq ξ,
      measurePreserving_turn.quasiMeasurePreserving.ae_eq_comp (CR.rep_ae_eq ξ)] with x h₁ h₂
    rw [h₁]
    exact h₂
  · rw [CR.rep_of_notMem _ hx, CR.rep_of_notMem _ fun h => hx (turn_mem_strip_iff.1 h)]

/-- The turned values in `L^p` with the opposite sign. -/
def negTurnValue (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  -(Lp.compMeasurePreservingₗᵢ ℝ turn measurePreserving_turn).toContinuousLinearMap

/-- The values of turned classes. -/
theorem negTurnValue_ae_eq (f : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    ⇑(negTurnValue d p f) =ᵐ[volume.restrict strip] fun x => -f (turn x) := by
  filter_upwards [Lp.coeFn_neg (Lp.compMeasurePreserving turn measurePreserving_turn f),
    Lp.coeFn_compMeasurePreserving f measurePreserving_turn] with x h₁ h₂
  exact h₁.trans (congrArg Neg.neg h₂)

/-- A class turned twice with two signs is the class. -/
theorem negTurnValue_negTurnValue (f : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    negTurnValue d p (negTurnValue d p f) = f := by
  refine Lp.ext ?_
  filter_upwards [negTurnValue_ae_eq (negTurnValue d p f),
    measurePreserving_turn.quasiMeasurePreserving.ae_eq_comp (negTurnValue_ae_eq f)] with x h₁ h₂
  refine h₁.trans ((congrArg Neg.neg h₂).trans ?_)
  simp [turn_turn]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a a' : TR.LeadCoeff d P}
  {b b' : TR.ZeroCoeff d P}

omit [Fact (1 ≤ p)] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The expression with turned coefficients at turned jets. -/
theorem jetExpr_turn (ha : ∀ x z, a' x z = a (turn x) z) (hb : ∀ x z, b' x z = -b (turn x) z)
    (x : ℝ × ℝ) (c : P) (z : TR.Jet d) :
    TR.jetExpr a' b' x (c, turnJet d z) = -TR.jetExpr a b (turn x) (c, z) := by
  simp only [TR.jetExpr, turnJet_apply, ha, hb, map_neg]
  abel

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The equation with turned coefficients is the turned equation. -/
theorem stripMap_turn (ha : ∀ x z, a' x z = a (turn x) z) (hb : ∀ x z, b' x z = -b (turn x) z)
    (c : P) (ξ : TR.StripSections d p) :
    TR.stripMap a' b' (c, turnSection d p ξ) = negTurnValue d p (TR.stripMap a b (c, ξ)) := by
  set f : ℝ × ℝ → Fin d → ℂ := fun x => TR.jetExpr a b x (c, CR.jet ξ x) with hf
  set f' : ℝ × ℝ → Fin d → ℂ :=
    fun x => TR.jetExpr a' b' x (c, CR.jet (turnSection d p ξ) x) with hf'
  have he : f' =ᵐ[volume.restrict strip] fun x => -f (turn x) := by
    filter_upwards [jet_turnSection_ae_eq ξ] with x hx
    rw [hf', hf]
    simp only [hx, jetExpr_turn ha hb]
  unfold TR.stripMap
  by_cases h : MemLp f p (volume.restrict strip)
  · have h' : MemLp f' p (volume.restrict strip) :=
      (h.comp_measurePreserving measurePreserving_turn).neg.ae_eq he.symm
    rw [dif_pos h, dif_pos h']
    refine Lp.ext ?_
    filter_upwards [h'.coeFn_toLp, negTurnValue_ae_eq (h.toLp f),
      measurePreserving_turn.quasiMeasurePreserving.ae_eq_comp h.coeFn_toLp, he]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₄]
    exact congrArg Neg.neg h₃.symm
  · have h' : ¬MemLp f' p (volume.restrict strip) := fun h' => h <| by
      have h2 := ((h'.ae_eq he).comp_measurePreserving measurePreserving_turn).neg
      refine h2.ae_eq (Filter.Eventually.of_forall fun x => ?_)
      simp [turn_turn]
    rw [dif_neg h, dif_neg h', map_zero]

/-- **Regular zeros turn into regular zeros.** -/
theorem isRegularZero_turn (ha : ∀ x z, a' x z = a (turn x) z)
    (hb : ∀ x z, b' x z = -b (turn x) z) {c : P} {ξ : TR.StripSections d p}
    (h : TR.IsRegularZero a b (c, ξ)) : TR.IsRegularZero a' b' (c, turnSection d p ξ) := by
  set e : (P × TR.StripSections d p) ≃L[ℝ] (P × TR.StripSections d p) :=
    (ContinuousLinearEquiv.refl ℝ P).prodCongr (turnEquiv d p) with he
  set n : Lp (Fin d → ℂ) p (volume.restrict strip) ≃L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict strip) :=
    .equivOfInverse (negTurnValue d p) (negTurnValue d p) negTurnValue_negTurnValue
      negTurnValue_negTurnValue with hn
  have hmap : TR.stripMap a' b' = n ∘ (TR.stripMap a b ∘ e) := funext fun z => by
    show _ = negTurnValue d p (TR.stripMap a b (z.1, turnSection d p z.2))
    rw [← stripMap_turn ha hb, turnSection_turnSection]
  refine ⟨?_, fun g => ?_⟩
  · rw [stripMap_turn ha hb, h.1, map_zero]
  · obtain ⟨δ, hδ⟩ := h.2 (n.symm g)
    refine ⟨turnSection d p δ, ?_⟩
    have hz : e (c, turnSection d p ξ) = (c, ξ) :=
      Prod.ext rfl (turnSection_turnSection ξ)
    have hδ' : e (0, turnSection d p δ) = (0, δ) :=
      Prod.ext rfl (turnSection_turnSection δ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hδ ⊢
    rw [hmap, n.comp_fderiv, e.comp_right_fderiv, hz]
    show n (fderiv ℝ (TR.stripMap a b) (c, ξ) (e (0, turnSection d p δ))) = g
    rw [hδ', hδ, n.apply_symm_apply]

end FloerAnalysis.StripTurn
