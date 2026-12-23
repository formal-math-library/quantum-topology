/-
The equation of a level in its chart of increments.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.GluedAbsorption

/-!
# The equation of a level in a chart of increments

Around a point `z₀` a level of a system of strips sends an increment to the glued equation at
`z₀` moved by it.  It is strictly differentiable at zero, and it absorbs the increments whose
parameter and readings are small: they stay in the domain and move it by the derivative up to a
small multiple of their norm.

## Main results

* `BorderedFloer.Strips.Gluing.exists_mem_stripDomain_add`: increments with small values stay in
  the domain of a strip.
* `BorderedFloer.Strips.Gluing.exists_mem_gluedDomain_add`: and of a glued equation.
* `BorderedFloer.Strips.Gluing.hasStrictFDerivAt_level`: differentiability.
* `BorderedFloer.Strips.Gluing.exists_absorb_level`: absorption.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Gluing

open Linear

/-- A map into a subspace is strictly differentiable when its composite with the inclusion is. -/
theorem hasStrictFDerivAt_of_subtypeL {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Submodule ℝ Y} {N : X → s} {D : X →L[ℝ] s}
    {x : X} (h : HasStrictFDerivAt (fun x => s.subtypeL (N x)) (s.subtypeL.comp D) x) :
    HasStrictFDerivAt N D x := by
  rw [hasStrictFDerivAt_iff_isLittleO] at h ⊢
  rw [← Asymptotics.isLittleO_norm_left] at h ⊢
  exact h.congr (fun q => by simp [Submodule.coe_norm]) fun _ => rfl

/-- An absorption estimate passes to a map into a subspace that reads it through a contraction. -/
theorem eventually_absorb_comp {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : X →L[ℝ] Y) (hJ : ∀ e, ‖J e‖ ≤ ‖e‖) {g : Y → V} {g' : Y →L[ℝ] V} {y₀ : Y} {O : Set Y}
    {small : Y → Prop} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ᶠ y in 𝓝 y₀, ∀ e, small e → y + e ∈ O ∧ ‖g (y + e) - g y - g' e‖ ≤ κ * ‖e‖)
    {s : Submodule ℝ V} {N : X → s} {D : X →L[ℝ] s} (hN : ∀ x, (N x : V) = g (y₀ + J x))
    (hD : ∀ x, (D x : V) = g' (J x)) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ e, small (J e) →
      y₀ + J (x + e) ∈ O ∧ ‖N (x + e) - N x - D e‖ ≤ κ * ‖e‖ := by
  filter_upwards [((J.continuous.const_add y₀).tendsto' 0 y₀ (by simp)).eventually h] with x hx
    e he
  obtain ⟨h₁, h₂⟩ := hx (J e) he
  rw [add_assoc, ← map_add] at h₁ h₂
  refine ⟨h₁, le_trans (le_of_eq ?_) (h₂.trans (mul_le_mul_of_nonneg_left (hJ e) hκ))⟩
  rw [Submodule.coe_norm]
  simp only [AddSubgroupClass.coe_sub, hN, hD]

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Increments with small parameter and values stay in the domain of a strip. -/
theorem exists_mem_stripDomain_add {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} (hU : IsOpen U) {ρ : ℝ}
    {z₀ : P × TR.StripSections d p} (hz₀ : z₀ ∈ TR.stripDomain U ρ) :
    ∃ m > 0, ∀ᶠ z in 𝓝 z₀, ∀ e : P × TR.StripSections d p, ‖e.1‖ ≤ m →
      (∀ x, ‖CR.rep e.2 x‖ ≤ m) → z + e ∈ TR.stripDomain U ρ := by
  obtain ⟨hc, hξ⟩ := (TR.mem_stripDomain_iff hp hp').1 hz₀
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU _ hc
  obtain ⟨s, hs₁, hs₂⟩ := exists_between hξ
  refine ⟨min (δ / 2) (ρ - s), lt_min (by positivity) (by linarith), ?_⟩
  filter_upwards [(continuous_fst.tendsto z₀).eventually (Metric.ball_mem_nhds _ (half_pos hδ)),
    ((TR.stripEval hp hp').continuous.comp continuous_snd).norm.continuousAt.eventually
      (gt_mem_nhds hs₁)] with z hz hzs e he₁ he₂
  refine (TR.mem_stripDomain_iff hp hp').2 ⟨hδU ?_, ?_⟩
  · rw [dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖(z + e).1 - z₀.1‖ = ‖(z.1 - z₀.1) + e.1‖ := by rw [Prod.fst_add]; congr 1; abel
      _ ≤ ‖z.1 - z₀.1‖ + ‖e.1‖ := norm_add_le _ _
      _ < δ := by linarith [he₁.trans (min_le_left _ _)]
  · rw [Prod.snd_add, map_add]
    refine (norm_add_le _ _).trans_lt ?_
    have he : ‖TR.stripEval hp hp' e.2‖ ≤ ρ - s :=
      (BoundedContinuousFunction.norm_le (by linarith)).2 fun x =>
        (he₂ _).trans (min_le_right _ _)
    simp only [Function.comp_apply] at hzs
    linarith

variable {ι : Type*} [Fintype ι] {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] {r G : ι → ι → Transfer d} {a : ι → TR.LeadCoeff d Q}
  {b : ι → TR.ZeroCoeff d Q} {U : Set Q} {ρ R : ι → ℝ} {S S' : GluingSystem ι d}
  {z₀ : Q × (ι → TR.StripSections d p)} {N : Q × S.sections p → S'.values p}
  {D : Q × S.sections p →L[ℝ] S'.values p}

set_option maxSynthPendingDepth 3 in
/-- The equation of a level is strictly differentiable at zero, with the derivative of the glued
equation. -/
theorem hasStrictFDerivAt_level (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) (hU : IsOpen U)
    (hz₀ : z₀ ∈ gluedDomain r U ρ)
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z₀ + (x.1, (x.2 : ι → TR.StripSections d p))))
    (hD : ∀ x, (D x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (Strips.gluedMap r G a b) z₀ (x.1, (x.2 : ι → TR.StripSections d p))) :
    HasStrictFDerivAt N D 0 := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  set J : Q × S.sections p →L[ℝ] Q × (ι → TR.StripSections d p) :=
    (ContinuousLinearMap.id ℝ Q).prodMap (S.sections p).subtypeL
  have h₁ : HasStrictFDerivAt (Strips.gluedMap r G a b)
      (fderiv ℝ (Strips.gluedMap r G a b) z₀) (z₀ + J 0) :=
    ((congrArg (z₀ + ·) J.map_zero).trans (add_zero z₀)).symm ▸
      ((contDiffOn_gluedMap hp hp' h).contDiffAt
        ((isOpen_gluedDomain hp hp' r hU ρ).mem_nhds hz₀)).hasStrictFDerivAt (by simp)
  have h₂ := h₁.comp (0 : Q × S.sections p) (J.hasStrictFDerivAt.const_add z₀)
  have h₃ : HasStrictFDerivAt (fun x => (S'.values p).subtypeL (N x))
      ((S'.values p).subtypeL.comp D) 0 := by
    refine (h₂.congr_of_eventuallyEq (Eventually.of_forall fun x => (hN x).symm)).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun x => (hD x).symm
  exact hasStrictFDerivAt_of_subtypeL (X := Q × S.sections p)
    (Y := ι → Lp (Fin d → ℂ) p (volume.restrict strip)) (s := S'.values p) (N := N) (D := D) h₃

set_option maxSynthPendingDepth 3 in
omit [FiniteDimensional ℝ Q] in
/-- Increments with small parameter and readings stay in the domain of a glued equation. -/
theorem exists_mem_gluedDomain_add (hp : 2 < p) (hp' : p ≠ ⊤) (hU : IsOpen U)
    (hz₀ : z₀ ∈ gluedDomain r U ρ) :
    ∃ m > 0, ∀ᶠ z in 𝓝 z₀, ∀ e : Q × (ι → TR.StripSections d p), ‖e.1‖ ≤ m →
      (∀ j y, ‖CR.rep (combine r p e.2 j) y‖ ≤ m) → z + e ∈ gluedDomain r U ρ := by
  choose m hm h using fun j => exists_mem_stripDomain_add hp hp' hU (hz₀.2 j)
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU _ hz₀.1
  obtain ⟨m₀, hm₀, hm₀j⟩ : ∃ m₀ > 0, ∀ j, m₀ ≤ m j := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, hι.elim⟩
    · obtain ⟨j₀, -, hj₀⟩ := Finset.univ.exists_min_image m Finset.univ_nonempty
      exact ⟨m j₀, hm j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
  refine ⟨min m₀ (δ / 2), lt_min hm₀ (half_pos hδ), ?_⟩
  filter_upwards [(continuous_fst.tendsto z₀).eventually (Metric.ball_mem_nhds _ (half_pos hδ)),
    eventually_all.2 fun j => ((readAt (p := p) (Q := Q) r j).continuous.tendsto z₀).eventually
      (h j)] with z hz hzd e he₁ he₂
  refine ⟨hδU ?_, fun j => ?_⟩
  · rw [dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖(z + e).1 - z₀.1‖ = ‖(z.1 - z₀.1) + e.1‖ := by rw [Prod.fst_add]; congr 1; abel
      _ ≤ ‖z.1 - z₀.1‖ + ‖e.1‖ := norm_add_le _ _
      _ < δ := by linarith [he₁.trans (min_le_right _ _)]
  · refine ((readAt r j).map_add z e).symm ▸ hzd j (readAt r j e) ?_ fun y => ?_
    · exact he₁.trans ((min_le_left _ _).trans (hm₀j j))
    · exact (he₂ j y).trans ((min_le_left _ _).trans (hm₀j j))

set_option maxSynthPendingDepth 3 in
/-- **Absorption by a level.**  An increment with small parameter and readings keeps the points
near zero in the domain and moves the equation by the derivative up to a small multiple of its
norm. -/
theorem exists_absorb_level (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j)) (hU : IsOpen U)
    (hz₀ : z₀ ∈ gluedDomain r U ρ)
    (hN : ∀ x, (N x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      Strips.gluedMap r G a b (z₀ + (x.1, (x.2 : ι → TR.StripSections d p))))
    (hD : ∀ x, (D x : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (Strips.gluedMap r G a b) z₀ (x.1, (x.2 : ι → TR.StripSections d p)))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ m > 0, ∀ᶠ x in 𝓝 (0 : Q × S.sections p), ∀ e : Q × S.sections p, ‖e.1‖ ≤ m →
      (∀ j y, ‖CR.rep (combine r p (e.2 : ι → TR.StripSections d p) j) y‖ ≤ m) →
      z₀ + ((x + e).1, ((x + e).2 : ι → TR.StripSections d p)) ∈ gluedDomain r U ρ ∧
        ‖N (x + e) - N x - D e‖ ≤ κ * ‖e‖ := by
  refine (exists_absorb_gluedMap (r := r) (G := G) hp hp' h hU hz₀ hκ).elim fun m₁ hm₁ =>
    (exists_mem_gluedDomain_add (r := r) hp hp' hU hz₀).elim fun m₂ hm₂ =>
      ⟨min m₁ m₂, lt_min hm₁.1 hm₂.1, ?_⟩
  have h₁₂ : ∀ᶠ z in 𝓝 z₀, ∀ e : Q × (ι → TR.StripSections d p), (‖e.1‖ ≤ min m₁ m₂ ∧
      ∀ j y, ‖CR.rep (combine r p e.2 j) y‖ ≤ min m₁ m₂) → z + e ∈ gluedDomain r U ρ ∧
        ‖Strips.gluedMap r G a b (z + e) - Strips.gluedMap r G a b z -
          fderiv ℝ (Strips.gluedMap r G a b) z₀ e‖ ≤ κ * ‖e‖ := by
    filter_upwards [hm₁.2, hm₂.2] with z hz hzd e he
    exact ⟨hzd e (he.1.trans (min_le_right _ _)) fun j y => (he.2 j y).trans (min_le_right _ _),
      hz e (he.1.trans (min_le_left _ _)) fun j y => (he.2 j y).trans (min_le_left _ _)⟩
  exact (eventually_absorb_comp ((ContinuousLinearMap.id ℝ Q).prodMap (S.sections p).subtypeL)
    (fun e => max_le (norm_fst_le e) (norm_snd_le e)) hκ.le h₁₂ hN hD).mono
      fun x hx e he₁ he₂ => hx e ⟨he₁, he₂⟩

end BorderedFloer.Strips.Gluing
