/-
Operators of two coefficient fields realised between the Banach spaces of the decaying sections.
-/
import Canon.Lemmas.FloerAnalysis.CR.EndsHomotopy
import Canon.Lemmas.FloerAnalysis.CR.ConstantBound
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Setting
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.Coefficients
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation

/-!
# Operators of coefficient fields, and the models

The operator of two coefficient fields with bounded derivatives carries decaying sections to
decaying right-hand sides, linearly, and is realised by its extension to `W^{1,p}` when that is
Fredholm.  For the constant structure `i` and a potential with generic ends `a`, `b` this is so,
with index `∑ ⌊b / π⌋ - ∑ ⌊a / π⌋`.  The extensions depend continuously on fields that vary
continuously, uniformly on the strip.

## Main results

* `FloerAnalysis.Orientation.realises_fieldOperator`: the realisation.
* `FloerAnalysis.Orientation.isFredholm_index_modelOperator`: the models are Fredholm.
* `FloerAnalysis.Orientation.realises_modelOperator`: the models are realised.
* `FloerAnalysis.Orientation.continuousOn_linOperator_of_isSupContinuous`: continuity.
-/

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

noncomputable section

namespace FloerAnalysis.Orientation

open HeegaardFloer (strip stripTargets stripSections ConvergesAtEnd)


variable {d : ℕ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The value on the strip. -/
theorem fieldOperator_apply (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (ξ : ℝ × ℝ → Fin d → ℂ) {x : ℝ × ℝ} (hx : x ∈ strip) :
    fieldOperator A B ξ x =
      fderivWithin ℝ ξ strip x (1, 0) + A x (fderivWithin ℝ ξ strip x (0, 1)) + B x (ξ x) :=
  if_pos hx

/-- The operator is zero off the strip. -/
theorem fieldOperator_of_notMem (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (ξ : ℝ × ℝ → Fin d → ℂ) {x : ℝ × ℝ} (hx : x ∉ strip) : fieldOperator A B ξ x = 0 :=
  if_neg hx

/-- On decaying sections the operator is linear. -/
theorem isLinearMap_fieldOperator (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    IsLinearMap ℝ fun u : sectionSubmodule d => fieldOperator A B u := by
  have hd : ∀ (w : sectionSubmodule d) {x : ℝ × ℝ}, x ∈ strip →
      DifferentiableWithinAt ℝ (w : ℝ × ℝ → Fin d → ℂ) strip x := fun w x hx =>
    (w.2.1.2.1 x hx).differentiableWithinAt (by simp)
  refine ⟨fun u v => funext fun x => ?_, fun c u => funext fun x => ?_⟩ <;>
    by_cases hx : x ∈ strip
  · rw [Pi.add_apply, fieldOperator_apply A B _ hx, fieldOperator_apply A B _ hx,
      fieldOperator_apply A B _ hx, Submodule.coe_add,
      fderivWithin_add (uniqueDiffOn_strip x hx) (hd u hx) (hd v hx)]
    simp only [add_apply, map_add, Pi.add_apply]
    abel
  · simp [fieldOperator_of_notMem A B _ hx]
  · rw [Pi.smul_apply, fieldOperator_apply A B _ hx, fieldOperator_apply A B _ hx,
      Submodule.coe_smul, fderivWithin_const_smul (uniqueDiffOn_strip x hx) (hd u hx)]
    simp only [smul_apply, map_smul, Pi.smul_apply, smul_add]
  · simp [fieldOperator_of_notMem A B _ hx]

/-- Coefficients with bounded derivatives carry decaying sections to decaying right-hand
sides. -/
theorem fieldOperator_mem_targets (hA : HasUniformDerivBounds ⊤ (fun _ : Unit => A) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip) (u : sectionSubmodule d) :
    fieldOperator A B u ∈ targetSubmodule d := by
  have hu := (mem_stripTargets_iff.1 u.2.1).2
  set f : ℝ × ℝ → Fin d → ℂ := (u : ℝ × ℝ → Fin d → ℂ)
  have hds : ∀ v : ℝ × ℝ, indicator strip (fun p => fderivWithin ℝ f strip p v) ∈
      stripTargets d := by
    intro v
    refine mem_stripTargets_iff.2 ⟨fun p hp => indicator_of_notMem hp _, fun m => ?_⟩
    exact ((hu (m + 1)).fderiv.clm_comp
      (ContinuousLinearMap.apply ℝ (Fin d → ℂ) v)).congr fun p hp => indicator_of_mem hp _
  have h := (targetSubmodule d).add_mem ((targetSubmodule d).add_mem (hds (1, 0))
    (clm_apply_mem_stripTargets (hasBoundedDeriv_of_uniform hA) (hds (0, 1))))
    (clm_apply_mem_stripTargets (hasBoundedDeriv_of_uniform hB) u.2.1)
  convert h using 1
  funext p
  by_cases hp : p ∈ strip
  · rw [fieldOperator_apply A B _ hp]
    simp [indicator_of_mem hp, f]
  · simp [fieldOperator_of_notMem A B _ hp, hp, f, u.2.1.1 p hp]

/-- The operator of a representative is the operator of its two coefficient fields. -/
theorem operator_eq_fieldOperator {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (r : HeegaardFloer.StripRep d X)
    (J : HeegaardFloer.EndomorphismPath (modelWithCornersSelf ℝ (Fin d → ℂ)) X) :
    r.operator J = fieldOperator (lead r J) r.potential := by
  funext ξ x
  by_cases hx : x ∈ strip
  · rw [fieldOperator_apply _ _ ξ hx]
    exact if_pos hx
  · rw [fieldOperator_of_notMem _ _ ξ hx]
    exact if_neg hx

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Realisation.**  A Fredholm operator of coefficient fields with bounded derivatives, with a
totally real edge condition, realises its formula. -/
theorem realises_fieldOperator (hp : 2 < p) (hp' : p ≠ ⊤)
    (hA : HasUniformDerivBounds ⊤ (fun _ : Unit => A) strip)
    (hB : HasUniformDerivBounds ⊤ (fun _ : Unit => B) strip)
    (hsq : ∀ x ∈ strip, ∀ v, A x (A x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖))
    (hL : (TR.linOperator A B : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p stripVolume).IsFredholm) :
    (stripRealisation (d := d) hp hp').Realises (fieldOperator A B) (TR.linOperator A B) :=
  realises_linOperator hp hp' hA hB hsq hinj hL (isLinearMap_fieldOperator A B)
    (fieldOperator_mem_targets hA hB) fun u _ x hx => by
      rw [fieldOperator_apply A B u (Transverse.openStrip_subset_strip hx),
        fderivWithin_of_mem_nhds (mem_of_superset (Transverse.isOpen_openStrip.mem_nhds hx)
          Transverse.openStrip_subset_strip)]

/-- For multiplication by `i` the edge condition is totally real. -/
theorem norm_le_coordIm_mulI (v : Fin d → ℂ) :
    ‖v‖ ≤ 1 * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (Gauge.mulI d v)‖) := by
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  refine (Complex.norm_le_abs_re_add_abs_im (v k)).trans ?_
  rw [add_comm]
  exact add_le_add (le_trans (by simp [TorusChart.coordIm])
      (norm_le_pi_norm (TorusChart.coordIm d v) k))
    (le_trans (by simp [TorusChart.coordIm, Gauge.mulI])
      (norm_le_pi_norm (TorusChart.coordIm d (Gauge.mulI d v)) k))

variable {a b : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A potential has bounded derivatives of all orders. -/
theorem IsPotential.hasUniformDerivBounds (hS : IsPotential a b S) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => S) strip :=
  (hasBoundedDeriv_of_ends hS.contDiffOn
    (hasBoundedDeriv_endRegion (R₀ := 0) (R₁ := 1) (fun p hp => hS.contDiffOn p hp.1)
      contDiffOn_const hS.right one_pos)
    (hasBoundedDeriv_endRegion (R₀ := 0) (R₁ := 1) (fun p hp => hS.contDiffOn p hp.1)
      contDiffOn_const hS.left one_pos)).uniform

/-- A map that converges at an end is uniformly close to its limit far out. -/
theorem exists_norm_sub_le_of_convergesAtEnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : ConvergesAtEnd f l σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ x ∈ strip, R ≤ ((σ : ℤ) : ℝ) * x.2 → ‖f x - l x.1‖ ≤ ε := by
  obtain ⟨δ, hδ, C, R, hC⟩ := h 0
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((show Tendsto (fun t => |C| * Real.exp (-δ * t)) atTop
    (𝓝 0) by simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul |C|).eventually
        (ge_mem_nhds hε))
  refine ⟨max R T, fun x hx hxR => ?_⟩
  have h1 := hC x hx ((le_max_left _ _).trans hxR)
  rw [norm_iteratedFDerivWithin_zero] at h1
  have habs : ((σ : ℤ) : ℝ) * x.2 ≤ |x.2| := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
  exact (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _))).trans
    (hT _ (((le_max_right _ _).trans hxR).trans habs))

set_option maxHeartbeats 800000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **The models are Fredholm**, of index `∑ ⌊b / π⌋ - ∑ ⌊a / π⌋`. -/
theorem isFredholm_index_modelOperator (hp : 2 < p) (hp' : p ≠ ⊤) (ha : IsGeneric a)
    (hb : IsGeneric b) (hS : IsPotential a b S) :
    (TR.linOperator (fun _ => Gauge.mulI d) S : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p stripVolume).IsFredholm ∧
      (TR.linOperator (fun _ => Gauge.mulI d) S : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p (Measure.restrict volume
          (Icc (0 : ℝ) 1 ×ˢ univ))).toLinearMap.index =
        ∑ k, ⌊b k / Real.pi⌋ - ∑ k, ⌊a k / Real.pi⌋ := by
  obtain ⟨C, -, hC⟩ := hS.hasUniformDerivBounds.exists_norm_le
  rw [TR.linOperator_eq_crOperator (fun x _ v => by simp [Gauge.mulI]) hS.contDiffOn.continuousOn
    ⟨C, fun x hx => hC () x hx⟩]
  refine CR.isFredholm_index_eq_of_ends_homotopy (P := fun _ _ => diagI b)
    (M := fun _ _ => diagI a) hp hp' hS.contDiffOn.continuousOn ⟨C, fun x hx => hC () x hx⟩
    continuousOn_const continuousOn_const (fun ε hε => ?_) (fun ε hε => ?_) ha hb
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => CR.exists_norm_le_crOperator_const hp hp' b hb)
    (fun _ _ => CR.exists_norm_le_crOperator_const hp hp' a ha)
  · obtain ⟨R, hR⟩ := exists_norm_sub_le_of_convergesAtEnd hS.right hε
    exact ⟨R, fun x hx hxR => hR x hx (by simpa using hxR)⟩
  · obtain ⟨R, hR⟩ := exists_norm_sub_le_of_convergesAtEnd hS.left hε
    exact ⟨-R, fun x hx hxR => hR x hx (by simp; linarith)⟩

/-- **The models are realised.** -/
theorem realises_modelOperator (hp : 2 < p) (hp' : p ≠ ⊤) (ha : IsGeneric a) (hb : IsGeneric b)
    (hS : IsPotential a b S) :
    (stripRealisation (d := d) hp hp').Realises (modelOperator S)
      (TR.linOperator (fun _ => Gauge.mulI d) S) :=
  realises_fieldOperator hp hp'
    (.of_const (c := fun _ : Unit => Gauge.mulI d) fun _ => le_rfl) hS.hasUniformDerivBounds
    (fun _ _ v => funext fun k => by simp [Gauge.mulI, ← mul_assoc])
    (fun _ _ _ v => norm_le_coordIm_mulI v) (isFredholm_index_modelOperator hp hp' ha hb hS).1

/-- Coefficient fields that are bounded and vary continuously, uniformly on the strip, give
norm continuous operators. -/
theorem continuousOn_linOperator_of_isSupContinuous {P : Type*} [TopologicalSpace P] {K : Set P}
    {A B : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ∀ τ ∈ K, ContinuousOn (A τ) strip) (hB : ∀ τ ∈ K, ContinuousOn (B τ) strip)
    (hb : ∀ τ ∈ K, ∃ C, ∀ x ∈ strip, ‖A τ x‖ ≤ C ∧ ‖B τ x‖ ≤ C)
    (hAc : IsSupContinuous A K) (hBc : IsSupContinuous B K) :
    ContinuousOn (fun τ => (TR.linOperator (A τ) (B τ) : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p stripVolume)) K := by
  intro τ₀ hτ₀
  refine (tendsto_iff_norm_sub_tendsto_zero (E := TR.StripSections d p →L[ℝ]
    Lp (Fin d → ℂ) p stripVolume)).2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨C, hC⟩ := hb τ₀ hτ₀
  filter_upwards [hAc τ₀ hτ₀ (min (ε / 4) 1) (by positivity),
    hBc τ₀ hτ₀ (min (ε / 4) 1) (by positivity), self_mem_nhdsWithin] with τ h₁ h₂ hτ
  rw [dist_zero_right, norm_norm]
  refine (TR.norm_linOperator_sub_le (hA τ hτ) (hA τ₀ hτ₀) (hB τ hτ) (hB τ₀ hτ₀)
    (ε := ε / 4) (C := C + 1) (by positivity) (fun x hx => ?_) fun x hx =>
      ⟨(h₁ x hx).trans (min_le_left _ _), (h₂ x hx).trans (min_le_left _ _)⟩).trans_lt
        (by linarith)
  refine ⟨?_, ?_, (hC x hx).1.trans (le_add_of_nonneg_right zero_le_one),
    (hC x hx).2.trans (le_add_of_nonneg_right zero_le_one)⟩
  · exact (norm_le_norm_add_norm_sub' _ (A τ₀ x)).trans
      (add_le_add (hC x hx).1 ((h₁ x hx).trans (min_le_right _ _)))
  · exact (norm_le_norm_add_norm_sub' _ (B τ₀ x)).trans
      (add_le_add (hC x hx).2 ((h₂ x hx).trans (min_le_right _ _)))

end FloerAnalysis.Orientation
