import Canon.CobordismLow.DimensionOne.Proofs.Circles.Regular
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreSubmanifold
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Critical times are null

Along a chart of a member the critical points are critical points of a smooth function of one
variable, so the critical times at each parameter form a null compact set and the regular times
are open and dense.

## Main results

* `CobordismLow.DimensionOne.isCompact_criticalTimes`, `interior_criticalTimes_eq_empty`.
-/

open CategoryTheory Set Filter MeasureTheory Canon Canon.Bordism
open scoped Topology ContDiff

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- The critical times of a member. -/
def criticalTimes (σ : BordismFamily 1 m k a.len) (s : Canon.TopologicalSimplex a.len) : Set ℝ :=
  (fun p : Point 1 a.len => p.1.2 0) '' (criticalPoints σ ∩ Prod.snd ⁻¹' {s})

/-- A time is regular exactly when it is not critical. -/
theorem isRegularTime_iff_notMem {σ : BordismFamily 1 m k a.len}
    {s : Canon.TopologicalSimplex a.len} {t : ℝ} :
    IsRegularTime σ s t ↔ t ∉ criticalTimes σ s := by
  rw [isRegularTime_iff]
  exact ⟨fun h ⟨p, ⟨hp, hps⟩, hpt⟩ => h p hp hps hpt, fun h p hp hps hpt => h ⟨p, ⟨hp, hps⟩, hpt⟩⟩

/-- The critical times of a member form a compact set. -/
theorem isCompact_criticalTimes {σ : BordismFamily 1 m k a.len}
    (s : Canon.TopologicalSimplex a.len) : IsCompact (criticalTimes σ s) :=
  ((isCompact_criticalPoints σ).inter_right
    (isClosed_singleton.preimage continuous_snd)).image (continuous_time.comp continuous_fst)

/-- The critical times of a member form a null set. -/
theorem volume_criticalTimes {σ : BordismFamily 1 m k a.len}
    (s : Canon.TopologicalSimplex a.len) : volume (criticalTimes σ s) = 0 := by
  obtain ⟨N, hN, hfam⟩ := σ.isBordismFamily_total.exists_chart
  let M : Set ((Fin N → ℝ) × (Fin 1 → ℝ)) := {v | (v, s) ∈ inclPoint N ⁻¹' σ.total}
  let pr : Point 1 a.len → (Fin N → ℝ) × (Fin 1 → ℝ) := fun p => projLinear 1 N p.1
  let Z : Set ((Fin N → ℝ) × (Fin 1 → ℝ)) := pr '' (criticalPoints σ ∩ Prod.snd ⁻¹' {s})
  have hZc : IsCompact Z :=
    ((isCompact_criticalPoints σ).inter_right
      (isClosed_singleton.preimage continuous_snd)).image
        ((projLinear 1 N).continuous.comp continuous_fst)
  have hincl : ∀ p ∈ criticalPoints σ ∩ Prod.snd ⁻¹' {s}, inclPoint N (pr p, s) = p :=
    fun p hp => by
      rw [← show p.2 = s from hp.2]
      exact inclPoint_projLinear (hN p hp.1.1)
  have hZM : ∀ v ∈ Z, v ∈ M := by
    rintro _ ⟨p, hp, rfl⟩
    change inclPoint N (pr p, s) ∈ σ.total
    rw [hincl p hp]
    exact hp.1.1
  choose c hc using fun v : Z => hfam.isSubmanifold_fibre s v.1 (hZM v v.2)
  obtain ⟨t, ht⟩ := hZc.elim_finite_subcover (fun v : Z => (c v).source)
    (fun v => (c v).isOpen_source) fun v hv => mem_iUnion.2 ⟨⟨v, hv⟩, hc ⟨v, hv⟩⟩
  let g : Z → ℝ → ℝ := fun v x => ((c v).param fun _ => x).2 0
  let C : Z → Set ℝ := fun v => {x | (fun _ => x) ∈ (c v).domain ∧ HasDerivAt (g v) 0 x}
  have hnull : ∀ v, volume (g v '' C v) = 0 := fun v =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fun _ => 0) volume
      (fun x hx => by simpa using hx.2.hasFDerivAt.hasFDerivWithinAt) fun x hx => by simp
  refine measure_mono_null ?_ ((measure_biUnion_null_iff t.countable_toSet).2 fun v _ => hnull v)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.1 (ht ⟨p, hp, rfl⟩)
  have hpM : pr p ∈ M := hZM _ ⟨p, hp, rfl⟩
  set d := c v
  let x : ℝ := d.coord (pr p) 0
  have hx : (fun _ => x) = d.coord (pr p) :=
    funext fun i => congrArg (d.coord (pr p)) (Subsingleton.elim 0 i)
  have hxd : (fun _ => x) ∈ d.domain := hx ▸ d.coord_mem _ hpv
  have hxp : d.param (fun _ => x) = pr p := by rw [hx, d.param_coord _ ⟨hpM, hpv⟩]
  refine mem_iUnion₂.2 ⟨v, hv, x, ⟨hxd, ?_⟩, ?_⟩
  · let ι : ℝ →L[ℝ] Fin 1 → ℝ := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
    have hd : HasFDerivAt d.param (fderiv ℝ d.param (fun _ => x)) (fun _ => x) :=
      ((d.contDiffOn_param.contDiffAt (d.isOpen_domain.mem_nhds hxd)).differentiableAt
        (by simp)).hasFDerivAt
    have hg : HasDerivAt (g v) ((fderiv ℝ d.param (fun _ => x) (fun _ => 1)).2 0) x := by
      have h₂ := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 1 → ℝ))).hasFDerivAt.comp (fun _ : Fin 1 => x)
          hd).comp x (ι.hasFDerivAt (x := x))
      simpa [ι, Function.comp_def, g, d] using h₂.hasDerivAt
    suffices h : (fderiv ℝ d.param (fun _ => x) (fun _ => 1)).2 0 = 0 by rwa [h] at hg
    by_contra hne
    refine hp.1.2 fun w => ?_
    -- the velocity of the chart is a tangent vector of the member
    have hcone : fderiv ℝ d.param (fun _ => x) (fun _ => 1) ∈ tangentConeAt ℝ M (pr p) := by
      rw [← hxp]
      have hsub : d.param '' d.domain ⊆ M := by
        rintro _ ⟨z, hz, rfl⟩
        exact (d.param_mem z hz).1
      refine tangentConeAt_mono hsub
        (hd.hasFDerivWithinAt.mapsTo_tangent_cone (s := d.domain) ?_)
      rw [tangentConeAt_of_mem_nhds (d.isOpen_domain.mem_nhds hxd)]
      trivial
    have hvt : inclLinear 1 N (fderiv ℝ d.param (fun _ => x) (fun _ => 1)) ∈
        verticalTangent σ.total p := by
      have h : inclLinear 1 N (fderiv ℝ d.param (fun _ => x) (fun _ => 1)) ∈
          verticalTangent σ.total (inclPoint N (pr p, s)) := by
        rw [verticalTangent_inclPoint hN]
        exact Submodule.mem_map_of_mem (Submodule.subset_span hcone)
      rwa [hincl p hp] at h
    refine ⟨(w 0 / (fderiv ℝ d.param (fun _ => x) (fun _ => 1)).2 0) •
      inclLinear 1 N (fderiv ℝ d.param (fun _ => x) (fun _ => 1)),
      Submodule.smul_mem _ _ hvt, fun j _ => ?_⟩
    rw [Subsingleton.elim j 0]
    simp [inclLinear, div_mul_cancel₀ _ hne]
  · change (d.param fun _ => x).2 0 = p.1.2 0
    rw [hxp]
    rfl

/-- The critical times of a member have empty interior. -/
theorem interior_criticalTimes_eq_empty {σ : BordismFamily 1 m k a.len}
    (s : Canon.TopologicalSimplex a.len) : interior (criticalTimes σ s) = ∅ :=
  Measure.interior_eq_empty_of_null (μ := volume) (volume_criticalTimes s)

end CobordismLow.DimensionOne
