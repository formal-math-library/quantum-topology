import Canon.CobordismProgram.Noncompact.Proofs.Maxima.Raise
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.ClassProperty

/-!
# Rising as a condition at points

Rising only sees the member near the point, and it is open: where the last time is not critical
on the member, or where the second derivative along a tangent field is positive, nearby points
rise.  So the rising class is that of a condition on points which does not see frames or labels.

## Main definitions

* `CobordismProgram.Oriented.risingPoints D`: the condition at a point.
* `CobordismProgram.Oriented.risingCondition L`: the condition on labelled frames.

## Main results

* `CobordismProgram.Oriented.isPointProperty_risingPoints`: rising is a condition at points.
* `CobordismProgram.Oriented.classProperty_risingCondition`: it is the condition on classes.
-/

open CategoryTheory Set Filter Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.FramedFunctions (Coords)
open CobordismProgram.Noncompact (IsRisingAt)
open CobordismProgram.Maxima (HasRisingCurve lastTime)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Oriented

variable {N l : ℕ}

/-- A point rises exactly when it does in the coordinates of a bound of the chart. -/
theorem isRisingAt_iff_hasRisingCurve {T : Set (Point 2 l)}
    (hN : ∀ p ∈ T, ∀ j, N ≤ j → p.1.1 j = 0) (q : Coords 2 N × TopologicalSimplex l) :
    IsRisingAt (fibre T q.2) (inclLinear 2 N q.1) ↔
      HasRisingCurve {e | (e, q.2) ∈ inclPoint N ⁻¹' T} (fun e ↦ lastTime N e) q.1 := by
  constructor
  · rintro ⟨γ, hγ0, hγS, h₁, h₂, h₃⟩
    refine ⟨fun r ↦ projLinear 2 N (γ r), by simp [hγ0, projLinear_inclLinear], ?_, ?_, ?_⟩
    · filter_upwards [hγS] with r hr
      show inclPoint N (projLinear 2 N (γ r), q.2) ∈ T
      rwa [inclPoint_projLinear (p := (γ r, q.2)) (hN _ hr)]
    · exact (contDiffAt_pi.2 fun j : Fin N ↦ h₁ j).prodMk h₂
    · rw [iteratedDeriv_succ, iteratedDeriv_one] at h₃
      exact h₃
  · rintro ⟨γ, hγ0, hγS, hγ, hpos⟩
    refine ⟨fun r ↦ inclLinear 2 N (γ r), by simp [hγ0], ?_, fun j ↦ ?_,
      (show ContDiffAt ℝ ∞ (fun r ↦ (γ r).2) 0 from hγ.snd), ?_⟩
    · filter_upwards [hγS] with r hr
      show (inclLinear 2 N (γ r), q.2) ∈ T
      have hr' : inclPoint N (γ r, q.2) ∈ T := hr
      rwa [inclPoint_eq] at hr'
    · by_cases hj : j < N
      · simpa [inclLinear, hj] using
          (contDiffAt_pi.1 hγ.fst ⟨j, hj⟩)
      · simpa [inclLinear, hj] using contDiffAt_const
    · rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hpos

/-- In coordinates the points which rise form an open set of the members. -/
theorem eventually_hasRisingCurve {d : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
    [CompactSpace P]
    {S : Set (Coords 2 N × P)} (hS : IsFibrewiseSubmanifold d S) {q : Coords 2 N × P}
    (hq : q ∈ S) (h : HasRisingCurve {e | (e, q.2) ∈ S} (fun e ↦ lastTime N e) q.1) :
    ∀ᶠ z in 𝓝 q, z ∈ S →
      HasRisingCurve {e | (e, z.2) ∈ S} (fun e ↦ lastTime N e) z.1 := by
  let f : Coords 2 N × P → ℝ := fun z ↦ lastTime N z.1
  have hf : IsSmoothAlongFibres f univ :=
    IsSmoothAlongFibres.of_contDiff (g := lastTime N) (lastTime N).contDiff
  by_cases hcrit : ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1),
      fibreDeriv f q v = 0
  · obtain ⟨X, hX, hXT, hpos⟩ := Maxima.exists_field_of_hasRisingCurve hS hf hq hcrit h
    have hc : Continuous (Maxima.fieldDeriv X (Maxima.fieldDeriv X f)) :=
      continuousOn_univ.1 (Maxima.isSmoothAlongFibres_fieldDeriv isOpen_univ hX
        (Maxima.isSmoothAlongFibres_fieldDeriv isOpen_univ hX hf)).continuousOn
    filter_upwards [hc.continuousAt.eventually_const_lt hpos] with z hz hzS
    by_cases hz' : ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2) ∈ S} z.1),
        fibreDeriv f z v = 0
    · exact Maxima.hasRisingCurve_of_secondDeriv_pos hS hf (V := fun _ : Fin 1 ↦ X)
        (fun _ ↦ hX) (fun _ ↦ hXT) hzS hz' (by simpa [Maxima.secondDeriv] using hz)
    · push Not at hz'
      obtain ⟨v, hv, hfv⟩ := hz'
      exact Maxima.hasRisingCurve_of_fibreDeriv_ne hS hf hzS hv hfv
  · push Not at hcrit
    obtain ⟨v, hv, hfv⟩ := hcrit
    obtain ⟨X, hX, hXT, hXq, -⟩ := Maxima.exists_tangentField hS hq hv isOpen_univ trivial
    have hc : Continuous (Maxima.fieldDeriv X f) :=
      continuousOn_univ.1 (Maxima.isSmoothAlongFibres_fieldDeriv isOpen_univ hX hf).continuousOn
    filter_upwards [hc.continuousAt.eventually_ne
      (show Maxima.fieldDeriv X f q ≠ 0 by rwa [Maxima.fieldDeriv, hXq])] with z hz hzS
    exact Maxima.hasRisingCurve_of_fibreDeriv_ne hS hf hzS (hXT z hzS) hz

/-- The point rises in its member. -/
def risingPoints (D : FieldType 2) : Tower.PointProperty D :=
  fun _ _ _ σ p ↦ IsRisingAt (fibre σ.family.total p.1.2) p.1.1

/-- **Rising is a condition at points.** -/
theorem isPointProperty_risingPoints (D : FieldType 2) :
    Tower.IsPointProperty (risingPoints D) where
  congr {_ _ _ _ _ _ σ τ p q} h := by
    have h' := h.mem_iff
    simp only [risingPoints]
    rw [h.fst_eq] at h' ⊢
    exact ⟨fun hr ↦ hr.mono (h'.mono fun z hz hz' ↦ hz.1 hz'),
      fun hr ↦ hr.mono (h'.mono fun z hz hz' ↦ hz.2 hz')⟩
  isOpen {m k a} σ := by
    obtain ⟨N, hN⟩ := Generic.exists_isChartBound σ.family
    refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
    let ψ : σ.family.total → Coords 2 N × TopologicalSimplex a.len :=
      fun z ↦ (projLinear 2 N z.1.1, z.1.2)
    have hψ : Continuous ψ := ((projLinear 2 N).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)
    have hψi : ∀ z : σ.family.total, inclPoint N (ψ z) = z.1 := fun z ↦
      inclPoint_projLinear (hN.zero z.1 z.2)
    have hiff : ∀ z : σ.family.total, IsRisingAt (fibre σ.family.total z.1.2) z.1.1 ↔
        HasRisingCurve {e | (e, z.1.2) ∈ inclPoint N ⁻¹' σ.family.total}
          (fun e ↦ lastTime N e) (ψ z).1 := fun z ↦ by
      rw [← isRisingAt_iff_hasRisingCurve hN.zero (ψ z)]
      have h := hψi z
      rw [inclPoint_eq] at h
      rw [show inclLinear 2 N (ψ z).1 = z.1.1 from congrArg Prod.fst h]
    have hev := eventually_hasRisingCurve hN.total
      (show inclPoint N (ψ p) ∈ σ.family.total from (hψi p).symm ▸ p.2) ((hiff p).1 hp)
    filter_upwards [hψ.continuousAt.eventually hev] with z hz
    exact (hiff z).2 (hz (show inclPoint N (ψ z) ∈ σ.family.total from (hψi z).symm ▸ z.2))

/-- The rising class is that of the condition at points. -/
theorem risingSub_eq_pointSub (D : FieldType 2) :
    Noncompact.risingSub D = Tower.pointSub (isPointProperty_risingPoints D) :=
  Local.Sub.ext fun {_ _} _ ↦ ⟨fun h p ↦ h p.1 p.2, fun h p hp ↦ h ⟨p, hp⟩⟩

/-- Rising, as a condition on labelled frames which sees neither. -/
def risingCondition (L : Type) : FrameCondition 2 L :=
  fun _ _ _ T p _ ↦ IsRisingAt (fibre T.total p.1.2) p.1.1

variable {L P : Type} [TopologicalSpace L] [TopologicalSpace P]
  [MulAction (Matrix.orthogonalGroup (Fin 2) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin 2) ℝ) L]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) L]

omit [TopologicalSpace L] [ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) L] in
/-- Rotations keep rising. -/
theorem isRotationStable_risingCondition : IsRotationStable (risingCondition L) :=
  fun _ _ _ _ _ _ _ _ h ↦ h

/-- On bordisms with classes the condition is rising. -/
theorem classProperty_risingCondition :
    classProperty (P := P) (risingCondition L) = risingPoints (labelledClassType P L) := by
  funext m k a σ p
  refine propext ⟨fun h ↦ ?_, fun h z _ ↦ h⟩
  obtain ⟨z, hz⟩ := Quotient.exists_rep (value σ p)
  exact h z hz.symm

end CobordismProgram.Oriented
