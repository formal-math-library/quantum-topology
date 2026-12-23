import Canon.CobordismGeneral.FramedFunctions.Proofs.OpenAdapted
import Canon.CobordismGeneral.FramedFunctions.Proofs.PositionCriteria
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.ChangedJet
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Coordinates
import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Parametrisation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Coordinates putting adapted critical points in position

Let `θ` be a continuous linear left inverse of the frame along a compact set of critical points
with adapted data.  Then there are a continuous field of symmetric bilinear maps `Γ`, the tie, and
a margin such that a map of the coordinates with first derivative near `θ` and second derivative
near the tie read by `θ` has the data of these points in position: in each chart of a member in
which the map is a translation.  The chart need not be a chart of the frame, so the statement
survives changes of the frame which keep members and labels.

## Main definitions

* `CobordismGeneral.FramedFunctions.tieForm`: the tie as a bilinear map.

## Main results

* `CobordismGeneral.FramedFunctions.fderiv_fderiv_lastTime_eq`: the Hessian is independent of the
  frame chart.
* `CobordismGeneral.FramedFunctions.isInPosition_of_parametrisation`: position at a point.
* `CobordismGeneral.FramedFunctions.exists_tie`: the tie and the margin.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory} {L : Type} [TopologicalSpace L]
  {x : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k b}

section Form

variable {C : ℝ} {H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} {w : (Fin n → ℝ) →L[ℝ] ℝ}

/-- The tie `tieQuadratic C H w` as a bilinear map. -/
def tieForm (C : ℝ) (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (w : (Fin n → ℝ) →L[ℝ] ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
  ∑ l, (ContinuousLinearMap.compL ℝ (Fin n → ℝ) ℝ (Fin n → ℝ)
      (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single l 1))).comp
    ((-C / 2) • (w.smulRight (H.flip (Pi.single l 1)) + (H.flip (Pi.single l 1)).smulRight w))

/-- The values of the tie. -/
theorem tieForm_apply (u v : Fin n → ℝ) : tieForm C H w u v = tieQuadratic C H w u v := by
  funext l
  simp [tieForm, tieQuadratic, Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib]
  ring

/-- The tie depends continuously on the Hessian and the covector. -/
theorem continuous_tieForm (C : ℝ) :
    Continuous fun p : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) × ((Fin n → ℝ) →L[ℝ] ℝ) ↦
      tieForm C p.1 p.2 := by
  refine continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun v ↦ ?_
  simp only [tieForm_apply]
  exact continuous_tieQuadratic.comp (continuous_const.prodMk (continuous_fst.prodMk
    (continuous_snd.prodMk (continuous_const.prodMk continuous_const))))

end Form

/-- At a critical point the last time is critical in each frame chart. -/
theorem fderiv_lastTime_eq_zero {q : Coords (n + 1) N × Canon.TopologicalSimplex b.len}
    (hq : q ∈ criticalSet x N) {S : Set (Ambient (n + 1))} {e : Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Ambient (n + 1)}
    (hc : IsFrameChart S e (value x ⟨_, hq.1⟩).1 c) :
    fderiv ℝ (fun z ↦ (c z).2 (Fin.last n)) 0 = 0 := by
  obtain ⟨_, h⟩ := (mem_criticalSet_iff (labelReading L)).1 hq
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [show fderiv ℝ (fun z ↦ (c z).2 (Fin.last n)) 0 w = fderiv ℝ (fun z ↦ (c z).2) 0 w (Fin.last n)
    from DFunLike.congr_fun ((ContinuousLinearMap.proj (R := ℝ) (Fin.last n)).hasFDerivAt.comp
      (0 : Fin (n + 1) → ℝ) (hc.contDiffAt_snd.differentiableAt (by simp)).hasFDerivAt).fderiv _,
    hc.fderiv_snd]
  simp only [Finset.sum_apply, Pi.smul_apply, zero_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [show ((value x ⟨_, hq.1⟩).1 i).2 (Fin.last n) = 0 from h i, smul_zero]

/-- **The Hessian at a critical point is independent of the frame chart.** -/
theorem fderiv_fderiv_lastTime_eq {p : x.family.total}
    {c d : (Fin (n + 1) → ℝ) → Ambient (n + 1)}
    (hc : IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c)
    (hd : IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 d)
    (hcc : fderiv ℝ (fun z ↦ (c z).2 (Fin.last n)) 0 = 0)
    (hdc : fderiv ℝ (fun z ↦ (d z).2 (Fin.last n)) 0 = 0) :
    fderiv ℝ (fderiv ℝ fun z ↦ (c z).2 (Fin.last n)) 0 =
      fderiv ℝ (fderiv ℝ fun z ↦ (d z).2 (Fin.last n)) 0 := by
  obtain ⟨X, e, -, hpX, he, -, -, hind⟩ := exists_frameCharts x p
  let H₀ := fderiv ℝ (fderiv ℝ fun z ↦ (e ⟨p, hpX⟩ z).2 (Fin.last n)) 0
  let Q : CriticalData (n + 1) L → Prop := fun J ↦ ∀ v w, J.hessian v w = H₀ v w
  have hQ : IsKernelDetermined Q := fun z z' _ h₁ _ _ h v w ↦ by
    change z'.1 v w = _
    rw [h₁]
    exact h v w
  have key : ∀ c', IsFrameChart (fibre x.family.total p.1.2) p.1.1 (value x p).1 c' →
      fderiv ℝ (fun z ↦ (c' z).2 (Fin.last n)) 0 = 0 →
      fderiv ℝ (fderiv ℝ fun z ↦ (c' z).2 (Fin.last n)) 0 = H₀ := fun c' hc' hcrit ↦ by
    have h := (hind ⟨p, hpX⟩ c' hc' hcrit hQ).2 (by
      rw [criticalData_eq_ofJet (he ⟨p, hpX⟩).contDiffAt_snd]
      exact fun _ _ ↦ rfl)
    rw [criticalData_eq_ofJet hc'.contDiffAt_snd] at h
    exact ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext (h v)
  exact (key c hc hcc).trans (key d hd hdc).symm

/-- **Position at a point from a parametrisation.** Let `σ` parametrise a member with a smooth
retraction `ρ` near a critical point `q`.  In a chart in which a map `ξ` is a translation the jet
is that of the parametrisation changed by `ξ`. -/
theorem isInPosition_of_parametrisation (hN : IsChartBound x.family N)
    {q : Coords (n + 1) N × Canon.TopologicalSimplex b.len}
    {σ : (Fin (n + 1) → ℝ) → Coords (n + 1) N} (hσ : ContDiffAt ℝ ∞ σ 0) (hσ₀ : σ 0 = q.1)
    {ρ : Coords (n + 1) N → Fin (n + 1) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ρ q.1 = 0)
    (hret : ∀ᶠ e in 𝓝 q.1, inclPoint N (e, q.2) ∈ x.family.total → σ (ρ e) = e)
    (hcrit : fderiv ℝ (fun z ↦ (σ z).2 (Fin.last n)) 0 = 0)
    {ξ : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ}
    (hξ : ContDiffAt ℝ 3 (fun e ↦ ξ (e, q.2)) q.1)
    {M : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ} (hM : IsUnit M)
    (hM' : M = (fibreDeriv ξ q).comp (fderiv ℝ σ 0))
    {w : (Fin (n + 1) → ℝ) →L[ℝ] ℝ} {z : FlagJet (n + 1)}
    (hz : changedJet (fderiv ℝ (fderiv ℝ fun z ↦ (σ z).2 (Fin.last n)) 0,
      fderiv ℝ (fderiv ℝ (fderiv ℝ fun z ↦ (σ z).2 (Fin.last n))) 0, w) (Ring.inverse M)
      ((fibreDeriv (fibreDeriv ξ) q).bilinearComp (fderiv ℝ σ 0) (fderiv ℝ σ 0) +
        (ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) (Coords (n + 1) N) (Fin (n + 1) → ℝ)
          (fibreDeriv ξ q)).comp (fderiv ℝ (fderiv ℝ σ) 0)) = z)
    (hpos : IsInPosition z.1 z.2.1 w (n + 1))
    {v : Fin (n + 1) → Ambient (n + 1)} {c : (Fin (n + 1) → ℝ) → Ambient (n + 1)}
    (hc : IsFrameChart (fibre x.family.total q.2) (inclPoint N q).1 v c)
    (htr : ∀ᶠ u in 𝓝 0, ξ (projLinear (n + 1) N (c u), q.2) = ξ q + u) :
    IsInPosition (fderiv ℝ (fderiv ℝ fun u ↦ (c u).2 (Fin.last n)) 0)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ fun u ↦ (c u).2 (Fin.last n))) 0) w (n + 1) := by
  let φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun u ↦ ξ (σ u, q.2) - ξ q
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hξσ : ContDiffAt ℝ 3 (fun e ↦ ξ (e, q.2)) (σ 0) := hσ₀.symm ▸ hξ
  have hφ : ContDiffAt ℝ 3 φ 0 :=
    (ContDiffAt.comp (g := fun e ↦ ξ (e, q.2)) 0 hξσ (hσ.of_le h3)).sub contDiffAt_const
  have hφ₀ : φ 0 = 0 := by simp [φ, hσ₀]
  have hD : fderiv ℝ φ 0 = M := by
    rw [hM', show fderiv ℝ φ 0 = fderiv ℝ (fun u ↦ ξ (σ u, q.2)) 0 from fderiv_sub_const _]
    refine (fderiv_comp (g := fun e ↦ ξ (e, q.2)) 0 (hξσ.differentiableAt (by simp))
      (hσ.differentiableAt (by simp))).trans ?_
    rw [hσ₀]
    rfl
  have hD₂ : fderiv ℝ (fderiv ℝ φ) 0 =
      (fibreDeriv (fibreDeriv ξ) q).bilinearComp (fderiv ℝ σ 0) (fderiv ℝ σ 0) +
        (ContinuousLinearMap.compL ℝ (Fin (n + 1) → ℝ) (Coords (n + 1) N) (Fin (n + 1) → ℝ)
          (fibreDeriv ξ q)).comp (fderiv ℝ (fderiv ℝ σ) 0) := by
    refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun a' ↦ ?_
    rw [show fderiv ℝ φ = fderiv ℝ (fun u ↦ ξ (σ u, q.2)) from funext fun u ↦ fderiv_sub_const _]
    refine (fderiv_fderiv_comp (ξ := fun e ↦ ξ (e, q.2)) (c := σ) (hξσ.of_le (by norm_num))
      (hσ.of_le (WithTop.coe_le_coe.2 le_top)) a a').trans ?_
    rw [hσ₀]
    rfl
  -- the chart and the parametrisation read the coordinates inversely
  have hp₀ : projLinear (n + 1) N (c 0) = q.1 := by
    rw [hc.apply_zero, inclPoint_eq]
    exact projLinear_inclLinear _
  have hpc : Tendsto (fun u ↦ projLinear (n + 1) N (c u)) (𝓝 0) (𝓝 q.1) := by
    have h := ((projLinear (n + 1) N).continuous.continuousAt.comp hc.continuousAt).tendsto
    simp only [Function.comp_def, hp₀] at h
    exact h
  let ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun u ↦ ρ (projLinear (n + 1) N (c u))
  have hσψ : ∀ᶠ u in 𝓝 0, σ (ψ u) = projLinear (n + 1) N (c u) := by
    filter_upwards [hpc.eventually hret, hc.eventually_mem] with u hu hmem
    exact hu (by rwa [inclPoint_projLinear (p := ((c u, q.2) : Point (n + 1) b.len))
      (hN.zero _ hmem)])
  have hφψ : ∀ᶠ u in 𝓝 0, φ (ψ u) = u := by
    filter_upwards [hσψ, htr] with u hu hu'
    simp [φ, hu, hu']
  have hψ : Tendsto ψ (𝓝 0) (𝓝 0) := by
    have h := (hρ.continuous.tendsto q.1).comp hpc
    rwa [hρ₀] at h
  obtain ⟨U, hU⟩ := hM
  have hst : HasStrictFDerivAt φ
      ((ContinuousLinearEquiv.ofUnit U : (Fin (n + 1) → ℝ) ≃L[ℝ] Fin (n + 1) → ℝ) :
        (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ) 0 := by
    rw [show ((ContinuousLinearEquiv.ofUnit U : (Fin (n + 1) → ℝ) ≃L[ℝ] Fin (n + 1) → ℝ) :
        (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ) = fderiv ℝ φ 0 from
      ContinuousLinearMap.ext fun _ ↦ by rw [hD, ← hU]; rfl]
    exact hφ.hasStrictFDerivAt (by simp)
  have hφt : Tendsto φ (𝓝 0) (𝓝 0) := by
    have h := hφ.continuousAt.tendsto
    rwa [hφ₀] at h
  have hψφ : ∀ᶠ u in 𝓝 0, ψ (φ u) = u := by
    filter_upwards [hst.eventually_left_inverse,
      (hψ.comp hφt).eventually hst.eventually_left_inverse, hφt.eventually hφψ] with u h₁ h₂ h₃
    simp only [Function.comp_apply, h₃] at h₂
    exact h₂.symm.trans h₁
  have hgφ : (fun u ↦ (c u).2 (Fin.last n)) ∘ φ =ᶠ[𝓝 0] fun u ↦ (σ u).2 (Fin.last n) := by
    filter_upwards [hψφ, hφt.eventually hσψ] with u h₁ h₂
    rw [h₁] at h₂
    exact congrArg (fun e : Coords (n + 1) N ↦ e.2 (Fin.last n)) h₂.symm
  have hE : ∀ a, fderiv ℝ φ 0 (Ring.inverse M a) = a := fun a ↦
    DFunLike.congr_fun (show fderiv ℝ φ 0 * Ring.inverse M = 1 by
      rw [hD, ← hU]
      exact Ring.mul_inverse_cancel _ U.isUnit) a
  exact (isInPosition_of_change (g := fun u ↦ (c u).2 (Fin.last n))
    ((contDiffAt_pi.1 hc.contDiffAt_snd (Fin.last n)).of_le h3) hφ hφ₀ hgφ hcrit hE
    (by rw [hD₂, hz]) hpos).2

set_option maxSynthPendingDepth 3 in
/-- The second derivative of coordinates at the tie moved by `δ`, read by parametrisations,
depends continuously on `δ` and the point. -/
theorem continuous_tiedForm {Y : Type*} [TopologicalSpace Y] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {z : Y → FlagJet n} (hz : Continuous z) {θ : Y → E →L[ℝ] Fin n → ℝ}
    (hθ : Continuous θ) {F : Y → (Fin n → ℝ) →L[ℝ] E}
    (hF : Continuous F) {B : Y → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] E} (hB : Continuous B)
    (C : ℝ) :
    Continuous fun p : ((E →L[ℝ] Fin n → ℝ) × (E →L[ℝ] E →L[ℝ] Fin n → ℝ)) × Y ↦
      ((tieForm C (z p.2).1 (z p.2).2.2).bilinearComp (θ p.2) (θ p.2) + p.1.2).bilinearComp
          (F p.2) (F p.2) +
        (ContinuousLinearMap.compL ℝ (Fin n → ℝ) E (Fin n → ℝ) (θ p.2 + p.1.1)).comp (B p.2) := by
  refine continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun v ↦ ?_
  simp only [ContinuousLinearMap.bilinearComp_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply]
  have ht : Continuous fun p : ((E →L[ℝ] Fin n → ℝ) × (E →L[ℝ] E →L[ℝ] Fin n → ℝ)) × Y ↦
      tieForm C (z p.2).1 (z p.2).2.2 :=
    ((continuous_tieForm C).comp (f := fun y ↦ ((z y).1, (z y).2.2))
      (hz.fst.prodMk hz.snd.snd)).comp continuous_snd
  exact (((ht.clm_apply (by fun_prop)).clm_apply (by fun_prop)).add (by fun_prop)).add (by fun_prop)

set_option maxSynthPendingDepth 3 in
/-- **The tie on a compact space of data.** With adapted data, differentials `F` of
parametrisations with left inverses `θ` and their second derivatives `B`, one constant gives a
margin on which the tie puts the data in position. -/
theorem exists_tie_margin {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Y → FlagJet n}
    (hz : Continuous z) (hadapt : ∀ y, IsAdapted (z y).1 (z y).2.1 (z y).2.2)
    {θ : Y → E →L[ℝ] Fin n → ℝ} (hθ : Continuous θ) {F : Y → (Fin n → ℝ) →L[ℝ] E}
    (hF : Continuous F) (hθF : ∀ y, (θ y).comp (F y) = 1)
    {B : Y → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] E} (hB : Continuous B) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ C, C₀ ≤ C → ∀ᶠ δ in 𝓝 (0 : (E →L[ℝ] Fin n → ℝ) ×
        (E →L[ℝ] E →L[ℝ] Fin n → ℝ)), ∀ y,
      IsUnit ((θ y + δ.1).comp (F y)) ∧
        let J := changedJet (z y) (Ring.inverse ((θ y + δ.1).comp (F y)))
          (((tieForm C (z y).1 (z y).2.2).bilinearComp (θ y) (θ y) + δ.2).bilinearComp (F y) (F y) +
            (ContinuousLinearMap.compL ℝ (Fin n → ℝ) E (Fin n → ℝ) (θ y + δ.1)).comp (B y))
        IsInPosition J.1 J.2.1 (z y).2.2 n := by
  -- the data in coordinates with linear part `θ`
  let zθ : Y → FlagJet n := fun y ↦ changedJet (z y) 1
    ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) E (Fin n → ℝ) (θ y)).comp (B y))
  have hzθ : Continuous zθ := continuous_changedJet.comp (f := fun y ↦ (z y,
    ((1 : (Fin n → ℝ) →L[ℝ] Fin n → ℝ), (ContinuousLinearMap.compL ℝ (Fin n → ℝ) E (Fin n → ℝ)
      (θ y)).comp (B y)))) (hz.prodMk (continuous_const.prodMk
    (((ContinuousLinearMap.compL ℝ (Fin n → ℝ) E (Fin n → ℝ)).continuous.comp hθ).clm_comp hB)))
  have hzθ₁ : ∀ y, (zθ y).1 = (z y).1 := fun y ↦
    ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ changedJet_fst ..
  have hzθA : ∀ y, IsAdapted (zθ y).1 (zθ y).2.1 (zθ y).2.2 := fun y ↦ by
    rw [hzθ₁]
    exact IsAdapted.congr_cubic (hadapt y) fun u hu ↦ by simp [zθ, changedJet_snd, hu]
  obtain ⟨C₀, hC₀, hC⟩ := exists_tie_isInPosition (isCompact_range hzθ)
    (by rintro _ ⟨y, rfl⟩; exact hzθA y)
  refine ⟨C₀, hC₀, fun C hCC ↦ ?_⟩
  let A : ((E →L[ℝ] Fin n → ℝ) × (E →L[ℝ] E →L[ℝ] Fin n → ℝ)) × Y →
      (Fin n → ℝ) →L[ℝ] Fin n → ℝ := fun p ↦ (θ p.2 + p.1.1).comp (F p.2)
  let Bq : ((E →L[ℝ] Fin n → ℝ) × (E →L[ℝ] E →L[ℝ] Fin n → ℝ)) × Y →
      (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ := fun p ↦
      (((tieForm C (z p.2).1 (z p.2).2.2).bilinearComp (θ p.2) (θ p.2) + p.1.2).bilinearComp
          (F p.2) (F p.2) +
        (ContinuousLinearMap.compL ℝ (Fin n → ℝ) E (Fin n → ℝ) (θ p.2 + p.1.1)).comp (B p.2))
  let J : ((E →L[ℝ] Fin n → ℝ) × (E →L[ℝ] E →L[ℝ] Fin n → ℝ)) × Y → FlagJet n := fun p ↦
    changedJet (z p.2) (Ring.inverse (A p)) (Bq p)
  have hA : Continuous A :=
    ((hθ.comp continuous_snd).add continuous_fst.fst).clm_comp (hF.comp continuous_snd)
  have hA0 : ∀ y, A (0, y) = 1 := fun y ↦ by simp [A, hθF y]
  have key : ∀ y ∈ (univ : Set Y), ∀ᶠ p in 𝓝 ((0 : (E →L[ℝ] Fin n → ℝ) ×
      (E →L[ℝ] E →L[ℝ] Fin n → ℝ)), y),
      IsUnit (A p) ∧ IsInPosition (J p).1 (J p).2.1 (J p).2.2 n := fun y _ ↦ by
    refine (hA.continuousAt.eventually (Units.isOpen.mem_nhds (by simp [hA0]))).and ?_
    have hJ : ContinuousAt J (0, y) := continuousAt_changedJet_inverse
      (z := fun p : ((E →L[ℝ] Fin n → ℝ) × (E →L[ℝ] E →L[ℝ] Fin n → ℝ)) × Y ↦ z p.2) (A := A)
      (B := Bq) (hz.comp continuous_snd).continuousAt hA.continuousAt
      (continuous_tiedForm hz hθ hF hB C).continuousAt (hA0 y)
    refine hJ.eventually ((isOpen_setOf_isInPosition n).mem_nhds ?_)
    have e : (J (0, y)).1 = (zθ y).1 := ContinuousLinearMap.ext fun u ↦
      ContinuousLinearMap.ext fun v ↦ by simp [J, zθ, changedJet_fst, hA0]
    have h := hC C hCC (zθ y) ⟨y, rfl⟩ (J (0, y)).2.1 fun u ↦ by
      have hu : ∀ v, θ y (F y v) = v := DFunLike.congr_fun (hθF y)
      rw [hzθ₁]
      simp only [map_add, ContinuousLinearMap.add_comp, hA0, Ring.inverse_one, Prod.snd_zero,
        add_zero, Prod.fst_zero, map_zero, ContinuousLinearMap.zero_comp, changedJet_snd,
        one_apply_eq_self, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.bilinearComp_apply, hu,
        tieForm_apply, apply_tieQuadratic, neg_mul, J, Bq, zθ]
      change _ = _ + 3 * C * (z y).2.2 u * _
      ring
    rw [← e] at h
    exact h
  exact (isCompact_univ.eventually_forall_of_forall_eventually key).mono fun δ hδ y ↦
    hδ y trivial

set_option maxSynthPendingDepth 3 in
/-- **The tie near a point.** -/
theorem exists_tie_near (hN : IsChartBound x.family N) {κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hκ : Continuous κ) {K : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)}
    (hK : IsCompact K) (hKc : K ⊆ criticalSet x N)
    (hA : ∀ q ∈ K, ∀ h : inclPoint N q ∈ x.family.total,
      IsCriticalIn (IsAdaptedData κ) x ⟨_, h⟩)
    {θ : Coords (n + 1) N × Canon.TopologicalSimplex b.len →
      Coords (n + 1) N →L[ℝ] Fin (n + 1) → ℝ} (hθ : ContinuousOn θ K)
    (hθF : ∀ q ∈ K, ∀ (h : inclPoint N q ∈ x.family.total) i,
      θ q (frameVector (labelReading L) x N ⟨_, h⟩ i) = Pi.single i 1)
    {H : Coords (n + 1) N × Canon.TopologicalSimplex b.len →
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hH : ∀ q ∈ K, ∀ (h : inclPoint N q ∈ x.family.total) c,
      IsFrameChart (fibre x.family.total q.2) (inclPoint N q).1 (value x ⟨_, h⟩).1 c →
        H q = fderiv ℝ (fderiv ℝ fun z ↦ (c z).2 (Fin.last n)) 0)
    {ω' : Coords (n + 1) N × Canon.TopologicalSimplex b.len → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hω : ∀ q ∈ K, ∀ h : inclPoint N q ∈ x.family.total, ω' q = κ (value x ⟨_, h⟩).2)
    {p : Coords (n + 1) N × Canon.TopologicalSimplex b.len} (hp : p ∈ K) :
    ∃ V ∈ 𝓝 p, ContinuousOn (fun q ↦ (H q, ω' q)) (K ∩ V) ∧
      ∃ C₀, 0 ≤ C₀ ∧ ∀ C, C₀ ≤ C → ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q ∈ K ∩ V,
        ∀ (h : inclPoint N q ∈ x.family.total)
        (ξ : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ),
        ContDiffAt ℝ 3 (fun e ↦ ξ (e, q.2)) q.1 → ‖fibreDeriv ξ q - θ q‖ ≤ η →
        ‖fibreDeriv (fibreDeriv ξ) q - (tieForm C (H q) (ω' q)).bilinearComp (θ q) (θ q)‖ ≤ η →
        ∀ v c, IsFrameChart (fibre x.family.total q.2) (inclPoint N q).1 v c →
          (∀ᶠ u in 𝓝 0, ξ (projLinear (n + 1) N (c u), q.2) = ξ q + u) →
          IsInPosition (chartJet c (value x ⟨_, h⟩).2).1 (chartJet c (value x ⟨_, h⟩).2).2.1
            (κ (value x ⟨_, h⟩).2) (n + 1) := by
  obtain ⟨X, σ, hX, hpX, hchart, hσ, hσ₁, hσ₂, hjet, hret⟩ :=
    exists_parametrisation hN (hKc hp).1
  obtain ⟨V, hV, hVc, hVX⟩ := exists_mem_nhds_isClosed_subset (hX.mem_nhds hpX)
  have : CompactSpace ↥(K ∩ V) := isCompact_iff_compactSpace.1 (hK.inter_right hVc)
  let j : ↥(K ∩ V) → ↥(X ∩ inclPoint N ⁻¹' x.family.total) := fun y ↦
    ⟨y.1, hVX y.2.2, (hKc y.2.1).1⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let z : ↥(K ∩ V) → FlagJet (n + 1) := fun y ↦
    ((chartJet (fun u ↦ inclLinear (n + 1) N (σ (j y) u)) (value x ⟨_, (j y).2.2⟩).2).1,
      (chartJet (fun u ↦ inclLinear (n + 1) N (σ (j y) u)) (value x ⟨_, (j y).2.2⟩).2).2.1,
      κ (value x ⟨_, (j y).2.2⟩).2)
  have hJ := hjet.comp hj
  have hz : Continuous z :=
    hJ.fst.prodMk (hJ.snd.fst.prodMk (hκ.comp hJ.snd.snd.snd))
  have hcrit : ∀ y, fderiv ℝ (fun u ↦ (σ (j y) u).2 (Fin.last n)) 0 = 0 := fun y ↦
    fderiv_lastTime_eq_zero (hKc y.2.1) (hchart (j y))
  have hHz : ∀ y : ↥(K ∩ V), H y.1 = (z y).1 := fun y ↦
    hH y.1 y.2.1 (j y).2.2 _ (hchart (j y))
  have hωz : ∀ y : ↥(K ∩ V), ω' y.1 = (z y).2.2 := fun y ↦ hω y.1 y.2.1 (j y).2.2
  have hadapt : ∀ y, IsAdapted (z y).1 (z y).2.1 (z y).2.2 := fun y ↦ by
    have h := hA y.1 y.2.1 (j y).2.2 _ (hchart (j y)) (hcrit y)
    rwa [criticalData_eq_ofJet (hchart (j y)).contDiffAt_snd, isAdaptedData_ofJet_iff] at h
  have hθF' : ∀ y : ↥(K ∩ V), (θ y.1).comp (fderiv ℝ (σ (j y)) 0) = 1 := fun y ↦
    ContinuousLinearMap.ext fun u ↦ by
      have hd := ((hchart (j y)).hasFDerivAt_projLinear N).fderiv
      simp only [projLinear_inclLinear] at hd
      change θ y.1 (fderiv ℝ (σ (j y)) 0 u) = u
      rw [hd, frameMap_apply, map_sum, Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, show θ y.1 (projLinear (n + 1) N ((value x ⟨_, (j y).2.2⟩).1 i)) =
          Pi.single i 1 from hθF y.1 y.2.1 (j y).2.2 i]]
      funext l
      simp [Pi.single_apply]
  obtain ⟨C₀, hC₀, hC⟩ := exists_tie_margin hz hadapt (θ := fun y ↦ θ y.1)
    ((hθ.mono inter_subset_left).comp_continuous continuous_subtype_val fun y ↦ y.2)
    (F := fun y ↦ fderiv ℝ (σ (j y)) 0) (hσ₁.comp hj) hθF'
    (B := fun y ↦ fderiv ℝ (fderiv ℝ (σ (j y))) 0) (hσ₂.comp hj)
  refine ⟨V, hV, continuousOn_iff_continuous_domRestrict.2
    ((hz.fst.prodMk hz.snd.snd).congr fun y ↦ (Prod.ext (hHz y) (hωz y)).symm),
    C₀, hC₀, fun C hCC ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hC C hCC)
  filter_upwards [Ioo_mem_nhdsGT hr] with η hη q hq h ξ hξ h₁ h₂ v c hc htr
  obtain ⟨hunit, hpos⟩ := hball (y := (fibreDeriv ξ q - θ q,
    fibreDeriv (fibreDeriv ξ) q - (tieForm C (H q) (ω' q)).bilinearComp (θ q) (θ q)))
    (by rw [dist_zero_right]; exact (max_le h₁ h₂).trans_lt hη.2) ⟨q, hq⟩
  obtain ⟨ρ, hρ, hρ₀, hρret⟩ := hret (j ⟨q, hq⟩)
  have hσ₀ : σ (j ⟨q, hq⟩) 0 = q.1 := by
    have h' := congrArg (projLinear (n + 1) N) (hchart (j ⟨q, hq⟩)).apply_zero
    rw [projLinear_inclLinear, inclPoint_eq, projLinear_inclLinear] at h'
    exact h'
  simp only [add_sub_cancel] at hunit hpos
  rw [← hHz ⟨q, hq⟩, ← hωz ⟨q, hq⟩, add_sub_cancel] at hpos
  rw [hωz ⟨q, hq⟩] at hpos
  exact isInPosition_of_parametrisation hN (hσ (j ⟨q, hq⟩)) hσ₀ hρ hρ₀ hρret (hcrit ⟨q, hq⟩) hξ
    hunit rfl rfl hpos hc htr

/-- **The tie.** Over a compact set of critical points with adapted data and a continuous left
inverse `θ` of the frame there, a continuous symmetric tie and a margin put the points in position
in all coordinates whose first two derivatives are within the margin of `θ` and the tie. -/
theorem exists_tie (hN : IsChartBound x.family N) {κ : L → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hκ : Continuous κ) {K : Set (Coords (n + 1) N × Canon.TopologicalSimplex b.len)}
    (hK : IsCompact K) (hKc : K ⊆ criticalSet x N)
    (hA : ∀ q ∈ K, ∀ h : inclPoint N q ∈ x.family.total,
      IsCriticalIn (IsAdaptedData κ) x ⟨_, h⟩)
    {θ : Coords (n + 1) N × Canon.TopologicalSimplex b.len →
      Coords (n + 1) N →L[ℝ] Fin (n + 1) → ℝ} (hθ : ContinuousOn θ K)
    (hθF : ∀ q ∈ K, ∀ (h : inclPoint N q ∈ x.family.total) i,
      θ q (frameVector (labelReading L) x N ⟨_, h⟩ i) = Pi.single i 1) :
    ∃ (Γ : Coords (n + 1) N × Canon.TopologicalSimplex b.len →
        (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ) (η : ℝ),
      0 < η ∧ ContinuousOn Γ K ∧ (∀ q u v, Γ q u v = Γ q v u) ∧
      ∀ q ∈ K, ∀ (h : inclPoint N q ∈ x.family.total)
        (ξ : Coords (n + 1) N × Canon.TopologicalSimplex b.len → Fin (n + 1) → ℝ),
        ContDiffAt ℝ 3 (fun e ↦ ξ (e, q.2)) q.1 → ‖fibreDeriv ξ q - θ q‖ ≤ η →
        ‖fibreDeriv (fibreDeriv ξ) q - (Γ q).bilinearComp (θ q) (θ q)‖ ≤ η →
        ∀ v c, IsFrameChart (fibre x.family.total q.2) (inclPoint N q).1 v c →
          (∀ᶠ u in 𝓝 0, ξ (projLinear (n + 1) N (c u), q.2) = ξ q + u) →
          IsInPosition (chartJet c (value x ⟨_, h⟩).2).1 (chartJet c (value x ⟨_, h⟩).2).2.1
            (κ (value x ⟨_, h⟩).2) (n + 1) := by
  classical
  -- the Hessian and the covector of the label
  let H : Coords (n + 1) N × Canon.TopologicalSimplex b.len →
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun q ↦
    if h : ∃ (hq : inclPoint N q ∈ x.family.total) (c : (Fin (n + 1) → ℝ) → Ambient (n + 1)),
        IsFrameChart (fibre x.family.total q.2) (inclPoint N q).1 (value x ⟨_, hq⟩).1 c
    then fderiv ℝ (fderiv ℝ fun z ↦ (h.choose_spec.choose z).2 (Fin.last n)) 0 else 0
  let ω' : Coords (n + 1) N × Canon.TopologicalSimplex b.len → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    fun q ↦ if h : inclPoint N q ∈ x.family.total then κ (value x ⟨_, h⟩).2 else 0
  have hH : ∀ q ∈ K, ∀ (h : inclPoint N q ∈ x.family.total) c,
      IsFrameChart (fibre x.family.total q.2) (inclPoint N q).1 (value x ⟨_, h⟩).1 c →
        H q = fderiv ℝ (fderiv ℝ fun z ↦ (c z).2 (Fin.last n)) 0 := fun q hq h c hc ↦ by
    have he : ∃ (hq : inclPoint N q ∈ x.family.total) (c : (Fin (n + 1) → ℝ) → Ambient (n + 1)),
        IsFrameChart (fibre x.family.total q.2) (inclPoint N q).1 (value x ⟨_, hq⟩).1 c :=
      ⟨h, c, hc⟩
    change dite _ _ _ = _
    rw [dif_pos he]
    exact fderiv_fderiv_lastTime_eq (p := ⟨inclPoint N q, h⟩) he.choose_spec.choose_spec hc
      (fderiv_lastTime_eq_zero (hKc hq) he.choose_spec.choose_spec)
      (fderiv_lastTime_eq_zero (hKc hq) hc)
  choose! V hV hc C₀ hC₀ hgood using fun p hp ↦
    exists_tie_near hN hκ hK hKc hA hθ hθF hH (ω' := ω') (fun q _ h ↦ dif_pos h) (p := p) hp
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover V hV
  let C := ∑ p ∈ t, C₀ p
  obtain ⟨η, hη, hηpos⟩ := ((t.eventually_all.2 fun p hp ↦ hgood p (ht p hp) C
    (Finset.single_le_sum (f := C₀) (fun i hi ↦ hC₀ i (ht i hi)) hp)).and
      self_mem_nhdsWithin).exists
  have hcont : ContinuousOn (fun q ↦ (H q, ω' q)) K := fun q hq ↦
    (hc q hq q ⟨hq, mem_of_mem_nhds (hV q hq)⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin K (hV q hq))
  refine ⟨fun q ↦ tieForm C (H q) (ω' q), η, hηpos, ?_, fun q u v ↦ ?_, fun q hq ↦ ?_⟩
  · exact (continuous_tieForm C).comp_continuousOn (f := fun q ↦ (H q, ω' q)) hcont
  · change tieForm C (H q) (ω' q) u v = tieForm C (H q) (ω' q) v u
    rw [tieForm_apply, tieForm_apply, tieQuadratic_comm]
  · obtain ⟨p, hp, hqV⟩ := mem_iUnion₂.1 (hKt hq)
    exact hη p hp q ⟨hq, hqV⟩

end CobordismGeneral.FramedFunctions
