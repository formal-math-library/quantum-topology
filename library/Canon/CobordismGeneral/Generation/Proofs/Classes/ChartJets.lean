import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ChartJets

/-!
# Jets of the last time in frame charts, in every dimension

The data of a frame chart are read off the second and third derivatives of the last time and the
first derivative of all times.  Two charts with the same differential give, at a critical point,
the same data up to cubic terms off the kernel of the Hessian.

## Main definitions

* `CobordismGeneral.CriticalJet`, `ofJet`, `chartJet`.
* `CobordismGeneral.IsKernelDetermined Q`.

## Main results

* `CobordismGeneral.criticalData_eq_ofJet`.
* `CobordismGeneral.mem_of_comp_eq`: independence of the chart.
-/

open Set Filter Canon.Bordism
open CobordismLow.DimensionTwo.Framed (fderiv_fderiv_comp_of_fderiv_eq_zero
  iteratedDeriv_three_comp iteratedDeriv_three_line)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral

variable {n : ℕ} {L : Type}

/-- The Hessian, the third derivative, the differential of the times and the label, as multilinear
maps. -/
abbrev CriticalJet (n : ℕ) (L : Type := Fin n → Fin n → ℝ) : Type :=
  ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) ×
      ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) ×
    ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) × L

/-- The data of a jet: the cubic term is the third derivative on the diagonal. -/
def ofJet (z : CriticalJet n L) : CriticalData n L where
  hessian v w := z.1 v w
  cubic v := z.2.1 v v v
  slope v := z.2.2.1 v
  label := z.2.2.2

/-- The jets with a symmetric Hessian, as those of charts. -/
abbrev SymmetricJet (n : ℕ) (L : Type := Fin n → Fin n → ℝ) : Type :=
  {z : CriticalJet n L // ∀ v w, z.1 v w = z.1 w v}

/-- A condition on data reads the cubic term only on the kernel of a symmetric Hessian. -/
def IsKernelDetermined (Q : CriticalData n L → Prop) : Prop :=
  ∀ z z' : CriticalJet n L, (∀ v w, z.1 v w = z.1 w v) → z'.1 = z.1 → z'.2.2 = z.2.2 →
    (∀ v, z.1 v = 0 → z'.2.1 v v v = z.2.1 v v v) → Q (ofJet z) → Q (ofJet z')

/-- The negation of a condition read only on the kernel is one. -/
theorem IsKernelDetermined.not {Q : CriticalData n L → Prop} (hQ : IsKernelDetermined Q) :
    IsKernelDetermined fun J ↦ ¬ Q J :=
  fun z z' hs h₁ h₂ hc h hz' ↦ h (hQ z' z (fun v w ↦ by rw [h₁]; exact hs v w) h₁.symm h₂.symm
    (fun v hv ↦ (hc v (h₁ ▸ hv)).symm) hz')

/-- Conditions which read the cubic term only on the kernel are closed under conjunction. -/
theorem IsKernelDetermined.and {Q R : CriticalData n L → Prop}
    (hQ : IsKernelDetermined Q) (hR : IsKernelDetermined R) :
    IsKernelDetermined fun J ↦ Q J ∧ R J := fun z z' a b c d ↦
  And.imp (hQ z z' a b c d) (hR z z' a b c d)

/-- The jet of a chart and a label. -/
def chartJet (c : (Fin (n + 1) → ℝ) → Ambient (n + 1)) (a : L) : CriticalJet (n + 1) L :=
  (fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 (Fin.last n)) 0,
    fderiv ℝ (fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 (Fin.last n))) 0, fderiv ℝ (fun ξ ↦ (c ξ).2) 0, a)

variable {c c' : (Fin (n + 1) → ℝ) → Ambient (n + 1)}

/-- The last time is smooth in a chart with smooth times. -/
theorem contDiffAt_lastTime (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0) :
    ContDiffAt ℝ 3 (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 :=
  (contDiffAt_pi.1 hc (Fin.last n)).of_le (WithTop.coe_le_coe.2 le_top)

/-- The data of a chart are those of its jet. -/
theorem criticalData_eq_ofJet (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0) (a : L) :
    criticalData c a = ofJet (chartJet c a) := by
  have hf := contDiffAt_lastTime hc
  have h₁ : ∀ v w : (Fin (n + 1) → ℝ), fderiv ℝ
      (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ w) 0 v =
      fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 (Fin.last n)) 0 v w := fun v w ↦ by
    rw [fderiv_clm_apply ((hf.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp))
      (differentiableAt_const w)]
    simp
  have h₂ : ∀ v : (Fin (n + 1) → ℝ), iteratedDeriv 3 (fun r : ℝ ↦ (c (r • v)).2 (Fin.last n)) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 (Fin.last n))) 0 v v v := fun v ↦ by
    have hz : ((0 : ℝ) • v) = 0 := zero_smul ℝ v
    have hγ : ContDiffAt ℝ 3 (fun r : ℝ ↦ r • v) 0 := contDiffAt_id.smul contDiffAt_const
    have hd : deriv (fun r : ℝ ↦ r • v) = fun _ ↦ v := funext fun r ↦ by
      simpa using ((hasDerivAt_id r).smul_const v).deriv
    have h := iteratedDeriv_three_comp (t := fun η ↦ (c η).2 (Fin.last n)) (γ := fun r : ℝ ↦ r • v)
      (by rwa [hz]) hγ
    rw [Function.comp_def] at h
    rw [h, hz, hd]
    simp
  simp only [criticalData, ofJet, chartJet, h₁, h₂]

/-- The jet of a chart has a symmetric Hessian. -/
theorem chartJet_symm (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0)
    (a : L) (v w : Fin (n + 1) → ℝ) :
    (chartJet c a).1 v w = (chartJet c a).1 w v :=
  ((contDiffAt_lastTime hc).of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) v w

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {t : T → ℝ}
  {ψ ψ' : (Fin (n + 1) → ℝ) → T}

/-- **Independence of the chart.** Let two charts read the last time as one function of
submersions with the same value and differential.  Then the one has a critical point exactly when
the other has, and then a condition which reads the cubic term only on the kernel holds for the
one exactly when for the other. -/
theorem mem_of_comp_eq (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0)
    (hc' : ContDiffAt ℝ ∞ (fun ξ ↦ (c' ξ).2) 0) (ht : ContDiffAt ℝ 3 t (ψ 0))
    (hψ : ContDiffAt ℝ 3 ψ 0) (hψ' : ContDiffAt ℝ 3 ψ' 0) (h₀ : ψ' 0 = ψ 0)
    (h₁ : fderiv ℝ ψ' 0 = fderiv ℝ ψ 0) (hsurj : Function.Surjective (fderiv ℝ ψ 0))
    (hf : (fun ξ ↦ (c ξ).2 (Fin.last n)) =ᶠ[𝓝 0] t ∘ ψ)
    (hf' : (fun ξ ↦ (c' ξ).2 (Fin.last n)) =ᶠ[𝓝 0] t ∘ ψ')
    (hslope : fderiv ℝ (fun ξ ↦ (c' ξ).2) 0 = fderiv ℝ (fun ξ ↦ (c ξ).2) 0)
    {Q : CriticalData (n + 1) L → Prop} (hQ : IsKernelDetermined Q) {a : L}
    (hcrit : fderiv ℝ (fun ξ ↦ (c' ξ).2 (Fin.last n)) 0 = 0) :
    fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
      (Q (criticalData c a) → Q (criticalData c' a)) := by
  have ht' : ContDiffAt ℝ 3 t (ψ' 0) := by rwa [h₀]
  have hcomp : ∀ {φ : (Fin (n + 1) → ℝ) → T}, ContDiffAt ℝ 3 t (φ 0) → ContDiffAt ℝ 3 φ 0 →
      fderiv ℝ (t ∘ φ) 0 = (fderiv ℝ t (φ 0)).comp (fderiv ℝ φ 0) := fun hφ' hφ ↦
    fderiv_comp 0 (hφ'.differentiableAt (by simp)) (hφ.differentiableAt (by simp))
  have hd : fderiv ℝ t (ψ 0) = 0 := by
    rw [hf'.fderiv_eq, hcomp ht' hψ', h₀, h₁] at hcrit
    refine ContinuousLinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := hsurj y
    exact DFunLike.congr_fun hcrit v
  refine ⟨by rw [hf.fderiv_eq, hcomp ht hψ, hd, ContinuousLinearMap.zero_comp], ?_⟩
  rw [criticalData_eq_ofJet hc, criticalData_eq_ofJet hc']
  have hH : ∀ {φ : (Fin (n + 1) → ℝ) → T} {g : (Fin (n + 1) → ℝ) → ℝ}, ContDiffAt ℝ 3 φ 0 →
      φ 0 = ψ 0 → fderiv ℝ φ 0 = fderiv ℝ ψ 0 → g =ᶠ[𝓝 0] t ∘ φ →
      ∀ v w, fderiv ℝ (fderiv ℝ g) 0 v w =
      fderiv ℝ (fderiv ℝ t) (ψ 0) (fderiv ℝ ψ 0 v) (fderiv ℝ ψ 0 w) := by
    intro φ g hφ e₀ e₁ hg v w
    rw [hg.fderiv.fderiv_eq,
      fderiv_fderiv_comp_of_fderiv_eq_zero (by rwa [e₀]) hφ (by rwa [e₀]), e₀, e₁]
  refine hQ _ _ (fun v w ↦ ?_) ?_ ?_ fun v hv ↦ ?_
  · exact chartJet_symm hc a v w
  · refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    exact (hH hψ' h₀ h₁ hf' v w).trans (hH hψ rfl rfl hf v w).symm
  · exact Prod.ext hslope rfl
  · have hker : ∀ y, fderiv ℝ (fderiv ℝ t) (ψ 0) (fderiv ℝ ψ 0 v) y = 0 := fun y ↦ by
      obtain ⟨w, rfl⟩ := hsurj y
      exact (hH hψ rfl rfl hf v w).symm.trans (DFunLike.congr_fun hv w)
    have hline : Tendsto (fun r : ℝ ↦ r • v) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ v)
    have e : iteratedDeriv 3 (fun r : ℝ ↦ (c' (r • v)).2 (Fin.last n)) 0 =
        iteratedDeriv 3 (fun r : ℝ ↦ (c (r • v)).2 (Fin.last n)) 0 := by
      refine ((hf'.comp_tendsto hline).iteratedDeriv_eq 3).trans
        (Eq.trans ?_ ((hf.comp_tendsto hline).iteratedDeriv_eq 3).symm)
      refine (iteratedDeriv_three_line ht' hψ' (by rwa [h₀]) (by rwa [h₀, h₁])).trans
        (Eq.trans ?_ (iteratedDeriv_three_line ht hψ hd hker).symm)
      rw [h₀, h₁]
    exact (congrArg (fun J : CriticalData (n + 1) L ↦ J.cubic v)
        (criticalData_eq_ofJet hc' a)).symm.trans
      (e.trans (congrArg (fun J : CriticalData (n + 1) L ↦ J.cubic v) (criticalData_eq_ofJet hc a)))

end CobordismGeneral
