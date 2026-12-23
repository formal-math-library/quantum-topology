import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Classes
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Jets of the last time in frame charts

The data of a frame chart at a point are read off the second and third derivatives of the last
time in the chart.  At a critical point the second derivative depends only on the differential of
the chart, and the third derivative on the vectors of the kernel of the second does too, by the
chain rule along lines.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.CriticalJet`, `ofJet`: data given by multilinear maps.
* `CobordismLow.DimensionTwo.Framed.IsKernelDetermined Q`: `Q` reads the cubic term only on the
  kernel of the Hessian.
* `CobordismLow.DimensionTwo.Framed.chartJet c a`: the jet of a chart.

## Main results

* `CobordismLow.DimensionTwo.Framed.iteratedDeriv_three_comp`: the third derivative along a curve.
* `CobordismLow.DimensionTwo.Framed.criticalData_eq_ofJet`.
* `CobordismLow.DimensionTwo.Framed.mem_of_comp_eq`: independence of the chart.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

section ChainRule

variable {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup T]
  [NormedSpace ℝ T] {t : T → ℝ}

/-- At a critical point the second derivative of a composite is that of the outer function on the
images of the vectors. -/
theorem fderiv_fderiv_comp_of_fderiv_eq_zero {ψ : V → T} {z : V}
    (ht : ContDiffAt ℝ 3 t (ψ z)) (hψ : ContDiffAt ℝ 3 ψ z) (h₀ : fderiv ℝ t (ψ z) = 0)
    (v w : V) :
    fderiv ℝ (fderiv ℝ (t ∘ ψ)) z v w =
      fderiv ℝ (fderiv ℝ t) (ψ z) (fderiv ℝ ψ z v) (fderiv ℝ ψ z w) := by
  have he : fderiv ℝ (t ∘ ψ) =ᶠ[𝓝 z] fun y ↦ (fderiv ℝ t (ψ y)).comp (fderiv ℝ ψ y) := by
    filter_upwards [hψ.eventually (by simp),
      hψ.continuousAt.eventually (ht.eventually (by simp))] with y hy hy'
    exact fderiv_comp y (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have hc : HasFDerivAt (fun y ↦ fderiv ℝ t (ψ y))
      ((fderiv ℝ (fderiv ℝ t) (ψ z)).comp (fderiv ℝ ψ z)) z :=
    ((ht.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)).hasFDerivAt.comp z
      (hψ.differentiableAt (by simp)).hasFDerivAt
  have hd := ((hψ.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  rw [he.fderiv_eq, (hc.clm_comp hd).fderiv]
  simp [h₀]

/-- The third derivative of a function along a curve. -/
theorem iteratedDeriv_three_comp {γ : ℝ → T} (ht : ContDiffAt ℝ 3 t (γ 0))
    (hγ : ContDiffAt ℝ 3 γ 0) :
    iteratedDeriv 3 (t ∘ γ) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ t)) (γ 0) (deriv γ 0) (deriv γ 0) (deriv γ 0) +
        fderiv ℝ (fderiv ℝ t) (γ 0) (deriv (deriv γ) 0) (deriv γ 0) +
        2 * fderiv ℝ (fderiv ℝ t) (γ 0) (deriv γ 0) (deriv (deriv γ) 0) +
        fderiv ℝ t (γ 0) (deriv (deriv (deriv γ)) 0) := by
  have hder : ∀ {k : ℕ} {f : ℝ → T} {y}, ContDiffAt ℝ (k + 1) f y →
      ContDiffAt ℝ k (deriv f) y := fun {k f y} h ↦
    ((h.fderiv_right (m := k) le_rfl).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ rfl)
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 γ y ∧ ContDiffAt ℝ 3 t (γ y) :=
    (hγ.eventually (by simp)).and (hγ.continuousAt.eventually (ht.eventually (by simp)))
  have hfirst : ∀ᶠ y in 𝓝 (0 : ℝ), HasDerivAt (t ∘ γ) (fderiv ℝ t (γ y) (deriv γ y)) y :=
    hev.mono fun y hy ↦ (hy.2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
      (hy.1.differentiableAt (by simp)).hasDerivAt
  have hone : ∀ y, ContDiffAt ℝ 3 γ y → ContDiffAt ℝ 3 t (γ y) →
      HasDerivAt (fun r ↦ fderiv ℝ t (γ r)) (fderiv ℝ (fderiv ℝ t) (γ y) (deriv γ y)) y :=
    fun y hy hy' ↦
      ((hy'.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivAt y (hy.differentiableAt (by simp)).hasDerivAt
  have htwo : ∀ y, ContDiffAt ℝ 3 γ y →
      HasDerivAt (deriv γ) (deriv (deriv γ) y) y := fun y hy ↦
    ((hder (k := 2) hy).differentiableAt (by simp)).hasDerivAt
  have hsecond : ∀ᶠ y in 𝓝 (0 : ℝ), HasDerivAt (deriv (t ∘ γ))
      (fderiv ℝ (fderiv ℝ t) (γ y) (deriv γ y) (deriv γ y) +
        fderiv ℝ t (γ y) (deriv (deriv γ) y)) y := by
    filter_upwards [hev, hfirst.eventually_nhds] with y hy hfy
    exact ((hone y hy.1 hy.2).clm_apply (htwo y hy.1)).congr_of_eventuallyEq
      (hfy.mono fun r hr ↦ hr.deriv)
  have hthree : HasDerivAt (fun r ↦ fderiv ℝ (fderiv ℝ t) (γ r))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ t)) (γ 0) (deriv γ 0)) 0 :=
    (((ht.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hγ.differentiableAt (by simp)).hasDerivAt
  have hthree' : HasDerivAt (deriv (deriv γ)) (deriv (deriv (deriv γ)) 0) 0 :=
    ((hder (k := 1) (hder (k := 2) hγ)).differentiableAt (by simp)).hasDerivAt
  have h := ((hthree.clm_apply (htwo 0 hγ)).clm_apply (htwo 0 hγ)).add
    ((hone 0 hγ ht).clm_apply hthree')
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    (h.congr_of_eventuallyEq (hsecond.mono fun r hr ↦ hr.deriv)).deriv]
  simp only [add_apply]
  ring

/-- On a vector of the kernel of the second derivative at a critical point the third derivative of
a composite along the line is that of the outer function. -/
theorem iteratedDeriv_three_line {ψ : V → T}
    (ht : ContDiffAt ℝ 3 t (ψ 0)) (hψ : ContDiffAt ℝ 3 ψ 0) (h₀ : fderiv ℝ t (ψ 0) = 0) {v : V}
    (hker : ∀ y, fderiv ℝ (fderiv ℝ t) (ψ 0) (fderiv ℝ ψ 0 v) y = 0) :
    iteratedDeriv 3 (fun r : ℝ ↦ t (ψ (r • v))) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ t)) (ψ 0) (fderiv ℝ ψ 0 v) (fderiv ℝ ψ 0 v)
        (fderiv ℝ ψ 0 v) := by
  have hz : ψ ((0 : ℝ) • v) = ψ 0 := by rw [zero_smul]
  have hγ : ContDiffAt ℝ 3 (fun r : ℝ ↦ ψ (r • v)) 0 :=
    ContDiffAt.comp (g := ψ) 0 (by rwa [zero_smul]) (contDiffAt_id.smul contDiffAt_const)
  have hd : deriv (fun r : ℝ ↦ ψ (r • v)) 0 = fderiv ℝ ψ 0 v := by
    have h : HasDerivAt (fun r : ℝ ↦ r • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact ((hψ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h
      (zero_smul ℝ v).symm).deriv
  have h := iteratedDeriv_three_comp (t := t) (γ := fun r : ℝ ↦ ψ (r • v)) (by rwa [hz]) hγ
  rw [Function.comp_def] at h
  rw [h, hd]
  simp [h₀, hker, ((ht.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq _
    (fderiv ℝ ψ 0 v)]

end ChainRule

/-- The Hessian, the third derivative, the differential of the first time and the label, as
multilinear maps. -/
abbrev CriticalJet : Type :=
  (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) × (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) ×
    (ℝ × ℝ →L[ℝ] ℝ) × (ℝ × ℝ)

/-- The data of a jet: the cubic term is the third derivative on the diagonal. -/
def ofJet (z : CriticalJet) : CriticalData where
  hessian v w := z.1 v w
  cubic v := z.2.1 v v v
  slope v := z.2.2.1 v
  label := z.2.2.2

/-- A condition on data reads the cubic term only on the kernel of a symmetric Hessian. -/
def IsKernelDetermined (Q : CriticalData → Prop) : Prop :=
  ∀ z z' : CriticalJet, (∀ v w, z.1 v w = z.1 w v) → z'.1 = z.1 → z'.2.2 = z.2.2 →
    (∀ v, z.1 v = 0 → z'.2.1 v v v = z.2.1 v v v) → Q (ofJet z) → Q (ofJet z')

/-- The negation of a condition read only on the kernel is one. -/
theorem IsKernelDetermined.not {Q : CriticalData → Prop} (hQ : IsKernelDetermined Q) :
    IsKernelDetermined fun J ↦ ¬ Q J :=
  fun z z' hs h₁ h₂ hc h hz' ↦ h (hQ z' z (fun v w ↦ by rw [h₁]; exact hs v w) h₁.symm h₂.symm
    (fun v hv ↦ (hc v (h₁ ▸ hv)).symm) hz')

/-- Conditions which read the cubic term only on the kernel are closed under disjunction. -/
theorem IsKernelDetermined.or {Q R : CriticalData → Prop}
    (hQ : IsKernelDetermined Q) (hR : IsKernelDetermined R) :
    IsKernelDetermined fun J ↦ Q J ∨ R J := fun z z' a b c d ↦
  Or.imp (hQ z z' a b c d) (hR z z' a b c d)

/-- Conditions which read the cubic term only on the kernel are closed under conjunction. -/
theorem IsKernelDetermined.and {Q R : CriticalData → Prop}
    (hQ : IsKernelDetermined Q) (hR : IsKernelDetermined R) :
    IsKernelDetermined fun J ↦ Q J ∧ R J := fun z z' a b c d ↦
  And.imp (hQ z z' a b c d) (hR z z' a b c d)

/-- The jet of a chart and a label. -/
def chartJet (c : ℝ × ℝ → Ambient 2) (a : ℝ × ℝ) : CriticalJet :=
  (fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0,
    fderiv ℝ (fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1)) 0, fderiv ℝ (fun ξ ↦ (c ξ).2 0) 0, a)

variable {c c' : ℝ × ℝ → Ambient 2}

/-- The last time is smooth in a chart with smooth times. -/
theorem contDiffAt_lastTime (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0) :
    ContDiffAt ℝ 3 (fun ξ ↦ (c ξ).2 1) 0 :=
  (contDiffAt_pi.1 hc 1).of_le (WithTop.coe_le_coe.2 le_top)

/-- The data of a chart are those of its jet. -/
theorem criticalData_eq_ofJet (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0) (a : ℝ × ℝ) :
    criticalData c a = ofJet (chartJet c a) := by
  have hf := contDiffAt_lastTime hc
  have h₁ : ∀ v w : ℝ × ℝ, fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 1) ξ w) 0 v =
      fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0 v w := fun v w ↦ by
    rw [fderiv_clm_apply ((hf.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp))
      (differentiableAt_const w)]
    simp
  have h₂ : ∀ v : ℝ × ℝ, iteratedDeriv 3 (fun r : ℝ ↦ (c (r • v)).2 1) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1)) 0 v v v := fun v ↦ by
    have hz : ((0 : ℝ) • v) = 0 := zero_smul ℝ v
    have hγ : ContDiffAt ℝ 3 (fun r : ℝ ↦ r • v) 0 := contDiffAt_id.smul contDiffAt_const
    have hd : deriv (fun r : ℝ ↦ r • v) = fun _ ↦ v := funext fun r ↦ by
      simpa using ((hasDerivAt_id r).smul_const v).deriv
    have h := iteratedDeriv_three_comp (t := fun η ↦ (c η).2 1) (γ := fun r : ℝ ↦ r • v)
      (by rwa [hz]) hγ
    rw [Function.comp_def] at h
    rw [h, hz, hd]
    simp
  simp only [criticalData, ofJet, chartJet, h₁, h₂]

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {t : T → ℝ}
  {ψ ψ' : ℝ × ℝ → T}

/-- **Independence of the chart.** Let two charts read the last time as one function of
submersions with the same value and differential.  Then the one has a critical point exactly when
the other has, and then a condition which reads the cubic term only on the kernel holds for the
one exactly when for the other. -/
theorem mem_of_comp_eq (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0)
    (hc' : ContDiffAt ℝ ∞ (fun ξ ↦ (c' ξ).2) 0) (ht : ContDiffAt ℝ 3 t (ψ 0))
    (hψ : ContDiffAt ℝ 3 ψ 0) (hψ' : ContDiffAt ℝ 3 ψ' 0) (h₀ : ψ' 0 = ψ 0)
    (h₁ : fderiv ℝ ψ' 0 = fderiv ℝ ψ 0) (hsurj : Function.Surjective (fderiv ℝ ψ 0))
    (hf : (fun ξ ↦ (c ξ).2 1) =ᶠ[𝓝 0] t ∘ ψ) (hf' : (fun ξ ↦ (c' ξ).2 1) =ᶠ[𝓝 0] t ∘ ψ')
    (hslope : fderiv ℝ (fun ξ ↦ (c' ξ).2 0) 0 = fderiv ℝ (fun ξ ↦ (c ξ).2 0) 0)
    {Q : CriticalData → Prop} (hQ : IsKernelDetermined Q) {a : ℝ × ℝ}
    (hcrit : fderiv ℝ (fun ξ ↦ (c' ξ).2 1) 0 = 0) :
    fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 ∧ (Q (criticalData c a) → Q (criticalData c' a)) := by
  have ht' : ContDiffAt ℝ 3 t (ψ' 0) := by rwa [h₀]
  have hcomp : ∀ {φ : ℝ × ℝ → T}, ContDiffAt ℝ 3 t (φ 0) → ContDiffAt ℝ 3 φ 0 →
      fderiv ℝ (t ∘ φ) 0 = (fderiv ℝ t (φ 0)).comp (fderiv ℝ φ 0) := fun hφ' hφ ↦
    fderiv_comp 0 (hφ'.differentiableAt (by simp)) (hφ.differentiableAt (by simp))
  have hd : fderiv ℝ t (ψ 0) = 0 := by
    rw [hf'.fderiv_eq, hcomp ht' hψ', h₀, h₁] at hcrit
    refine ContinuousLinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := hsurj y
    exact DFunLike.congr_fun hcrit v
  refine ⟨by rw [hf.fderiv_eq, hcomp ht hψ, hd, ContinuousLinearMap.zero_comp], ?_⟩
  rw [criticalData_eq_ofJet hc, criticalData_eq_ofJet hc']
  have hH : ∀ {φ : ℝ × ℝ → T} {g : ℝ × ℝ → ℝ}, ContDiffAt ℝ 3 φ 0 → φ 0 = ψ 0 →
      fderiv ℝ φ 0 = fderiv ℝ ψ 0 → g =ᶠ[𝓝 0] t ∘ φ → ∀ v w, fderiv ℝ (fderiv ℝ g) 0 v w =
      fderiv ℝ (fderiv ℝ t) (ψ 0) (fderiv ℝ ψ 0 v) (fderiv ℝ ψ 0 w) := by
    intro φ g hφ e₀ e₁ hg v w
    rw [hg.fderiv.fderiv_eq,
      fderiv_fderiv_comp_of_fderiv_eq_zero (by rwa [e₀]) hφ (by rwa [e₀]), e₀, e₁]
  refine hQ _ _ (fun v w ↦ ?_) ?_ ?_ fun v hv ↦ ?_
  · exact ((contDiffAt_lastTime hc).of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp) v w
  · refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    exact (hH hψ' h₀ h₁ hf' v w).trans (hH hψ rfl rfl hf v w).symm
  · exact Prod.ext hslope rfl
  · have hker : ∀ y, fderiv ℝ (fderiv ℝ t) (ψ 0) (fderiv ℝ ψ 0 v) y = 0 := fun y ↦ by
      obtain ⟨w, rfl⟩ := hsurj y
      exact (hH hψ rfl rfl hf v w).symm.trans (DFunLike.congr_fun hv w)
    have hline : Tendsto (fun r : ℝ ↦ r • v) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ v)
    have e : iteratedDeriv 3 (fun r : ℝ ↦ (c' (r • v)).2 1) 0 =
        iteratedDeriv 3 (fun r : ℝ ↦ (c (r • v)).2 1) 0 := by
      refine ((hf'.comp_tendsto hline).iteratedDeriv_eq 3).trans
        (Eq.trans ?_ ((hf.comp_tendsto hline).iteratedDeriv_eq 3).symm)
      refine (iteratedDeriv_three_line ht' hψ' (by rwa [h₀]) (by rwa [h₀, h₁])).trans
        (Eq.trans ?_ (iteratedDeriv_three_line ht hψ hd hker).symm)
      rw [h₀, h₁]
    exact (congrArg (fun J : CriticalData ↦ J.cubic v) (criticalData_eq_ofJet hc' a)).symm.trans
      (e.trans (congrArg (fun J : CriticalData ↦ J.cubic v) (criticalData_eq_ofJet hc a)))

end CobordismLow.DimensionTwo.Framed
