/-
The components of closed two-forms on the product of the line with a three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Fibre
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ThickForm
import Canon.Lemmas.Manifold.AlgebraConnection.Curvature
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Divergence.ChartField
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.Manifold.FrameStokes
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# The components of closed two-forms

A closed two-form on the product of the line with a framed three-manifold consists of a one-form and
a two-form on the slices that change with the time. The derivative of the two-form in time is the
exterior derivative of the one-form.

## Main results

* `EmbeddedContact.contMDiff_apply_of_boxForm`: the components are smooth.
* `EmbeddedContact.IsCountingForm.hasDerivAt_apply`: the derivative in time.
-/

open Manifold Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The coordinates of `ℝ × M` given by the chart of `M` at `x₀`. -/
def chartBox (S : (ℂ × ℂ) ≃L[ℝ] ℝ × Space) (x₀ : M) (p : ℂ × ℂ) : ℝ × M :=
  ((S p).1, (extChartAt (𝓡 3) x₀).symm (S p).2)

variable (S : (ℂ × ℂ) ≃L[ℝ] ℝ × Space) {x₀ : M} {p : ℂ × ℂ}

theorem isOpen_chartBox (x₀ : M) : IsOpen {p | (S p).2 ∈ (extChartAt (𝓡 3) x₀).target} :=
  (isOpen_extChartAt_target x₀).preimage (continuous_snd.comp S.continuous)

variable [IsManifold (𝓡 3) ∞ M]

theorem contMDiffOn_chartBox (x₀ : M) : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
    (chartBox S x₀) {p | (S p).2 ∈ (extChartAt (𝓡 3) x₀).target} :=
  (contDiff_fst.comp S.contDiff).contMDiff.contMDiffOn.prodMk
    ((contMDiffOn_extChartAt_symm x₀).comp (contDiff_snd.comp S.contDiff).contMDiff.contMDiffOn
      fun _ => id)

theorem boxDeriv_chartBox (hp : (S p).2 ∈ (extChartAt (𝓡 3) x₀).target) (u : ℂ × ℂ) :
    boxDeriv (chartBox S x₀) p u =
      ((S u).1, mfderiv 𝓘(ℝ, Space) (𝓡 3) (extChartAt (𝓡 3) x₀).symm (S p).2 (S u).2) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, Space) (𝓡 3) (extChartAt (𝓡 3) x₀).symm (S p).2 :=
    ((contMDiffOn_extChartAt_symm (n := 1) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hp)).mdifferentiableAt one_ne_zero
  have h2 : HasFDerivAt (fun q => (S q).2)
      ((ContinuousLinearMap.snd ℝ ℝ Space).comp (S : ℂ × ℂ →L[ℝ] ℝ × Space)) p :=
    (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp p S.hasFDerivAt
  have h3 : HasFDerivAt (fun q => (S q).1)
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp (S : ℂ × ℂ →L[ℝ] ℝ × Space)) p :=
    (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp p S.hasFDerivAt
  exact Prod.ext (DFunLike.congr_fun h3.fderiv u)
    (DFunLike.congr_fun (h1.hasMFDerivAt.comp p h2.hasMFDerivAt).mfderiv u)

variable {τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The components** on smooth fields of a two-form that is smooth in all coordinates. -/
theorem contMDiff_apply_of_boxForm (h : ∀ (Φ : ℂ × ℂ → ℝ × M) (W : Set (ℂ × ℂ)), IsOpen W →
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W → ContDiffOn ℝ ∞ (boxForm Φ τ) W)
    (a b : ℝ) {v w : (x : M) → TangentSpace (𝓡 3) x}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M))
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℝ × M => τ p ![(a, v p.2), (b, w p.2)] := fun ⟨t, x⟩ => by
  obtain ⟨S⟩ : Nonempty ((ℂ × ℂ) ≃L[ℝ] ℝ × Space) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp)
  have hW := isOpen_chartBox S x
  have h1 := h _ _ hW (contMDiffOn_chartBox S x)
  set W := {p | (S p).2 ∈ (extChartAt (𝓡 3) x).target}
  let P (v : (x : M) → TangentSpace (𝓡 3) x) (a : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
    S.symm (a, chartVectorField (E := Space) v x (S p).2)
  have h2 {v : (x : M) → TangentSpace (𝓡 3) x}
      (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) (a : ℝ) :
      ContDiffOn ℝ ∞ (P v a) W :=
    S.symm.contDiff.comp_contDiffOn (contDiffOn_const.prodMk
      ((contDiffOn_chartVectorField hv x).comp (contDiff_snd.comp S.contDiff).contDiffOn
        fun _ => id))
  have h3 (v : (x : M) → TangentSpace (𝓡 3) x) (a : ℝ) (p : ℂ × ℂ) (hp : p ∈ W) :
      boxDeriv (chartBox S x) p (P v a p) = (a, v (chartBox S x p).2) := by
    rw [boxDeriv_chartBox S hp, S.apply_symm_apply]
    exact congrArg (Prod.mk a) (mfderiv_extChartAt_symm_chartVectorField v x hp)
  have hP : ContDiffOn ℝ ∞ (fun p => ![P v a p, P w b p]) W :=
    contDiffOn_pi.2 (Fin.forall_fin_two.2 ⟨h2 hv a, h2 hw b⟩)
  have h4 : ContDiffOn ℝ ∞ (fun p => boxForm (chartBox S x) τ p ![P v a p, P w b p]) W :=
    (ContinuousLinearMap.cpolynomialOn_uncurry_of_multilinear
      (f := (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ :
        ((ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℂ × ℂ) ℝ))
      (s := univ)).contDiffOn.comp (h1.prodMk hP) fun _ _ => mem_univ _
  have h5 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : ℝ × M => S.symm (q.1, extChartAt (𝓡 3) x q.2)) (t, x) :=
    S.symm.contDiff.contMDiff.contMDiffAt.comp (t, x) (contMDiffAt_fst.prodMk_space
      (contMDiffAt_extChartAt.comp (t, x) contMDiffAt_snd))
  have h6 : S.symm (t, extChartAt (𝓡 3) x x) ∈ W := by
    simp only [W, mem_ofPred_eq, S.apply_symm_apply]
    exact mem_extChartAt_target x
  refine ((h4.contDiffAt (hW.mem_nhds h6)).contMDiffAt.comp (t, x) h5).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd (X := ℝ)).continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 3) x)] with q hq
  have h7 : S.symm (q.1, extChartAt (𝓡 3) x q.2) ∈ W := by
    simp only [W, mem_ofPred_eq, S.apply_symm_apply]
    exact (extChartAt (𝓡 3) x).map_source hq
  have h8 : chartBox S x (S.symm (q.1, extChartAt (𝓡 3) x q.2)) = q := by
    simp only [chartBox, S.apply_symm_apply]
    exact Prod.ext rfl ((extChartAt (𝓡 3) x).left_inv hq)
  have h9 : boxForm (chartBox S x) τ (S.symm (q.1, extChartAt (𝓡 3) x q.2))
      ![P v a (S.symm (q.1, extChartAt (𝓡 3) x q.2)),
        P w b (S.symm (q.1, extChartAt (𝓡 3) x q.2))] = τ q ![(a, v q.2), (b, w q.2)] := by
    rw [boxForm, ContinuousAlternatingMap.compContinuousLinearMap_apply, h8]
    refine congrArg (τ q) (funext fun i => ?_)
    fin_cases i
    · exact (h3 v a _ h7).trans (by rw [h8]; rfl)
    · exact (h3 w b _ h7).trans (by rw [h8]; rfl)
  exact h9.symm

namespace IsCountingForm

variable {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ} (h : IsCountingForm Z c τ)
include h

/-- **The components** of the form on smooth fields are smooth. -/
theorem contMDiff_apply (a b : ℝ) {v w : (x : M) → TangentSpace (𝓡 3) x}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M))
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => τ p ![(a, v p.2), (b, w p.2)] :=
  contMDiff_apply_of_boxForm h.contDiffOn a b hv hw

/-- **The derivative in time** of the two-form on the slices is the exterior derivative of the
one-form. -/
theorem hasDerivAt_apply {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (t : ℝ) (x : M) (k : Fin 3) :
    HasDerivAt (fun s => τ (s, x) ![(0, e (k + 1) x), (0, e (k + 2) x)])
      (frameCurl he (fun l y => τ (t, y) ![(1, 0), (0, e l y)]) k x) t := by
  obtain ⟨S⟩ : Nonempty ((ℂ × ℂ) ≃L[ℝ] ℝ × Space) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp)
  have hW := isOpen_chartBox S x
  have h1 := h.contDiffOn _ _ hW (contMDiffOn_chartBox S x)
  have h2 := h.extDeriv_eq_zero _ _ hW (contMDiffOn_chartBox S x)
  have hE (l : Fin 3) := contMDiff_totalSpace_of_isLocalFrameOn he l
  have h0 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, 0⟩ : TangentBundle (𝓡 3) M) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)
  have hμ (l : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => τ (t, y) ![(1, 0), (0, e l y)] :=
    (h.contMDiff_apply 1 0 h0 (hE l)).comp (contMDiff_const.prodMk contMDiff_id)
  have h3 : frameCurl he (fun l y => τ (t, y) ![(1, 0), (0, e l y)]) k x =
      Manifold.extDeriv (𝓡 3) (ofFrame he fun l y => τ (t, y) ![(1, 0), (0, e l y)]) x
        ![e (k + 1) x, e (k + 2) x] := (extDeriv_ofFrame_apply he hμ _ _ _).symm
  have hs := isSmoothForm_ofFrame he hμ
  set η := ofFrame he fun l y => τ (t, y) ![(1, 0), (0, e l y)]
  set σ := boxForm (chartBox S x) τ
  set W := {p | (S p).2 ∈ (extChartAt (𝓡 3) x).target}
  set z₀ := extChartAt (𝓡 3) x x
  have hz₀ : z₀ ∈ (extChartAt (𝓡 3) x).target := mem_extChartAt_target x
  have h8 : S.symm (t, z₀) ∈ W := by
    simp only [W, mem_ofPred_eq, S.apply_symm_apply]
    exact hz₀
  have hσ : HasFDerivAt σ (fderiv ℝ σ (S.symm (t, z₀))) (S.symm (t, z₀)) :=
    ((h1.contDiffAt (hW.mem_nhds h8)).differentiableAt (by simp)).hasFDerivAt
  -- the one-form on vectors
  have h4 (y : M) (v : Space) : η y ![v] = τ (t, y) ![(1, 0), (0, v)] := by
    let L : Space →ₗ[ℝ] ℝ := ((τ (t, y)).toMultilinearMap.toLinearMap ![(1, 0), 0] 1).comp
      (LinearMap.inr ℝ ℝ Space)
    have hL (w : Space) : L w = τ (t, y) ![(1, 0), (0, w)] :=
      congrArg (τ (t, y)) (by ext i : 1; fin_cases i <;> rfl)
    have h5 : L v = ∑ k, (he.toBasisAt (mem_univ y)).repr v k • L (e k y) := by
      refine (congrArg L ((he.toBasisAt (mem_univ y)).sum_repr v).symm).trans
        ((map_sum L _ _).trans (Finset.sum_congr rfl fun k _ => ?_))
      rw [he.toBasisAt_coe]
      exact L.map_smul _ _
    rw [← hL, h5]
    exact (ofFrame_apply he _ y v).trans (Finset.sum_congr rfl fun k _ => congrArg₂ (· • ·)
      (he.coeff_apply_of_mem (mem_univ y) (fun _ => v) k) (hL _).symm)
  -- the two-form in the chart
  have h5 (s : ℝ) (z : Space) (hz : z ∈ (extChartAt (𝓡 3) x).target) (a b : ℝ) (v w : Space) :
      σ (S.symm (s, z)) ![S.symm (a, v), S.symm (b, w)] = τ (s, (extChartAt (𝓡 3) x).symm z)
        ![(a, tangentCoordChange (𝓡 3) x ((extChartAt (𝓡 3) x).symm z)
          ((extChartAt (𝓡 3) x).symm z) v), (b, tangentCoordChange (𝓡 3) x
            ((extChartAt (𝓡 3) x).symm z) ((extChartAt (𝓡 3) x).symm z) w)] := by
    have hz' : (S (S.symm (s, z))).2 ∈ (extChartAt (𝓡 3) x).target := by rwa [S.apply_symm_apply]
    have h6 : mfderiv 𝓘(ℝ, Space) (𝓡 3) (extChartAt (𝓡 3) x).symm z =
        tangentCoordChange (𝓡 3) x ((extChartAt (𝓡 3) x).symm z) ((extChartAt (𝓡 3) x).symm z) := by
      have h7 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) (x₀ := x)
        (x := (extChartAt (𝓡 3) x).symm z) (by simpa using (extChartAt (𝓡 3) x).map_target hz)
      rwa [(extChartAt (𝓡 3) x).right_inv hz, ModelWithCorners.range_eq_univ,
        mfderivWithin_univ] at h7
    have h7 (c : ℝ) (u : Space) : boxDeriv (chartBox S x) (S.symm (s, z)) (S.symm (c, u)) =
        (c, tangentCoordChange (𝓡 3) x ((extChartAt (𝓡 3) x).symm z)
          ((extChartAt (𝓡 3) x).symm z) u) := by
      rw [boxDeriv_chartBox S hz', S.apply_symm_apply, S.apply_symm_apply, h6]
      rfl
    have h8 : chartBox S x (S.symm (s, z)) = (s, (extChartAt (𝓡 3) x).symm z) := by
      simp only [chartBox, S.apply_symm_apply]
    simp only [σ, boxForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [h8]
    refine congrArg (τ _) (funext fun i => ?_)
    fin_cases i
    · exact h7 a v
    · exact h7 b w
  have h6 (z : Space) (hz : z ∈ (extChartAt (𝓡 3) x).target) (w : Space) :
      formInChartB (𝓡 3) x η z ![w] = σ (S.symm (t, z)) ![S.symm (1, 0), S.symm (0, w)] := by
    rw [h5 t z hz, map_zero, ← h4]
    exact (formInChart_apply x η z _).trans (congrArg (η _) (by ext i : 1; fin_cases i; rfl))
  have h7 (u w : Space) : fderivWithin ℝ (formInChartB (𝓡 3) x η) (range (𝓡 3)) z₀ u ![w] =
      fderiv ℝ σ (S.symm (t, z₀)) (S.symm (0, u)) ![S.symm (1, 0), S.symm (0, w)] := by
    have h8 : (fun z => formInChartB (𝓡 3) x η z ![w]) =ᶠ[𝓝 z₀]
        fun z => σ (S.symm (t, z)) ![S.symm (1, 0), S.symm (0, w)] :=
      Filter.eventually_of_mem ((isOpen_extChartAt_target x).mem_nhds hz₀) fun z hz => h6 z hz w
    have h9 := (((hσ.continuousAlternatingMap_apply_const ![S.symm (1, 0), S.symm (0, w)]).comp z₀
      (S.symm.hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_right t z₀))).congr_of_eventuallyEq h8)
    have h10 : DifferentiableAt ℝ (formInChartB (𝓡 3) x η) z₀ := ((hs x).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hz₀)).differentiableAt (by simp)
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    exact (fderiv_continuousAlternatingMap_apply_const_apply h10 ![w] u).symm.trans
      (DFunLike.congr_fun h9.fderiv u)
  have h9 : HasDerivAt
      (fun s => σ (S.symm (s, z₀)) ![S.symm (0, e (k + 1) x), S.symm (0, e (k + 2) x)])
      (fderiv ℝ σ (S.symm (t, z₀)) (S.symm (1, 0))
        ![S.symm (0, e (k + 1) x), S.symm (0, e (k + 2) x)]) t := by
    have h10 := (hσ.continuousAlternatingMap_apply_const
      ![S.symm (0, e (k + 1) x), S.symm (0, e (k + 2) x)]).comp t
        (S.symm.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t z₀))
    exact h10.hasDerivAt
  refine (h9.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · exact (fderiv_apply_of_extDeriv (h2 (S.symm (t, z₀)) h8) _ _ _).trans
      ((congrArg₂ (· - ·) (h7 _ _) (h7 _ _)).symm.trans
        ((extDeriv_apply_eq_fderivWithin hs x _ _).symm.trans h3.symm))
  · have h10 (u : Space) : tangentCoordChange (𝓡 3) x x x u = u :=
      tangentCoordChange_self (mem_extChartAt_source x)
    have h11 (v w : Space) :
        σ (S.symm (s, z₀)) ![S.symm (0, v), S.symm (0, w)] = τ (s, x) ![(0, v), (0, w)] := by
      have h12 := h5 s z₀ hz₀ 0 0 v w
      rwa [extChartAt_to_inv, h10, h10] at h12
    exact (h11 _ _).symm

end IsCountingForm

end EmbeddedContact
