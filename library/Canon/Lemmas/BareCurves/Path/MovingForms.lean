/-
Forms on a manifold that are restricted by moving embeddings.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.TameCurves

/-!
# Forms that are restricted by moving embeddings

A manifold moves in a vector space with a two-form that depends on the time.  If the form bounds the
energy, then its restrictions to the manifold depend continuously on the time.

## Main result

* `BareCurves.isContinuousFamily_of_restriction`
-/

open Filter Function Manifold SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {e : ℝ → X → V}

/-- The differentials of moving immersions are those at one time, followed by linear maps that
depend continuously on the time and the point. -/
theorem exists_eventually_mfderiv_eq
    (he : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ fun q : ℝ × X => e q.1 q.2) (t : ℝ) {x₀ : X}
    (hd : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) x₀)) :
    ∃ A : ℝ × V → V →L[ℝ] V, ContinuousAt A (t, e t x₀) ∧ ∀ᶠ q : ℝ × X in 𝓝 (t, x₀),
      ∀ v : TangentSpace 𝓘(ℝ, E) q.2, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e q.1) q.2 v : V) =
        A (q.1, e t q.2) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) q.2 v) := by
  have het : ∀ s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (e s) := fun s =>
    he.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨π, hπ, hπe⟩ := exists_localRetraction (het t) hd
  let c := chartAt E x₀
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm (π (e t x₀)) := by
    rw [hπe.self_of_nhds]
    exact contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (mem_chart_target E x₀))
  have h2 : ∀ᶠ x in 𝓝 x₀, c.symm (π (e t x)) = x := by
    filter_upwards [hπe, c.open_source.mem_nhds (mem_chart_source E x₀)] with x hx hx'
    rw [hx, c.left_inv hx']
  let Φ (q : ℝ × V) : V := e q.1 (c.symm (π q.2))
  have h0 : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) ∞ (fun q : ℝ × V => c.symm (π q.2)) (t, e t x₀) :=
    ContMDiffAt.comp (g := fun y => c.symm (π y)) (t, e t x₀) (h1.comp _ hπ)
      contDiff_snd.contMDiff.contMDiffAt
  have hΦ : ContDiffAt ℝ ∞ Φ (t, e t x₀) :=
    (he.contMDiffAt.comp (t, e t x₀) (contDiff_fst.contMDiff.contMDiffAt.prodMk h0)).contDiffAt
  refine ⟨fun q => (fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ V),
    (hΦ.fderiv_right (m := 0) (by simp)).continuousAt.clm_comp continuousAt_const, ?_⟩
  have h3 : Tendsto (fun q : ℝ × X => (q.1, e t q.2)) (𝓝 (t, x₀)) (𝓝 (t, e t x₀)) :=
    (continuous_fst.prodMk ((het t).continuous.comp continuous_snd)).tendsto (t, x₀)
  filter_upwards [h3.eventually ((hΦ.of_le (m := 1) (by simp)).eventually (by simp)),
    (continuous_snd.tendsto (t, x₀)).eventually h2.eventually_nhds] with q hq hq' v
  have h4 : HasFDerivAt (fun y => Φ (q.1, y)) ((fderiv ℝ Φ (q.1, e t q.2)).comp
      (ContinuousLinearMap.inr ℝ ℝ V)) (e t q.2) :=
    (hq.differentiableAt (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)
  have h5 := (h4.hasMFDerivAt.comp q.2
    ((het t).mdifferentiable (by simp) q.2).hasMFDerivAt).congr_of_eventuallyEq
      (f₁ := e q.1) (hq'.mono fun x hx => by simp only [comp_apply, Φ, hx])
  exact DFunLike.congr_fun h5.mfderiv v

/-- **Forms that are restricted by moving immersions** depend continuously on the time. -/
theorem isContinuousFamily_of_restriction {η : ℝ → V → V [⋀^Fin 2]→L[ℝ] ℝ}
    {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
    (he : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ fun q : ℝ × X => e q.1 q.2)
    (hd : ∀ t x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) x))
    (hη : ∀ t x, ContinuousAt (fun q : ℝ × V => η q.1 q.2) (t, e t x))
    (hσ : ∀ t x v w, (σ t).toFun x ![v, w] =
      η t (e t x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) x w]) {M : ℝ}
    (hM : 0 < M) (hJ : ∀ t x (v : TangentSpace 𝓘(ℝ, E) x),
      ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) x v)‖ ^ 2 ≤ M * (σ t).toFun x ![v, J t x v]) :
    IsContinuousFamily σ J := by
  intro t K hK ε hε
  refine hK.eventually_forall_of_forall_eventually fun x₀ _ => ?_
  obtain ⟨A, hA, hA'⟩ := exists_eventually_mfderiv_eq he t (hd t x₀)
  let G (q : ℝ × X) : V [⋀^Fin 2]→L[ℝ] ℝ :=
    (η q.1 (e q.1 q.2)).compContinuousLinearMap (A (q.1, e t q.2))
  have h1 : Tendsto (fun q : ℝ × X => (t, q.2)) (𝓝 (t, x₀)) (𝓝 (t, x₀)) :=
    (continuous_const.prodMk continuous_snd).tendsto (t, x₀)
  have hG : ContinuousAt G (t, x₀) := by
    have h2 : ContinuousAt (fun q : ℝ × X => η q.1 (e q.1 q.2)) (t, x₀) :=
      ContinuousAt.comp (g := fun q : ℝ × V => η q.1 q.2) (x := (t, x₀)) (hη t x₀)
        (continuous_fst.prodMk he.continuous).continuousAt
    have h3 : ContinuousAt (fun q : ℝ × X => A (q.1, e t q.2)) (t, x₀) :=
      ContinuousAt.comp (g := A) (x := (t, x₀)) hA
        (continuous_fst.prodMk (he.continuous.comp
          (continuous_const.prodMk continuous_snd))).continuousAt
    exact contDiff_alternating_compContinuousLinearMap.continuous.continuousAt.comp (h2.prodMk h3)
  have h2 : ∀ᶠ q in 𝓝 (t, x₀), ‖G q - G (t, q.2)‖ * M < ε := by
    have h3 := ((hG.tendsto.sub (hG.tendsto.comp h1)).norm.mul_const M)
    rw [sub_self, norm_zero, zero_mul] at h3
    exact h3.eventually_lt_const hε
  filter_upwards [h2, hA', h1.eventually hA'] with q hq hq1 hq2 v w
  let D (v : TangentSpace 𝓘(ℝ, E) q.2) : V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (e t) q.2 v
  have h3 : (σ q.1).toFun q.2 ![v, w] = G q ![D v, D w] := by
    rw [hσ, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    exacts [hq1 v, hq1 w]
  have h4 : (σ t).toFun q.2 ![v, w] = G (t, q.2) ![D v, D w] := by
    rw [hσ, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i
    exacts [hq2 v, hq2 w]
  rw [h3, h4, ← ContinuousAlternatingMap.sub_apply]
  have h5 : ‖D v‖ ^ 2 ≤ M * (σ t).toFun q.2 ![v, J t q.2 v] := hJ t q.2 v
  have h6 : ‖D w‖ ^ 2 ≤ M * (σ t).toFun q.2 ![w, J t q.2 w] := hJ t q.2 w
  refine (abs_apply_two_le _ _ _).trans ?_
  set S := (σ t).toFun q.2 ![v, J t q.2 v] + (σ t).toFun q.2 ![w, J t q.2 w] with hS
  have h7 : ‖D v‖ * ‖D w‖ ≤ M * S := by nlinarith [sq_nonneg (‖D v‖ - ‖D w‖)]
  have h8 : 0 ≤ S := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ ‖D v‖ * ‖D w‖).trans h7) hM
  calc ‖G q - G (t, q.2)‖ * ‖D v‖ * ‖D w‖ = ‖G q - G (t, q.2)‖ * (‖D v‖ * ‖D w‖) := mul_assoc _ _ _
    _ ≤ ‖G q - G (t, q.2)‖ * (M * S) := by gcongr
    _ = ‖G q - G (t, q.2)‖ * M * S := (mul_assoc _ _ _).symm
    _ ≤ ε * S := by gcongr

end BareCurves

end
