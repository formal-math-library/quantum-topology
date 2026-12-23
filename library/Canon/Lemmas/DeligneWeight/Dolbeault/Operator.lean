/-
The equation `∂̄ g = f` in one of several complex variables.
-/
import Canon.Lemmas.DeligneWeight.Dolbeault.Contraction
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Cauchy
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# The equation `∂̄ g = f` in one of several variables

A smooth function `f` on a polydisc is `∂̄ g` for the coordinate `j` on a smaller polydisc.  The
solution `g` is the Cauchy transform of `f` in this coordinate, so it is holomorphic in the other
coordinates in which `f` is holomorphic, and has values in the closed subspaces in which `f` has.

## Main result

* `FurtherNotions.DeligneWeight.exists_dbarDeriv_eq`
-/

open Complex Set Metric Topology MeasureTheory LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful
open scoped ContDiff

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {d : ℕ}

/-- The integral of a function with values in a closed subspace is in this subspace. -/
theorem integral_mem_of_isClosed [CompleteSpace V] {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} {S : Submodule ℂ V} (hS : IsClosed (S : Set V)) {f : α → V}
    (h : ∀ a, f a ∈ S) : ∫ a, f a ∂μ ∈ S := by
  have := hS.completeSpace_coe
  have h1 := S.subtypeₗᵢ.integral_comp_comm (μ := μ) fun a => ⟨f a, h a⟩
  exact h1.symm ▸ (∫ a, (⟨f a, h a⟩ : S) ∂μ).2

/-- The derivative of a family of Cauchy transforms in a direction of the parameters that does not
move the point. -/
theorem fderiv_cauchyTransform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℂ → V} {s : Set E} {K : Set ℂ} (hs : IsOpen s) (hK : IsCompact K)
    (h0 : ∀ x, ∀ z ∉ K, G x z = 0) (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (s ×ˢ univ))
    (l : E →L[ℝ] ℂ) {x v : E} (hx : x ∈ s) (hv : l v = 0) :
    fderiv ℝ (fun y => cauchyTransform (G y) (l y)) x v =
      cauchyTransform (fun z => fderiv ℝ (fun y => G y z) x v) (l x) := by
  have hG' : ContDiffOn ℝ 1 (Function.uncurry G) (s ×ˢ univ) := hG.of_le (by simp)
  have hopen : IsOpen (s ×ˢ (univ : Set ℂ)) := hs.prod isOpen_univ
  have hD0 : ∀ z ∉ K, fderiv ℝ (Function.uncurry G) (x, z) = 0 := by
    intro z hz
    refine HasFDerivAt.fderiv (hasFDerivAt_zero_of_eventually_const 0 ?_)
    filter_upwards [continuousAt_snd.eventually (hK.isClosed.isOpen_compl.mem_nhds hz)]
      with q hq using h0 q.1 q.2 hq
  have hDc : Continuous fun z => fderiv ℝ (Function.uncurry G) (x, z) :=
    (hG'.continuousOn_fderiv_of_isOpen hopen le_rfl).comp_continuous (by fun_prop)
      fun z => ⟨hx, mem_univ z⟩
  have hD : ∀ z, fderiv ℝ (fun y => G y z) x v = fderiv ℝ (Function.uncurry G) (x, z) (v, 0) := by
    intro z
    have h1 : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) (x, z)) (x, z) :=
      ((hG'.contDiffAt (hopen.mem_nhds ⟨hx, mem_univ z⟩)).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x z)
    rw [show fderiv ℝ (fun y => G y z) x = _ from h2.fderiv]
    simp
  obtain ⟨A, hA, hA'⟩ : ∃ A : E × ℂ →L[ℝ] V,
      HasFDerivAt (fun q : E × ℂ => cauchyTransform (G q.1) q.2) A (x, l x) ∧
        A (v, 0) = cauchyTransform (fun z => fderiv ℝ (Function.uncurry G) (x, z) (v, 0)) (l x) :=
    ⟨_, hasFDerivAt_convolution_right_with_param (μ := volume) (ContinuousLinearMap.lsmul ℝ ℂ)
      hs hK (fun y z _ => h0 y z) locallyIntegrable_cauchyKernel hG' (x, l x) hx,
      convolution_precompR_apply (μ := volume) (ContinuousLinearMap.lsmul ℝ ℂ)
        locallyIntegrable_cauchyKernel (.intro hK hD0) hDc (l x) (v, 0)⟩
  have h2 : HasFDerivAt (fun y => (y, l y)) ((ContinuousLinearMap.id ℝ E).prod l) x :=
    (hasFDerivAt_id x).prodMk l.hasFDerivAt
  have h3 := hA.comp x h2
  rw [show fderiv ℝ (fun y => cauchyTransform (G y) (l y)) x = _ from h3.fderiv]
  simp only [hD, ← hA']
  simp [hv]

/-- The derivative of the change of a coordinate to a fixed value. -/
theorem hasFDerivAt_update_left (j : Fin d) (ζ : ℂ) (z : Fin d → ℂ) :
    HasFDerivAt (fun y : Fin d → ℂ => Function.update y j ζ)
      (.id ℝ _ - (ContinuousLinearMap.single ℝ (fun _ => ℂ) j).comp (.proj j)) z := by
  have h : (fun y : Fin d → ℂ => Function.update y j ζ) = fun y =>
      (.id ℝ _ - (ContinuousLinearMap.single ℝ (fun _ => ℂ) j).comp (.proj j) :
        (Fin d → ℂ) →L[ℝ] Fin d → ℂ) y + Pi.single j ζ := by
    funext y k
    rcases eq_or_ne k j with rfl | hk <;> simp [*]
  exact h ▸ (ContinuousLinearMap.hasFDerivAt _).add_const _

theorem dbarDeriv_single (i : Fin d) (f : (Fin d → ℂ) → V) (z : Fin d → ℂ) :
    dbarDeriv (.lsmul ℝ ℂ I) (Pi.single i 1) f z =
      fderiv ℝ f z (Pi.single i 1) + I • fderiv ℝ f z (Pi.single i I) := by
  rw [dbarDeriv, ContinuousLinearMap.lsmul_apply, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- **The equation `∂̄ g = f` in one variable**, on a polydisc. -/
theorem exists_dbarDeriv_eq [CompleteSpace V] (x : Fin d → ℂ) (j : Fin d) {r R : ℝ} (hr : 0 < r)
    (hR : r < R) {f : (Fin d → ℂ) → V} (hf : ContDiffOn ℝ ∞ f (ball x R)) :
    ∃ g : (Fin d → ℂ) → V, ContDiffOn ℝ ∞ g (ball x R) ∧
      (∀ z ∈ ball x r, dbarDeriv (.lsmul ℝ ℂ I) (Pi.single j 1) g z = f z) ∧
      (∀ i ≠ j, (∀ z ∈ ball x R, dbarDeriv (.lsmul ℝ ℂ I) (Pi.single i 1) f z = 0) →
        ∀ z ∈ ball x R, dbarDeriv (.lsmul ℝ ℂ I) (Pi.single i 1) g z = 0) ∧
      ∀ S : Submodule ℂ V, IsClosed (S : Set V) → (∀ z ∈ ball x R, f z ∈ S) →
        ∀ z ∈ ball x R, g z ∈ S := by
  let ψ : ContDiffBump (x j) := ⟨r, (r + R) / 2, hr, by linarith⟩
  let G : (Fin d → ℂ) → ℂ → V := fun z ζ => ψ ζ • f (Function.update z j ζ)
  have hupd : ∀ z ∈ ball x R, ∀ ζ ∈ ball (x j) R, Function.update z j ζ ∈ ball x R := by
    intro z hz ζ hζ
    refine (dist_pi_lt_iff (hr.trans hR)).2 fun i => ?_
    rcases eq_or_ne i j with rfl | hi
    · simpa using hζ
    · simpa [hi] using (dist_pi_lt_iff (hr.trans hR)).1 hz i
  have hG0 : ∀ z, ∀ ζ ∉ closedBall (x j) ((r + R) / 2), G z ζ = 0 := fun z ζ hζ => by
    simp only [G, ψ.zero_of_le_dist (not_le.1 hζ).le, zero_smul]
  have hball : closedBall (x j) ((r + R) / 2) ⊆ ball (x j) R := closedBall_subset_ball (by linarith)
  have hU : ContDiff ℝ ∞ fun q : (Fin d → ℂ) × ℂ => Function.update q.1 j q.2 :=
    contDiff_pi.2 fun i => by
      rcases eq_or_ne i j with rfl | hi
      · simpa using contDiff_snd
      · simp only [Function.update_of_ne hi]
        exact (contDiff_apply ℝ ℂ i).comp contDiff_fst
  have hK := isCompact_closedBall (x j) ((r + R) / 2)
  have hG : ContDiffOn ℝ ∞ (Function.uncurry G) (ball x R ×ˢ univ) := by
    rintro ⟨z, ζ⟩ ⟨hz, -⟩
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hζ : ζ ∈ closedBall (x j) ((r + R) / 2)
    · exact (ψ.contDiff.contDiffAt.comp (z, ζ) contDiffAt_snd).smul
        ((hf.contDiffAt (isOpen_ball.mem_nhds (hupd z hz ζ (hball hζ)))).comp (z, ζ) hU.contDiffAt)
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hK.isClosed.isOpen_compl.mem_nhds hζ)]
        with q hq using hG0 q.1 q.2 hq
  let g : (Fin d → ℂ) → V := fun z => (2 : ℂ)⁻¹ • cauchyTransform (G z) (z j)
  have hg : ContDiffOn ℝ ∞ g (ball x R) :=
    (contDiffOn_convolution_right_with_param_comp (n := ⊤) (ContinuousLinearMap.lsmul ℝ ℂ)
      (contDiff_apply ℝ ℂ j).contDiffOn isOpen_ball hK (fun z ζ _ => hG0 z ζ)
      locallyIntegrable_cauchyKernel hG).const_smul _
  refine ⟨g, hg, fun z hz => ?_, fun i hi hfi z hz => ?_, fun S hS hfS z hz => ?_⟩
  · have hz' : z ∈ ball x R := ball_subset_ball hR.le hz
    have hGz : ContDiff ℝ ∞ (G z) := contDiffOn_univ.1 <|
      hG.comp (contDiff_prodMk_right z).contDiffOn fun ζ _ => ⟨hz', mem_univ ζ⟩
    have hGc : HasCompactSupport (G z) := .intro hK (hG0 z)
    have h1 : (fun ζ => g (Function.update z j ζ)) =
        fun ζ => (2 : ℂ)⁻¹ • cauchyTransform (G z) ζ := by
      funext ζ
      simp [g, G]
    have h2 : HasFDerivAt g (fderiv ℝ g z) (Function.update z j (z j)) := by
      rw [Function.update_eq_self]
      exact ((hg.contDiffAt (isOpen_ball.mem_nhds hz')).differentiableAt (by simp)).hasFDerivAt
    have h3 := h2.comp (z j) (hasFDerivAt_update (𝕜 := ℝ) z (z j))
    have h4 : ∀ c : ℂ, fderiv ℝ g z (Pi.single j c) =
        fderiv ℝ (fun ζ => (2 : ℂ)⁻¹ • cauchyTransform (G z) ζ) (z j) c := by
      intro c
      rw [← h1, show fderiv ℝ (fun ζ => g (Function.update z j ζ)) (z j) = _ from h3.fderiv]
      refine congrArg (fderiv ℝ g z) (funext fun i => ?_)
      rcases eq_or_ne i j with rfl | hi <;> simp [*]
    have h5 : dbarDeriv (.lsmul ℝ ℂ I) (Pi.single j 1) g z =
        (2 : ℂ) • dzbar (fun ζ => (2 : ℂ)⁻¹ • cauchyTransform (G z) ζ) (z j) := by
      rw [dbarDeriv_single, dzbar, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, ← h4, ← h4]
    rw [h5, (dz_const_smul _ ((contDiff_cauchyTransform hGz hGc).differentiable (by simp) _)).2,
      dzbar_cauchyTransform hGz hGc, smul_smul]
    simp [G, ψ.one_of_mem_closedBall (ball_subset_closedBall ((dist_pi_lt_iff hr).1 hz j))]
  · let D : ℂ → ℂ → V := fun c ζ => fderiv ℝ (fun y => G y ζ) z (Pi.single i c)
    have hD : ∀ c, fderiv ℝ g z (Pi.single i c) = (2 : ℂ)⁻¹ • cauchyTransform (D c) (z j) := by
      intro c
      have h1 := fderiv_cauchyTransform isOpen_ball hK hG0 hG (.proj j) (v := Pi.single i c) hz
        (by simp [hi.symm])
      have h2 := fderiv_const_smul_field (𝕜 := ℝ) (2 : ℂ)⁻¹
        (f := fun y => cauchyTransform (G y) (y j))
      exact (DFunLike.congr_fun (congrFun h2 z) _).trans
        (congrArg (fun v : V => (2 : ℂ)⁻¹ • v) h1)
    have hI : D 1 = fun ζ => -I • D I ζ := by
      funext ζ
      by_cases hζ : ζ ∈ closedBall (x j) ((r + R) / 2)
      · have hu := hupd z hz ζ (hball hζ)
        have h1 : HasFDerivAt f (fderiv ℝ f (Function.update z j ζ)) (Function.update z j ζ) :=
          ((hf.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
        have h2 : HasFDerivAt (fun y => G y ζ) _ z :=
          (h1.comp z (hasFDerivAt_update_left j ζ z)).const_smul (ψ ζ)
        have h3 : ∀ c, D c ζ = ψ ζ • fderiv ℝ f (Function.update z j ζ) (Pi.single i c) := by
          intro c
          simp only [D, h2.fderiv]
          simp [hi.symm]
        have h4 := hfi _ hu
        rw [dbarDeriv_single] at h4
        rw [h3, h3, eq_neg_of_add_eq_zero_left h4, smul_neg, neg_smul, smul_comm]
      · simp [D, hG0 _ ζ hζ]
    have h1 : cauchyTransform (fun ζ => -I • D I ζ) (z j) = -I • cauchyTransform (D I) (z j) := by
      rw [cauchyTransform, cauchyTransform, ← integral_smul]
      exact integral_congr_ae (.of_forall fun w => smul_comm _ _ _)
    rw [dbarDeriv_single, hD, hD, hI, h1, smul_comm I, ← smul_add, neg_smul, neg_add_cancel,
      smul_zero]
  · refine S.smul_mem _ (integral_mem_of_isClosed hS fun ζ => S.smul_mem _ ?_)
    by_cases hζ : z j - ζ ∈ closedBall (x j) ((r + R) / 2)
    · exact S.smul_of_tower_mem _ (hfS _ (hupd z hz _ (hball hζ)))
    · rw [hG0 z _ hζ]
      exact zero_mem _

end FurtherNotions.DeligneWeight

end
